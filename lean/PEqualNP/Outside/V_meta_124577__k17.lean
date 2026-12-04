import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_124577__k17
namespace SparseFoundation
namespace Group4.Fanout
open Finset
open Relation
open scoped BigOperators
structure OrderedCircuit (N : Nat) where
 input : Finset (Fin N)
 parents : Fin N → Finset (Fin N)
 isOr : Fin N → Bool
 inputParents : ∀ w ∈ input,parents w = ∅
 parentsCard : ∀ w ∉ input,(parents w).card = 2
 earlier : ∀ {w v},v ∈ parents w → v < w
 value : Finset (Fin N) → Fin N → Bool
 inputValue : ∀ P w,w ∈ input → value P w = decide (w ∈ P)
 gateValue : ∀ P w,w ∉ input → value P w =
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
 D.users v = {w} ∧ D.isOr w = true
abbrev orPath := ReflTransGen D.orStep
def OrEnd (v w : Fin N) : Prop :=
 D.orPath v w ∧ ¬ ∃ z,D.orStep w z
theorem unique_user {v w z : Fin N} (hx : D.users v = {w}) (hz : v ∈ D.parents z) :
  z = w := by
 have h := (D.mem_users).mpr hz
 rwa [hx,mem_singleton] at h
theorem successor_parent {v w : Fin N} (h : D.orStep v w) : v ∈ D.parents w :=
 (D.mem_users).mp (by rw [h.1]; exact mem_singleton_self _)
theorem successor_lt {v w : Fin N} (h : D.orStep v w) : v < w :=
 D.earlier (D.successor_parent h)
theorem successor_eq {v w z : Fin N} (hw : D.orStep v w) (hz : D.orStep v z) : z = w :=
 D.unique_user hw.1 (D.successor_parent hz)
theorem find_end (v : Fin N) : ∃ w,D.OrEnd v w := by
 induction v using (measure (fun w : Fin N => N - w.val)).wf.induction with
 | h v ih =>
  by_cases next : ∃ z,D.orStep v z
  ·obtain ⟨z,hz⟩ := next
   have lt := D.successor_lt hz
   have hlt : N - z.val < N - v.val := by
    have hzN := z.isLt
    change v.val < z.val at lt
    omega
   obtain ⟨w,hp,hf⟩ := ih z hlt
   exact ⟨w,hp.head hz,hf⟩
  ·exact ⟨v,.refl,next⟩
theorem end_or_follow {v w : Fin N} (h : D.OrEnd v w) :
  ∀ a,D.orPath v a → a = w ∨ ∃ b,D.orStep a b := by
 obtain ⟨p,stop⟩ := h
 induction p using ReflTransGen.head_induction_on with
 | refl =>
  intro a pa
  rcases pa.cases_head with h | ⟨b,wb,_⟩
  ·exact Or.inl h.symm
  ·exact False.elim (stop ⟨b,wb⟩)
 | head hst _ ih =>
  intro a pa
  rcases pa.cases_head with rfl | ⟨b,hb,ba⟩
  ·exact Or.inr ⟨_,hst⟩
  ·rw [D.successor_eq hst hb] at ba
   exact ih a ba
theorem suffix_to_end {v w : Fin N} (h : D.OrEnd v w) :
  ∀ a,D.orPath v a → D.orPath a w := by
 obtain ⟨p,stop⟩ := h
 induction p using ReflTransGen.head_induction_on with
 | refl =>
  intro a pa
  rcases pa.cases_head with h | ⟨b,wb,_⟩
  ·subst a
   exact .refl
  ·exact False.elim (stop ⟨b,wb⟩)
 | head hst htail ih =>
  intro a pa
  rcases pa.cases_head with rfl | ⟨b,hb,ba⟩
  ·exact htail.head hst
  ·rw [D.successor_eq hst hb] at ba
   exact ih a ba
theorem gate_congr {P Q : Finset (Fin N)} {w : Fin N} (hw : w ∉ D.input)
  (h : ∀ v ∈ D.parents w,D.value P v = D.value Q v) :
  D.value P w = D.value Q w := by
 rw [D.gateValue P w hw,D.gateValue Q w hw]
 split_ifs
 ·congr 1
  apply propext
  exact exists_congr (fun x => and_congr_right fun hx => by rw [h x hx])
 ·congr 1
  apply propext
  exact forall_congr' (fun x => imp_congr_right fun hx => by rw [h x hx])
theorem gate_true {P : Finset (Fin N)} {w : Fin N} (hw : w ∉ D.input)
  (ha : ∃ v ∈ D.parents w,D.value P v = true)
  (hall : D.isOr w = false → ∀ v ∈ D.parents w,D.value P v = true) :
  D.value P w = true := by
 rw [D.gateValue P w hw]
 cases hwop : D.isOr w
 ·simpa [hwop] using hall hwop
 ·simpa [hwop] using ha
theorem value_mono {P Q : Finset (Fin N)} (h : P ⊆ Q) (w : Fin N) :
  D.value P w = true → D.value Q w = true := by
 induction w using (measure (fun v : Fin N => v.val)).wf.induction with
 | h w ih =>
  intro yes
  by_cases hw : w ∈ D.input
  ·simp only [D.inputValue _ _ hw,decide_eq_true_eq] at yes ⊢
   exact h yes
  ·rw [D.gateValue P w hw] at yes
   rw [D.gateValue Q w hw]
   cases form : D.isOr w
   ·simp [form] at yes ⊢
    exact fun v hv => ih v (D.earlier hv) (yes v hv)
   ·simp [form] at yes ⊢
    obtain ⟨v,hv,hv'⟩ := yes
    exact ⟨v,hv,ih v (D.earlier hv) hv'⟩
theorem value_zero (w : Fin N) : D.value ∅ w = false := by
 induction w using (measure (fun v : Fin N => v.val)).wf.induction with
 | h w ih =>
  by_cases hw : w ∈ D.input
  ·simp [D.inputValue _ _ hw]
  ·rw [D.gateValue ∅ w hw]
   obtain ⟨a,ah⟩ := card_pos.mp (by rw [D.parentsCard w hw]; decide : 0 < (D.parents w).card)
   cases form : D.isOr w
   ·simp only [Bool.false_eq_true,ite_false,decide_eq_false_iff_not]
    exact fun h => Bool.false_ne_true ((ih _ (D.earlier ah)).symm.trans (h _ ah))
   ·simp only [ite_true,decide_eq_false_iff_not]
    exact fun ⟨v,hv,ht⟩ => Bool.false_ne_true ((ih _ (D.earlier hv)).symm.trans ht)
theorem good_or_path {P : Finset (Fin N)} {v w : Fin N}
  (h : D.orPath v w) (yes : D.value P v = true) : D.value P w = true := by
 induction h with
 | refl => exact yes
 | @tail j k hp hs ih =>
  have hm := D.successor_parent hs
  have nw : k ∉ D.input := fun hmem => by simp [D.inputParents _ hmem] at hm
  rw [D.gateValue P _ nw,if_pos hs.2]
  exact decide_eq_true ⟨_,hm,ih⟩
theorem stable_outside {P Q : Finset (Fin N)} {x e : Fin N} (h : D.OrEnd x e)
  (differ : ∀ z ∈ D.input,z ≠ x → (z ∈ P ↔ z ∈ Q))
  (stop : D.value P e = D.value Q e) :
  ∀ w,¬ D.orPath x w → D.value P w = D.value Q w := by
 intro w
 induction w using (measure (fun v : Fin N => v.val)).wf.induction with
 | h w ih =>
  intro hw
  by_cases source : w ∈ D.input
  ·rw [D.inputValue P _ source,D.inputValue Q _ source,
    decide_eq_decide]
   refine differ w source ?_
   rintro rfl
   exact hw .refl
  ·apply D.gate_congr source
   intro a ha
   by_cases reach : D.orPath x a
   ·rcases D.end_or_follow h a reach with rfl | ⟨b,hab⟩
    ·exact stop
    ·have hb := D.unique_user hab.1 ha
     exact False.elim (hw (reach.tail (hb ▸ hab)))
   ·exact ih a (D.earlier ha) reach
theorem stable_off_end {P Q : Finset (Fin N)} {x e w : Fin N} (h : D.OrEnd x e)
  (differ : ∀ z ∈ D.input,z ≠ x → (z ∈ P ↔ z ∈ Q))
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
 ·exact endEq
 ·exact False.elim ((D.end_spec x).2 next)
structure Sparse where
 output : Fin N
 outputNoUsers : D.users output = ∅
 everyWireUsed : ∀ w,w ≠ output → 0 < D.outdeg w
 singletonFalse : ∀ x ∈ D.input,D.value {x} output = false
namespace Sparse
variable {D} (S : D.Sparse)
def Adj (x y : Fin N) : Prop := D.value {x,y} S.output = true
theorem adj_symm {x y} (h : S.Adj x y) : S.Adj y x := by
 simpa [Adj,Finset.pair_comm] using h
theorem not_loop {x} (hx : x ∈ D.input) : ¬ S.Adj x x := by
 simp [Adj,S.singletonFalse _ hx]
theorem own_end (_S : D.Sparse) {x} (hx : x ∈ D.input) : D.value {x} (D.endWire x) = true :=
 D.good_or_path (D.end_spec x).1 (by rw [D.inputValue _ _ hx]; simp)
theorem no_output_path {x} (hx : x ∈ D.input) : ¬ D.orPath x S.output := by
 intro ht
 have yes := D.good_or_path (P := {x}) ht (by rw [D.inputValue _ _ hx]; simp)
 rw [S.singletonFalse _ hx] at yes
 contradiction
theorem support_dominates {x y} (hx : x ∈ D.input)
  (signal : D.value {y} (D.endWire x) = true) :
  ∀ z,S.Adj x z → S.Adj y z := by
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
 ·apply S.support_dominates hx
  rw [eq]
  exact S.own_end hy
 ·apply S.support_dominates hy
  rw [← eq]
  exact S.own_end hx
theorem pos_distinct_ends {x y} (hx : x ∈ D.input) (hy : y ∈ D.input) (h : S.Adj x y) :
  D.endWire x ≠ D.endWire y :=
 fun eq => S.not_loop hy ((S.same_end_twins hx hy eq y).mp h)
def Branch (_S : D.Sparse) (x : Fin N) : Prop := 2 ≤ D.outdeg (D.endWire x)
end Sparse
def AndExit (x g : Fin N) : Prop :=
 D.users (D.endWire x) = {g} ∧ D.isOr g = false
theorem exit_parent {x g} (h : D.AndExit x g) : D.endWire x ∈ D.parents g :=
 (D.mem_users).mp (by rw [h.1]; exact mem_singleton_self _)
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
 ·exact hne he
 ·have hg := D.unique_user hw.1 hz
  have eq : D.isOr g = true := hg.symm ▸ hw.2
  rw [h.2] at eq
  contradiction
theorem stable_at_and {x g : Fin N} (h : D.AndExit x g)
  {P Q : Finset (Fin N)} (diff : ∀ a ∈ D.input,a ≠ x → (a ∈ P ↔ a ∈ Q))
  (region : Fin N → Prop)
  (earlierRegion : ∀ {w v},region w → v ∈ D.parents w → region v)
  (gateEqual : region g → D.value P g = D.value Q g) :
  ∀ w,region w → ¬ D.orPath x w → D.value P w = D.value Q w := by
 intro w
 induction w using (measure (fun v : Fin N => v.val)).wf.induction with
 | h w ih =>
  intro hw hpath
  by_cases wi : w ∈ D.input
  ·rw [D.inputValue P _ wi,D.inputValue Q _ wi,decide_eq_decide]
   exact diff w wi (fun e => hpath (e ▸ .refl))
  ·by_cases he : w = g
   ·subst w
    exact gateEqual hw
   ·apply D.gate_congr wi
    intro a ha
    by_cases reach : D.orPath x a
    ·rcases D.end_or_follow (D.end_spec x) a reach with e | ⟨b,hb⟩
     ·subst a
      exact False.elim (he (D.unique_user h.1 ha))
     ·have eb := D.unique_user hb.1 ha
      exact False.elim (hpath (reach.tail (eb ▸ hb)))
    ·exact ih a (D.earlier ha) (earlierRegion hw ha) reach
theorem stable_before_and {x g z} (h : D.AndExit x g)
  {P Q : Finset (Fin N)} (diff : ∀ a ∈ D.input,a ≠ x → (a ∈ P ↔ a ∈ Q))
  (earlier : z < g) (hpath : ¬ D.orPath x z) :
  D.value P z = D.value Q z :=
 D.stable_at_and h diff (· < g) (fun hr hp => (D.earlier hp).trans hr)
  (fun impossible => (lt_irrefl g impossible).elim) z earlier hpath
theorem unbranch_singleton {x g} (hx : x ∈ D.input) (h : D.AndExit x g) (w : Fin N) :
  D.value {x} w = true ↔ D.orPath x w := by
 constructor
 ·intro ht
  by_contra hn
  obtain ⟨z,hz,hne⟩ := D.other_parent h
  have diff : ∀ a ∈ D.input,a ≠ x → (a ∈ ({x} : Finset (Fin N)) ↔
    a ∈ (∅ : Finset (Fin N))) := by
   intro a _ ha
   simp [ha]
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
 ·intro path
  exact D.good_or_path path (by rw [D.inputValue _ _ hx]; simp)
namespace Sparse
variable {D} (S : D.Sparse)
theorem find_and_exit {x y} (hx : x ∈ D.input) (hb : ¬ S.Branch x)
  (hy : y ∈ D.input) (adj : S.Adj x y) :
  ∃ g,D.AndExit x g := by
 have pos : 0 < D.outdeg (D.endWire x) := by
  by_contra! dead
  have empty : D.users (D.endWire x) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero dead)
  have stable (w : Fin N) : ¬ D.orPath x w → D.value {x,y} w = D.value {y} w := by
   induction w using (measure (fun v : Fin N => v.val)).wf.induction with
   | h w ih =>
    intro off
    by_cases hw : w ∈ D.input
    ·have ne : w ≠ x := fun e => off (e ▸ .refl)
     simp [D.inputValue _ _ hw,ne]
    ·apply D.gate_congr hw
     intro a ha
     apply ih a (D.earlier ha)
     intro path
     rcases D.end_or_follow (D.end_spec x) a path with eq | ⟨b,step⟩
     ·have mem := D.mem_users.mpr ha
      rw [eq,empty] at mem
      exact Finset.notMem_empty _ mem
     ·exact off (path.tail ((D.unique_user step.1 ha) ▸ step))
  exact Bool.false_ne_true (((S.singletonFalse _ hy).symm.trans (stable _ (S.no_output_path hx)).symm).trans adj)
 have one : (D.users (D.endWire x)).card = 1 := by
  unfold Branch outdeg at hb
  unfold outdeg at pos
  omega
 obtain ⟨g,hg⟩ := card_eq_one.mp one
 have hop : D.isOr g = false := by
  cases e : D.isOr g
  ·rfl
  ·exact False.elim ((D.end_spec x).2 ⟨g,hg,e⟩)
 exact ⟨g,hg,hop⟩
theorem exit_guard {x y g z} (hx : x ∈ D.input) (hy : y ∈ D.input)
  (adj : S.Adj x y) (he : D.AndExit x g) (hz : z ∈ D.parents g) (hne : z ≠ D.endWire x) :
  D.value {y} z = true := by
 by_contra! no
 let P : Finset (Fin N) := {y}
 let Q : Finset (Fin N) := {x,y}
 have diff : ∀ a ∈ D.input,a ≠ x → (a ∈ P ↔ a ∈ Q) := by
  intro a _ ha
  simp [P,Q,ha]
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
 ·subst z
  exact D.unique_user ey.1 hz
 ·have same := D.unique_user step.1 hz
  have e : D.isOr g = true := same ▸ step.2
  rw [ex.2] at e
  contradiction
theorem parents_pair {x y g : Fin N} (ex : D.AndExit x g) (ey : D.AndExit y g)
  (diff : D.endWire x ≠ D.endWire y) :
  D.parents g = {D.endWire x,D.endWire y} := by
 symm
 apply Finset.eq_of_subset_of_card_le
 ·intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl
  ·exact D.exit_parent ex
  ·exact D.exit_parent ey
 ·rw [D.parentsCard g (D.exit_not_input ex)]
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
  ∀ {a b},a ∈ D.input → b ∈ D.input → S.Adj x a → S.Adj y b → S.Adj a b := by
 intro a b ha _ hxa hyb
 have same := S.matching_exits hx hy hxy xx yy
 subst gy
 have hyPartner := D.exit_parent yy
 have yes := S.exit_guard hx ha hxa xx hyPartner (S.pos_distinct_ends hx hy hxy).symm
 exact S.support_dominates hy yes b hyb
theorem single_exit_boundary {x y g} (hx : x ∈ D.input) (hy : y ∈ D.input)
  (adj : S.Adj x y) (ex : D.AndExit x g) :
  D.value {y} g = false ∧ ∃ z ∈ D.parents g,D.value {y} z = true := by
 obtain ⟨z,hz,hd⟩ := D.other_parent ex
 have no : D.value {y} (D.endWire x) = false := by
  cases e : D.value {y} (D.endWire x)
  ·rfl
  ·exact False.elim (S.support_not_adj hx hy e adj)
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
  ∃ g,D.isOr g = false ∧ D.value {x} g = false ∧ D.value {y} g = false ∧
   ∃ a ∈ D.parents g,∃ b ∈ D.parents g,a ≠ b ∧
    D.value {x} a = true ∧ D.value {y} a = false ∧
    D.value {x} b = false ∧ D.value {y} b = true := by
 classical
 let interesting := univ.filter fun w =>
  D.value {x,y} w = true ∧ D.value {x} w = false ∧ D.value {y} w = false
 have hmem : ∀ (w : Fin N),w ∈ interesting ↔
   D.value {x,y} w = true ∧ D.value {x} w = false ∧ D.value {y} w = false := by
  simp [interesting]
 have nonempty : interesting.Nonempty :=
  ⟨S.output,(hmem _).mpr ⟨h,S.singletonFalse _ hx,S.singletonFalse _ hy⟩⟩
 let g := interesting.min' nonempty
 obtain ⟨gxy,gx,gy⟩ := (hmem g).mp (Finset.min'_mem _ nonempty)
 have input : g ∉ D.input := by
  intro hg
  rw [D.inputValue _ _ hg,decide_eq_true_eq,mem_insert,mem_singleton] at gxy
  rcases gxy with ex | ey
  ·rw [ex,D.inputValue _ _ hx] at gx
   simp at gx
  ·rw [ey,D.inputValue _ _ hy] at gy
   simp at gy
 have parent_on : ∀ a ∈ D.parents g,D.value {x,y} a = true →
   D.value {x} a = true ∨ D.value {y} a = true := by
  intro a ha hpair
  by_contra! hn
  have amem := (hmem a).mpr ⟨hpair,Bool.eq_false_iff.mpr hn.1,Bool.eq_false_iff.mpr hn.2⟩
  exact (not_lt_of_ge (Finset.min'_le interesting a amem)) (D.earlier ha)
 have andGate : D.isOr g = false := by
  cases f : D.isOr g
  ·rfl
  ·change D.value {x,y} g = true at gxy
   rw [D.gateValue _ _ input,if_pos f,decide_eq_true_eq] at gxy
   obtain ⟨a,ha,hp⟩ := gxy
   rcases parent_on a ha hp with tx | ty
   ·rw [D.gateValue _ _ input,if_pos f,decide_eq_false_iff_not] at gx
    exact False.elim (gx ⟨a,ha,tx⟩)
   ·rw [D.gateValue _ _ input,if_pos f,decide_eq_false_iff_not] at gy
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
theorem run_length (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
 induction gs using List.reverseRecOn with
 | nil => simp [run]
 | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega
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
  rw [← List.append_assoc,run_snoc,getD_ltz false _ _ _ (by
   rw [run_length,List.length_append]; omega),ih]
theorem run_input (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
  (run gs x).getD i false = x.getD i false := by
 have := run_init [] gs x i (by simpa using hi)
 simpa [run] using this
theorem run_gate (gs : List Gate) (x : List Bool) : ∀ (j : ℕ) (hj : j < gs.length),
  (run gs x).getD (x.length + j) false = gs[j].op.eval (gs[j].inputs.map fun i =>
   if i < x.length + j then (run gs x).getD i false else false) := by
 induction gs using List.reverseRecOn with
 | nil => intro j hj; simp at hj
 | append_singleton gs g ih =>
  intro j hj
  have hlen : (run gs x).length = x.length + gs.length := run_length gs x
  have same : ∀ (k : ℕ),k ≤ gs.length → ∀ l : List ℕ,
    (l.map fun i => if i < x.length + k then (run (gs ++ [g]) x).getD i false else false) =
    l.map fun i => if i < x.length + k then (run gs x).getD i false else false := by
   intro k hk l
   refine List.map_congr_left fun i _ => ?_
   split_ifs with h
   ·exact run_init gs [g] x i (by omega)
   ·rfl
  rcases Nat.lt_or_ge j gs.length with h | h
  ·rw [List.getElem_append_left h,same j (by omega),run_init gs [g] x _ (by omega)]
   exact ih j h
  ·have hjj : j = gs.length := by simp at hj; omega
   subst hjj
   have hg : (gs ++ [g])[gs.length] = g := by simp
   rw [hg,same _ le_rfl,run_snoc,← hlen,getD_at']
   congr 1
   refine List.map_congr_left fun i _ => ?_
   split_ifs with h
   ·rfl
   ·exact List.getD_eq_default _ _ (by omega)
abbrev Wire (n : Nat) (C : Circuit) := Fin (n + C.size)
abbrev earlierBinary (n : Nat) (C : Circuit) :=
 ∀ j < C.gates.length,∃ a b,(gateAt C j).inputs = [a,b] ∧
  a < n + j ∧ b < n + j ∧ a ≠ b
def raw (n : Nat) (C : Circuit) : Finset (Wire n C) :=
 univ.filter fun w => w.val < n
def actualGate (n : Nat) (C : Circuit) (w : Wire n C) : Gate :=
 gateAt C (w.val - n)
def parents (n : Nat) (C : Circuit) (w : Wire n C) : Finset (Wire n C) :=
 if w.val < n then ∅ else
  univ.filter fun v => v.val ∈ (actualGate n C w).inputs
def isOr (n : Nat) (C : Circuit) (w : Wire n C) : Bool :=
 match (actualGate n C w).op with
 | .or => true
 | _ => false
def fromInputs (n : Nat) (C : Circuit) (P : Finset (Wire n C)) : List Bool :=
 List.ofFn fun i : Fin n => decide (Fin.castAdd C.size i ∈ P)
def circuitValue (n : Nat) (C : Circuit) (P : Finset (Wire n C)) (w : Wire n C) :
  Bool :=
 (C.wires (fromInputs n C P)).getD w.val false
theorem raw_iff {n C} {w : Wire n C} : w ∈ raw n C ↔ w.val < n := by
 simp [raw]
theorem gate_index {n C} (w : Wire n C) (hw' : n ≤ w.val) :
  w.val - n < C.gates.length := by
 have hw : w.val < n + C.gates.length := w.isLt
 omega
theorem two_parents {n C} (sh : earlierBinary n C) {w : Wire n C} (hw : n ≤ w.val) :
  ∃ a b : Wire n C,(actualGate n C w).inputs = [a.val,b.val] ∧
   a < w ∧ b < w ∧ a ≠ b ∧ parents n C w = {a,b} := by
 obtain ⟨x,y,hxy,hx,hy,hne⟩ := sh (w.val-n) (gate_index w hw)
 have hxw : x < w.val := by omega
 have hyw : y < w.val := by omega
 let a : Wire n C := ⟨x,hxw.trans w.isLt⟩
 let b : Wire n C := ⟨y,hyw.trans w.isLt⟩
 refine ⟨a,b,hxy,hxw,hyw,(fun e => hne (congrArg Fin.val e)),?_⟩
 ext v
 simp [parents,actualGate,Nat.not_lt_of_ge hw,hxy,a,b,Fin.ext_iff]
theorem value_of_input {n C} (P : Finset (Wire n C)) (w : Wire n C)
  (hw : w ∈ raw n C) : circuitValue n C P w = decide (w ∈ P) := by
 have small := raw_iff.mp hw
 have xlen : (fromInputs n C P).length = n := by simp [fromInputs]
 unfold circuitValue
 change (run C.gates (fromInputs n C P)).getD w.val false = _
 rw [run_input _ _ _ (by simpa [xlen] using small)]
 rw [List.getD_eq_getElem _ _ (by simpa [xlen] using small)]
 simp only [fromInputs,List.getElem_ofFn]
 change decide (Fin.castAdd C.size ⟨w.val,small⟩ ∈ P) = _
 have eq : Fin.castAdd C.size ⟨w.val,small⟩ = w := Fin.ext rfl
 rw [eq]
theorem value_of_gate {n C} (P : Finset (Wire n C)) {w a b : Wire n C}
  (hw : n ≤ w.val) (ha : a < w) (hb : b < w) (inp : (actualGate n C w).inputs = [a.val,b.val]) :
  circuitValue n C P w =
   (actualGate n C w).op.eval [circuitValue n C P a,circuitValue n C P b] := by
 let j := w.val - n
 have hj : j < C.gates.length := gate_index w hw
 have hwj : w.val = n + j := by dsimp [j]; omega
 have hlen : (fromInputs n C P).length = n := by simp [fromInputs]
 have hg : C.gates[j]'hj = actualGate n C w := by
  unfold actualGate gateAt
  exact (List.getD_eq_getElem _ _ hj).symm
 unfold circuitValue
 change (run C.gates (fromInputs n C P)).getD w.val false =
  (actualGate n C w).op.eval
   [(run C.gates (fromInputs n C P)).getD a.val false,
    (run C.gates (fromInputs n C P)).getD b.val false]
 have ix : w.val = (fromInputs n C P).length + j :=
  hwj.trans (congrArg (· + j) hlen.symm)
 rw [ix,run_gate _ _ j hj,hg,inp]
 simp [← ix,show a.val < w.val from ha,show b.val < w.val from hb]
def toOrdered (n : Nat) (C : Circuit) (hmono : Monotone2 C) (sh : earlierBinary n C) :
  OrderedCircuit (n + C.size) where
 input := raw n C
 parents := parents n C
 isOr := isOr n C
 inputParents := by
  intro w hw
  simp [parents,raw_iff.mp hw]
 parentsCard := by
  intro w hw
  have after : n ≤ w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
  obtain ⟨a,b,_,_,_,hne,he⟩ := two_parents sh after
  simp [he,hne]
 earlier := by
  intro w v hv
  by_cases less : w.val < n
  ·simp [parents,less] at hv
  ·obtain ⟨a,b,_,ha,hb,_,he⟩ := two_parents sh (Nat.le_of_not_lt less)
   rw [he,mem_insert,mem_singleton] at hv
   exact hv.elim (fun e => e ▸ ha) (fun e => e ▸ hb)
 value := circuitValue n C
 inputValue := value_of_input
 gateValue := by
  intro P w hw
  have after : n ≤ w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
  obtain ⟨a,b,inp,ha,hb,hne,he⟩ := two_parents sh after
  have hgc : actualGate n C w ∈ C.gates := by
   unfold actualGate gateAt
   rw [List.getD_eq_getElem _ _ (gate_index w after)]
   exact List.getElem_mem (gate_index w after)
  have hop := (hmono (actualGate n C w) hgc).1
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rw [value_of_gate P after ha hb inp,he]
  rcases hop with hop | hop <;> simp [isOr,hop,GateOp.eval]
def inputLift {n : Nat} (C : Circuit) (i : Fin n) : Wire n C := Fin.castAdd C.size i
def rowLift (C : Circuit) (r : Fin 6) : Wire 12 C := inputLift C (Fin.castAdd 6 r)
def colLift (C : Circuit) (r : Fin 6) : Wire 12 C := inputLift C (Fin.natAdd 6 r)
theorem same_pair (C : Circuit) (i j : Fin 6) :
  fromInputs 12 C {rowLift C i,colLift C j} = oneEach i j := by
 unfold fromInputs oneEach
 rw [List.ofFn_add (n := 6) (m := 6)]
 congr 1
 ·congr 1
  funext a
  have hn : (a : Nat) ≠ j.val + 6 := by omega
  simp [rowLift,colLift,inputLift,Fin.ext_iff,hn]
 ·congr 1
  funext a
  have hn : (a.val + 6) ≠ i.val := by omega
  simp [rowLift,colLift,inputLift,Fin.ext_iff,hn]
theorem output_on_pair {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
  (ho : C.output < 12+C.size) (r c : Fin 6) :
  (toOrdered 12 C hm hs).value {rowLift C r,colLift C c} ⟨C.output,ho⟩ =
   C.eval (oneEach r c) := by
 change (C.wires (fromInputs 12 C {rowLift C r,colLift C c})).getD C.output false = _
 rw [same_pair,Circuit.eval]
theorem output_singleton_false {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
  (hm : Monotone2 C) (hs : earlierBinary 12 C) (ho : C.output < 12 + C.size)
  (rep : Represents A C) (nfullRow : ∀ r,∃ c,A r c = false)
  (nfullCol : ∀ c,∃ r,A r c = false) :
  ∀ v ∈ (toOrdered 12 C hm hs).input,
   (toOrdered 12 C hm hs).value {v} ⟨C.output,ho⟩ = false := by
 let D := toOrdered 12 C hm hs
 intro v hv
 have hv12 := raw_iff.mp hv
 by_contra bad
 have on : D.value {v} ⟨C.output,ho⟩ = true := by
  cases e : D.value {v} ⟨C.output,ho⟩
  ·exact False.elim (bad e)
  ·rfl
 by_cases h : v.val < 6
 ·let r : Fin 6 := ⟨v.val,h⟩
  obtain ⟨c,hc⟩ := nfullRow r
  have eq : v = rowLift C r := Fin.ext rfl
  have onPair := D.value_mono (P := {v}) (Q := {rowLift C r,colLift C c})
   (singleton_subset_iff.mpr (by simp [eq])) _ on
  have e := output_on_pair hm hs ho r c
  rw [rep,hc] at e
  exact Bool.false_ne_true (e.symm.trans onPair)
 ·let c : Fin 6 := ⟨v.val-6,by omega⟩
  obtain ⟨r,hr⟩ := nfullCol c
  have eq : v = colLift C c := Fin.ext (by simp [c,colLift,inputLift]; omega)
  have onPair := D.value_mono (P := {v}) (Q := {rowLift C r,colLift C c})
   (singleton_subset_iff.mpr (by simp [eq])) _ on
  have e := output_on_pair hm hs ho r c
  rw [rep,hr] at e
  exact Bool.false_ne_true (e.symm.trans onPair)
def toSparse {A : Fin 6 → Fin 6 → Bool} {C : Circuit} (hm : Monotone2 C)
  (hs : earlierBinary 12 C) (last : C.output + 1 = 12 + C.size)
  (used : ∀ w < 12 + C.size,w ≠ C.output →
   ∃ j < C.gates.length,w ∈ (gateAt C j).inputs)
  (rep : Represents A C) (nfullRow : ∀ r,∃ c,A r c = false)
  (nfullCol : ∀ c,∃ r,A r c = false) :
  (toOrdered 12 C hm hs).Sparse where
 output := ⟨C.output,by omega⟩
 outputNoUsers := by
  apply eq_empty_of_forall_notMem
  intro v hp
  have p := (OrderedCircuit.mem_users _).mp hp
  have q := (toOrdered 12 C hm hs).earlier p
  change C.output < v.val at q
  have w := v.isLt
  omega
 everyWireUsed := by
  intro v h
  have hne : v.val ≠ C.output := fun eq => h (Fin.ext eq)
  obtain ⟨j,hj,hread⟩ := used v.val v.isLt hne
  let t : Wire 12 C := ⟨12+j,by simp [Circuit.size]; omega⟩
  apply card_pos.mpr
  refine ⟨t,(OrderedCircuit.mem_users _).mpr ?_⟩
  change v ∈ parents 12 C t
  simp [parents,actualGate,t,hread]
 singletonFalse := output_singleton_false hm hs (by omega) rep nfullRow nfullCol
end Group4.Fanout.OrderedBridge
namespace Group4.Sized
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout.OrderedBridge
variable {width : Nat}
def oneWord : (BitVec width) := BitVec.allOnes width
def gateWord (p : List (BitVec width)) (g : Gate) : (BitVec width) :=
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
 gates.foldl (fun ws g => ws ++ [gateWord ws g]) p
def readBit (k : Nat) (w : (BitVec width)) : Bool := w.getLsbD k
theorem read_getD (k : Nat) (p : List (BitVec width)) (w : Nat) :
  readBit k (p.getD w 0) = (p.map (readBit k)).getD w false := by
 by_cases inside : w < p.length
 ·simp [inside]
 ·rw [List.getD_eq_default _ _ (by omega),
    List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside)]
  simp [readBit]
theorem gateBit {g : Gate} (k : Fin width) (ws : List (BitVec width))
  (hg : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
  readBit k.val (gateWord ws g) =
   g.op.eval (g.inputs.map fun w => (ws.map (readBit k.val)).getD w false) := by
 obtain ⟨op,l⟩ := g
 have h₁ := hg.1
 have h₂ := hg.2
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h₁
 obtain rfl | rfl := h₁
 all_goals
  rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
  ·simp [gateWord,GateOp.eval,readBit,oneWord,k.isLt]
  ·simpa [gateWord,GateOp.eval] using (read_getD k.val ws a)
  ·simp only [gateWord,GateOp.eval,List.map_cons,List.map_nil]
   simp only [readBit,BitVec.getLsbD_and,BitVec.getLsbD_or]
   rw [← read_getD,← read_getD]
   simp [readBit]
  ·simp at h₂
theorem wordRunBit (gs : List Gate) (k : Fin width) (roots : List (BitVec width))
  (valid : Monotone2 ⟨gs,0⟩) :
  (wordRun gs roots).map (readBit k.val) = run gs (roots.map (readBit k.val)) := by
 induction gs generalizing roots with
 | nil => rfl
 | cons g gs ih =>
  have step := gateBit k roots (valid g (by simp))
  have remainder : Monotone2 ⟨gs,0⟩ := fun g' hg => valid g' (List.mem_cons_of_mem _ hg)
  change (wordRun gs (roots ++ [gateWord roots g])).map (readBit k.val) =
   run gs (roots.map (readBit k.val) ++ [g.op.eval (g.inputs.map
    (fun w => (roots.map (readBit k.val)).getD w false))])
  rw [ih _ remainder]
  simp only [List.map_append,List.map_singleton,step]
def Available (ws : List (BitVec width)) (x : (BitVec width)) : Prop :=
 x = 0 ∨ x = oneWord ∨ x ∈ ws
inductive BuildStep (ws : List (BitVec width)) : (BitVec width) → Prop
 | conj {a b} : a ∈ ws → b ∈ ws → BuildStep ws (a &&& b)
 | disj {a b} : a ∈ ws → b ∈ ws → BuildStep ws (a ||| b)
inductive Built (roots : List (BitVec width)) : Nat → List (BitVec width) → Prop
 | base : Built roots 0 roots
 | add {n ws w} : Built roots n ws → BuildStep ws w → ¬Available ws w →
   Built roots (n+1) (ws ++ [w])
theorem available_getD {p ws : List (BitVec width)} (h : ∀ w ∈ p,Available ws w) (i : Nat) :
  Available ws (p.getD i 0) := by
 by_cases hi : i < p.length
 ·rw [List.getD_eq_getElem _ _ hi]
  exact h _ (List.getElem_mem _)
 ·rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
  exact Or.inl rfl
theorem available_and {ws : List (BitVec width)} {a b : (BitVec width)}
  (ha : Available ws a) (hb : Available ws b) :
  Available ws (a &&& b) ∨ BuildStep ws (a &&& b) := by
 rcases ha with rfl | rfl | ha
 ·rw [show (0 : (BitVec width)) &&& b = 0 from BitVec.zero_and]
  exact Or.inl (Or.inl rfl)
 ·rw [show oneWord &&& b = b from BitVec.allOnes_and]
  exact Or.inl hb
 ·rcases hb with rfl | rfl | hb
  ·rw [show a &&& (0 : (BitVec width)) = 0 from BitVec.and_zero]
   exact Or.inl (Or.inl rfl)
  ·rw [show a &&& oneWord = a from BitVec.and_allOnes]
   exact Or.inl (Or.inr (Or.inr ha))
  ·exact Or.inr (.conj ha hb)
theorem available_or {ws : List (BitVec width)} {a b : (BitVec width)}
  (ha : Available ws a) (hb : Available ws b) :
  Available ws (a ||| b) ∨ BuildStep ws (a ||| b) := by
 rcases ha with rfl | rfl | ha
 ·rw [show (0 : (BitVec width)) ||| b = b from BitVec.zero_or]
  exact Or.inl hb
 ·rw [show oneWord ||| b = oneWord from BitVec.allOnes_or]
  exact Or.inl (Or.inr (Or.inl rfl))
 ·rcases hb with rfl | rfl | hb
  ·rw [show a ||| (0 : (BitVec width)) = a from BitVec.or_zero]
   exact Or.inl (Or.inr (Or.inr ha))
  ·rw [show a ||| oneWord = oneWord from BitVec.or_allOnes]
   exact Or.inl (Or.inr (Or.inl rfl))
  ·exact Or.inr (.disj ha hb)
theorem gateWord_available {p ws : List (BitVec width)} (h : ∀ w ∈ p,Available ws w)
  (g : Gate) :
  Available ws (gateWord p g) ∨ BuildStep ws (gateWord p g) := by
 have hi (i : Nat) := available_getD h i
 obtain ⟨o,l⟩ := g
 cases o
 ·rcases l with _ | ⟨a,_ | ⟨b,l⟩⟩
  ·exact Or.inl (Or.inr (Or.inl rfl))
  ·exact Or.inl (hi a)
  ·exact available_and (hi a) (hi b)
 ·rcases l with _ | ⟨a,_ | ⟨b,l⟩⟩
  ·exact Or.inl (Or.inl rfl)
  ·exact Or.inl (hi a)
  ·exact available_or (hi a) (hi b)
 ·exact Or.inl (Or.inl rfl)
 ·exact Or.inl (Or.inl rfl)
 ·exact Or.inl (Or.inl rfl)
theorem available_append {ws : List (BitVec width)} {x w : (BitVec width)} (h : Available ws x) :
  Available (ws ++ [w]) x := by
 rcases h with h | h | h
 ·exact Or.inl h
 ·exact Or.inr (Or.inl h)
 ·exact Or.inr (Or.inr (List.mem_append_left _ h))
theorem wordRun_available (gs : List Gate) (p ws : List (BitVec width)) (n : Nat)
  (hb : Built roots n ws) (h : ∀ w ∈ p,Available ws w) :
  ∃ (k : Nat) (ys : List (BitVec width)),k ≤ n + gs.length ∧ Built roots k ys ∧
   ∀ w ∈ wordRun gs p,Available ys w := by
 induction gs generalizing p ws n with
 | nil => exact ⟨n,ws,by simp,hb,h⟩
 | cons g gs ih =>
  have finish {k : Nat} {ys : List (BitVec width)} (hn : k ≤ n + 1) (hy : Built roots k ys)
    (hay : ∀ w ∈ p ++ [gateWord p g],Available ys w) :
    ∃ (t : Nat) (zs : List (BitVec width)),t ≤ n + (g :: gs).length ∧ Built roots t zs ∧
     ∀ w ∈ wordRun (g :: gs) p,Available zs w := by
   obtain ⟨t,zs,ht,hz,hzmem⟩ := ih _ _ _ hy hay
   exact ⟨t,zs,by simp [List.length_cons] at *; omega,hz,hzmem⟩
  by_cases ha : Available ws (gateWord p g)
  ·apply finish (k := n) (ys := ws) (by omega) hb
   intro w hw
   rcases List.mem_append.mp hw with hw | hw
   ·exact h w hw
   ·simpa only [List.mem_singleton.mp hw] using ha
  ·have hs := (gateWord_available h g).resolve_left ha
   apply finish (k := n+1) (ys := ws ++ [gateWord p g]) (by omega) (.add hb hs ha)
   intro w hw
   rcases List.mem_append.mp hw with hw | hw
   ·exact available_append (h w hw)
   ·exact Or.inr (Or.inr (List.mem_append_right _ hw))
theorem run_snoc (gs : List Gate) (g : Gate) (roots : List (BitVec width)) :
  wordRun (gs ++ [g]) roots = wordRun gs roots ++ [gateWord (wordRun gs roots) g] := by
 simp [wordRun,List.foldl_append]
theorem builtLength {k : Nat} {ws : List (BitVec width)} (b : Built roots k ws) : ws.length = roots.length + k := by
 induction b with
 | base => rfl
 | add _ _ _ ih => simp [ih,Nat.add_assoc]
theorem stepData {ws : List (BitVec width)} {w : (BitVec width)} (step : BuildStep ws w) :
  ∃ (a b : (BitVec width)) (isOr : Bool),a ∈ ws ∧ b ∈ ws ∧
   w = if isOr then a ||| b else a &&& b := by
 cases step with
 | conj ha hb => exact ⟨_,_,false,ha,hb,rfl⟩
 | disj ha hb => exact ⟨_,_,true,ha,hb,rfl⟩
theorem appendBinary {n : Nat} {C : Circuit} (old : earlierBinary n C)
  {a b : Nat} {op : GateOp}
  (aOld : a < n + C.gates.length) (bOld : b < n + C.gates.length) (ne : a ≠ b) :
  earlierBinary n ⟨C.gates ++ [⟨op,[a,b]⟩],0⟩ := by
 intro i hi
 by_cases before : i < C.gates.length
 ·have same : gateAt ⟨C.gates ++ [⟨op,[a,b]⟩],0⟩ i = gateAt C i := by
   unfold gateAt
   simp only [List.getD_eq_getElem?_getD]
   rw [List.getElem?_append_left before]
  rw [same]
  exact old i before
 ·have eq : i = C.gates.length := by simp only [List.length_append,List.length_singleton] at hi; omega
  subst i
  exact ⟨a,b,by simp [gateAt,List.getD_eq_getElem?_getD],aOld,bOld,ne⟩
theorem realizeBuilt {k : Nat} {ws : List (BitVec width)} (build : Built roots k ws) :
  ∃ C : Circuit,C.gates.length = k ∧ wordRun C.gates roots = ws ∧
   Monotone2 C ∧ earlierBinary roots.length C := by
 induction build with
 | base =>
  refine ⟨⟨[],0⟩,rfl,rfl,?_,?_⟩
  ·simp [Monotone2]
  ·intro i h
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
    rw [← swap] at equation
    cases mode <;> simpa using equation
   exact fresh (Or.inr (Or.inr (eqW.symm ▸ am)))
  let op : GateOp := if mode then .or else .and
  let g : Gate := ⟨op,[i,j]⟩
  let grown : Circuit := ⟨C.gates ++ [g],0⟩
  have evaluated : gateWord ws g = w := by
   have argI : ws.getD i 0 = a := by
    rw [List.getD_eq_getElem _ _ hi]
    exact v_i
   have argJ : ws.getD j 0 = b := by
    rw [List.getD_eq_getElem _ _ hj]
    exact v_j
   rw [equation]
   cases mode <;> simp only [g,op,gateWord,List.map_cons,List.map_nil,Bool.false_eq_true,
    if_false,if_true,argI,argJ]
  refine ⟨grown,by simp [grown,length],?_,?_,?_⟩
  ·change wordRun (C.gates ++ [g]) roots = ws ++ [w]
   rw [run_snoc,encoded,evaluated]
  ·intro q hq
   rcases List.mem_append.mp hq with inner | appended
   ·exact mono q inner
   ·obtain rfl := List.mem_singleton.mp appended
    cases mode <;> simp [g,op]
  ·exact appendBinary binary (by omega) (by omega) different
theorem lastInMinimum {k : Nat} {ws : List (BitVec width)}
  (program : Built roots k ws) {target : (BitVec width)} (hits : target ∈ ws) (fresh : target ∉ roots)
  (minimal : ∀ j < k,¬∃ ys,Built roots j ys ∧ target ∈ ys) :
  0 < k ∧ ws.getD (roots.length+k-1) 0 = target := by
 cases program with
 | base => exact False.elim (fresh hits)
 | @add k starting w run _ _ =>
  have hlen := builtLength run
  have onlyLast : target = w := by
   rcases List.mem_append.mp hits with older | new
   ·exact False.elim (minimal k (by omega) ⟨starting,run,older⟩)
   ·exact List.mem_singleton.mp new
  refine ⟨by omega,?_⟩
  have ix : roots.length+(k+1)-1 = starting.length := by omega
  rw [ix,getD_at']
  exact onlyLast.symm
def represents {n : Nat} (input : Fin width → Fin n → Bool) (target : (BitVec width)) (C : Circuit) : Prop :=
 ∀ p : Fin width,C.eval (List.ofFn (input p)) = readBit p.val target
theorem normalizeSamples {n : Nat} (input : Fin width → Fin n → Bool)
  (roots : List (BitVec width)) (length : roots.length = n)
  (real : ∀ p : Fin width,roots.map (readBit p.val) = List.ofFn (input p))
  (target : (BitVec width)) (proper : target ≠ 0 ∧ target ≠ oneWord ∧ target ∉ roots)
  {C : Circuit} (mono : Monotone2 C) (correct : represents input target C) :
  ∃ D : Circuit,Monotone2 D ∧ represents input target D ∧ D.size ≤ C.size ∧
   earlierBinary n D ∧ D.output + 1 = n+D.size ∧
   ∀ E : Circuit,Monotone2 E → represents input target E → D.size ≤ E.size := by
 classical
 have reaches (F : Circuit) (ok : Monotone2 F) (samples : represents input target F) :
   ∃ k ≤ F.size,∃ ys,Built roots k ys ∧ target ∈ ys := by
  have output : (wordRun F.gates roots).getD F.output 0 = target := by
   apply BitVec.eq_of_getLsbD_eq
   intro p hp
   let i : Fin width := ⟨p,hp⟩
   change readBit p ((wordRun F.gates roots).getD F.output 0) = readBit p target
   rw [read_getD,wordRunBit F.gates i roots ok,real i]
   exact samples i
  obtain ⟨k,ys,upper,run,h⟩ := wordRun_available F.gates roots roots 0
   (Built.base : Built roots 0 roots) (fun _ mem => Or.inr (Or.inr mem))
  have avail := available_getD h F.output
  rw [output] at avail
  exact ⟨k,by simpa [Circuit.size] using upper,ys,run,
   (avail.resolve_left proper.1).resolve_left proper.2.1⟩
 obtain ⟨k,cap,ys,run,hit⟩ := reaches C mono correct
 let good (k : Nat) := ∃ ys,Built roots k ys ∧ target ∈ ys
 have goodSome : ∃ k,good k := ⟨k,ys,run,hit⟩
 let k₀ := Nat.find goodSome
 have kCap : k₀ ≤ C.size := (Nat.find_min' goodSome (show good k from ⟨ys,run,hit⟩)).trans cap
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
  rw [← read_getD,hitLast] at value
  exact value.symm
 refine ⟨D,mono,same,?_,?_,dOut,?_⟩
 ·rw [dlen]; exact kCap
 ·intro j hj
  obtain ⟨a,b,inputs,ha,hb,distinct⟩ := binary j hj
  exact ⟨a,b,inputs,by simpa only [length] using ha,by simpa only [length] using hb,distinct⟩
 ·intro E allows answer
  obtain ⟨q,upper,words,trace,found⟩ := reaches E allows answer
  have smaller : k₀ ≤ q := Nat.find_min' goodSome (show good q from ⟨words,trace,found⟩)
  rw [dlen]
  exact smaller.trans upper
end Group4.Sized
namespace PEqualNP.CircuitMoves
open PEqualNP.CircuitLowerBounds
def eraseRedirect (n m p i : ℕ) : ℕ :=
 if i = n + m then p else if n + m < i then i - 1 else i
def eraseGate (n : ℕ) (C : Circuit) (m p : ℕ) : Circuit :=
  if m < C.gates.length then
    { gates := C.gates.take m ++
        (C.gates.drop (m + 1)).map (fun g => ⟨g.op, g.inputs.map (eraseRedirect n m p)⟩)
      output := eraseRedirect n m p C.output }
  else C
end PEqualNP.CircuitMoves
namespace Group4.Fanout.NoDeadWire
open PEqualNP.CircuitLowerBounds PEqualNP.CircuitMoves
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OrderedBridge Finset
def renamed (n m : ℕ) (g : Gate) : Gate :=
 ⟨g.op,g.inputs.map (eraseRedirect n m 0)⟩
theorem drop_gates (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
  (eraseGate n C m 0).gates =
   C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m) := by
 unfold eraseGate
 rw [ite_eq_left hm]
 rfl
theorem drop_size (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
  (eraseGate n C m 0).size + 1 = C.size := by
 simp only [Circuit.size,drop_gates n m C hm,List.length_append,List.length_take,
  List.length_map,List.length_drop]
 omega
theorem drop_mono (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
  (hc : Monotone2 C) : Monotone2 (eraseGate n C m 0) := by
 intro g hg
 rw [drop_gates n m C hm,List.mem_append,List.mem_map] at hg
 rcases hg with l | ⟨u,hu,rfl⟩
 ·exact hc g (List.mem_of_mem_take l)
 ·have h := hc u (List.mem_of_mem_drop hu)
  exact ⟨h.1,by simpa [renamed] using h.2⟩
theorem read_append (w : List Bool) (b : Bool) (i : ℕ) :
  (w ++ [b]).getD i false =
   if i < w.length then w.getD i false else if i = w.length then b else false := by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_append]
 split_ifs with h1 h2
 ·rfl
 ·subst h2
  simp
 ·have : 1 ≤ i - w.length := by omega
  rw [List.getElem?_eq_none (by simpa using this)]
  rfl
theorem unread_suffix (n m : ℕ) (gs : List Gate)
  (no : ∀ g ∈ gs,n + m ∉ g.inputs) (before after : List Bool)
  (lengths : before.length = after.length + 1) (loc : n + m ≤ after.length)
  (agree : ∀ i,i ≠ n + m → before.getD i false =
   after.getD (eraseRedirect n m 0 i) false) :
  ∀ i,i ≠ n + m → (run gs before).getD i false =
   (run (gs.map (renamed n m)) after).getD (eraseRedirect n m 0 i) false := by
 induction gs generalizing before after with
 | nil => exact agree
 | cons g gs ih =>
  let b := g.op.eval (g.inputs.map fun j => before.getD j false)
  let c := (renamed n m g).op.eval ((renamed n m g).inputs.map fun j => after.getD j false)
  change ∀ i,i ≠ n + m → (run gs (before ++ [b])).getD i false =
   (run (gs.map (renamed n m)) (after ++ [c])).getD (eraseRedirect n m 0 i) false
  apply ih (fun g hg => no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
   (by simp; omega)
  have bc : b = c := by
   simp only [b,c,renamed,List.map_map]
   congr 1
   exact List.map_congr_left fun j hj =>
    agree j (fun h => no g List.mem_cons_self (h ▸ hj))
  intro i hi
  have he := agree i hi
  have er : eraseRedirect n m 0 i = (if n + m < i then i - 1 else i) := by
   simp [eraseRedirect,hi]
  rw [read_append,read_append]
  by_cases early : i < before.length
  ·have ee : eraseRedirect n m 0 i < after.length := by
    rw [er]
    split_ifs <;> omega
   simpa only [ite_eq_left early,ite_eq_left ee] using he
  ·by_cases here : i = before.length
   ·have ee : eraseRedirect n m 0 i = after.length := by
     rw [er]
     split_ifs <;> omega
    rw [ite_eq_right early,ite_eq_left here,ite_eq_right (by omega),ite_eq_left ee]
    exact bc
   ·have ee : after.length < eraseRedirect n m 0 i := by
     rw [er]
     split_ifs <;> omega
    rw [ite_eq_right early,ite_eq_right here,ite_eq_right (by omega),ite_eq_right (by omega)]
theorem gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
  gateAt C j = C.gates[j] :=
 List.getD_eq_getElem _ _ hj
theorem drop_eval (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (ho : C.output ≠ n + m)
    (no : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs)
    (xs : List Bool) (len : xs.length = n) :
    C.eval xs = (eraseGate n C m 0).eval xs := by
  let pre := C.gates.take m
  let gs := C.gates.drop (m + 1)
  let a := run pre xs
  let b := C.gates[m].op.eval (C.gates[m].inputs.map fun i => a.getD i false)
  have alen : a.length = n + m := by
    simp [a, pre, run_length, len, Nat.min_eq_left hm.le]
  have gc : C.gates = (pre ++ [C.gates[m]]) ++ gs := by
    simp [pre, gs]
  have old : run C.gates xs = run gs (a ++ [b]) := by
    rw [gc]
    have happ (l r : List Gate) : run (l ++ r) xs = run r (run l xs) := by
      simp [run, List.foldl_append]
    rw [happ, run_snoc]
  have new : run (eraseGate n C m 0).gates xs = run (gs.map (renamed n m)) a := by
    simp [drop_gates n m C hm, run, List.foldl_append, gs, a, pre]
  have out : (eraseGate n C m 0).output = eraseRedirect n m 0 C.output := by
    simp [eraseGate, hm]
  have noSuffix : ∀ g ∈ gs, n + m ∉ g.inputs := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have small : m + 1 + j < C.gates.length := by
      change j < (C.gates.drop (m + 1)).length at hj
      rw [List.length_drop] at hj
      omega
    have no' := no (m + 1 + j) small
    rw [gateAt_eq small] at no'
    simpa only [gs, List.getElem_drop] using no'
  have inputAgree : ∀ i, i ≠ n + m → (a ++ [b]).getD i false =
      a.getD (eraseRedirect n m 0 i) false := by
    intro i hi
    rw [read_append, alen]
    by_cases h : i < n + m
    · simp [h, hi, eraseRedirect, show ¬n + m < i by omega]
    · rw [ite_eq_right h, ite_eq_right hi, eraseRedirect, ite_eq_right hi, ite_eq_left (by omega)]
      exact (List.getD_eq_default _ _ (by omega)).symm
  change (run C.gates xs).getD C.output false =
    (run (eraseGate n C m 0).gates xs).getD (eraseGate n C m 0).output false
  rw [old, new, out]
  exact unread_suffix n m gs noSuffix _ _ (by simp) alen.ge inputAgree _ ho
theorem drop_binary (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
  (shape : earlierBinary n C)
  (no : ∀ j < C.gates.length,n + m ∉ (gateAt C j).inputs) :
  earlierBinary n (eraseGate n C m 0) := by
 let D := eraseGate n C m 0
 have len : D.gates.length + 1 = C.gates.length := drop_size n m C hm
 have gs : D.gates = C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m) :=
  drop_gates n m C hm
 intro j hj
 change j < D.gates.length at hj
 by_cases pre : j < m
 ·have old : j < C.gates.length := by omega
  have eq : gateAt D j = gateAt C j := by
   have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m)).length := by
    rwa [← gs]
   change D.gates.getD j ⟨.or,[]⟩ = gateAt C j
   rw [gs,List.getD_eq_getElem _ _ all,
    List.getElem_append_left (by simpa [List.length_take,Nat.min_eq_left hm.le] using pre),
    List.getElem_take,gateAt_eq old]
  rw [eq]
  exact shape j old
 ·have old : j + 1 < C.gates.length := by omega
  have eq : gateAt D j = renamed n m (gateAt C (j+1)) := by
   have after : (C.gates.take m).length ≤ j := by simp [List.length_take]; omega
   have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m)).length := by
    rwa [← gs]
   change D.gates.getD j ⟨.or,[]⟩ = renamed n m (gateAt C (j+1))
   rw [gs,List.getD_eq_getElem _ _ all,List.getElem_append_right after,
    List.getElem_map,List.getElem_drop,gateAt_eq old]
   congr 2
   simp only [List.length_take,Nat.min_eq_left hm.le]
   omega
  obtain ⟨a,b,hp,ha,hb,hab⟩ := shape (j+1) old
  have an : a ≠ n+m := fun e => no _ old (by simp [hp,← e])
  have bn : b ≠ n+m := fun e => no _ old (by simp [hp,← e])
  refine ⟨eraseRedirect n m 0 a,eraseRedirect n m 0 b,?_ ,?_ ,?_ ,?_⟩
  ·change (gateAt D j).inputs = _
   rw [eq]
   change ((gateAt C (j+1)).inputs.map _) = _
   rw [hp]
   rfl
  ·unfold eraseRedirect
   split_ifs <;> omega
  ·unfold eraseRedirect
   split_ifs <;> omega
  ·unfold eraseRedirect
   split_ifs <;> omega
theorem erase_unused_at {n : ℕ} {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary n C)
    (last : C.output + 1 = n + C.size) (m : ℕ) (bound : m < C.gates.length)
    (notOutput : C.output ≠ n + m)
    (unused : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs) :
    ∃ D : Circuit, D.size + 1 = C.size ∧ Monotone2 D ∧ earlierBinary n D ∧
      D.output + 1 = n + D.size ∧ ∀ xs : List Bool, xs.length = n → C.eval xs = D.eval xs := by
  let D := eraseGate n C m 0
  have sizes : D.size + 1 = C.size := drop_size n m C bound
  have above : n + m < C.output := by
    change m < C.size at bound
    omega
  refine ⟨D, sizes, drop_mono n m C bound hm, drop_binary n m C bound hs unused, ?_, ?_⟩
  · have output : D.output = C.output - 1 := by
      simp [D, eraseGate, bound, eraseRedirect, notOutput, above]
    omega
  · exact drop_eval n m C bound notOutput unused
theorem all_used_of_minimal {n : ℕ} {C : Circuit} {P : Circuit → Prop}
  (hm : Monotone2 C) (hs : earlierBinary n C)
  (last : C.output + 1 = n + C.size)
  (inUse : ∀ w < n,w ≠ C.output → ∃ j < C.gates.length,w ∈ (gateAt C j).inputs)
  (preserve : ∀ D : Circuit,(∀ xs : List Bool,xs.length = n → C.eval xs = D.eval xs) → P D)
  (minimal : ∀ D : Circuit,Monotone2 D → earlierBinary n D →
   D.output + 1 = n + D.size → P D → C.size ≤ D.size) :
  ∀ w < n + C.size,w ≠ C.output → ∃ j < C.gates.length,w ∈ (gateAt C j).inputs := by
 intro w hw hne
 by_cases h : w < n
 ·exact inUse w h hne
 ·by_contra! no
  let m := w-n
  have eq : n+m=w := by dsimp [m]; omega
  have small : m < C.gates.length := by change m < C.size; omega
  obtain ⟨D,ds,dm,db,dl,same⟩ :=
   erase_unused_at hm hs last m small (by omega) (by simpa [eq] using no)
  have mc := minimal D dm db dl (preserve D same)
  omega
end Group4.Fanout.NoDeadWire
namespace Group4.Fanout
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]
def uses (pred : V → Finset V) (v : V) : Finset V :=
 univ.filter fun w => v ∈ pred w
def leaving (pred : V → Finset V) (wires : Finset V) : Finset V :=
 univ.filter fun w => w ∉ wires ∧ ∃ v ∈ wires,v ∈ pred w
theorem sum_uses (pred : V → Finset V) (wires : Finset V) :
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
theorem leaving_le (pred : V → Finset V) (wires : Finset V) {source : V}
  (hs : source ∈ wires)
  (reachable : ∀ v ∈ wires,v ≠ source → (pred v ∩ wires).Nonempty)
  :
  (leaving pred wires).card ≤ 1 + ∑ v ∈ wires,((uses pred v).card - 1) := by
 classical
 let boundary := leaving pred wires
 have dis : Disjoint wires boundary := by
  rw [Finset.disjoint_left]
  intro w hw hb
  exact (Finset.mem_filter.mp hb).2.1 hw
 have boundaryCard : boundary.card ≤ ∑ v ∈ boundary,(pred v ∩ wires).card := by
  have h := sum_le_sum (s := boundary) (f := fun _ => 1) (g := fun v => (pred v ∩ wires).card)
   (fun a ha => by
    obtain ⟨a',ha',hpred⟩ := (Finset.mem_filter.mp ha).2.2
    exact card_pos.mpr ⟨a',mem_inter.mpr ⟨hpred,ha'⟩⟩)
  simpa using h
 have wiresCard : wires.card - 1 ≤ ∑ v ∈ wires,(pred v ∩ wires).card := by
  have h := sum_le_sum (s := wires.erase source) (f := fun _ => 1)
   (g := fun v => (pred v ∩ wires).card)
   (fun v hv => card_pos.mpr (reachable v (mem_of_mem_erase hv) (ne_of_mem_erase hv)))
  have k := sum_le_sum_of_subset (f := fun v => (pred v ∩ wires).card) (erase_subset source wires)
  simpa [card_erase_of_mem hs] using h.trans k
 have both := sum_le_sum_of_subset (f := fun v => (pred v ∩ wires).card)
  (subset_univ (wires ∪ boundary))
 rw [sum_union dis,← sum_uses pred wires] at both
 have outSum : (∑ v ∈ wires,(uses pred v).card) ≤
   (∑ v ∈ wires,((uses pred v).card - 1)) + wires.card := by
  rw [card_eq_sum_ones wires,← sum_add_distrib]
  exact sum_le_sum (fun w _ => by omega)
 have : (leaving pred wires).card = boundary.card := rfl
 have positive : 0 < wires.card := card_pos.mpr ⟨source,hs⟩
 omega
end Group4.Fanout
namespace Group4.Fanout
open Finset
open scoped BigOperators
theorem mem_leaving_iff {V : Type} [Fintype V] [DecidableEq V]
  {pred : V → Finset V} {A : Finset V} {w : V} :
  w ∈ leaving pred A ↔ w ∉ A ∧ ∃ v ∈ A,v ∈ pred w := by
 simp [leaving]
namespace OrderedCircuit
variable {N : Nat} {D : OrderedCircuit N}
theorem parent_pair_of_card {g a b : Fin N} (ha : a ∈ D.parents g)
  (hb : b ∈ D.parents g) (hne : a ≠ b) :
  D.parents g = {a,b} := by
 have hgi : g ∉ D.input := fun h => by simp [D.inputParents _ h] at ha
 symm
 apply Finset.eq_of_subset_of_card_le
 ·intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl
  ·exact ha
  ·exact hb
 ·rw [D.parentsCard _ hgi]
  simp [hne]
namespace Sparse
variable (S : D.Sparse)
noncomputable def excess (_S : D.Sparse) : Nat :=
 ∑ w : Fin N,(D.outdeg w - 1)
theorem excess_count (hn : 0 < N) :
  S.excess + (N - 1) = 2 * (N - D.input.card) := by
 classical
 have hsum := sum_uses D.parents (univ : Finset (Fin N))
 change (∑ w : Fin N,D.outdeg w) = _ at hsum
 simp only [inter_univ] at hsum
 have gateDec : ∀ w,(D.parents w).card = if w ∈ D.input then 0 else 2 := by
  intro w
  by_cases hw : w ∈ D.input
  ·simp [hw,D.inputParents _ hw]
  ·simp [hw,D.parentsCard _ hw]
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
  simpa using Nat.sub_add_cancel (show 1 ≤ D.outdeg w by omega)
 have hnon : nonoutput.card = N - 1 := by simp [nonoutput]
 unfold excess
 rw [←hrem1,←hnon,hs,hrem2,totalOut]
def active (_S : D.Sparse) (x : Fin N) : Finset (Fin N) :=
 univ.filter fun w => D.value {x} w = true
theorem active_eq {x w} : w ∈ S.active x ↔ D.value {x} w = true := by
 simp [active]
theorem active_parent {x} (hx : x ∈ D.input) :
  ∀ w ∈ S.active x,w ≠ x → (D.parents w ∩ S.active x).Nonempty := by
 intro w hw hne
 have val := S.active_eq.mp hw
 have hin : w ∉ D.input := by
  intro q
  simpa [D.inputValue _ _ q,hne] using val
 rw [D.gateValue _ _ hin] at val
 cases p : D.isOr w
 ·simp [p] at val
  obtain ⟨v,hv⟩ := card_pos.mp (by rw [D.parentsCard _ hin]; decide : 0 < (D.parents w).card)
  exact ⟨v,mem_inter.mpr ⟨hv,S.active_eq.mpr (val _ hv)⟩⟩
 ·simp [p] at val
  obtain ⟨v,hv,yes⟩ := val
  exact ⟨v,mem_inter.mpr ⟨hv,S.active_eq.mpr yes⟩⟩
theorem boundary_le_branch_excess {x} (hx : x ∈ D.input) (T : Finset (Fin N))
  (ht : ∀ w ∈ T,2 ≤ D.outdeg w) :
  (leaving D.parents (S.active x)).card ≤
   1 + (S.active x ∩ T).card + (S.excess - T.card) := by
 classical
 have hxact : x ∈ S.active x := by
  simp [active,D.inputValue _ _ hx]
 have general := leaving_le D.parents (S.active x)
  (source := x) hxact (S.active_parent hx)
 change (leaving D.parents (S.active x)).card ≤
  1 + ∑ w ∈ S.active x,(D.outdeg w - 1) at general
 let fee (w : Fin N) : Nat := if w ∈ T then 1 else 0
 let remainder (w : Fin N) : Nat := D.outdeg w - 1 - fee w
 have split (A : Finset (Fin N)) :
   (∑ w ∈ A,(D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A,remainder w := by
  have pieces (w : Fin N) : D.outdeg w - 1 = fee w + remainder w := by
   by_cases hT : w ∈ T
   ·have pos := ht w hT
    simp only [fee,hT,ite_true,remainder]
    omega
   ·simp [fee,hT,remainder]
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
 ∀ z ∈ R,S.Adj w z → S.Adj v z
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
  (separate : ∀ {v w},v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w) :
  (S.branchReps R).card ≤ S.excess := by
 classical
 let T := S.branchWires R
 have same : T.card = (S.branchReps R).card := by
  apply card_image_of_injOn
  intro a ha b hb hab
  exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
 have paid : T.card ≤ ∑ w ∈ T,(D.outdeg w - 1) := by
  rw [card_eq_sum_ones T]
  apply sum_le_sum
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  have take : 2 ≤ D.outdeg (D.endWire v) := (mem_filter.mp hv).2
  omega
 rw [←same]
 exact paid.trans (sum_le_sum_of_subset (f := fun w => D.outdeg w - 1) (subset_univ T))
theorem active_branch_card {R : Finset (Fin N)} (sub : R ⊆ D.input) {x : Fin N} :
  (S.active x ∩ S.branchWires R).card ≤ 1 + (S.dominated R x).card := by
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
  ·simp [e]
  ·exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,hv⟩,dom⟩)
 exact (card_le_card inc).trans (card_image_le.trans ((card_insert_le _ _).trans (by omega)))
theorem branch_compact_capacity {R : Finset (Fin N)} (sub : R ⊆ D.input)
  {v : Fin N} (hv : v ∈ R) :
  (leaving D.parents (S.active v)).card ≤
   2 + (S.dominated R v).card + (S.excess - (S.branchWires R).card) := by
 have hT : ∀ w ∈ S.branchWires R,2 ≤ D.outdeg w := by
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  exact (mem_filter.mp hx).2
 have hi := S.boundary_le_branch_excess (sub hv) _ hT
 have hc := S.active_branch_card sub (x := v)
 omega
def needsNewExit (R : Finset (Fin N)) (v : Fin N) : Prop :=
 ∃ p ∈ S.branchReps R,S.Adj v p ∧ ∀ u ∈ S.unbranchNbrs R v,¬ S.dominates R p u
noncomputable instance decidableNeedsNewExit (R) (v) :
  Decidable (S.needsNewExit R v) := by
 unfold needsNewExit
 infer_instance
theorem branch_exit_requirement {R : Finset (Fin N)} (sub : R ⊆ D.input)
  (separate : ∀ {v w},v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w)
  {v : Fin N} (hv : v ∈ R) :
  (S.unbranchNbrs R v).card + (if S.needsNewExit R v then 1 else 0) ≤
   (leaving D.parents (S.active v)).card := by
 classical
 let U := S.unbranchNbrs R v
 let L := leaving D.parents (S.active v)
 have hvI := sub hv
 have parts (u : Fin N) (hu : u ∈ U) : u ∈ R ∧ ¬S.Branch u ∧ S.Adj v u := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
  obtain ⟨hu,hn⟩ := mem_filter.mp h₁
  exact ⟨hu,hn,h₂⟩
 have found (u : Fin N) (hu : u ∈ U) : ∃ g,D.AndExit u g :=
  S.find_and_exit (sub (parts u hu).1) (parts u hu).2.1 hvI (S.adj_symm (parts u hu).2.2)
 let ex (u : Fin N) : Fin N := if h : u ∈ U then Classical.choose (found u h) else v
 have hx (u : Fin N) (hu : u ∈ U) : D.AndExit u (ex u) := by
  simp only [ex,dif_pos hu]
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
 change U.card + (if S.needsNewExit R v then 1 else 0) ≤ L.card
 by_cases need : S.needsNewExit R v
 ·rw [if_pos need]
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
   rw [parent_pair_of_card ha hb diff,mem_insert,mem_singleton] at m
   have uh := parts u hu
   rcases m with ea | eb
   ·have vu : D.value {v} (D.endWire u) = true := ea.symm ▸ ona
    exact S.support_not_adj (sub uh.1) hvI vu (S.adj_symm uh.2.2)
   ·have pu : D.value {p} (D.endWire u) = true := eb.symm ▸ onb
    apply (hn _ hu)
    exact fun z _ huz => S.support_dominates (sub uh.1) pu z huz
  have ct := card_le_card (insert_subset hg hsub)
  rw [card_insert_of_notMem fresh,hsame] at ct
  exact ct
 ·have facts := card_le_card hsub
  rw [hsame] at facts
  simpa [need] using facts
theorem branch_graph_necessary {R : Finset (Fin N)} (sub : R ⊆ D.input)
  (separate : ∀ {v w},v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w)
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
def maskOf (xs : List Nat) : Nat := xs.foldl (fun acc i => acc ||| (1 <<< i)) 0
def countBits (n w : Nat) : Nat := (List.range n).countP w.testBit
def members (n w : Nat) : List Nat := (List.range n).filter w.testBit
def locate (classes : List Nat) (v : Nat) : Nat := (classes.findIdx? (fun s => s.testBit v)).getD 0
def full (n : Nat) : Nat := (1 <<< n)-1
def neighborhoods (graph : Graph) (v : Nat) : Nat := graph.getD v 0
def others (n v : Nat) : Nat := full n ^^^ (1 <<< v)
def possibleDominates (g z : Graph) (b r : Nat) : Bool :=
 (neighborhoods g r &&& (neighborhoods z b ||| (1 <<< b))) == 0
def pays (g z : Graph) (u limit : Nat) : Bool :=
 let n := g.length
 let b := full n ^^^ u
 let bCount := countBits n b
 bCount ≤ limit && (members n b).all fun v =>
  let peers := ((members n (b &&& others n v)).filter (possibleDominates g z v)).length
  let demand := members n (neighborhoods g v &&& u)
  let branchEdge := (members n (neighborhoods g v &&& b)).any (fun w =>
   demand.all (fun j => !possibleDominates g z w j))
  demand.length + (if branchEdge then 1 else 0) ≤ 2 + (limit-bCount) + peers
def arcMasks (n : Nat) (arcs : List (Nat × Nat)) : Graph :=
 (List.range n).map (fun i => arcs.foldl
  (fun acc (a,b) => if a == i then acc ||| (1 <<< b)
   else if b == i then acc ||| (1 <<< a) else acc) 0)
def complement (g : Graph) : Graph :=
 g.map (fun mask => full g.length ^^^ mask)
end Group4.Finite
namespace Group4.Finite
theorem one_shift_test (p q : Nat) : (1 <<< p).testBit q = decide (q = p) := by
 apply Bool.eq_iff_iff.mpr
 simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
  Nat.testBit_one_eq_true_iff_self_eq_zero]
 omega
theorem members_mem {n m q : Nat} : q ∈ members n m ↔ q < n ∧ m.testBit q = true := by
 simp [members]
theorem members_count (n m : Nat) : (members n m).length = countBits n m := by
 simp [members,countBits,List.countP_eq_length_filter]
theorem maskFold_bit (l : List Nat) (i acc : Nat) :
  (l.foldl (fun acc a => acc ||| (1 <<< a)) acc).testBit i =
   (acc.testBit i || decide (i ∈ l)) := by
 induction l generalizing acc with
 | nil => simp
 | cons a l ih =>
  rw [List.foldl_cons,ih,Nat.testBit_or,one_shift_test]
  simp [Bool.or_assoc]
theorem maskOf_bit (l : List Nat) (i : Nat) : (maskOf l).testBit i = decide (i ∈ l) := by
 simp [maskOf,maskFold_bit]
def touch (i acc : Nat) (e : Nat × Nat) : Nat :=
 if e.1 = i then acc ||| (1 <<< e.2) else if e.2 = i then acc ||| (1 <<< e.1) else acc
def endpoints (i j : Nat) (e : Nat × Nat) : Prop :=
 (e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j)
instance endpointDecidable (i j : Nat) (e : Nat × Nat) :
  Decidable (endpoints i j e) := by
 unfold endpoints
 infer_instance
theorem touch_bit (i j acc : Nat) (e : Nat × Nat) :
  (touch i acc e).testBit j = (acc.testBit j || decide (endpoints i j e)) := by
 rcases e with ⟨a,b⟩
 change ((if a=i then acc ||| (1 <<< b) else if b=i then acc ||| (1 <<< a) else acc).testBit j) =
  (acc.testBit j || decide (endpoints i j (a,b)))
 by_cases h₁ : a = i
 ·have eq : (j=b) ↔ endpoints i j (a,b) := by
   unfold endpoints
   dsimp
   omega
  rw [if_pos h₁,Nat.testBit_or,one_shift_test,decide_eq_decide.mpr eq]
 ·by_cases h₂ : b = i
  ·have eq : (j=a) ↔ endpoints i j (a,b) := by
    unfold endpoints
    dsimp
    omega
   rw [if_neg h₁,if_pos h₂,Nat.testBit_or,one_shift_test,decide_eq_decide.mpr eq]
  ·have neq : ¬ endpoints i j (a,b) := by
    unfold endpoints
    dsimp
    omega
   simp [h₁,h₂,neq]
theorem arcs_fold_bit (l : List (Nat × Nat)) (i j acc : Nat) :
  (l.foldl (touch i) acc).testBit j =
   (acc.testBit j || l.any (fun e => decide (endpoints i j e))) := by
 induction l generalizing acc with
 | nil => simp
 | cons e t ih =>
  rw [List.foldl_cons,ih,touch_bit,Bool.or_assoc,List.any_cons]
theorem arcs_testBit {n i j : Nat} (l : List (Nat × Nat)) (h : i < n) :
  (neighborhoods (arcMasks n l) i).testBit j = true ↔
   ∃ e ∈ l,(e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j) := by
 have g : neighborhoods (arcMasks n l) i = l.foldl (touch i) 0 := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by simp [arcMasks,h])]
  simp [arcMasks] <;> (congr 1 <;> rfl)
 simp [g,arcs_fold_bit,endpoints]
end Group4.Finite
namespace Group4.Finite
def arc (g : Graph) (p q : Nat) : Bool := (neighborhoods g p).testBit q
def pairConflict (g z : Graph) (p q : Nat) : Bool :=
 arc g p q && !(members g.length (neighborhoods g p)).all (fun u =>
  (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0)
def conflictMasks (g z : Graph) : Graph :=
 (List.range g.length).map fun p =>
  maskOf ((List.range g.length).filter fun q => pairConflict g z p q || pairConflict g z q p)
def canAdd (g forbidden : Graph) (p chosen : Nat) : Bool :=
 let ns := neighborhoods g p &&& chosen
 (neighborhoods forbidden p &&& chosen) == 0 &&
  (ns == 0 ||
   ((ns &&& (ns - 1)) == 0 && (neighborhoods g ns.log2 &&& chosen) == 0))
def grow (g forbidden : Graph) : Nat → Nat → Nat → Nat → List Nat
 | 0,_,_,chosen => [chosen]
 | rem+1,p,skip,chosen =>
  (if canAdd g forbidden p chosen then
   grow g forbidden rem (p+1) skip (chosen ||| (1 <<< p))
  else []) ++
  (if skip = 0 then [] else grow g forbidden rem (p+1) (skip-1) chosen)
def passingFast (g z : Graph) (cap : Nat) : List Nat :=
 (grow g (conflictMasks g z) g.length 0 cap 0).filter (fun u => pays g z u cap)
def consume (bits : List Bool) (p chosen : Nat) : Nat :=
 match bits with
 | [] => chosen
 | use :: rest => consume rest (p+1) (if use then chosen ||| (1 <<< p) else chosen)
def validSteps (g bad : Graph) (bits : List Bool) (p chosen : Nat) : Prop :=
 match bits with
 | [] => True
 | use :: rest =>
  if use then
   canAdd g bad p chosen = true ∧ validSteps g bad rest (p+1) (chosen ||| (1 <<< p))
  else validSteps g bad rest (p+1) chosen
theorem grow_complete (g bad : Graph) (bits : List Bool) (p chosen skip : Nat)
  (budget : bits.count false ≤ skip)
  (follows : validSteps g bad bits p chosen) :
  consume bits p chosen ∈ grow g bad bits.length p skip chosen := by
 induction bits generalizing p chosen skip with
 | nil => simp [consume,grow]
 | cons x xs ih =>
  cases x
  ·have positive : skip ≠ 0 := by simp at budget; omega
   simp only [List.count_cons_self,List.length_cons] at budget ⊢
   simp only [consume,grow,Bool.false_eq_true,↓reduceIte,if_neg positive]
   apply List.mem_append_right
   apply ih
   ·omega
   ·simpa [validSteps] using follows
  ·have h : canAdd g bad p chosen = true ∧
     validSteps g bad xs (p+1) (chosen ||| (1 <<< p)) := by
    simpa [validSteps] using follows
   simp only [List.count_cons,Bool.false_eq_true,beq_false,List.length_cons] at budget ⊢
   simp only [consume,grow,↓reduceIte,if_pos h.1]
   apply List.mem_append_left
   apply ih
   ·simpa using budget
   ·exact h.2
end Group4.Finite
namespace Group4.Finite
theorem and_mask_zero {m : Nat} {l : List Nat}
  (h : ∀ i ∈ l,m.testBit i = false) : m &&& maskOf l = 0 := by
 apply Nat.eq_of_testBit_eq
 intro i
 rw [Nat.testBit_and,maskOf_bit]
 by_cases p : i ∈ l
 ·simp [p,h i p]
 ·simp [p]
theorem and_mask_single {m : Nat} {l : List Nat} {q : Nat}
  (hq : q ∈ l) (on : m.testBit q = true)
  (unique : ∀ i ∈ l,m.testBit i = true → i=q) :
  m &&& maskOf l = 1 <<< q := by
 apply Nat.eq_of_testBit_eq
 intro i
 apply Bool.eq_iff_iff.mpr
 rw [Nat.testBit_and,maskOf_bit,one_shift_test]
 simp only [Bool.and_eq_true,decide_eq_true_eq]
 exact ⟨fun ⟨h₁,h₂⟩ => unique i h₂ h₁,fun e => e.symm ▸ ⟨on,hq⟩⟩
theorem canAdd_of_relation (g forbidden : Graph) (p : Nat) (selected : List Nat)
  (compatible : ∀ q ∈ selected,(neighborhoods forbidden p).testBit q = false)
  (oneNbr : ∀ q ∈ selected,∀ r ∈ selected,arc g p q = true → arc g p r = true → q=r)
  (disconnected : ∀ q ∈ selected,arc g p q = true → ∀ r ∈ selected,arc g q r = false) :
  canAdd g forbidden p (maskOf selected) = true := by
 have noBad := and_mask_zero compatible
 unfold canAdd
 dsimp
 rw [noBad]
 by_cases h : ∃ q ∈ selected,arc g p q = true
 ·obtain ⟨q,hq,hx⟩ := h
  have sq := and_mask_single hq hx (fun r hr hy => oneNbr _ hr _ hq hy hx)
  have sg : (1 <<< q : Nat) &&& ((1 <<< q) - 1) = 0 := by
   simp [Nat.shiftLeft_eq]
  have ln : (1 <<< q : Nat).log2 = q := by simp [Nat.shiftLeft_eq,Nat.log2_two_pow]
  have qnone := and_mask_zero (disconnected q hq hx)
  simp [sq,sg,ln,qnone]
 ·have zero : neighborhoods g p &&& maskOf selected = 0 := by
   apply and_mask_zero
   intro q hq
   apply Bool.eq_false_iff.mpr
   intro yes
   exact h ⟨q,hq,yes⟩
  simp [zero]
def selectedIndices : Nat → List Bool → List Nat
 | _,[] => []
 | p,b::bs => if b then p :: selectedIndices (p+1) bs else selectedIndices (p+1) bs
theorem maskOf_append (a b : List Nat) : maskOf (a++b) = maskOf a ||| maskOf b := by
 apply Nat.eq_of_testBit_eq
 intro i
 apply Bool.eq_iff_iff.mpr
 simp [maskOf_bit]
theorem maskOf_singleton (p : Nat) : maskOf [p] = 1 <<< p := by
 simp [maskOf]
theorem mask_append_single (l : List Nat) (p : Nat) : maskOf (l++[p]) = maskOf l ||| (1 <<< p) := by
 rw [maskOf_append,maskOf_singleton]
theorem consume_selected (bits : List Bool) (p : Nat) (prior : List Nat) :
  consume bits p (maskOf prior) = maskOf (prior ++ selectedIndices p bits) := by
 induction bits generalizing p prior with
 | nil => simp [consume,selectedIndices]
 | cons b tail ih =>
  cases b
  ·simp [consume,selectedIndices,ih]
  ·simp only [consume,selectedIndices,ite_true,← mask_append_single,ih]
   rw [List.append_assoc]
   rfl
theorem valid_selected_steps (g bad : Graph) (bits : List Bool) (p : Nat) (prior : List Nat)
  (R : Nat → Prop) (prev : ∀ q ∈ prior,q < p ∧ R q)
  (future : ∀ q ∈ selectedIndices p bits,R q)
  (can : ∀ r,R r → ∀ known : List Nat,(∀ q ∈ known,q < r ∧ R q) →
   canAdd g bad r (maskOf known) = true) :
  validSteps g bad bits p (maskOf prior) := by
 induction bits generalizing p prior with
 | nil => trivial
 | cons b tail ih =>
  cases b
  ·change validSteps g bad tail (p+1) (maskOf prior)
   apply ih
   ·intro q hq
    obtain ⟨hq',hRq⟩ := prev q hq
    exact ⟨by omega,hRq⟩
   ·exact future
  ·change canAdd g bad p (maskOf prior) = true ∧
    validSteps g bad tail (p+1) (maskOf prior ||| (1 <<< p))
   have hp : R p := future p (by simp [selectedIndices])
   refine ⟨can p hp prior prev,?_⟩
   rw [← mask_append_single]
   apply ih
   ·intro q hq
    rcases List.mem_append.mp hq with h | h
    ·obtain ⟨h0,hR⟩ := prev q h
     exact ⟨by omega,hR⟩
    ·obtain rfl := List.mem_singleton.mp h
     exact ⟨Nat.lt_succ_self _,hp⟩
   ·exact fun q hq => future q (by simp [selectedIndices,hq])
theorem grow_of_selected (g bad : Graph) (bits : List Bool) (cap : Nat)
  (R : Nat → Prop) (budget : bits.count false ≤ cap)
  (future : ∀ q ∈ selectedIndices 0 bits,R q)
  (can : ∀ p,R p → ∀ prior : List Nat,(∀ q ∈ prior,q < p ∧ R q) →
   canAdd g bad p (maskOf prior) = true) :
  maskOf (selectedIndices 0 bits) ∈ grow g bad bits.length 0 cap 0 := by
 have steps := valid_selected_steps g bad bits 0 [] R (by simp) future can
 have yes := grow_complete g bad bits 0 (maskOf []) cap budget steps
 rw [consume_selected] at yes
 simpa [maskOf] using yes
theorem selectedIndices_filter (p count : Nat) (f : Nat → Bool) :
  selectedIndices p ((List.range' p count).map f) = (List.range' p count).filter f := by
 induction count generalizing p with
 | zero => rfl
 | succ k ih =>
  rw [List.range',List.map_cons,List.filter_cons]
  by_cases h : f p = true <;> simp [selectedIndices,h,ih]
theorem branch_count_false (n u : Nat) :
  ((List.range n).map u.testBit).count false = countBits n (full n ^^^ u) := by
 simp only [List.count_eq_countP,List.countP_map,countBits]
 apply List.countP_congr
 intro j hj
 have lt := List.mem_range.mp hj
 have fullBit : (full n).testBit j = true := by simp [full,Nat.shiftLeft_eq,lt]
 rw [Nat.testBit_xor,fullBit,Bool.true_xor]
 change (u.testBit j == false) = true ↔ (!u.testBit j) = true
 cases u.testBit j <;> decide
theorem maskOf_members {n u : Nat} (outside : ∀ i,n ≤ i → u.testBit i = false) :
  maskOf (members n u) = u := by
 apply Nat.eq_of_testBit_eq
 intro i
 apply Bool.eq_iff_iff.mpr
 rw [maskOf_bit,decide_eq_true_eq,members_mem]
 constructor
 ·exact And.right
 ·intro h
  by_cases ih : i<n
  ·exact ⟨ih,h⟩
  ·rw [outside i (Nat.le_of_not_lt ih)] at h
   contradiction
theorem passingFast_of_cap {g z : Graph} {u cap : Nat}
  (outside : ∀ i,g.length ≤ i → u.testBit i = false)
  (budget : countBits g.length (full g.length ^^^ u) ≤ cap)
  (can : ∀ p,p < g.length → u.testBit p = true →
   ∀ known : List Nat,(∀ q ∈ known,q < p ∧ q < g.length ∧ u.testBit q = true) →
    canAdd g (conflictMasks g z) p (maskOf known) = true)
  (payment : pays g z u cap = true) :
  u ∈ passingFast g z cap := by
 let n := g.length
 let bs := (List.range n).map u.testBit
 have hselected : selectedIndices 0 bs = members n u := by
  simp only [bs,members,List.range_eq_range']
  exact selectedIndices_filter 0 n u.testBit
 have hfuel : bs.count false ≤ cap := by
  exact (branch_count_false n u).trans_le budget
 have selection : ∀ q ∈ selectedIndices 0 bs,q<n ∧ u.testBit q = true := by
  intro q hq
  rw [hselected] at hq
  exact members_mem.mp hq
 have h := grow_of_selected g (conflictMasks g z) bs cap
  (fun q => q<n ∧ u.testBit q = true) hfuel selection
  (fun p hp known prev => can p hp.1 hp.2 known prev)
 have length : bs.length = g.length := by simp [bs,n]
 rw [hselected,maskOf_members outside,length] at h
 exact List.mem_filter.mpr ⟨h,payment⟩
end Group4.Finite
namespace Group4.Finite
theorem pairConflict_false {g z : Graph} {p q : Nat}
  (rowBound : ∀ j,g.length ≤ j → arc g q j = false)
  (compatible : arc g p q = true →
   ∀ a b,a < g.length → b < g.length →
    arc g p a = true → arc g q b = true → arc z a b = false ∧ a ≠ b) :
  pairConflict g z p q = false := by
 by_cases hit : arc g p q = true
 ·have all :
    (members g.length (neighborhoods g p)).all
     (fun u => (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0) = true := by
   apply List.all_eq_true.mpr
   intro a ha
   obtain ⟨hr,onA⟩ := members_mem.mp ha
   apply beq_iff_eq.mpr
   apply Nat.eq_of_testBit_eq
   intro b
   simp only [Nat.testBit_and,Nat.testBit_or,one_shift_test,Nat.testBit_zero]
   by_cases hb : b < g.length
   ·by_cases onB : arc g q b = true
    ·obtain ⟨off,ne⟩ := compatible hit a b hr hb onA onB
     have bne : b ≠ a := fun e => ne e.symm
     simp [show (neighborhoods z a).testBit b = false from off,bne]
    ·have no : (neighborhoods g q).testBit b = false := Bool.eq_false_iff.mpr onB
     simp [no]
   ·have no : (neighborhoods g q).testBit b = false := rowBound b (Nat.le_of_not_lt hb)
    simp [no]
  unfold pairConflict
  rw [hit,all]
  rfl
 ·have no := Bool.eq_false_iff.mpr hit
  simp [pairConflict,no]
theorem conflict_mask_bit_false {g z : Graph} {p q : Nat} (hp : p < g.length)
  (h1 : pairConflict g z p q = false) (h2 : pairConflict g z q p = false) :
  (neighborhoods (conflictMasks g z) p).testBit q = false := by
 unfold neighborhoods
 rw [List.getD_eq_getElem _ _ (by simp [conflictMasks,hp])]
 simp [conflictMasks,maskOf_bit,h1,h2]
end Group4.Finite
namespace Group4.Finite
theorem possibleDominates_relax {g z G Z : Graph}
  (keptTrue : ∀ a b,arc g a b = true → arc G a b = true)
  (keptFalse : ∀ a b,arc z a b = true → arc Z a b = true)
  {v r : Nat} (strong : possibleDominates G Z v r = true) :
  possibleDominates g z v r = true := by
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
 rw [← Nat.testBit_or,← Nat.testBit_and,final,Nat.zero_testBit] at truth
 contradiction
theorem members_nodup (n mask : Nat) : (members n mask).Nodup :=
 (List.nodup_range (n := n)).filter _
theorem pays_relax {g z G Z : Graph} (same : g.length = G.length)
  (keptTrue : ∀ a b,arc g a b = true → arc G a b = true)
  (keptFalse : ∀ a b,arc z a b = true → arc Z a b = true)
  {u cap : Nat} (bound : pays G Z u cap = true) : pays g z u cap = true := by
 let n := G.length
 let b := full n ^^^ u
 let bCount := countBits n b
 simp only [pays,Bool.and_eq_true,decide_eq_true_eq,same] at bound ⊢
 refine ⟨bound.1,List.all_eq_true.mpr ?_⟩
 intro v vb
 have bv := of_decide_eq_true (List.all_eq_true.mp bound.2 v vb)
 let d := members n (neighborhoods g v &&& u)
 let D := members n (neighborhoods G v &&& u)
 let p := (members n (b &&& others n v)).filter (possibleDominates g z v)
 let P := (members n (b &&& others n v)).filter (possibleDominates G Z v)
 let extra (g z : Graph) (l : List Nat) :=
  (members n (neighborhoods g v &&& b)).any fun w =>
   l.all fun j => !possibleDominates g z w j
 have adjSubset (mask : Nat) :
   members n (neighborhoods g v &&& mask) ⊆
    members n (neighborhoods G v &&& mask) := by
  intro a ha
  rw [members_mem,Nat.testBit_and,Bool.and_eq_true] at ha ⊢
  exact ⟨ha.1,keptTrue v a ha.2.1,ha.2.2⟩
 have ds : d ⊆ D := adjSubset u
 have nd : d.Nodup := members_nodup _ _
 have bigNodup : D.Nodup := members_nodup _ _
 have pNodup : P.Nodup := (members_nodup _ _).filter _
 have peer_included : P ⊆ p := by
  intro a ha
  obtain ⟨mem,dom⟩ := List.mem_filter.mp ha
  exact List.mem_filter.mpr ⟨mem,possibleDominates_relax keptTrue keptFalse dom⟩
 have peer_count := pNodup.length_le_of_subset peer_included
 have deg_count := nd.length_le_of_subset ds
 have strictCount :
   d.length + (if extra g z d then 1 else 0) ≤
    D.length + (if extra G Z D then 1 else 0) := by
  by_cases eq : d.length = D.length
  ·have memEq : ∀ a ∈ D,a ∈ d := by
    have inc : d.toFinset ⊆ D.toFinset := fun a h =>
     List.mem_toFinset.mpr (ds (List.mem_toFinset.mp h))
    have card : D.toFinset.card ≤ d.toFinset.card := by
     rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup bigNodup,eq]
    have eqF := Finset.eq_of_subset_of_card_le inc card
    intro a ha
    rw [← List.mem_toFinset,eqF]
    exact List.mem_toFinset.mpr ha
   by_cases fresh : extra g z d = true
   ·obtain ⟨w,hw,yes⟩ := List.any_eq_true.mp fresh
    have new : extra G Z D = true := List.any_eq_true.mpr ⟨w,adjSubset b hw,by
     apply List.all_eq_true.mpr
     intro j hj
     have no := List.all_eq_true.mp yes j (memEq j hj)
     cases e : possibleDominates G Z w j
     ·rfl
     ·have := possibleDominates_relax keptTrue keptFalse e
      simp [this] at no⟩
    simp [eq,fresh,new]
   ·simp [eq,fresh]
  ·have lt : d.length < D.length := by omega
   split_ifs <;> omega
 change (D.length + (if extra G Z D then 1 else 0) ≤ 2+(cap-bCount)+P.length) at bv
 apply decide_eq_true
 change (d.length + (if extra g z d then 1 else 0) ≤ 2+(cap-bCount)+p.length)
 omega
end Group4.Finite
namespace Group4.Fanout
open Finset OrderedCircuit
open Group4.Finite
structure Numbered {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (n : Nat) where
 classWire : Fin n → Fin N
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
 ·rintro ⟨c,hc,e⟩
  have h := List.mem_filter.mp hc
  exact (Fin.ext e : c = w) ▸ of_decide_eq_true h.2
 ·intro h
  exact ⟨w,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩
set_option maxHeartbeats 1500000 in
noncomputable def actualGraph : Graph :=
 List.ofFn fun v : K.Class => maskOf (K.neighbors v)
set_option maxHeartbeats 1500000 in
theorem graph_length : K.actualGraph.length = n := by
 simp [actualGraph]
set_option maxHeartbeats 1500000 in
theorem graph_bit (v w : K.Class) :
  (neighborhoods K.actualGraph v.val).testBit w.val = true ↔ K.classAdj v w := by
 unfold neighborhoods
 rw [List.getD_eq_getElem _ _ (by rw [K.graph_length]; exact v.isLt)]
 simp only [actualGraph,List.getElem_ofFn,maskOf_bit,decide_eq_true_eq]
 exact K.neighbor_mem v w
set_option maxHeartbeats 1500000 in
theorem class_adj_symm (v w : K.Class) : K.classAdj v w ↔ K.classAdj w v :=
 ⟨S.adj_symm,S.adj_symm⟩
set_option maxHeartbeats 1500000 in
theorem not_class_loop (v : K.Class) : ¬ K.classAdj v v :=
 S.not_loop (K.classWire_raw v)
set_option maxHeartbeats 1500000 in
noncomputable def unbranchMask : Nat :=
 maskOf (((List.finRange n).filter
  fun w => decide (¬ S.Branch (K.classWire w))).map Fin.val)
set_option maxHeartbeats 1500000 in
theorem unbranch_mask_bit (u : K.Class) :
  K.unbranchMask.testBit u.val = true ↔ ¬ S.Branch (K.classWire u) := by
 simp only [unbranchMask,maskOf_bit,decide_eq_true_eq]
 rw [List.mem_map]
 constructor
 ·rintro ⟨v,hv,e⟩
  exact (Fin.ext e : v = u) ▸ of_decide_eq_true (List.mem_filter.mp hv).2
 ·intro h
  exact ⟨u,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩
set_option maxHeartbeats 1500000 in
theorem classWire_injective : Function.Injective K.classWire :=
 fun _ _ eq => K.classWire_end_injective (congrArg D.endWire eq)
set_option maxHeartbeats 1500000 in
theorem count_class_predicate (mask : Nat) (pred : Fin N → Prop) [DecidablePred pred]
  (spec : ∀ v : K.Class,mask.testBit v.val = true ↔ pred (K.classWire v)) :
  countBits n mask = (K.classBank.filter pred).card := by
 let chosen : Finset (Fin n) := univ.filter fun v => pred (K.classWire v)
 let integers := members n mask
 have equalFirst : integers.toFinset = chosen.image Fin.val := by
  ext w
  rw [List.mem_toFinset,mem_image]
  constructor
  ·intro hw
   obtain ⟨hi,hit⟩ := members_mem.mp hw
   let v : Fin n := ⟨w,hi⟩
   exact ⟨v,mem_filter.mpr ⟨mem_univ _,(spec v).mp hit⟩,rfl⟩
  ·rintro ⟨v,hv,rfl⟩
   exact members_mem.mpr ⟨v.isLt,(spec v).mpr (mem_filter.mp hv).2⟩
 have equalLast : chosen.image K.classWire = K.classBank.filter pred := by
  ext w
  change w ∈ chosen.image K.classWire ↔ w ∈ (univ.image K.classWire).filter pred
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  ·rintro ⟨v,hv,rfl⟩
   exact ⟨⟨v,rfl⟩,(mem_filter.mp hv).2⟩
  ·rintro ⟨⟨v,rfl⟩,h⟩
   exact ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
 have norm : integers.Nodup := (List.nodup_range (n := n)).filter _
 calc
  countBits n mask = integers.length := (members_count _ _).symm
  _ = integers.toFinset.card := (List.toFinset_card_of_nodup norm).symm
  _ = (chosen.image Fin.val).card := by rw [equalFirst]
  _ = chosen.card := card_image_of_injective _ Fin.val_injective
  _ = (chosen.image K.classWire).card := (card_image_of_injective _ K.classWire_injective).symm
  _ = (K.classBank.filter pred).card := by rw [equalLast]
set_option maxHeartbeats 1500000 in
theorem branch_mask_bit (v : K.Class) :
  ((full n) ^^^ K.unbranchMask).testBit v.val = true ↔
   S.Branch (K.classWire v) := by
 have hi : (full n).testBit v.val = true := by
  simp [full,Nat.shiftLeft_eq,v.isLt]
 rw [Nat.testBit_xor,hi,Bool.true_xor]
 calc
  _ ↔ ¬ K.unbranchMask.testBit v.val = true := by
   cases K.unbranchMask.testBit v.val <;> decide
  _ ↔ _ := by simp [K.unbranch_mask_bit]
set_option maxHeartbeats 1500000 in
theorem count_branch_mask :
  countBits n
    (full n ^^^ K.unbranchMask) =
   (S.branchReps K.classBank).card :=
 K.count_class_predicate _ S.Branch K.branch_mask_bit
set_option maxHeartbeats 1500000 in
theorem full_bit {n j : Nat} (h : j<n) : (full n).testBit j = true := by
 simp [full,Nat.shiftLeft_eq,h]
set_option maxHeartbeats 1500000 in
theorem complement_graph_bit (v w : K.Class) :
  (neighborhoods (complement K.actualGraph) v.val).testBit w.val = true ↔ ¬ K.classAdj v w := by
 have hv : v.val < K.actualGraph.length := by rw [K.graph_length]; exact v.isLt
 unfold neighborhoods
 rw [List.getD_eq_getElem _ _ (by simpa [complement] using hv)]
 simp only [complement,List.getElem_map]
 rw [Nat.testBit_xor,full_bit (by rw [K.graph_length]; exact w.isLt),Bool.true_xor]
 have hx := K.graph_bit v w
 unfold neighborhoods at hx
 rw [List.getD_eq_getElem _ _ hv] at hx
 cases e : K.actualGraph[v.val].testBit w.val <;> simp [e] at hx ⊢
 ·exact hx
 ·simp [hx]
set_option maxHeartbeats 1500000 in
theorem graph_off_scope (v : K.Class) (w : Nat) (h : n ≤ w) :
  (neighborhoods K.actualGraph v.val).testBit w = false := by
 unfold neighborhoods
 rw [List.getD_eq_getElem _ _ (by rw [K.graph_length]; exact v.isLt)]
 simp only [actualGraph,List.getElem_ofFn,maskOf_bit,decide_eq_false_iff_not]
 intro hit
 obtain ⟨w',_,eq⟩ := List.mem_map.mp hit
 have lt := w'.isLt
 rw [eq] at lt
 omega
set_option maxHeartbeats 1500000 in
theorem actual_possible_iff (v r : K.Class) :
  possibleDominates K.actualGraph (complement K.actualGraph) v.val r.val = true ↔
   S.dominates K.classBank (K.classWire v) (K.classWire r) := by
 unfold possibleDominates
 rw [beq_iff_eq]
 constructor
 ·intro e q hq hrq
  obtain ⟨w,_,rfl⟩ := mem_image.mp hq
  have yes := (K.graph_bit r w).mpr hrq
  have bad := congrArg (fun x : Nat => x.testBit w.val) e
  rw [Nat.testBit_and,Nat.testBit_or,yes,Bool.true_and,Nat.zero_testBit] at bad
  have off := (Bool.or_eq_false_iff.mp bad).1
  by_contra ne
  exact Bool.false_ne_true (off.symm.trans ((K.complement_graph_bit v w).mpr ne))
 ·intro condition
  apply Nat.eq_of_testBit_eq
  intro w
  simp only [Nat.testBit_and,Nat.testBit_or,one_shift_test,Nat.zero_testBit]
  by_cases inScope : w < n
  ·let q : K.Class := ⟨w,inScope⟩
   by_cases hit : K.classAdj r q
   ·have h := condition _ (mem_image_of_mem _ (mem_univ q)) hit
    have no : (neighborhoods (complement K.actualGraph) v.val).testBit w = false :=
     Bool.eq_false_iff.mpr (fun h' => (K.complement_graph_bit v q).mp h' h)
    have neq : w ≠ v.val := by
     intro e
     have E : q = v := Fin.ext e
     rw [E] at h
     exact K.not_class_loop v h
    simp [no,neq]
   ·have off : (neighborhoods K.actualGraph r.val).testBit w = false :=
     Bool.eq_false_iff.mpr (fun h => hit ((K.graph_bit r q).mp h))
    simp [off]
  ·simp [K.graph_off_scope r w (Nat.le_of_not_lt inScope)]
set_option maxHeartbeats 1500000 in
theorem count_of_nodup (l : List Nat) (nodup : l.Nodup)
  {n : Nat} (scope : ∀ w ∈ l,w<n) : countBits n (maskOf l) = l.length := by
 let p := members n (maskOf l)
 have eq : ∀ w,w ∈ p ↔ w ∈ l := by
  intro w
  change w ∈ members n (maskOf l) ↔ w ∈ l
  rw [members_mem,maskOf_bit,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨scope w h,h⟩⟩
 have np : p.Nodup := (List.nodup_range (n := n)).filter _
 have len : p.length = l.length := Nat.le_antisymm
  (np.length_le_of_subset fun w h => (eq w).mp h)
  (nodup.length_le_of_subset fun w h => (eq w).mpr h)
 exact (members_count n (maskOf l)).symm.trans len
set_option maxHeartbeats 1500000 in
theorem demand_count (v : K.Class) :
  (members n
   (neighborhoods K.actualGraph v.val &&& K.unbranchMask)).length =
   (S.unbranchNbrs K.classBank (K.classWire v)).card := by
 rw [members_count]
 have e := K.count_class_predicate (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
  (fun w => ¬ S.Branch w ∧ S.Adj (K.classWire v) w) (fun a => by
   rw [Nat.testBit_and,Bool.and_eq_true,K.graph_bit,K.unbranch_mask_bit]
   exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩,fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩⟩)
 rw [e]
 simp [Sparse.unbranchNbrs,Sparse.unbranchReps,Finset.filter_filter]
set_option maxHeartbeats 1500000 in
theorem other_bit (v w : K.Class) :
  (others n v.val).testBit w.val = true ↔ w ≠ v := by
 have hi := full_bit w.isLt
 unfold others
 rw [Nat.testBit_xor,hi,Bool.true_xor,one_shift_test]
 by_cases h : w = v
 ·simp [h]
 ·have h' : w.val ≠ v.val := fun e => h (Fin.ext e)
  simp [h,h']
set_option maxHeartbeats 1500000 in
theorem peer_count (v : K.Class) (b : Nat)
  (branch : ∀ w : K.Class,b.testBit w.val = true ↔ S.Branch (K.classWire w)) :
  ((members n (b &&& others n v.val)).filter
   (possibleDominates K.actualGraph (complement K.actualGraph) v.val)).length =
   (S.dominated K.classBank (K.classWire v)).card := by
 let list := (members n (b &&& others n v.val)).filter
  (possibleDominates K.actualGraph (complement K.actualGraph) v.val)
 have nd : list.Nodup := ((List.nodup_range (n := n)).filter _).filter _
 have scope : ∀ w ∈ list,w<n := fun w h => (members_mem.mp (List.mem_filter.mp h).1).1
 have count := count_of_nodup list nd scope
 have matchesBit (w : K.Class) : (maskOf list).testBit w.val = true ↔
   (S.Branch (K.classWire w) ∧ K.classWire w ≠ K.classWire v) ∧
   S.dominates K.classBank (K.classWire v) (K.classWire w) := by
  rw [maskOf_bit,decide_eq_true_eq,List.mem_filter,members_mem,
   Nat.testBit_and,Bool.and_eq_true,branch,K.other_bit,K.actual_possible_iff]
  have one : w ≠ v ↔ K.classWire w ≠ K.classWire v :=
   ⟨fun h e => h (K.classWire_injective e),fun h e => h (congrArg K.classWire e)⟩
  rw [one]
  exact ⟨fun ⟨⟨_,p⟩,d⟩ => ⟨p,d⟩,fun ⟨p,d⟩ => ⟨⟨w.isLt,p⟩,d⟩⟩
 change list.length = _
 rw [←count,K.count_class_predicate _ (fun w =>
  (S.Branch w ∧ w ≠ K.classWire v) ∧ S.dominates K.classBank (K.classWire v) w) matchesBit]
 congr 1
 ext w
 simp only [Sparse.dominated,Sparse.branchReps,Finset.mem_filter,Finset.mem_erase]
 exact ⟨fun ⟨inBank,⟨isBranch,other⟩,dom⟩ => ⟨⟨other,inBank,isBranch⟩,dom⟩,
  fun ⟨⟨other,inBank,isBranch⟩,dom⟩ => ⟨inBank,⟨isBranch,other⟩,dom⟩⟩
set_option maxHeartbeats 1500000 in
theorem actual_pays {cap : Nat} (bound : S.excess ≤ cap) :
  pays K.actualGraph (complement K.actualGraph) K.unbranchMask cap = true := by
 classical
 let b := full n ^^^ K.unbranchMask
 have bcount : countBits n b = (S.branchReps K.classBank).card := K.count_branch_mask
 have hclass (w : K.Class) : K.classWire w ∈ K.classBank :=
  mem_image_of_mem _ (mem_univ w)
 have hbranch := S.branch_count_le_excess K.classBank_end_unique
 simp only [pays,K.graph_length,Bool.and_eq_true,decide_eq_true_eq]
 refine ⟨bcount.trans_le (hbranch.trans bound),List.all_eq_true.mpr ?_⟩
 intro index hi
 let v : K.Class := ⟨index,(members_mem.mp hi).1⟩
 let demand := members n (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
 let peers := ((members n (b &&& others n v.val)).filter
  (possibleDominates K.actualGraph (complement K.actualGraph) v.val)).length
 let extra := (members n (neighborhoods K.actualGraph v.val &&& b)).any (fun w =>
  demand.all fun j => !possibleDominates K.actualGraph (complement K.actualGraph) w j)
 apply decide_eq_true
 change demand.length + (if extra then 1 else 0) ≤ 2 + (cap-countBits n b) + peers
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
  change (!possibleDominates K.actualGraph (complement K.actualGraph) w.val a.val) = true at fail
  simp [success] at fail
 have extra_le : (if extra then (1 : Nat) else 0) ≤
   (if S.needsNewExit K.classBank (K.classWire v) then 1 else 0) := by
  by_cases h : extra = true
  ·simp [h,extra_necessary h]
  ·simp [h]
 have peerEq : peers = (S.dominated K.classBank (K.classWire v)).card :=
  K.peer_count v b K.branch_mask_bit
 rw [bcount,K.demand_count v,peerEq]
 omega
set_option maxHeartbeats 1500000 in
theorem unbranch_outside (i : Nat) (hi : n ≤ i) :
  K.unbranchMask.testBit i = false := by
 unfold unbranchMask
 rw [maskOf_bit,decide_eq_false_iff_not]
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
  (outside : ∀ (v : K.Class) j,g.length ≤ j → arc g v.val j = false)
  (on : ∀ v w : K.Class,arc g v.val w.val = true → K.classAdj v w)
  (off : ∀ v w : K.Class,arc z v.val w.val = true → ¬ K.classAdj v w)
  {cap : Nat} (bound : S.excess ≤ cap) (payment : pays g z K.unbranchMask cap = true) :
  K.unbranchMask ∈ passingFast g z cap := by
 apply passingFast_of_cap _ _ _ payment
 ·intro i h
  rw [width] at h
  exact K.unbranch_outside i h
 ·rw [width,K.count_branch_mask]
  exact (S.branch_count_le_excess K.classBank_end_unique).trans bound
 ·intro p hp useP selected prior
  let v : K.Class := ⟨p,width ▸ hp⟩
  have vUn := (K.unbranch_mask_bit v).mp useP
  have idx (q : Nat) (hq : q ∈ selected) : q < n :=
   width ▸ (prior q hq).2.1
  let point (q : Nat) (hq : q ∈ selected) : K.Class := ⟨q,idx q hq⟩
  have pointUn (q : Nat) (hq : q ∈ selected) : ¬ S.Branch (K.classWire (point q hq)) :=
   (K.unbranch_mask_bit (point q hq)).mp (prior q hq).2.2
  have noConflict (a b : K.Class) (aUn : ¬ S.Branch (K.classWire a))
    (bUn : ¬ S.Branch (K.classWire b)) : pairConflict g z a.val b.val = false := by
   apply pairConflict_false (outside b)
   intro hab i j hi hj hai hbj
   let x : K.Class := ⟨i,width ▸ hi⟩
   let y : K.Class := ⟨j,width ▸ hj⟩
   have hxy := K.class_unbranch_cross aUn bUn (on a b hab) (on a x hai) (on b y hbj)
   refine ⟨Bool.eq_false_iff.mpr (fun yes => off x y yes hxy),?_⟩
   intro eq
   have coincide : y = x := Fin.ext eq.symm
   rw [coincide] at hxy
   exact K.not_class_loop x hxy
  apply canAdd_of_relation
  ·intro q hq
   exact conflict_mask_bit_false hp
    (noConflict v (point q hq) vUn (pointUn q hq))
    (noConflict (point q hq) v (pointUn q hq) vUn)
  ·intro q hq r hr hpq hpr
   exact congrArg (fun w : K.Class => w.val) (K.class_unbranch_unique vUn (pointUn q hq) (pointUn r hr)
    (on v (point q hq) hpq) (on v (point r hr) hpr))
  ·intro q hq hpq r hr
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
namespace Group4.Fanout.OrderedCircuit.Sparse
open Finset
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
def OnSide (_ : D.Sparse) (gate vertex parent : Fin N) : Prop :=
 D.isOr gate = false ∧ parent ∈ D.parents gate ∧ D.value {vertex} parent = true ∧
  ∀ other ∈ D.parents gate,other ≠ parent → D.value {vertex} other = false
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
 rw [parent_pair_of_card ha hb neq,mem_insert,mem_singleton] at hw
 exact (hw.resolve_left hn) ▸ no
theorem pair_crosses {v w : Fin N} (hv : v ∈ D.input) (hw : w ∈ D.input) (h : S.Adj v w) :
  ∃ g a b,a ≠ b ∧ S.OnSide g v a ∧ S.OnSide g w b := by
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
  ∃ parent,parent ≠ D.endWire u ∧ S.OnSide g v parent := by
 obtain ⟨z,hz,ne⟩ := D.other_parent exit
 have zero : D.value {v} (D.endWire u) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact (S.support_not_adj hu hv yes) edge
 exact ⟨z,ne,S.side_of_parents exit.2 hz (D.exit_parent exit) ne
  (S.exit_guard hu hv edge exit hz ne) zero⟩
theorem pin_own_side_dominates {u v g : Fin N} (hu : u ∈ D.input)
  (h : S.OnSide g v (D.endWire u)) :
  ∀ w,S.Adj u w → S.Adj v w := S.support_dominates hu h.2.2.1
theorem onSide_boundary {g v a : Fin N} (side : S.OnSide g v a) :
  g ∈ leaving D.parents (S.active v) := by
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
  rw [D.gateValue _ _ gi,if_neg (by simp [op]),decide_eq_true_eq] at yes
  exact Bool.false_ne_true ((other b hb bne).symm.trans (yes b hb))
 simp only [leaving,mem_filter,mem_univ,true_and]
 exact ⟨off,a,S.active_eq.mpr active,ha⟩
theorem cut_budget {v : Fin N} (hv : v ∈ D.input) (branch : Finset (Fin N))
  (eachBranch : ∀ w ∈ branch,2 ≤ D.outdeg w) (gates : Finset (Fin N))
  (counted : ∀ g ∈ gates,∃ parent,S.OnSide g v parent) :
  gates.card ≤ 1 + (S.active v ∩ branch).card + (S.excess - branch.card) := by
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
def aligned (v : Nat) (c : Cut) : Cut :=
 if c.posA.testBit v then c else flip c
def touches (v : Nat) (c : Cut) : Bool := (c.posA ||| c.posB).testBit v
def merge (a b : Cut) : Option Cut :=
 let r : Cut := ⟨a.posA ||| b.posA,a.posB ||| b.posB,a.negA ||| b.negA,
  a.negB ||| b.negB,a.pinA ||| b.pinA,a.pinB ||| b.pinB⟩
 if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
   (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
 then none else some r
def selectEach {α : Type} : List α → List (α × List α)
 | [] => []
 | h :: t => (h,t) :: (selectEach t).map fun (x,rest) => (x,h :: rest)
def selectPairs {α : Type} : List α → List (α × α × List α)
 | [] => []
 | a :: rest =>
  (selectEach rest).map (fun (b,others) => (a,b,others)) ++
  (selectPairs rest).map (fun (b,c,others) => (b,c,a :: others))
def next (v : Nat) (cuts : List Cut) : List (List Cut) :=
 let used := cuts.filter (touches v)
 let other := cuts.filter (fun c => !touches v c)
 (selectPairs used).filterMap fun (a,b,rest) =>
  (merge (aligned v a) (aligned v b)).map fun output => output :: (rest ++ other)
def excessAt (cap : List Nat) (cuts : List Cut) (v : Nat) : Nat :=
 ((cuts.filter (touches v)).length - cap.getD v 0)
theorem selectEach_complete {α : Type} (prior after : List α) (chosen : α) :
  (chosen,prior ++ after) ∈ selectEach (prior ++ chosen :: after) := by
 induction prior with
 | nil => simp [selectEach]
 | cons a rest ih =>
  rw [List.cons_append,List.cons_append,selectEach]
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨(chosen,rest ++ after),ih,rfl⟩
theorem selectPairs_complete {α : Type} (prior between after : List α) (a b : α) :
  (a,b,prior ++ between ++ after) ∈
   selectPairs (prior ++ a :: (between ++ b :: after)) := by
 induction prior with
 | nil =>
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨(b,between ++ after),selectEach_complete between after b,rfl⟩
 | cons x rest ih =>
  rw [List.cons_append,List.cons_append,List.cons_append,selectPairs]
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(a,b,rest ++ between ++ after),ih,rfl⟩
end Group4.CutCheck
namespace Group4.CutCheck
def noLater (a b : Cut) : Bool :=
 if a.posA ≠ b.posA then decide (a.posA < b.posA)
 else if a.posB ≠ b.posB then decide (a.posB < b.posB)
 else if a.negA ≠ b.negA then decide (a.negA < b.negA)
 else decide (a.negB ≤ b.negB)
def insert (x : Cut) : List Cut → List Cut
 | [] => [x]
 | y :: ys => if noLater x y then x :: y :: ys else y :: insert x ys
def canonical (cuts : List Cut) : List Cut :=
 cuts.foldr (fun c rest => let d := flip c; insert (if noLater c d then c else d) rest) []
def walkChildren (step : List Cut → List Nat → Option (List Nat)) :
  List (List Cut) → List Nat → Option (List Nat)
 | [],history => some history
 | current :: rest,history => (step current history).bind (walkChildren step rest)
def check (cap : List Nat) : Nat → List Cut → List Nat → Option (List Nat)
 | 0,_,_ => none
 | _+1,_,[] => none
 | fuel+1,board,v :: history =>
  if excessAt cap board v == 0 then none
  else walkChildren (check cap fuel) ((next v board).map canonical) history
theorem anyChecked {step : List Cut → List Nat → Option (List Nat)}
  {all : List (List Cut)} {input output : List Nat}
  (checked : walkChildren step all input = some output) {want : List Cut} (hw : want ∈ all) :
  ∃ before after,step want before = some after := by
 induction all generalizing input with
 | nil => cases hw
 | cons top rest ih =>
  simp only [walkChildren] at checked
  cases hs : step top input with
  | none => simp [hs] at checked
  | some mid =>
   rw [hs] at checked
   rcases List.mem_cons.mp hw with same | tail
   ·subst want
    exact ⟨input,mid,hs⟩
   ·exact ih checked tail
theorem check_sound {P : List Cut → Prop} {cap : List Nat}
  (cover : ∀ {board v},P board → 0 < excessAt cap board v →
   ∃ child ∈ next v board,P (canonical child))
  {fuel : Nat} {board : List Cut} {trace remainder : List Nat}
  (checked : check cap fuel board trace = some remainder) : ¬ P board := by
 induction fuel generalizing board trace remainder with
 | zero => simp [check] at checked
 | succ fuel ih =>
  intro possible
  cases trace with
  | nil => simp [check] at checked
  | cons vertex past =>
   by_cases empty : excessAt cap board vertex = 0
   ·simp [check,empty] at checked
   ·have over : 0 < excessAt cap board vertex := Nat.pos_of_ne_zero empty
    obtain ⟨child,mem,yes⟩ := cover possible over
    have ok : walkChildren (check cap fuel) ((next vertex board).map canonical) past = some remainder := by
     simpa [check,empty] using checked
    obtain ⟨front,back,run⟩ := anyChecked ok (List.mem_map_of_mem mem)
    exact ih run yes
end Group4.CutCheck
namespace Group4.CutCheck
structure Model (cap : List Nat) where
 side : Nat → Nat → Bool → Bool
 opposite : ∀ gate v,side gate v false = true → side gate v true = false
 capacity : ∀ (v : Nat) (gates : List Nat),gates.Nodup →
  (∀ g ∈ gates,∃ b,side g v b = true) → gates.length ≤ cap.getD v 0
structure Paints {cap : List Nat} (M : Model cap) (c : Cut) (g : Nat) (o : Bool) : Prop where
 left : ∀ v,c.posA.testBit v = true → M.side g v o = true
 right : ∀ v,c.posB.testBit v = true → M.side g v (!o) = true
 forbidsLeft : ∀ v,c.negA.testBit v = true → M.side g v o = false
 forbidsRight : ∀ v,c.negB.testBit v = true → M.side g v (!o) = false
def Bare (c : Cut) : Prop := c.pinA = 0 ∧ c.pinB = 0
def Feasible {cap : List Nat} (M : Model cap) (board : List Cut) : Prop :=
 ∀ c ∈ board,Bare c ∧ ∃ code : Nat × Bool,Paints M c code.1 code.2
theorem noDouble {cap : List Nat} (M : Model cap)
  {g v : Nat} {o : Bool} (a : M.side g v o = true)
  (b : M.side g v (!o) = true) : False := by
 cases o
 ·exact Bool.false_ne_true ((M.opposite g v a).symm.trans b)
 ·exact Bool.false_ne_true ((M.opposite g v b).symm.trans a)
theorem paintedFlip {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
  {c : Cut} (h : Paints M c g o) : Paints M (flip c) g (!o) := by
 refine ⟨h.right,?_,h.forbidsRight,?_⟩
 ·simpa [flip] using h.left
 ·simpa [flip] using h.forbidsLeft
theorem paintedAlign {cap : List Nat} {M : Model cap} {g v : Nat} {o : Bool}
  {c : Cut} (h : Paints M c g o) (touch : touches v c = true) :
  ∃ color : Bool,Paints M (aligned v c) g color ∧ M.side g v color = true := by
 rw [touches,Nat.testBit_or,Bool.or_eq_true] at touch
 by_cases yes : c.posA.testBit v = true
 ·exact ⟨o,by simpa [aligned,yes] using h,h.left _ yes⟩
 ·have other := touch.resolve_left yes
  exact ⟨!o,by simpa [aligned,yes] using paintedFlip h,h.right _ other⟩
theorem bareAlign {c : Cut} (base : Bare c) (v : Nat) : Bare (aligned v c) := by
 rcases base with ⟨a,b⟩
 by_cases has : c.posA.testBit v = true <;> simp [aligned,has,Bare,flip,a,b]
theorem noOverlap {p q : Nat}
  (separate : ∀ v,p.testBit v = true → q.testBit v = true → False) :
  p &&& q = 0 := by
 apply Nat.eq_of_testBit_eq
 intro v
 simp only [Nat.testBit_and,Nat.zero_testBit]
 cases hp : p.testBit v <;> cases hq : q.testBit v <;> first
 | rfl
 | exact False.elim (separate v hp hq)
theorem paintedMerge {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
  {a b : Cut} (ha : Paints M a g o) (hb : Paints M b g o)
  (pa : Bare a) (pb : Bare b) : ∃ r,merge a b = some r ∧ Bare r ∧ Paints M r g o := by
 let r : Cut := ⟨a.posA ||| b.posA,a.posB ||| b.posB,a.negA ||| b.negA,
  a.negB ||| b.negB,a.pinA ||| b.pinA,a.pinB ||| b.pinB⟩
 have all : Paints M r g o := by
  constructor
  ·intro v h
   simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
   exact h.elim (ha.left v) (hb.left v)
  ·intro v h
   simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
   exact h.elim (ha.right v) (hb.right v)
  ·intro v h
   simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
   exact h.elim (ha.forbidsLeft v) (hb.forbidsLeft v)
  ·intro v h
   simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
   exact h.elim (ha.forbidsRight v) (hb.forbidsRight v)
 have cross : r.posA &&& r.posB = 0 := noOverlap
  (fun v x y => noDouble M (all.left v x) (all.right v y))
 have absentA : r.posA &&& r.negA = 0 := noOverlap
  (fun v x y => Bool.false_ne_true ((all.forbidsLeft v y).symm.trans (all.left v x)))
 have absentB : r.posB &&& r.negB = 0 := noOverlap
  (fun v x y => Bool.false_ne_true ((all.forbidsRight v y).symm.trans (all.right v x)))
 refine ⟨r,?_,?_,all⟩
 ·change
   (if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
    (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
   then none else some r) = some r
  simp [cross,absentA,absentB,pa.1,pa.2]
 ·simp [r,Bare,pa.1,pa.2,pb.1,pb.2]
theorem insert_mem {x a : Cut} {board : List Cut}
  (h : x ∈ insert a board) : x = a ∨ x ∈ board := by
 induction board with
 | nil => simpa [insert] using h
 | cons y ys ih =>
  unfold insert at h
  split at h
  ·exact List.mem_cons.mp h
  ·rcases List.mem_cons.mp h with same | later
   ·exact Or.inr (same ▸ List.mem_cons_self)
   ·rcases ih later with head | rest
    ·exact Or.inl head
    ·exact Or.inr (List.mem_cons_of_mem _ rest)
theorem feasible_canonical {cap : List Nat} {M : Model cap} {board : List Cut}
  (h : Feasible M board) : Feasible M (canonical board) := by
 induction board with
 | nil => intro x hx; cases hx
 | cons a list ih =>
  have tail : Feasible M list := fun c hc => h c (List.mem_cons_of_mem _ hc)
  intro c hc
  change c ∈ insert (if noLater a (flip a) then a else flip a) (canonical list) at hc
  rcases insert_mem hc with new | old
  ·obtain ⟨pins,s,actual⟩ := h a List.mem_cons_self
   rw [new]
   by_cases earlier : noLater a (flip a) = true
   ·simpa [earlier] using h a List.mem_cons_self
   ·simp only [earlier,ite_false]
    exact ⟨⟨pins.2,pins.1⟩,⟨s.1,!s.2⟩,paintedFlip actual⟩
  ·exact ih tail c old
theorem collision {α β : Type} [DecidableEq β] (f : α → β) (l : List α)
  (duplicated : ¬(l.map f).Nodup) :
  ∃ pre mid post a b,l = pre ++ a :: (mid ++ b :: post) ∧ f a = f b := by
 induction l with
 | nil => exact False.elim (duplicated List.nodup_nil)
 | cons a old ih =>
  by_cases ha : f a ∈ old.map f
  ·obtain ⟨b,inB,eq⟩ := List.mem_map.mp ha
   obtain ⟨mid,post,form⟩ := List.append_of_mem inB
   exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
  ·have rest : ¬List.Nodup (old.map f) := by
    intro yes
    exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
   obtain ⟨pre,mid,post,b,c,form,eq⟩ := ih rest
   exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩
theorem stepCovers {cap : List Nat} (M : Model cap) {board : List Cut} {v : Nat}
  (possible : Feasible M board) (over : 0 < excessAt cap board v) :
  ∃ child ∈ next v board,Feasible M child := by
 classical
 let used := board.filter (touches v)
 let code (c : Cut) : Nat × Bool :=
  if h : c ∈ board then Classical.choose (possible c h).2 else (0,false)
 have paint (c : Cut) (hc : c ∈ board) : Paints M c (code c).1 (code c).2 := by
  have chosen := Classical.choose_spec (possible c hc).2
  simpa [code,hc] using chosen
 have isOn (c : Cut) (hc : c ∈ used) : ∃ o,M.side (code c).1 v o = true := by
  have test := List.mem_filter.mp hc
  obtain ⟨color,_,positive⟩ := paintedAlign (paint c test.1) test.2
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
 obtain ⟨oa,pa,ta⟩ := paintedAlign (paint a aTest.1) aTest.2
 obtain ⟨ob,pb,tb⟩ := paintedAlign (paint b bTest.1) bTest.2
 rw [← same] at pb tb
 have color : oa = ob := by
  cases oa <;> cases ob
  ·rfl
  ·exact False.elim (noDouble M (o := false) ta tb)
  ·exact False.elim (noDouble M (o := true) ta tb)
  ·rfl
 rw [← color] at pb
 obtain ⟨out,existsMerge,outZero,outPainted⟩ := paintedMerge pa pb
  (bareAlign (possible a aTest.1).1 v) (bareAlign (possible b bTest.1).1 v)
 let other := board.filter (fun c => !touches v c)
 let tail := pre ++ mid ++ post
 refine ⟨out :: (tail ++ other),?_,?_⟩
 ·apply List.mem_filterMap.mpr
  refine ⟨(a,b,tail),?_,?_⟩
  ·change (a,b,tail) ∈ selectPairs used
   rw [shape]
   exact selectPairs_complete pre mid post a b
  ·change ((merge (aligned v a) (aligned v b)).map (fun c => c :: (tail ++ other))) =
    some (out :: (tail ++ other))
   rw [existsMerge]
   rfl
 ·intro c hc
  rcases List.mem_cons.mp hc with rfl | rest
  ·exact ⟨outZero,⟨(code a).1,oa⟩,outPainted⟩
  ·apply possible
   rcases List.mem_append.mp rest with before | elsewhere
   ·have enters : c ∈ used := by
     change c ∈ (pre ++ mid) ++ post at before
     rw [shape]
     rcases List.mem_append.mp before with earlier | later
     ·rcases List.mem_append.mp earlier with first | middle
      ·exact List.mem_append_left _ first
      ·exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ middle))
     ·exact List.mem_append_right _ (List.mem_cons_of_mem _
       (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
    exact (List.mem_filter.mp enters).1
   ·exact (List.mem_filter.mp elsewhere).1
theorem model_excluded {cap : List Nat} {fuel : Nat} {board : List Cut} {recipe : List Nat}
  (checked : check cap fuel board recipe = some []) (M : Model cap) : ¬Feasible M board := by
 apply check_sound (P := Feasible M) ?_ checked
 intro board v possible over
 obtain ⟨child,listed,good⟩ := stepCovers M possible over
 exact ⟨child,listed,feasible_canonical good⟩
end Group4.CutCheck
namespace Group4.CutCheck
open Finset
open Group4.Finite
open Group4.Fanout
open OrderedCircuit
def rootMask (n : Nat) (p : Nat → Bool) : Nat :=
 maskOf ((List.range n).filter p)
theorem rootMask_bit {n v : Nat} {p : Nat → Bool} :
  (rootMask n p).testBit v = true ↔ v < n ∧ p v = true := by
 simp [rootMask,maskOf_bit]
def rootEdge (graph : Graph) (a b : Nat) : Bool :=
 (neighborhoods graph a).testBit b
def branchPair (graph : Graph) (u : Nat) (a b : Nat) : Bool :=
 decide (a < b) && (!u.testBit a && (!u.testBit b && rootEdge graph a b))
def pairCut (a b : Nat) : Cut := ⟨1 <<< a,1 <<< b,0,0,0,0⟩
def knownZero (zeros : Graph) (a b : Nat) : Bool :=
 (a == b) || rootEdge zeros a b
def pinBlocked (n : Nat) (graph zeros : Graph) (u a b : Nat) : Bool :=
 (u.testBit b && decide (b ≠ a)) ||
  (List.range n).any (fun z => rootEdge graph a z && knownZero zeros b z)
def pinCut (n : Nat) (graph zeros : Graph) (u a : Nat) : Cut :=
 ⟨1 <<< a,rootMask n (rootEdge graph a),rootMask n (pinBlocked n graph zeros u a),0,0,0⟩
def rootCuts (n : Nat) (graph zeros : Graph) (u : Nat) : List Cut :=
 ((List.range n).flatMap fun a =>
  (List.range n).filterMap fun b =>
   if branchPair graph u a b then some (pairCut a b) else none) ++
  ((List.range n).filterMap fun a =>
   if u.testBit a then some (pinCut n graph zeros u a) else none)
theorem rootCuts_cases {n u : Nat} {graph zeros : Graph} {c : Cut}
  (member : c ∈ rootCuts n graph zeros u) :
  (∃ a b : Fin n,branchPair graph u a.val b.val = true ∧ c = pairCut a.val b.val) ∨
   (∃ a : Fin n,u.testBit a.val = true ∧ c = pinCut n graph zeros u a.val) := by
 rcases List.mem_append.mp member with edge | pin
 ·obtain ⟨a,ha,hit⟩ := List.mem_flatMap.mp edge
  obtain ⟨b,hb,found⟩ := List.mem_filterMap.mp hit
  have aLt : a < n := List.mem_range.mp ha
  have bLt : b < n := List.mem_range.mp hb
  by_cases h : branchPair graph u a b = true
  ·exact Or.inl ⟨⟨a,aLt⟩,⟨b,bLt⟩,h,by simpa [h,eq_comm] using found⟩
  ·simp [h] at found
 ·obtain ⟨a,ha,found⟩ := List.mem_filterMap.mp pin
  have aLt : a < n := List.mem_range.mp ha
  by_cases h : u.testBit a = true
  ·exact Or.inr ⟨⟨a,aLt⟩,h,by simpa [h,eq_comm] using found⟩
  ·simp [h] at found
def rootBranchCount (n u : Nat) : Nat :=
 (List.range n).countP (fun w => !u.testBit w)
def rootEligible (n : Nat) (graph zeros : Graph) (u v w : Nat) : Bool :=
 !u.testBit w && (List.range n).all (fun z => !rootEdge graph w z || !knownZero zeros v z)
def rootCap (n maxExcess : Nat) (graph zeros : Graph) (u v : Nat) : Nat :=
 if u.testBit v then 1 else
  1 + (maxExcess - rootBranchCount n u) + (List.range n).countP (rootEligible n graph zeros u v)
def rootCaps (n maxExcess : Nat) (graph zeros : Graph) (u : Nat) : List Nat :=
 (List.range n).map (rootCap n maxExcess graph zeros u)
theorem rootCaps_get {n v : Nat} (maxExcess : Nat) (graph zeros : Graph) (u : Nat) (h : v < n) :
  (rootCaps n maxExcess graph zeros u).getD v 0 = rootCap n maxExcess graph zeros u v := by
 rw [List.getD_eq_getElem _ _ (by simpa [rootCaps] using h)]
 simp [rootCaps]
theorem count_range_mask (n : Nat) (p : Nat → Bool) :
  (List.range n).countP p = ((univ : Finset (Fin n)).filter (fun v => p v.val = true)).card := by
 let marks := (List.range n).filter p
 let indices := (univ : Finset (Fin n)).filter (fun v => p v.val = true)
 have eq : marks.toFinset = indices.image Fin.val := by
  ext j
  rw [List.mem_toFinset,mem_image]
  constructor
  ·intro h
   obtain ⟨h1,h2⟩ : j < n ∧ p j = true := by simpa [marks] using h
   exact ⟨⟨j,h1⟩,by simp [indices,h2],rfl⟩
  ·rintro ⟨j,h,rfl⟩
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
noncomputable def wireColor (D : OrderedCircuit N) (g p : Fin N) : Bool := by
 classical
 exact decide (∃ a ∈ D.parents g,a < p)
theorem wireColor_other {g p q : Fin N} (hp : p ∈ D.parents g)
  (hq : q ∈ D.parents g) (ne : p ≠ q) : wireColor D g q = !wireColor D g p := by
 classical
 unfold wireColor
 rw [parent_pair_of_card hp hq ne]
 by_cases less : p < q
 ·have notLess : ¬ q < p := not_lt_of_ge (le_of_lt less)
  simp [less,notLess]
 ·have reverse : q < p := lt_of_le_of_ne (le_of_not_gt less) ne.symm
  simp [less,reverse]
noncomputable def actualSide (rep : Fin n → Fin N) (g v : Nat) (b : Bool) : Bool := by
 classical
 exact if hg : g < N then
  if hv : v < n then
   decide (∃ p,S.OnSide ⟨g,hg⟩ (rep ⟨v,hv⟩) p ∧ wireColor D ⟨g,hg⟩ p = b)
  else false
 else false
theorem actualSide_iff (rep : Fin n → Fin N) (g : Fin N) (v : Fin n) (b : Bool) :
  actualSide S rep g.val v.val b = true ↔
   ∃ p,S.OnSide g (rep v) p ∧ wireColor D g p = b := by
 simp [actualSide,g.isLt,v.isLt]
theorem actualSide_bounds (rep : Fin n → Fin N) {g v : Nat} {b : Bool}
  (h : actualSide S rep g v b = true) : g < N ∧ v < n := by
 by_cases gOk : g < N
 ·by_cases vOk : v < n
  ·exact ⟨gOk,vOk⟩
  ·simp [actualSide,gOk,vOk] at h
 ·simp [actualSide,gOk] at h
theorem actualSide_opposite (rep : Fin n → Fin N) (g v : Nat)
  (h : actualSide S rep g v false = true) : actualSide S rep g v true = false := by
 obtain ⟨gOk,vOk⟩ := actualSide_bounds S rep h
 let g' : Fin N := ⟨g,gOk⟩
 let v' : Fin n := ⟨v,vOk⟩
 obtain ⟨a,sideA,colorA⟩ := (actualSide_iff S rep g' v' false).mp h
 apply Bool.eq_false_iff.mpr
 intro both
 obtain ⟨b,sideB,colorB⟩ := (actualSide_iff S rep g' v' true).mp both
 have e := S.side_unique sideA sideB
 rw [← e,colorA] at colorB
 contradiction
theorem unbranch_onSide_gate {v ex g p : Fin N} (vi : v ∈ D.input)
  (exit : D.AndExit v ex) (on : S.OnSide g v p) : g = ex := by
 have path := (D.unbranch_singleton vi exit p).mp on.2.2.1
 rcases D.end_or_follow (D.end_spec v) p path with last | ⟨next,hnext⟩
 ·rw [last] at on
  exact D.unique_user exit.1 on.2.1
 ·have eq := D.unique_user hnext.1 on.2.1
  have op := on.1
  rw [eq,hnext.2] at op
  contradiction
theorem root_capacity (rep : Fin n → Fin N) (input : ∀ v,rep v ∈ D.input)
  (separate : Function.Injective (fun v => D.endWire (rep v)))
  (neighbors : ∀ a : Fin n,∃ b : Fin n,S.Adj (rep a) (rep b))
  (graph zeros : Graph) (u maxExcess : Nat)
  (edgeSpec : ∀ a b : Fin n,rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
  (noEdge : ∀ a b : Fin n,rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
  (unbranchSpec : ∀ a : Fin n,u.testBit a.val = true ↔ ¬ S.Branch (rep a))
  (excessBound : S.excess ≤ maxExcess) (v : Fin n) (gates : Finset (Fin N))
  (counted : ∀ g ∈ gates,∃ p,S.OnSide g (rep v) p) :
  gates.card ≤ (rootCaps n maxExcess graph zeros u).getD v.val 0 := by
 classical
 rw [rootCaps_get _ _ _ _ v.isLt]
 by_cases noFork : u.testBit v.val = true
 ·obtain ⟨w,adj⟩ := neighbors v
  obtain ⟨ex,hex⟩ := S.find_and_exit (input v) ((unbranchSpec v).mp noFork) (input w) adj
  have sub : gates ⊆ {ex} := by
   intro g hg
   obtain ⟨p,hp⟩ := counted g hg
   exact Finset.mem_singleton.mpr (unbranch_onSide_gate S (input v) hex hp)
  have count := card_le_card sub
  simpa [rootCap,noFork] using count
 ·let forked := (univ : Finset (Fin n)).filter (fun w => !u.testBit w.val = true)
  let terminal (w : Fin n) := D.endWire (rep w)
  let branch := forked.image terminal
  have cardBranch : branch.card = rootBranchCount n u := by
   rw [card_image_of_injective forked separate]
   exact (count_range_mask n (fun w => !u.testBit w)).symm
  have each : ∀ w ∈ branch,2 ≤ D.outdeg w := by
   intro w hw
   obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
   have off : !u.testBit j.val = true := (mem_filter.mp hj).2
   have warm : S.Branch (rep j) := by
    by_contra no
    rw [(unbranchSpec j).mpr no] at off
    contradiction
   exact warm
  let sources := (univ : Finset (Fin n)).filter (fun w => rootEligible n graph zeros u v.val w.val = true)
  have inclusion : S.active (rep v) ∩ branch ⊆ sources.image terminal := by
   intro w hw
   obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_inter.mp hw).2
   have sig := S.active_eq.mp (mem_inter.mp hw).1
   have dominates (z : Fin n) (edge : rootEdge graph j.val z.val = true) :
     (!knownZero zeros v.val z.val) = true := by
    cases off : knownZero zeros v.val z.val
    ·rfl
    exfalso
    have on := S.support_dominates (input j) sig (rep z) (edgeSpec j z edge)
    rcases Bool.or_eq_true_iff.mp off with same | known
    ·have eq : v = z := Fin.ext (beq_iff_eq.mp same)
     exact S.not_loop (input z) (eq ▸ on)
    ·exact noEdge v z known on
   exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by
    unfold rootEligible
    rw [Bool.and_eq_true]
    refine ⟨(mem_filter.mp hj).2,List.all_eq_true.mpr ?_⟩
    intro z hz
    let z' : Fin n := ⟨z,List.mem_range.mp hz⟩
    by_cases alt : rootEdge graph j.val z = true
    ·exact Bool.or_eq_true_iff.mpr (Or.inr (dominates z' alt))
    ·simp [Bool.eq_false_iff.mpr alt]⟩,rfl⟩
  have sigCount : (S.active (rep v) ∩ branch).card ≤ (List.range n).countP (rootEligible n graph zeros u v.val) := by
   exact (card_le_card inclusion).trans ((card_image_le).trans
    ((count_range_mask n (rootEligible n graph zeros u v.val)).symm.le))
  have spend := S.cut_budget (input v) branch each gates counted
  have extra : S.excess - branch.card ≤ maxExcess - rootBranchCount n u := by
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
theorem actualSide_capacity (rep : Fin n → Fin N) (cap : List Nat)
  (bound : ∀ v : Fin n,∀ gates : Finset (Fin N),
   (∀ g ∈ gates,∃ p,S.OnSide g (rep v) p) → gates.card ≤ cap.getD v.val 0)
  (v : Nat) (gates : List Nat) (unique : gates.Nodup)
  (hit : ∀ g ∈ gates,∃ b,actualSide S rep g v b = true) :
  gates.length ≤ cap.getD v 0 := by
 classical
 by_cases vOk : v < n
 ·let j : Fin n := ⟨v,vOk⟩
  have bounded (g : Nat) (hg : g ∈ gates) : g < N := by
   obtain ⟨b,hb⟩ := hit g hg
   exact (actualSide_bounds S rep hb).1
  let actual := (univ : Finset (Fin N)).filter fun g => g.val ∈ gates
  have mapEq : actual.image Fin.val = gates.toFinset := by
   ext k
   rw [mem_image,List.mem_toFinset]
   constructor
   ·rintro ⟨g,hg,rfl⟩
    exact (mem_filter.mp hg).2
   ·intro hk
    let g : Fin N := ⟨k,bounded k hk⟩
    exact ⟨g,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
  have count : actual.card = gates.length := by
   rw [← List.toFinset_card_of_nodup unique,← mapEq,
    card_image_of_injective actual Fin.val_injective]
  have used := bound j actual (by
   intro g hg
   obtain ⟨b,ok⟩ := hit g.val (mem_filter.mp hg).2
   obtain ⟨p,on,_⟩ := (actualSide_iff S rep g j b).mp ok
   exact ⟨p,on⟩)
  simpa [count,j] using used
 ·cases gates with
  | nil => exact Nat.zero_le _
  | cons g gates =>
   obtain ⟨b,ok⟩ := hit g List.mem_cons_self
   exact (vOk (actualSide_bounds S rep ok).2).elim
noncomputable def numberedRootModel (rep : Fin n → Fin N) (input : ∀ v,rep v ∈ D.input)
  (separate : Function.Injective (fun v => D.endWire (rep v)))
  (neighbors : ∀ a : Fin n,∃ b : Fin n,S.Adj (rep a) (rep b))
  (graph zeros : Graph) (u maxExcess : Nat)
  (edgeSpec : ∀ a b : Fin n,rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
  (noEdge : ∀ a b : Fin n,rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
  (unbranchSpec : ∀ a : Fin n,u.testBit a.val = true ↔ ¬ S.Branch (rep a))
  (excessBound : S.excess ≤ maxExcess) : Model (rootCaps n maxExcess graph zeros u) where
 side := actualSide S rep
 opposite := actualSide_opposite S rep
 capacity := actualSide_capacity S rep _
  (root_capacity S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec excessBound)
theorem oneBit_hit {a v : Nat} (h : (1 <<< a).testBit v = true) : v = a := by
 rw [one_shift_test] at h
 exact of_decide_eq_true h
theorem rootCuts_feasible (rep : Fin n → Fin N) (input : ∀ v,rep v ∈ D.input)
  (separate : Function.Injective (fun v => D.endWire (rep v)))
  (neighbors : ∀ a : Fin n,∃ b : Fin n,S.Adj (rep a) (rep b))
  (graph zeros : Graph) (u maxExcess : Nat)
  (edgeSpec : ∀ a b : Fin n,rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
  (noEdge : ∀ a b : Fin n,rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
  (unbranchSpec : ∀ a : Fin n,u.testBit a.val = true ↔ ¬ S.Branch (rep a))
  (excessBound : S.excess ≤ maxExcess) :
  Feasible (numberedRootModel S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec
   excessBound) (rootCuts n graph zeros u) := by
 intro cut member
 rcases rootCuts_cases member with ⟨a,b,yes,rfl⟩ | ⟨a,unbranched,rfl⟩
 ·have on : rootEdge graph a.val b.val = true := by
   simp only [branchPair,Bool.and_eq_true] at yes
   exact yes.2.2.2
  obtain ⟨g,x,y,ne,hx,hy⟩ := S.pair_crosses (input a) (input b) (edgeSpec a b on)
  refine ⟨⟨rfl,rfl⟩,⟨g.val,wireColor D g x⟩,⟨?_,?_,?_,?_⟩⟩
  ·intro v vbit
   have same : v = a.val := oneBit_hit vbit
   subst v
   exact (actualSide_iff S rep g a _).mpr ⟨x,hx,rfl⟩
  ·intro v vbit
   have same : v = b.val := oneBit_hit vbit
   subst v
   exact (actualSide_iff S rep g b _).mpr ⟨y,hy,wireColor_other hx.2.1 hy.2.1 ne⟩
  ·intro v absent
   simp [pairCut] at absent
  ·intro v absent
   simp [pairCut] at absent
 ·obtain ⟨w,adj⟩ := neighbors a
  obtain ⟨g,exit⟩ := S.find_and_exit (input a) ((unbranchSpec a).mp unbranched) (input w) adj
  let endParent := D.endWire (rep a)
  have own : S.OnSide g (rep a) endParent := S.pin_occupies_side (input a) exit
  refine ⟨⟨rfl,rfl⟩,⟨g.val,wireColor D g endParent⟩,⟨?_,?_,?_,?_⟩⟩
  ·intro v vbit
   have same : v = a.val := oneBit_hit vbit
   subst v
   exact (actualSide_iff S rep g a _).mpr ⟨endParent,own,rfl⟩
  ·intro v vbit
   obtain ⟨vlt,neighbor⟩ := rootMask_bit.mp vbit
   let b : Fin n := ⟨v,vlt⟩
   obtain ⟨p,other,on⟩ := S.pin_neighbors_cross (input a) (input b)
    (edgeSpec a b neighbor) exit
   exact (actualSide_iff S rep g b _).mpr ⟨p,on,wireColor_other own.2.1 on.2.1 other.symm⟩
  ·intro v vbit
   obtain ⟨vlt,forbidden⟩ := rootMask_bit.mp vbit
   let b : Fin n := ⟨v,vlt⟩
   apply Bool.eq_false_iff.mpr
   intro pos
   obtain ⟨p,active,color⟩ := (actualSide_iff S rep g b (wireColor D g endParent)).mp pos
   have equality : p = endParent := by
    by_contra nonsame
    have reverse : endParent ≠ p := fun same => nonsame same.symm
    have oth := wireColor_other own.2.1 active.2.1 reverse
    have impossible : wireColor D g endParent = !wireColor D g endParent :=
     color.symm.trans oth
    cases eval : wireColor D g endParent <;> simp [eval] at impossible
   have onEnd : S.OnSide g (rep b) (D.endWire (rep a)) := by
    rw [equality] at active
    exact active
   unfold pinBlocked at forbidden
   rw [Bool.or_eq_true] at forbidden
   rcases forbidden with alt | alt
   ·rw [Bool.and_eq_true] at alt
    have noBranch : u.testBit b.val = true := alt.1
    have neVal : b.val ≠ a.val := of_decide_eq_true alt.2
    obtain ⟨w',adj'⟩ := neighbors b
    obtain ⟨gb,exitb⟩ := S.find_and_exit (input b) ((unbranchSpec b).mp noBranch) (input w') adj'
    have path := (D.unbranch_singleton (input b) exitb (D.endWire (rep a))).mp onEnd.2.2.1
    have ends := D.paths_join_at_end (D.end_spec (rep a)).1 path
    exact neVal (congrArg Fin.val (separate ends).symm)
   ·obtain ⟨w,wmem,collision⟩ := List.any_eq_true.mp alt
    let c : Fin n := ⟨w,List.mem_range.mp wmem⟩
    rw [Bool.and_eq_true] at collision
    obtain ⟨aEdge,bAbsent⟩ := collision
    have reached := S.pin_own_side_dominates (input a) onEnd (rep c) (edgeSpec a c aEdge)
    rcases Bool.or_eq_true_iff.mp bAbsent with same | known
    ·have eq : b = c := Fin.ext (beq_iff_eq.mp same)
     exact S.not_loop (input c) (eq ▸ reached)
    ·exact noEdge b c known reached
  ·intro v vbit
   simp [pinCut] at vbit
end Actual
end Group4.CutCheck
namespace Group4.Fanout.OrderedCircuit.Sparse
open Finset
open scoped BigOperators
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
def activeExcess (x : Fin N) : Nat :=
 ∑ w ∈ S.active x,(D.outdeg w - 1)
def TightBoundary (x : Fin N) : Prop :=
 (leaving D.parents (S.active x)).card = 1 + S.activeExcess x
theorem edge_count (A : Finset (Fin N)) (used : ∀ w ∈ A,1 ≤ D.outdeg w) :
  (∑ g : Fin N,(D.parents g ∩ A).card) =
   (∑ w ∈ A,(D.outdeg w - 1)) + A.card := by
 rw [← sum_uses D.parents A]
 change (∑ w ∈ A,D.outdeg w) = _
 rw [card_eq_sum_ones A,← sum_add_distrib]
 exact sum_congr rfl fun w hw => (Nat.sub_add_cancel (used w hw)).symm
def LiveInput (_shape : D.Sparse) (x : Fin N) : Prop :=
 x ∈ D.input
theorem live_is_input {x : Fin N} (hx : S.LiveInput x) : x ∈ D.input :=
 hx
theorem active_used {x : Fin N} (hx : S.LiveInput x) {w : Fin N}
  (hw : w ∈ S.active x) : 1 ≤ D.outdeg w := by
 have hn : w ≠ S.output := by
  intro eq
  have on := S.active_eq.mp hw
  rw [eq,S.singletonFalse x (S.live_is_input hx)] at on
  contradiction
 exact S.everyWireUsed w hn
theorem leaving_parent {A : Finset (Fin N)} {g : Fin N}
  (h : g ∈ leaving D.parents A) : g ∉ A ∧ ∃ p ∈ A,p ∈ D.parents g := by
 simpa only [leaving,mem_filter,mem_univ,true_and] using h
theorem tight_parent_count {x g : Fin N} (hx : S.LiveInput x)
  (t : S.TightBoundary x) (hg : g ∈ S.active x) :
  (D.parents g ∩ S.active x).card ≤ 1 := by
 classical
 by_cases eq : g = x
 ·subst g
  simp [D.inputParents _ (S.live_is_input hx)]
 let A := S.active x
 let B := leaving D.parents A
 let f (w : Fin N) := (D.parents w ∩ A).card
 have xIn : x ∈ A := S.active_eq.mpr (by simp [D.inputValue _ _ (S.live_is_input hx)])
 have takeA (w : Fin N) (hw : w ∈ A.erase x) : 1 ≤ f w :=
  card_pos.mpr (S.active_parent (S.live_is_input hx) w (mem_of_mem_erase hw) (ne_of_mem_erase hw))
 have takeB (w : Fin N) (hw : w ∈ B) : 1 ≤ f w := by
  obtain ⟨_,p,hp,hread⟩ := leaving_parent (D := D) hw
  exact card_pos.mpr ⟨p,mem_inter.mpr ⟨hread,hp⟩⟩
 have dis : Disjoint (A.erase x) B := by
  rw [Finset.disjoint_left]
  intro w ha hb
  exact (leaving_parent (D := D) hb).1 (mem_of_mem_erase ha)
 by_contra! failure
 have strict : A.card - 1 < ∑ w ∈ A.erase x,f w := by
  have grow := Finset.sum_lt_sum (s := A.erase x) (f := fun _ => 1) (g := f)
   takeA ⟨g,mem_erase.mpr ⟨eq,hg⟩,failure⟩
  simpa [card_erase_of_mem xIn] using grow
 have bCount : B.card ≤ ∑ w ∈ B,f w := by
  simpa using Finset.sum_le_sum (s := B) (f := fun _ => 1) (g := f) takeB
 have fit := Finset.sum_le_sum_of_subset (f := f) (subset_univ (A.erase x ∪ B))
 rw [sum_union dis] at fit
 have total : ∑ w : Fin N,f w = S.activeExcess x + A.card :=
  edge_count A (fun w hw => S.active_used hx hw)
 have budget : B.card = 1 + S.activeExcess x := t
 have Apos : 0 < A.card := card_pos.mpr ⟨x,xIn⟩
 omega
theorem gate_not_input {g p : Fin N} (read : p ∈ D.parents g) : g ∉ D.input := by
 intro h
 simpa [D.inputParents _ h] using read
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
 have inputs := parent_pair_of_card read hq diff.symm
 have gInput := gate_not_input read
 have on : D.value {x} g = true := D.gate_true gInput ⟨p,read,S.active_eq.mp active⟩ (by
  intro _
  rw [inputs]
  intro w hw
  rcases mem_insert.mp hw with rfl | hw
  ·exact S.active_eq.mp active
  ·have eq : w = q := mem_singleton.mp hw
   subst w
   exact qon)
 exact Bool.false_ne_true (op.symm.trans (S.active_or_of_tight hx t gInput (S.active_eq.mpr on)))
theorem onSide_transfer {v w g p : Fin N} (live : S.LiveInput v)
  (tight : S.TightBoundary v) (support : D.value {v} (D.endWire w) = true)
  (side : S.OnSide g w p) : S.OnSide g v p := by
 apply S.tight_onSide live tight side.1 side.2.1
 apply S.active_eq.mpr
 by_cases path : D.orPath w p
 ·rcases D.end_or_follow (D.end_spec w) p path with rfl | ⟨next,step⟩
  ·exact support
  ·have same := D.unique_user step.1 side.2.1
   exact False.elim (Bool.false_ne_true (side.1.symm.trans (same ▸ step.2)))
 ·have on := D.value_mono (P := {w}) (Q := {v,w}) (by simp) p side.2.2.1
  have endOn := D.value_mono (P := {v}) (Q := {v,w}) (by simp) (D.endWire w) support
  have stable := D.stable_off_end (D.end_spec w) (P := {v}) (Q := {v,w})
   (fun x _ ne => by simp [ne]) (support.trans endOn.symm) path
  exact stable.trans on
end Group4.Fanout.OrderedCircuit.Sparse
namespace Group4.Fanout.OrderedCircuit.Sparse
open Finset
open scoped BigOperators
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
def otherExcess (D : OrderedCircuit N) (T : Finset (Fin N)) (w : Fin N) : Nat :=
 D.outdeg w - 1 - (if w ∈ T then 1 else 0)
theorem split_excess (A T : Finset (Fin N)) (hT : ∀ w ∈ T,2 ≤ D.outdeg w) :
  (∑ w ∈ A,(D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A,otherExcess D T w := by
 have split (w : Fin N) : (D.outdeg w - 1) =
   (if w ∈ T then 1 else 0) + otherExcess D T w := by
  by_cases hit : w ∈ T
  ·have pos := hT w hit
   simp only [otherExcess,hit,ite_true]
   omega
  ·simp [otherExcess,hit]
 simp_rw [split]
 rw [sum_add_distrib]
 simp
theorem boundary_le_active_excess {x : Fin N} (hx : x ∈ D.input) :
  (leaving D.parents (S.active x)).card ≤ 1 + S.activeExcess x := by
 have xIn : x ∈ S.active x := S.active_eq.mpr (by simp [D.inputValue _ _ hx])
 exact leaving_le D.parents (S.active x) xIn (S.active_parent hx)
set_option maxHeartbeats 1500000 in
theorem saturated_boundary (T allowed : Finset (Fin N)) {cap : Nat}
  (within : S.excess ≤ cap) (hT : ∀ w ∈ T,2 ≤ D.outdeg w)
  {v : Fin N} (input : v ∈ D.input)
  (limited : S.active v ∩ T ⊆ allowed)
  (enough : 1 + allowed.card + (cap - T.card) ≤ (leaving D.parents (S.active v)).card) :
  S.TightBoundary v ∧ allowed ⊆ S.active v ∧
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
 refine ⟨by unfold TightBoundary; omega,?_,by omega⟩
 intro w hw
 rw [← equal] at hw
 exact (mem_inter.mp hw).1
theorem common_residual_branch (T X : Finset (Fin N)) {cap : Nat} (count : T.card < cap)
  (within : S.excess ≤ cap) (hT : ∀ w ∈ T,2 ≤ D.outdeg w)
  (nonempty : X.Nonempty)
  (each : ∀ v ∈ X,S.TightBoundary v ∧
   ∑ w ∈ S.active v,otherExcess D T w = cap - T.card) :
  ∃ p,2 ≤ D.outdeg p ∧ ∀ v ∈ X,p ∈ S.active v ∧ S.TightBoundary v := by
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
 refine ⟨p,by unfold otherExcess at positive; omega,?_⟩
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
  (branch : 2 ≤ D.outdeg p)
  (each : ∀ x ∈ X,p ∈ S.active x ∧ S.TightBoundary x) :
  ∃ g h,g ≠ h ∧
   (∃ a,∀ x ∈ X,S.OnSide g x a) ∧
   (∃ a,∀ x ∈ X,S.OnSide h x a) := by
 classical
 obtain ⟨seed,seedIn⟩ := nonempty
 let A : Finset (Fin N) := univ.filter fun w => ∀ x ∈ X,w ∈ S.active x
 let B := leaving D.parents A
 let f (w : Fin N) := (D.parents w ∩ A).card
 have parts {w : Fin N} (hw : w ∈ A) (x : Fin N) (hx : x ∈ X) :
   w ∈ S.active x := (mem_filter.mp hw).2 x hx
 have pIn : p ∈ A := mem_filter.mpr ⟨mem_univ _,fun x hx => (each x hx).1⟩
 have f_le_one (g : Fin N) : f g ≤ 1 := by
  by_contra! big
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < f g by omega)
  have others : 0 < ((D.parents g ∩ A).erase a).card := by
   rw [card_erase_of_mem ha]
   exact Nat.sub_pos_of_lt big
  obtain ⟨b,hb⟩ := card_pos.mp others
  have hA := mem_inter.mp ha
  have hB := mem_inter.mp (mem_of_mem_erase hb)
  have pair := parent_pair_of_card hA.1 hB.1 (ne_of_mem_erase hb).symm
  have gInput := gate_not_input hA.1
  have gOn : g ∈ S.active seed := S.active_eq.mpr (D.gate_true gInput
   ⟨a,hA.1,S.active_eq.mp (parts hA.2 seed seedIn)⟩ (by
    intro _
    rw [pair]
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    ·exact S.active_eq.mp (parts hA.2 seed seedIn)
    ·have eq : w = b := mem_singleton.mp hw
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
  have le : least ≤ w := A.min'_le _ fine.2
  exact (not_lt_of_ge le) (D.earlier fine.1)
 have dis : Disjoint (A.erase least) B := by
  rw [Finset.disjoint_left]
  intro w wa wb
  exact (leaving_parent (D := D) wb).1 (mem_of_mem_erase wa)
 have sub := subset_univ (A.erase least ∪ B)
 have sumSub : (∑ w ∈ A.erase least ∪ B,f w) = ∑ w : Fin N,f w := by
  apply sum_subset sub
  intro w _ hn
  by_cases wIn : w ∈ A
  ·have eq : w = least := by
    by_contra different
    exact hn (mem_union_left _ (mem_erase.mpr ⟨different,wIn⟩))
   simpa [eq] using zero
  ·apply card_eq_zero.mpr
   apply eq_empty_of_forall_notMem
   intro v hv
   have edge := mem_inter.mp hv
   apply hn
   exact mem_union_right _ (by
    simpa only [B,leaving,mem_filter,mem_univ,true_and] using
     (show w ∉ A ∧ ∃ y ∈ A,y ∈ D.parents w from ⟨wIn,v,edge.2,edge.1⟩))
 have upper := Finset.sum_le_sum (s := A.erase least ∪ B) (f := f) (g := fun _ => 1)
  (fun w _ => f_le_one w)
 rw [sumSub,← card_eq_sum_ones,card_union_of_disjoint dis,card_erase_of_mem leastIn] at upper
 have expense : 1 ≤ ∑ w ∈ A,(D.outdeg w - 1) := by
  have paid := single_le_sum (s := A) (f := fun v => D.outdeg v - 1) (fun _ _ => Nat.zero_le _) pIn
  omega
 have total := edge_count A (fun w hw => S.active_used (input seed seedIn) (parts hw seed seedIn))
 change (∑ g : Fin N,f g) = _ at total
 have positive : 0 < A.card := card_pos.mpr ⟨p,pIn⟩
 have many : 2 ≤ B.card := by omega
 obtain ⟨g,hg⟩ := card_pos.mp (show 0 < B.card by omega)
 obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (B.erase g).card by rw [card_erase_of_mem hg]; omega)
 have onSide (v : Fin N) (hv : v ∈ B) :
   ∃ a,∀ x ∈ X,S.OnSide v x a := by
  obtain ⟨out,a,inside,read⟩ := leaving_parent (D := D) hv
  have vInput := gate_not_input read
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
end SparseFoundation
namespace Board124577Screen
open SparseFoundation
namespace Target
open Group4.Fanout
open Group4.Finite (Matching Graph locate arcMasks neighborhoods arcs_testBit
 arc passingFast conflictMasks pays_relax complement)
open Finset
def certificateCap : Nat := 5
def table : Nat := 19101242972
def bitEdge (r c : Nat) : Bool := table.testBit (6*r+c)
def rowRange : List Nat := List.range 6
def colRange : List Nat := List.range 6
def range12 : List Nat := List.range 12
def matchingExtension (m : Matching) (r c : Nat) : Bool :=
 !bitEdge r c && m.all (fun (p,q) => c != q && (bitEdge p c == bitEdge r q))
def matchingsFrom : Nat → Nat → Matching → List Matching
 | 0,_,m => [m]
 | k+1,r,m =>
  matchingsFrom k (r+1) m ++ colRange.flatMap (fun c =>
   if matchingExtension m r c then matchingsFrom k (r+1) (m ++ [(r,c)]) else [])
def matchings : List Matching := matchingsFrom 6 0 []
def classes (m : Matching) : List Nat :=
 let paired := m.map (fun (i,j) => (1 <<< i) ||| (1 <<< (6+j)))
 let used := paired.foldl (· ||| ·) 0
 paired ++ ((range12.filter (fun r => !used.testBit r)).map (fun r => 1 <<< r))
def forcedArcs (m : Matching) (label : Bool) : List (Nat × Nat) :=
 let reps := classes m
 rowRange.flatMap (fun r => colRange.filterMap (fun c =>
  if bitEdge r c == label then some (locate reps r,locate reps (6+c)) else none))
def forcedGraph (m : Matching) (label : Bool) : Graph :=
 arcMasks (classes m).length (forcedArcs m label)
def compatiblePair (left right : Nat × Nat) : Prop :=
 right.2 ≠ left.2 ∧ bitEdge left.1 right.2 = bitEdge right.1 left.2
def ready (lo span : Nat) (past future : Matching) : Prop :=
 (∀ a ∈ future,lo ≤ a.1 ∧ a.1 < lo + span ∧ a.2 < 6 ∧ bitEdge a.1 a.2 = false) ∧
 future.Pairwise (fun a b => a.1 < b.1 ∧ compatiblePair a b) ∧
 ∀ a ∈ past,∀ b ∈ future,compatiblePair a b
theorem matchingsFrom_complete (span lo : Nat) (past future : Matching)
  (valid : ready lo span past future) : past ++ future ∈ matchingsFrom span lo past := by
 induction span generalizing lo past future with
 | zero =>
  cases future with
  | nil => simp [matchingsFrom]
  | cons a tail =>
   have needs := valid.1 a (by simp)
   omega
 | succ span ih =>
  rcases future with _ | ⟨head,tail⟩
  ·rw [matchingsFrom]
   apply List.mem_append_left
   exact ih (lo+1) past [] (by simp [ready])
  ·have headSpec := valid.1 head (by simp)
   have split := List.pairwise_cons.mp valid.2.1
   by_cases atHead : head.1 = lo
   ·rw [matchingsFrom]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨head.2,List.mem_range.mpr headSpec.2.2.1,?_⟩
    have oldCompatible := fun a m => valid.2.2 a m head (by simp)
    have good : matchingExtension past lo head.2 = true := by
     simp only [matchingExtension,Bool.and_eq_true]
     refine ⟨by simpa [← atHead] using headSpec.2.2.2,?_⟩
     apply List.all_eq_true.mpr
     intro a m
     obtain ⟨ne,eq⟩ := oldCompatible a m
     simpa [Bool.and_eq_true,← atHead] using And.intro ne eq
    rw [if_pos good]
    have entry : (lo,head.2) = head := by exact Prod.ext atHead.symm rfl
    rw [entry]
    change (past ++ ([head] ++ tail)) ∈ matchingsFrom span (lo+1) (past ++ [head])
    rw [← List.append_assoc]
    apply ih (lo+1) (past ++ [head]) tail
    refine ⟨?_,split.2,?_⟩
    ·intro b hb
     have h := valid.1 b (List.mem_cons_of_mem _ hb)
     have strict := (split.1 b hb).1
     exact ⟨by omega,by omega,h.2.2⟩
    ·intro a ma b mb
     rcases List.mem_append.mp ma with old | hit
     ·exact valid.2.2 a old b (List.mem_cons_of_mem _ mb)
     ·obtain rfl := List.mem_singleton.mp hit
      exact (split.1 b mb).2
   ·rw [matchingsFrom]
    apply List.mem_append_left
    apply ih (lo+1) past (head :: tail)
    refine ⟨?_,valid.2⟩
    intro b mb
    have h := valid.1 b mb
    have bottom : lo+1 ≤ b.1 := by
     rcases List.mem_cons.mp mb with rfl | ht
     ·omega
     ·have strict := (split.1 b ht).1
      omega
    exact ⟨bottom,by omega,h.2.2⟩
theorem allMatchings {pairs : Matching} (valid : ready 0 6 [] pairs) : pairs ∈ matchings := by
 simpa [matchings] using matchingsFrom_complete 6 0 [] pairs valid
def representativeIndex (m : Matching) (q : Nat) : Nat :=
 (range12.find? (fun x => locate (classes m) x == q)).getD 0
def listedTogether (m : Matching) (v w : Nat) : Bool :=
 v == w || m.any fun p => (v == p.1 && w == 6+p.2) || (w == p.1 && v == 6+p.2)
def classCheck (m : Matching) : Bool :=
 (range12.all fun v => decide (locate (classes m) v < (classes m).length)) &&
 (range12.all fun v => range12.all fun w =>
  (locate (classes m) v == locate (classes m) w) == listedTogether m v w) &&
 ((List.range (classes m).length).all fun q =>
  decide (representativeIndex m q < 12) &&
   (locate (classes m) (representativeIndex m q) == q))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem classes_certified : matchings.all classCheck = true := by
 decide +kernel
theorem checked {m : Matching} (hm : m ∈ matchings) : classCheck m = true :=
 List.all_eq_true.mp classes_certified m hm
theorem class_index_lt {m : Matching} (hm : m ∈ matchings) {v : Nat} (hv : v < 12) :
  locate (classes m) v < (classes m).length := by
 have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).1
 exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_range.mpr hv))
theorem class_index_eq {m : Matching} (hm : m ∈ matchings) {v w : Nat}
  (hv : v < 12) (hw : w < 12) :
  locate (classes m) v = locate (classes m) w ↔
   v = w ∨ ∃ p ∈ m,(v = p.1 ∧ w = 6+p.2) ∨ (w = p.1 ∧ v = 6+p.2) := by
 have h₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).2
 have h₂ := List.all_eq_true.mp (List.all_eq_true.mp h₁ v (List.mem_range.mpr hv)) w
  (List.mem_range.mpr hw)
 have h := beq_iff_eq.mp h₂
 calc
  _ ↔ ((locate (classes m) v == locate (classes m) w) = true) := beq_iff_eq.symm
  _ ↔ _ := by rw [h]; simp [listedTogether,Bool.and_eq_true]
theorem representative_index_spec {m : Matching} (hm : m ∈ matchings) {q : Nat}
  (hq : q < (classes m).length) :
  representativeIndex m q < 12 ∧ locate (classes m) (representativeIndex m q) = q := by
 have h₁ := (Bool.and_eq_true_iff.mp (checked hm)).2
 have h₂ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁ q (List.mem_range.mpr hq))
 exact ⟨of_decide_eq_true h₂.1,beq_iff_eq.mp h₂.2⟩
theorem forcedArcs_mem {m : Matching} {label : Bool} {a b : Nat} :
  (a,b) ∈ forcedArcs m label ↔ ∃ r < 6,∃ c < 6,bitEdge r c = label ∧
   locate (classes m) r = a ∧ locate (classes m) (6+c) = b := by
 unfold forcedArcs
 rw [List.mem_flatMap]
 constructor
 ·rintro ⟨r,hr,hm⟩
  obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hm
  have rr := List.mem_range.mp hr
  have cc := List.mem_range.mp hc
  by_cases h : bitEdge r c = label
  ·have ec : locate (classes m) r = a ∧ locate (classes m) (6+c) = b := by
    simpa [h] using he
   exact ⟨r,rr,c,cc,h,ec.1,ec.2⟩
  ·simp [h] at he
 ·rintro ⟨r,hr,c,hc,h,hea,heb⟩
  refine ⟨r,List.mem_range.mpr hr,?_⟩
  exact List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc,by simp [h,hea,heb]⟩
theorem forcedGraph_length (m : Matching) (label : Bool) :
  (forcedGraph m label).length = (classes m).length := by
 simp [forcedGraph,arcMasks]
theorem forcedGraph_outside {m : Matching} (hm : m ∈ matchings) {label i j}
  (hi : i < (classes m).length) (hj : (classes m).length ≤ j) :
  (neighborhoods (forcedGraph m label) i).testBit j = false := by
 apply Bool.eq_false_iff.mpr
 intro on
 obtain ⟨⟨a,b⟩,he,side⟩ := (arcs_testBit (forcedArcs m label) hi).mp on
 obtain ⟨r,hr,c,hc,_,ea,eb⟩ := forcedArcs_mem.mp he
 rcases side with ⟨_,x⟩ | ⟨_,x⟩
 ·change b = j at x
  have idx : locate (classes m) (6+c) < (classes m).length :=
   class_index_lt hm (by omega)
  rw [eb,x] at idx
  omega
 ·change a = j at x
  have idx : locate (classes m) r < (classes m).length :=
   class_index_lt hm (by omega)
  rw [ea,x] at idx
  omega
theorem forcedGraph_scope {m : Matching} (hm : m ∈ matchings) {label i j}
  (on : (neighborhoods (forcedGraph m label) i).testBit j = true) :
  i < (classes m).length ∧ j < (classes m).length := by
 have hi : i < (classes m).length := by
  by_contra! h
  unfold neighborhoods at on
  have o := List.getD_eq_default (forcedGraph m label) 0 (n := i)
   (by simpa [forcedGraph_length] using h)
  rw [o,Nat.zero_testBit] at on
  contradiction
 refine ⟨hi,?_⟩
 by_contra! hj
 rw [forcedGraph_outside hm hi hj] at on
 contradiction
section EndMatching
variable {α : Type}
noncomputable def mateInEnds (left : Fin 6 → α) (right : Fin 6 → α) (r : Fin 6) : Option (Fin 6) := by
 classical
 exact if h : ∃ c,left r = right c then some (Classical.choose h) else none
noncomputable def entryFromEnds (left : Fin 6 → α) (right : Fin 6 → α) (r : Fin 6) : Option (Nat × Nat) :=
 (mateInEnds left right r).map fun c => (r.val,c.val)
noncomputable def matchingFromEnds (left : Fin 6 → α) (right : Fin 6 → α) : Matching :=
 (List.finRange 6).filterMap (entryFromEnds left right)
theorem mate_sound {left : Fin 6 → α} {right : Fin 6 → α} {r c}
  (h : mateInEnds left right r = some c) : left r = right c := by
 unfold mateInEnds at h
 split_ifs at h with has
 ·have eq := Option.some.inj h
  rw [←eq]
  exact Classical.choose_spec has
theorem mate_complete {left : Fin 6 → α} {right : Fin 6 → α} {r c}
  (inj : Function.Injective right) (eq : left r = right c) :
  mateInEnds left right r = some c := by
 have has : ∃ c',left r = right c' := ⟨c,eq⟩
 unfold mateInEnds
 rw [dif_pos has]
 exact congrArg some (inj ((Classical.choose_spec has).symm.trans eq))
theorem entry_sound {left : Fin 6 → α} {right : Fin 6 → α} {r p}
  (h : entryFromEnds left right r = some p) :
  ∃ c : Fin 6,p = (r.val,c.val) ∧ left r = right c := by
 cases eq : mateInEnds left right r with
 | none => simp [entryFromEnds,eq] at h
 | some c =>
  have pe : (r.val,c.val) = p := by simpa [entryFromEnds,eq] using h
  exact ⟨c,pe.symm,mate_sound eq⟩
theorem matching_mem_iff {left : Fin 6 → α} {right : Fin 6 → α} (inj : Function.Injective right)
  (r : Fin 6) (c : Fin 6) : (r.val,c.val) ∈ matchingFromEnds left right ↔ left r = right c := by
 constructor
 ·intro h
  obtain ⟨r',_,hr⟩ := List.mem_filterMap.mp h
  obtain ⟨c',indices,eq⟩ := entry_sound hr
  have rr : r = r' := Fin.ext (congrArg Prod.fst indices)
  have cc : c = c' := Fin.ext (congrArg Prod.snd indices)
  simpa [rr,cc] using eq
 ·intro h
  apply List.mem_filterMap.mpr
  refine ⟨r,by simp,?_⟩
  simp [entryFromEnds,mate_complete inj h]
theorem matching_ready {left : Fin 6 → α} {right : Fin 6 → α}
  (rowInj : Function.Injective left)
  (zero : ∀ r c,left r = right c → bitEdge r.val c.val = false)
  (cross : ∀ r r' c c',left r = right c → left r' = right c' →
   bitEdge r.val c'.val = bitEdge r'.val c.val) :
  ready 0 6 [] (matchingFromEnds left right) := by
 refine ⟨?_,?_,by simp⟩
 ·intro p hp
  obtain ⟨r,_,ok⟩ := List.mem_filterMap.mp hp
  obtain ⟨c,rfl,eq⟩ := entry_sound ok
  exact ⟨Nat.zero_le _,by simpa using r.isLt,c.isLt,zero _ _ eq⟩
 ·unfold matchingFromEnds
  refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_finRange 6)
  intro r r' strict p hp p' hp'
  obtain ⟨c,rfl,eq⟩ := entry_sound hp
  obtain ⟨c',rfl,eq'⟩ := entry_sound hp'
  refine ⟨strict,?_,cross _ _ _ _ eq eq'⟩
  intro same
  have hh : c' = c := Fin.ext same
  have rr := rowInj (eq.trans ((congrArg right hh.symm).trans eq'.symm))
  exact (ne_of_lt strict) rr
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
variable {left : Fin 6 → Fin N} {right : Fin 6 → Fin N}
variable (leftInput : ∀ r,left r ∈ D.input) (rightInput : ∀ c,right c ∈ D.input)
variable (agreesPairs : ∀ r c,S.Adj (left r) (right c) ↔ bitEdge r.val c.val = true)
theorem rows_distinct :
  ∀ r r' : Fin 6,r ≠ r' → ∃ c : Fin 6,bitEdge r.val c.val ≠ bitEdge r'.val c.val := by
 decide +kernel
theorem cols_distinct :
  ∀ c c' : Fin 6,c ≠ c' → ∃ r : Fin 6,bitEdge r.val c.val ≠ bitEdge r.val c'.val := by
 decide +kernel
include leftInput agreesPairs in
theorem end_rows_injective : Function.Injective (D.endWire ∘ left) := by
 intro r r' same
 by_contra ne
 obtain ⟨c,bad⟩ := rows_distinct r r' ne
 apply bad
 apply Bool.eq_iff_iff.mpr
 rw [← agreesPairs r c,← agreesPairs r' c]
 exact S.same_end_twins (leftInput r) (leftInput r') same (right c)
include rightInput agreesPairs in
theorem end_cols_injective : Function.Injective (D.endWire ∘ right) := by
 intro c c' same
 by_contra ne
 obtain ⟨r,bad⟩ := cols_distinct c c' ne
 apply bad
 apply Bool.eq_iff_iff.mpr
 rw [← agreesPairs r c,← agreesPairs r c']
 have eq := S.same_end_twins (rightInput c) (rightInput c') same (left r)
 exact ⟨fun h => S.adj_symm (eq.mp (S.adj_symm h)),
  fun h => S.adj_symm (eq.mpr (S.adj_symm h))⟩
include leftInput rightInput agreesPairs in
theorem end_match_zero (r : Fin 6) (c : Fin 6) (eq : D.endWire (left r) = D.endWire (right c)) :
  bitEdge r.val c.val = false := by
 apply Bool.eq_false_iff.mpr
 intro yes
 exact S.pos_distinct_ends (leftInput r) (rightInput c) ((agreesPairs r c).mpr yes) eq
include leftInput rightInput agreesPairs in
theorem end_match_cross (r r' : Fin 6) (c c' : Fin 6)
  (eq : D.endWire (left r) = D.endWire (right c))
  (eq' : D.endWire (left r') = D.endWire (right c')) :
  bitEdge r.val c'.val = bitEdge r'.val c.val := by
 apply Bool.eq_iff_iff.mpr
 rw [← agreesPairs r c',← agreesPairs r' c]
 have a := S.same_end_twins (leftInput r) (rightInput c) eq (right c')
 have b := S.same_end_twins (leftInput r') (rightInput c') eq' (right c)
 exact ⟨fun h => b.mpr (S.adj_symm (a.mp h)),
  fun h => a.mpr (S.adj_symm (b.mp h))⟩
include leftInput rightInput agreesPairs in
theorem ends_ready : ready 0 6 [] (matchingFromEnds (D.endWire ∘ left) (D.endWire ∘ right)) :=
 matching_ready (end_rows_injective S leftInput agreesPairs)
  (end_match_zero S leftInput rightInput agreesPairs)
  (end_match_cross S leftInput rightInput agreesPairs)
include rightInput agreesPairs in
theorem end_matching_mem (r : Fin 6) (c : Fin 6) :
  (r.val,c.val) ∈ matchingFromEnds (D.endWire ∘ left) (D.endWire ∘ right) ↔
   D.endWire (left r) = D.endWire (right c) :=
 matching_mem_iff (end_cols_injective S rightInput agreesPairs) r c
end EndMatching
structure Realization {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) where
 wire : Fin 12 → Fin N
 wire_input : ∀ v,wire v ∈ D.input
 table_agreement : ∀ (r : Fin 6) (c : Fin 6),
  S.Adj (wire (Fin.castAdd 6 r)) (wire (Fin.natAdd 6 c)) ↔ bitEdge r.val c.val = true
namespace Realization
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
abbrev row (r : Fin 6) : Fin N := K.wire (Fin.castAdd 6 r)
abbrev col (c : Fin 6) : Fin N := K.wire (Fin.natAdd 6 c)
noncomputable def matching : Matching :=
 matchingFromEnds (D.endWire ∘ K.row) (D.endWire ∘ K.col)
theorem matching_ready : ready 0 6 [] K.matching :=
 ends_ready S (fun r => K.wire_input _) (fun c => K.wire_input _) K.table_agreement
theorem matching_mem (r : Fin 6) (c : Fin 6) :
  (r.val,c.val) ∈ K.matching ↔ D.endWire (K.row r) = D.endWire (K.col c) :=
 end_matching_mem S (fun c => K.wire_input _) K.table_agreement r c
theorem endpoints_rows_injective : Function.Injective (D.endWire ∘ K.row) :=
 end_rows_injective S (fun r => K.wire_input _) K.table_agreement
theorem endpoints_cols_injective : Function.Injective (D.endWire ∘ K.col) :=
 end_cols_injective S (fun r => K.wire_input _) K.table_agreement
theorem matching_listed : K.matching ∈ matchings := allMatchings K.matching_ready
theorem row_of_raw (v : Fin 12) (hv : v.val < 6) :
  v = Fin.castAdd 6 (⟨v.val,hv⟩ : Fin 6) := Fin.ext rfl
theorem col_of_raw (v : Fin 12) (hv : ¬ v.val < 6) :
  v = Fin.natAdd 6 (⟨v.val-6,by have := v.isLt; omega⟩ : Fin 6) := by
 apply Fin.ext
 simp
 omega
theorem endpoints_same_raw_iff (v w : Fin 12) :
  D.endWire (K.wire v) = D.endWire (K.wire w) ↔
   v = w ∨ ∃ p ∈ K.matching,
    (v.val = p.1 ∧ w.val = 6+p.2) ∨ (w.val = p.1 ∧ v.val = 6+p.2) := by
 constructor
 ·intro eq
  by_cases vR : v.val < 6 <;> by_cases wR : w.val < 6
  ·left
   rw [row_of_raw v vR,row_of_raw w wR] at eq
   apply Fin.ext
   exact congrArg (fun q : Fin 6 => q.val) (K.endpoints_rows_injective eq)
  ·right
   rw [row_of_raw v vR,col_of_raw w wR] at eq
   have hw := w.isLt
   have yes := (K.matching_mem ⟨v.val,vR⟩ ⟨w.val-6,by omega⟩).mpr eq
   exact ⟨(v.val,w.val-6),yes,Or.inl ⟨rfl,by omega⟩⟩
  ·right
   rw [col_of_raw v vR,row_of_raw w wR] at eq
   have hv := v.isLt
   have yes := (K.matching_mem ⟨w.val,wR⟩ ⟨v.val-6,by omega⟩).mpr eq.symm
   exact ⟨(w.val,v.val-6),yes,Or.inr ⟨rfl,by omega⟩⟩
  ·left
   rw [col_of_raw v vR,col_of_raw w wR] at eq
   have h : v.val - 6 = w.val - 6 := congrArg Fin.val (K.endpoints_cols_injective eq)
   exact Fin.ext (by omega)
 ·rintro (rfl | ⟨p,hp,hpair⟩)
  ·rfl
  ·obtain ⟨_,pr,pc,_⟩ := K.matching_ready.1 p hp
   let r : Fin 6 := ⟨p.1,by simpa using pr⟩
   let c : Fin 6 := ⟨p.2,pc⟩
   have same := (K.matching_mem r c).mp hp
   rcases hpair with ⟨rv,wv⟩ | ⟨wv,rv⟩
   ·have eq1 : v = Fin.castAdd 6 r := Fin.ext rv
    have eq2 : w = Fin.natAdd 6 c := Fin.ext (by simpa [c,Nat.add_comm] using wv)
    simpa only [eq1,eq2] using same
   ·have eq1 : w = Fin.castAdd 6 r := Fin.ext wv
    have eq2 : v = Fin.natAdd 6 c := Fin.ext (by simpa [c,Nat.add_comm] using rv)
    simpa only [eq1,eq2] using same.symm
theorem endpoints_class_eq (v w : Fin 12) :
  D.endWire (K.wire v) = D.endWire (K.wire w) ↔
   locate (classes K.matching) v.val = locate (classes K.matching) w.val := by
 rw [K.endpoints_same_raw_iff,class_index_eq K.matching_listed v.isLt w.isLt]
 simp only [Fin.ext_iff]
abbrev Class := Fin (classes K.matching).length
noncomputable def classIndex (v : Fin 12) : K.Class :=
 ⟨locate (classes K.matching) v.val,class_index_lt K.matching_listed v.isLt⟩
noncomputable def classRaw (q : K.Class) : Fin 12 :=
 ⟨representativeIndex K.matching q.val,
  (representative_index_spec K.matching_listed q.isLt).1⟩
theorem classIndex_raw (q : K.Class) : K.classIndex (K.classRaw q) = q :=
 Fin.ext (representative_index_spec K.matching_listed q.isLt).2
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
    (K.classIndex (Fin.natAdd 6 c)).val = bitEdge r.val c.val := by
 apply Bool.eq_iff_iff.mpr
 rw [K.numbered.graph_bit]
 exact (K.class_adj_on_original _ _).trans (K.table_agreement r c)
theorem forced_arc_correct {label : Bool} {v w : K.Class}
  (h : (neighborhoods (forcedGraph K.matching label) v.val).testBit w.val = true) :
  (neighborhoods K.numbered.actualGraph v.val).testBit w.val = label := by
 obtain ⟨e,he,side⟩ := (arcs_testBit (forcedArcs K.matching label) v.isLt).mp h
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
 ·change a = v.val at x
  change b = w.val at y
  rwa [x,y] at ev
 ·change b = v.val at x
  change a = w.val at y
  rw [x,y] at ev
  apply Bool.eq_iff_iff.mpr
  rw [← ev,K.numbered.graph_bit,K.numbered.graph_bit]
  exact K.numbered.class_adj_symm _ _
theorem forced_passing {cap : Nat} (bound : S.excess ≤ cap) :
  K.numbered.unbranchMask ∈ passingFast (forcedGraph K.matching true) (forcedGraph K.matching false) cap := by
 have width := forcedGraph_length K.matching true
 have htrue : ∀ a b,arc (forcedGraph K.matching true) a b = true →
   arc K.numbered.actualGraph a b = true := by
  intro a b h
  obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
  exact K.forced_arc_correct (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) h
 have hfalse : ∀ a b,arc (forcedGraph K.matching false) a b = true →
   arc (complement K.numbered.actualGraph) a b = true := by
  intro a b h
  obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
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
 ·intro v j hj
  rw [width] at hj
  exact forcedGraph_outside K.matching_listed v.isLt hj
 ·intro v w h
  exact (K.numbered.graph_bit v w).mp (htrue _ _ h)
 ·intro v w h
  exact (K.numbered.complement_graph_bit v w).mp (hfalse _ _ h)
end Realization
open Group4.Finite Group4.Fanout
structure RowData where
 matching : Matching
 pos : Graph
 neg : Graph
 bad : Graph
 passing : List Nat
def RowData.check (r : RowData) : Bool := decide
 (forcedGraph r.matching true = r.pos ∧ forcedGraph r.matching false = r.neg ∧
  conflictMasks r.pos r.neg = r.bad ∧
  (grow r.pos r.bad r.pos.length 0 5 0).filter (fun u => pays r.pos r.neg u 5) = r.passing)
theorem RowData.correct {r : RowData} (checked : r.check = true) :
  passingFast (forcedGraph r.matching true) (forcedGraph r.matching false) 5 = r.passing := by
 obtain ⟨a,b,c,d⟩ := of_decide_eq_true (show decide _ = true from checked)
 unfold passingFast
 rwa [a,b,c]
def batch0 : List RowData := [⟨[],[1792,1600,1856,2112,3200,1088,46,16,5,7,55,24],[2240,2432,2176,1920,832,2944,17,47,58,56,8,39],[1536,1600,1856,2112,3072,1088,46,0,4,7,55,24],[]⟩,
⟨[(5,1)],[608,896,832,960,1088,1537,29,10,14,47,48],[1439,1089,1153,1025,897,448,34,53,49,16,15],[608,768,832,960,1088,1537,29,8,14,47,48],[]⟩,
⟨[(5,2)],[586,769,832,833,1088,1664,29,32,14,47,48],[1461,1216,1153,1152,897,321,34,31,49,16,15],[586,769,832,833,1088,1536,29,0,14,47,48],[]⟩,
⟨[(5,3)],[590,769,577,833,1088,1664,29,32,10,47,48],[1457,1216,1408,1152,897,321,34,31,53,16,15],[590,513,577,833,1088,1536,29,0,8,47,48],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch0Passed : batch0.all RowData.check = true := by decide +kernel
def batch1 : List RowData := [⟨[(5,5)],[1136,1792,1600,1856,65,1153,29,32,10,14,47],[911,193,385,129,1920,832,34,31,53,49,16],[1136,1536,1600,1856,65,1025,29,0,8,14,47],[]⟩,
⟨[(4,0)],[1660,896,769,897,1025,513,1,10,14,47,17],[387,1089,1216,1088,960,1472,62,53,49,16,46],[1596,768,769,897,1025,513,0,8,14,47,17],[]⟩,
⟨[(4,0),(5,1)],[826,257,448,385,449,513,20,28,31,33],[197,766,515,578,514,450,43,35,32,30],[826,257,384,385,449,513,16,28,31,33],[]⟩,
⟨[(4,0),(5,5)],[634,545,896,769,897,3,1,20,28,31],[389,478,67,194,66,960,62,43,35,32],[570,545,768,769,897,3,0,16,28,31],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch1Passed : batch1.all RowData.check = true := by decide +kernel
def batch2 : List RowData := [⟨[(4,2)],[1674,769,832,833,1088,576,60,1,14,47,17],[373,1216,1153,1152,897,1409,3,62,49,16,46],[1546,769,832,833,1088,576,60,0,14,47,17],[]⟩,
⟨[(4,2),(5,3)],[916,348,259,322,323,576,58,1,31,33],[107,675,704,641,640,387,5,62,32,30],[788,348,259,322,323,576,58,0,31,33],[]⟩,
⟨[(4,3)],[1678,769,577,833,1088,576,60,1,10,47,17],[369,1216,1408,1152,897,1409,3,62,53,16,46],[1550,513,577,833,1088,576,60,0,8,47,17],[]⟩,
⟨[(4,3),(5,2)],[924,340,259,321,323,576,58,1,31,33],[99,683,704,642,640,387,5,62,32,30],[796,340,259,321,323,576,58,0,31,33],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch2Passed : batch2.all RowData.check = true := by decide +kernel
def batch3 : List RowData := [⟨[(3,1)],[1104,896,832,960,1537,576,45,10,14,62,17],[943,1089,1153,1025,448,1409,18,53,49,1,46],[1104,768,832,960,1537,576,45,8,14,62,17],[]⟩,
⟨[(3,1),(5,2)],[608,340,386,448,450,769,27,28,62,33],[415,683,577,515,513,194,36,35,1,30],[608,340,386,448,450,769,27,28,62,33],[]⟩,
⟨[(3,1),(5,3)],[608,348,386,322,450,769,27,20,62,33],[415,675,577,641,513,194,36,43,1,30],[608,348,258,322,450,769,27,16,62,33],[]⟩,
⟨[(3,1),(4,0)],[514,825,448,386,450,258,20,28,62,3],[509,198,515,577,513,705,43,35,1,60],[514,825,384,386,450,258,16,28,62,3],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch3Passed : batch3.all RowData.check = true := by decide +kernel
def batch4 : List RowData := [⟨[(3,2)],[1098,769,832,833,1664,576,45,16,14,62,17],[949,1216,1153,1152,321,1409,18,47,49,1,46],[1096,768,832,833,1536,576,45,0,14,62,17],[]⟩,
⟨[(3,2),(5,1)],[596,352,385,448,449,770,27,28,62,33],[427,671,578,515,514,193,36,35,1,30],[592,352,384,448,449,770,27,28,62,33],[]⟩,
⟨[(3,2),(5,3)],[596,348,259,322,323,896,27,32,62,33],[427,675,704,641,640,67,36,31,1,30],[596,348,259,322,323,768,27,0,62,33],[]⟩,
⟨[(3,2),(4,3)],[596,924,259,322,323,320,57,2,62,3],[427,99,704,641,640,643,6,61,1,60],[596,796,259,322,323,320,57,0,62,3],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch4Passed : batch4.all RowData.check = true := by decide +kernel
def batch5 : List RowData := [⟨[(3,3)],[1102,769,577,833,1664,576,45,16,10,62,17],[945,1216,1408,1152,321,1409,18,47,53,1,46],[1102,513,577,833,1536,576,45,0,8,62,17],[]⟩,
⟨[(3,3),(5,1)],[604,352,385,321,449,770,27,20,62,33],[419,671,578,642,514,193,36,43,1,30],[604,352,257,321,449,770,27,16,62,33],[]⟩,
⟨[(3,3),(5,2)],[604,340,259,321,323,896,27,32,62,33],[419,683,704,642,640,67,36,31,1,30],[604,340,259,321,323,768,27,0,62,33],[]⟩,
⟨[(3,3),(4,2)],[604,916,259,321,323,320,57,2,62,3],[419,107,704,642,640,643,6,61,1,60],[604,788,259,321,323,320,57,0,62,3],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch5Passed : batch5.all RowData.check = true := by decide +kernel
def batch6 : List RowData := [⟨[(3,4)],[1150,769,577,833,1153,65,45,16,10,14,17],[897,1216,1408,1152,832,1920,18,47,53,49,46],[1150,513,577,833,1025,65,45,0,8,14,17],[]⟩,
⟨[(3,4),(5,5)],[126,97,769,577,833,131,27,32,20,28],[897,926,194,386,130,832,36,31,43,35],[126,97,513,577,833,3,27,0,16,28],[]⟩,
⟨[(3,4),(4,0)],[574,633,385,259,387,3,2,20,28,3],[449,390,578,704,576,960,61,43,35,60],[574,569,257,259,387,3,0,16,28,3],[]⟩,
⟨[(3,4),(4,0),(5,5)],[62,117,3,385,259,387,2,40,56],[449,394,508,70,196,68,61,23,7],[62,53,3,257,259,387,0,32,56],[202,450,220,204,452,216]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch6Passed : batch6.all RowData.check = true := by decide +kernel
def batch7 : List RowData := [⟨[(2,1)],[976,896,832,1088,1537,576,45,3,7,55,24],[1071,1089,1153,897,448,1409,18,60,56,8,39],[976,768,832,1088,1537,576,45,1,7,55,24],[]⟩,
⟨[(2,1),(5,5)],[992,624,896,832,66,515,27,5,13,47],[31,399,67,131,897,448,36,58,50,16],[992,624,768,832,66,515,27,1,13,47],[]⟩,
⟨[(2,1),(4,0)],[450,825,448,386,514,258,5,13,47,18],[573,198,515,577,449,705,58,50,16,45],[450,825,384,386,514,258,1,13,47,18],[]⟩,
⟨[(2,1),(4,0),(5,5)],[450,309,290,448,386,6,9,25,31],[61,202,221,7,69,449,54,38,32],[450,309,290,384,386,6,1,25,31],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch7Passed : batch7.all RowData.check = true := by decide +kernel
def batch8 : List RowData := [⟨[(2,1),(4,2)],[450,773,386,448,576,320,57,13,47,18],[573,250,577,515,387,643,6,50,16,45],[450,773,386,448,576,320,57,13,47,18],[]⟩,
⟨[(2,1),(4,3)],[450,781,386,322,576,320,57,5,47,18],[573,242,577,641,387,643,6,58,16,45],[450,781,258,322,576,320,57,1,47,18],[]⟩,
⟨[(2,5)],[1880,1792,1600,65,1153,1088,45,16,3,7,55],[167,193,385,1920,832,897,18,47,60,56,8],[1880,1536,1600,65,1025,1088,45,0,1,7,55],[446,442]⟩,
⟨[(2,5),(5,1)],[1008,608,896,832,65,515,27,5,13,47],[15,415,67,131,898,448,36,58,50,16],[1008,608,768,832,65,515,27,1,13,47],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch8Passed : batch8.all RowData.check = true := by decide +kernel
def batch9 : List RowData := [⟨[(2,5),(4,0)],[914,633,896,770,3,514,2,5,13,47],[109,390,67,193,960,449,61,58,50,16],[914,569,768,770,3,514,0,1,13,47],[]⟩,
⟨[(2,5),(4,0),(5,1)],[482,309,258,448,386,3,9,25,31],[29,202,253,7,69,452,54,38,32],[482,309,258,384,386,3,1,25,31],[124,108,228]⟩,
⟨[(2,5),(4,2)],[850,645,770,832,65,576,57,2,13,47],[173,378,193,131,898,387,6,61,50,16],[850,517,770,832,65,576,57,0,13,47],[]⟩,
⟨[(2,5),(4,3)],[850,653,770,578,65,576,57,2,5,47],[173,370,193,385,898,387,6,61,58,16],[850,525,514,578,65,576,57,0,1,47],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch9Passed : batch9.all RowData.check = true := by decide +kernel
def batch10 : List RowData := [⟨[(2,5),(3,2)],[850,69,770,832,641,576,43,16,13,61],[173,954,193,131,322,387,20,47,50,2],[850,65,768,832,513,576,43,0,13,61],[190,182]⟩,
⟨[(2,5),(3,2),(5,1)],[482,73,352,386,448,261,23,25,61],[29,438,159,69,7,194,40,38,2],[482,65,352,384,448,261,23,25,61],[]⟩,
⟨[(2,5),(3,2),(4,3)],[326,73,409,262,324,320,51,4,61],[185,438,102,193,131,135,12,59,2],[326,73,281,262,324,320,51,0,61],[]⟩,
⟨[(2,5),(3,3)],[850,77,770,578,641,576,43,16,5,61],[173,946,193,385,322,387,20,47,58,2],[850,77,514,578,513,576,43,0,1,61],[444,436]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch10Passed : batch10.all RowData.check = true := by decide +kernel
def batch11 : List RowData := [⟨[(2,5),(3,3),(5,1)],[482,89,352,386,322,261,23,9,61],[29,422,159,69,133,194,40,54,2],[482,89,352,258,322,261,23,1,61],[]⟩,
⟨[(2,5),(3,3),(4,2)],[326,89,393,262,322,320,51,4,61],[185,422,118,193,133,135,12,59,2],[326,89,265,262,322,320,51,0,61],[]⟩,
⟨[(2,5),(3,4)],[850,125,770,578,131,66,43,16,5,13],[173,898,193,385,832,897,20,47,58,50],[850,125,514,578,3,66,43,0,1,13],[444,436]⟩,
⟨[(2,5),(3,4),(4,0)],[390,61,115,386,262,6,4,9,25],[121,450,396,69,193,449,59,54,38],[390,61,51,258,262,6,0,1,25],[204,452,248,216,232,480]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch11Passed : batch11.all RowData.check = true := by decide +kernel
def batch12 : List RowData := [⟨[(1,1)],[848,896,960,1088,1537,576,45,6,7,55,24],[1199,1089,1025,897,448,1409,18,57,56,8,39],[848,768,960,1088,1537,576,45,4,7,55,24],[]⟩,
⟨[(1,1),(5,2)],[480,332,386,450,576,769,27,13,47,48],[543,691,577,513,387,194,36,50,16,15],[480,332,386,450,576,769,27,13,47,48],[]⟩,
⟨[(1,1),(5,5)],[864,624,896,960,66,515,27,12,13,47],[159,399,67,3,897,448,36,51,50,16],[864,624,768,960,66,515,27,8,13,47],[]⟩,
⟨[(1,1),(4,0)],[386,825,448,450,514,258,12,13,47,18],[637,198,515,513,449,705,51,50,16,45],[386,825,384,450,514,258,8,13,47,18],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch12Passed : batch12.all RowData.check = true := by decide +kernel
def batch13 : List RowData := [⟨[(1,1),(4,0),(5,5)],[386,309,290,448,450,6,24,25,31],[125,202,221,7,5,449,39,38,32],[386,309,290,384,450,6,16,25,31],[]⟩,
⟨[(1,1),(4,3)],[322,781,386,450,576,320,57,12,47,18],[701,242,577,513,387,643,6,51,16,45],[322,781,258,450,576,320,57,8,47,18],[]⟩,
⟨[(1,1),(4,3),(5,2)],[194,409,216,134,198,320,53,31,34],[317,102,295,321,257,135,10,32,29],[194,409,216,134,198,320,53,31,34],[]⟩,
⟨[(1,1),(3,2)],[464,588,386,450,769,320,43,13,61,18],[559,435,577,513,194,643,20,50,2,45],[464,584,384,450,769,320,43,13,61,18],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch13Passed : batch13.all RowData.check = true := by decide +kernel
def batch14 : List RowData := [⟨[(1,1),(3,2),(4,3)],[196,344,409,134,198,192,51,61,6],[315,167,102,321,257,263,12,2,57],[196,344,409,134,198,192,51,61,6],[]⟩,
⟨[(1,1),(2,5)],[848,984,896,66,515,576,43,6,7,55],[175,39,67,897,448,387,20,57,56,8],[848,984,768,66,515,576,43,2,7,55],[188]⟩,
⟨[(1,1),(2,5),(4,0)],[388,468,307,448,6,260,10,11,47],[123,43,204,7,449,195,53,52,16],[388,468,307,384,6,260,2,11,47],[121,120,240]⟩,
⟨[(1,1),(2,5),(4,3)],[324,468,267,388,66,320,51,10,47],[187,43,244,67,389,135,12,53,16],[324,468,267,260,66,320,51,2,47],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch14Passed : batch14.all RowData.check = true := by decide +kernel
def batch15 : List RowData := [⟨[(1,1),(2,5),(3,2)],[464,468,74,388,259,320,39,11,59],[47,43,437,67,196,135,24,52,4],[464,468,66,384,259,320,39,11,59],[60]⟩,
⟨[(1,1),(2,5),(3,2),(4,3)],[200,204,82,147,140,192,39,59],[55,51,173,108,67,15,24,4],[200,204,82,147,140,192,39,59],[]⟩,
⟨[(1,2)],[838,769,833,1088,1664,576,45,16,7,55,24],[1209,1216,1152,897,321,1409,18,47,56,8,39],[838,769,833,1088,1536,576,45,0,7,55,24],[]⟩,
⟨[(1,2),(5,1)],[460,352,385,449,576,770,27,13,47,48],[563,671,578,514,387,193,36,50,16,15],[460,352,385,449,576,770,27,13,47,48],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch15Passed : batch15.all RowData.check = true := by decide +kernel
def batch16 : List RowData := [⟨[(1,2),(5,5)],[844,624,769,833,66,642,27,32,13,47],[179,399,194,130,897,321,36,31,50,16],[844,624,769,833,66,514,27,0,13,47],[]⟩,
⟨[(1,2),(3,1)],[460,592,385,449,770,320,43,13,61,18],[563,431,578,514,193,643,20,50,2,45],[460,592,385,449,770,320,43,13,61,18],[]⟩,
⟨[(1,5)],[1624,1792,1856,65,1153,1088,45,16,6,7,55],[423,193,129,1920,832,897,18,47,57,56,8],[1624,1536,1856,65,1025,1088,45,0,4,7,55],[442]⟩,
⟨[(1,5),(5,1)],[880,608,896,960,65,515,27,12,13,47],[143,415,67,3,898,448,36,51,50,16],[880,608,768,960,65,515,27,8,13,47],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch16Passed : batch16.all RowData.check = true := by decide +kernel
def batch17 : List RowData := [⟨[(1,5),(5,2)],[880,588,770,834,65,641,27,32,13,47],[143,435,193,129,898,322,36,31,50,16],[880,588,770,834,65,513,27,0,13,47],[]⟩,
⟨[(1,5),(4,0)],[786,633,896,898,3,514,2,12,13,47],[237,390,67,65,960,449,61,51,50,16],[786,569,768,898,3,514,0,8,13,47],[]⟩,
⟨[(1,5),(4,0),(5,1)],[418,309,258,448,450,3,24,25,31],[93,202,253,7,5,452,39,38,32],[418,309,258,384,450,3,16,25,31],[108]⟩,
⟨[(1,5),(4,3)],[594,653,770,834,65,576,57,2,12,47],[429,370,193,129,898,387,6,61,51,16],[594,525,514,834,65,576,57,0,8,47],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch17Passed : batch17.all RowData.check = true := by decide +kernel
def batch18 : List RowData := [⟨[(1,5),(4,3),(5,2)],[354,409,344,262,326,65,53,2,31],[157,102,167,193,129,390,10,61,32],[354,281,344,262,326,65,53,0,31],[]⟩,
⟨[(1,5),(3,3)],[594,77,770,834,641,576,43,16,12,61],[429,946,193,129,322,387,20,47,51,2],[594,77,514,834,513,576,43,0,8,61],[436]⟩,
⟨[(1,5),(3,3),(5,1)],[354,89,352,386,450,261,23,24,61],[157,422,159,69,5,194,40,39,2],[354,89,352,258,450,261,23,16,61],[]⟩,
⟨[(1,5),(3,3),(5,2)],[354,89,344,262,326,385,23,32,61],[157,422,167,193,129,70,40,31,2],[354,89,344,262,326,257,23,0,61],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch18Passed : batch18.all RowData.check = true := by decide +kernel
def batch19 : List RowData := [⟨[(1,5),(3,4)],[594,125,770,834,131,66,43,16,12,13],[429,898,193,129,832,897,20,47,51,50],[594,125,514,834,3,66,43,0,8,13],[436]⟩,
⟨[(1,5),(3,4),(4,0)],[262,61,115,386,390,6,4,24,25],[249,450,396,69,65,449,59,39,38],[262,61,51,258,390,6,0,16,25],[233,201,204,452,232,480]⟩,
⟨[(1,5),(2,1)],[856,976,896,65,515,576,43,6,7,55],[167,47,67,898,448,387,20,57,56,8],[856,976,768,65,515,576,43,2,7,55],[188]⟩,
⟨[(1,5),(2,1),(4,0)],[404,452,307,448,5,260,10,11,47],[107,59,204,7,450,195,53,52,16],[404,452,307,384,5,260,2,11,47],[120]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch19Passed : batch19.all RowData.check = true := by decide +kernel
def batch20 : List RowData := [⟨[(1,5),(2,1),(4,3)],[340,452,267,388,65,320,51,10,47],[171,59,244,67,390,135,12,53,16],[340,452,267,260,65,320,51,2,47],[]⟩,
⟨[(0,0)],[942,769,897,1025,1600,513,16,5,7,55,24],[1105,1216,1088,960,385,1472,47,58,56,8,39],[942,769,897,1025,1536,513,0,5,7,55,24],[]⟩,
⟨[(0,0),(5,2)],[414,265,385,387,513,832,32,13,47,48],[609,758,578,576,450,131,31,50,16,15],[414,265,385,387,513,768,0,13,47,48],[]⟩,
⟨[(0,0),(5,3)],[414,269,259,387,513,832,32,9,47,48],[609,754,704,576,450,131,31,54,16,15],[414,269,259,387,513,768,0,9,47,48],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch20Passed : batch20.all RowData.check = true := by decide +kernel
def batch21 : List RowData := [⟨[(0,0),(3,2)],[430,521,385,387,832,257,16,13,61,18],[593,502,578,576,131,706,47,50,2,45],[430,521,385,387,768,257,0,13,61,18],[]⟩,
⟨[(0,0),(3,2),(5,3)],[158,273,153,133,135,448,32,61,34],[353,238,358,322,320,7,31,2,29],[158,273,153,133,135,384,0,61,34],[]⟩,
⟨[(0,0),(3,3)],[430,525,259,387,832,257,16,9,61,18],[593,498,704,576,131,706,47,54,2,45],[430,525,259,387,768,257,0,9,61,18],[]⟩,
⟨[(0,0),(3,3),(5,2)],[158,281,145,131,135,448,32,61,34],[353,230,366,324,320,7,31,2,29],[158,281,145,131,135,384,0,61,34],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch21Passed : batch21.all RowData.check = true := by decide +kernel
def batch22 : List RowData := [⟨[(0,0),(3,4)],[430,573,259,387,578,3,16,9,13,18],[593,450,704,576,385,960,47,54,50,45],[430,573,259,387,514,3,0,9,13,18],[]⟩,
⟨[(0,0),(1,2)],[430,389,387,513,832,257,16,7,55,24],[593,634,576,450,131,706,47,56,8,39],[430,389,387,513,768,257,0,7,55,24],[]⟩,
⟨[(0,1)],[912,832,960,1088,1537,576,46,5,7,55,24],[1135,1153,1025,897,448,1409,17,58,56,8,39],[784,832,960,1088,1537,576,46,4,7,55,24],[]⟩,
⟨[(0,1),(5,5)],[928,624,832,960,66,515,30,9,13,47],[95,399,131,3,897,448,33,54,50,16],[800,624,832,960,66,515,30,8,13,47],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch22Passed : batch22.all RowData.check = true := by decide +kernel
def batch23 : List RowData := [⟨[(0,1),(4,2)],[386,777,448,450,576,320,60,13,47,18],[637,246,515,513,387,643,3,50,16,45],[386,777,448,450,576,320,60,13,47,18],[]⟩,
⟨[(0,1),(4,3)],[386,781,322,450,576,320,60,9,47,18],[637,242,641,513,387,643,3,54,16,45],[258,781,322,450,576,320,60,8,47,18],[]⟩,
⟨[(0,1),(2,5)],[912,984,832,66,515,576,46,3,7,55],[111,39,131,897,448,387,17,60,56,8],[784,984,832,66,515,576,46,2,7,55],[]⟩,
⟨[(0,1),(2,5),(4,2)],[388,468,259,448,66,320,58,11,47],[123,43,252,7,389,135,5,52,16],[388,468,259,448,66,320,58,11,47],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch23Passed : batch23.all RowData.check = true := by decide +kernel
def batch24 : List RowData := [⟨[(0,1),(2,5),(4,3)],[388,468,267,324,66,320,58,3,47],[123,43,244,131,389,135,5,60,16],[260,468,267,324,66,320,58,2,47],[]⟩,
⟨[(0,1),(1,5)],[912,856,960,66,515,576,46,5,7,55],[111,167,3,897,448,387,17,58,56,8],[784,856,960,66,515,576,46,4,7,55],[]⟩,
⟨[(0,1),(1,5),(4,3)],[388,340,267,452,66,320,58,9,47],[123,171,244,3,389,135,5,54,16],[260,340,267,452,66,320,58,8,47],[]⟩,
⟨[(0,5)],[1816,1600,1856,65,1153,1088,46,16,5,7,55],[231,385,129,1920,832,897,17,47,58,56,8],[1560,1600,1856,65,1025,1088,46,0,4,7,55],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch24Passed : batch24.all RowData.check = true := by decide +kernel
def batch25 : List RowData := [⟨[(0,5),(5,1)],[944,608,832,960,65,515,30,9,13,47],[79,415,131,3,898,448,33,54,50,16],[816,608,832,960,65,515,30,8,13,47],[]⟩,
⟨[(0,5),(4,2)],[786,649,832,834,65,576,60,2,13,47],[237,374,131,129,898,387,3,61,50,16],[786,521,832,834,65,576,60,0,13,47],[]⟩,
⟨[(0,5),(4,3)],[786,653,578,834,65,576,60,2,9,47],[237,370,385,129,898,387,3,61,54,16],[530,525,578,834,65,576,60,0,8,47],[]⟩,
⟨[(0,5),(3,2)],[786,73,832,834,641,576,46,16,13,61],[237,950,131,129,322,387,17,47,50,2],[786,73,832,834,513,576,46,0,13,61],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch25Passed : batch25.all RowData.check = true := by decide +kernel
def batch26 : List RowData := [⟨[(0,5),(3,2),(5,1)],[418,81,352,448,450,261,30,25,61],[93,430,159,7,5,194,33,38,2],[418,81,352,448,450,261,30,25,61],[]⟩,
⟨[(0,5),(3,2),(4,3)],[262,81,409,324,326,320,58,4,61],[249,430,102,131,129,135,5,59,2],[262,81,281,324,326,320,58,0,61],[]⟩,
⟨[(0,5),(3,3)],[786,77,578,834,641,576,46,16,9,61],[237,946,385,129,322,387,17,47,54,2],[530,77,578,834,513,576,46,0,8,61],[]⟩,
⟨[(0,5),(3,3),(5,1)],[418,89,352,322,450,261,30,17,61],[93,422,159,133,5,194,33,46,2],[290,89,352,322,450,261,30,16,61],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch26Passed : batch26.all RowData.check = true := by decide +kernel
def batch27 : List RowData := [⟨[(0,5),(3,3),(4,2)],[262,89,401,322,326,320,58,4,61],[249,422,110,133,129,135,5,59,2],[262,89,273,322,326,320,58,0,61],[]⟩,
⟨[(0,5),(3,4)],[786,125,578,834,131,66,46,16,9,13],[237,898,385,129,832,897,17,47,54,50],[530,125,578,834,3,66,46,0,8,13],[]⟩,
⟨[(0,5),(2,1)],[920,976,832,65,515,576,46,3,7,55],[103,47,131,898,448,387,17,60,56,8],[920,976,832,65,515,576,46,3,7,55],[]⟩,
⟨[(0,5),(2,1),(4,2)],[404,452,259,448,65,320,58,11,47],[107,59,252,7,390,135,5,52,16],[404,452,259,448,65,320,58,11,47],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch27Passed : batch27.all RowData.check = true := by decide +kernel
def batch28 : List RowData := [⟨[(0,5),(2,1),(4,3)],[404,452,267,324,65,320,58,3,47],[107,59,244,131,390,135,5,60,16],[404,452,267,324,65,320,58,3,47],[]⟩,
⟨[(0,5),(1,1)],[920,848,960,65,515,576,46,5,7,55],[103,175,3,898,448,387,17,58,56,8],[792,848,960,65,515,576,46,4,7,55],[]⟩,
⟨[(0,5),(1,1),(4,3)],[404,324,267,452,65,320,58,9,47],[107,187,244,3,390,135,5,54,16],[276,324,267,452,65,320,58,8,47],[]⟩,
⟨[(0,5),(1,1),(3,2)],[404,464,73,452,259,320,46,11,59],[107,47,438,3,196,135,17,52,4],[404,464,73,452,259,320,46,11,59],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch28Passed : batch28.all RowData.check = true := by decide +kernel
def batch29 : List RowData := [⟨[(0,5),(1,1),(3,2),(4,3)],[140,200,81,147,204,192,54,59],[115,55,174,108,3,15,9,4],[140,200,81,147,204,192,54,59],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem batch29Passed : batch29.all RowData.check = true := by decide +kernel
def data := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15 ++ batch16 ++ batch17 ++ batch18 ++ batch19 ++ batch20 ++ batch21 ++ batch22 ++ batch23 ++ batch24 ++ batch25 ++ batch26 ++ batch27 ++ batch28 ++ batch29
theorem allRows : data.all RowData.check = true := by
 simp only [data,List.all_append,batch0Passed,batch1Passed,batch2Passed,batch3Passed,batch4Passed,batch5Passed,batch6Passed,batch7Passed,batch8Passed,batch9Passed,batch10Passed,batch11Passed,batch12Passed,batch13Passed,batch14Passed,batch15Passed,batch16Passed,batch17Passed,batch18Passed,batch19Passed,batch20Passed,batch21Passed,batch22Passed,batch23Passed,batch24Passed,batch25Passed,batch26Passed,batch27Passed,batch28Passed,batch29Passed,Bool.and_self]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem dataEnumerates : matchings = data.map RowData.matching := by decide +kernel
abbrev EndpointCase := Matching × Nat
def cases : List EndpointCase := [([(3,4),(4,0),(5,5)],202),
([(3,4),(4,0),(5,5)],450),
([(3,4),(4,0),(5,5)],220),
([(3,4),(4,0),(5,5)],204),
([(3,4),(4,0),(5,5)],452),
([(3,4),(4,0),(5,5)],216),
([(2,5)],446),
([(2,5)],442),
([(2,5),(4,0),(5,1)],124),
([(2,5),(4,0),(5,1)],108),
([(2,5),(4,0),(5,1)],228),
([(2,5),(3,2)],190),
([(2,5),(3,2)],182),
([(2,5),(3,3)],444),
([(2,5),(3,3)],436),
([(2,5),(3,4)],444),
([(2,5),(3,4)],436),
([(2,5),(3,4),(4,0)],204),
([(2,5),(3,4),(4,0)],452),
([(2,5),(3,4),(4,0)],248),
([(2,5),(3,4),(4,0)],216),
([(2,5),(3,4),(4,0)],232),
([(2,5),(3,4),(4,0)],480),
([(1,1),(2,5)],188),
([(1,1),(2,5),(4,0)],121),
([(1,1),(2,5),(4,0)],120),
([(1,1),(2,5),(4,0)],240),
([(1,1),(2,5),(3,2)],60),
([(1,5)],442),
([(1,5),(4,0),(5,1)],108),
([(1,5),(3,3)],436),
([(1,5),(3,4)],436),
([(1,5),(3,4),(4,0)],233),
([(1,5),(3,4),(4,0)],201),
([(1,5),(3,4),(4,0)],204),
([(1,5),(3,4),(4,0)],452),
([(1,5),(3,4),(4,0)],232),
([(1,5),(3,4),(4,0)],480),
([(1,5),(2,1)],188),
([(1,5),(2,1),(4,0)],120)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem flatten : data.flatMap (fun r => r.passing.map fun v => (r.matching,v)) = cases := by decide +kernel
theorem coversAll {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
  (budget : S.excess ≤ 5) : (K.matching,K.numbered.unbranchMask) ∈ cases := by
 have h := K.matching_listed
 rw [dataEnumerates,List.mem_map] at h
 obtain ⟨r,hr,eqn⟩ := h
 have actual := K.forced_passing budget
 have checked := RowData.correct (List.all_eq_true.mp allRows r hr)
 have eqpass := congrArg (fun m => passingFast (forcedGraph m true) (forcedGraph m false) 5) eqn
 rw [← eqpass,checked] at actual
 rw [← flatten]
 apply List.mem_flatMap.mpr
 refine ⟨r,hr,List.mem_map.mpr ?_⟩
 exact ⟨_,actual,by rw [eqn]⟩
end Target
end Board124577Screen
namespace Board124577ProducerOrders
abbrev Pair := Nat × Nat
inductive Closure (history : List Nat) : Nat → Prop where
 | zero : Closure history 0
 | prev {v} : v ∈ history → Closure history v
 | join {a b} : Closure history a → Closure history b → Closure history (a ||| b)
 | meet {a b} : Closure history a → Closure history b → Closure history (a &&& b)
theorem Closure.zeroAt {ws : List Nat} {w p : Nat} (g : Closure ws w)
  (empty : ∀ a ∈ ws,a.testBit p = false) : w.testBit p = false := by
 induction g with
 | zero => simp
 | prev mem => exact empty _ mem
 | join _ _ x y => simp [Nat.testBit_or,x,y]
 | meet _ _ x y => simp [Nat.testBit_and,x,y]
theorem Closure.monoAt {ws : List Nat} {w p n : Nat} (g : Closure ws w)
  (inc : ∀ a ∈ ws,a.testBit p = true → a.testBit n = true) :
  w.testBit p = true → w.testBit n = true := by
 induction g with
 | zero => simp
 | prev mem => exact inc _ mem
 | join _ _ x y => simp only [Nat.testBit_or,Bool.or_eq_true]; exact Or.imp x y
 | meet _ _ x y => simp only [Nat.testBit_and,Bool.and_eq_true]; exact And.imp x y
inductive Generated : List Pair → List Nat → Prop where
 | nil : Generated [] []
 | gate {old s a b u v} : Generated old s → Closure s u → Closure s v →
  Generated ((a,b)::old) (((a ||| u) &&& (b ||| v))::s)
def survey (p n : Nat) : List Pair → Bool × Bool
 | [] => (false,true)
 | (a,b)::more =>
  let (was,good) := survey p n more
  let possible := was || (a.testBit p && b.testBit p)
  let keeps := (!a.testBit p || a.testBit n) && (!b.testBit p || b.testBit n)
  (possible,good && (!possible || keeps))
theorem survey_sound {ss : List Pair} {words : List Nat} (g : Generated ss words) (p n : Nat) :
  ((survey p n ss).1 = false → ∀ w ∈ words,w.testBit p = false) ∧
  ((survey p n ss).2 = true → ∀ w ∈ words,w.testBit p = true → w.testBit n = true) := by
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
  have mono (hg : good = true) (keepA : a.testBit p = true → a.testBit n = true)
    (keepB : b.testBit p = true → b.testBit n = true) :
    z.testBit p = true → z.testBit n = true := by
   have x := lu.monoAt (ih.2 hg)
   have y := rv.monoAt (ih.2 hg)
   simp only [z,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]
   exact And.imp (Or.imp keepA x) (Or.imp keepB y)
  simp only [survey,e]
  constructor
  ·intro impossible w hw
   have h0 : was = false ∧ (a.testBit p && b.testBit p) = false := by simpa using impossible
   rcases List.mem_cons.mp hw with rfl | rest
   ·exact zero h0.1 h0.2
   ·exact ih.1 h0.1 _ rest
  ·intro ok w hw
   simp only [Bool.and_eq_true] at ok
   have good0 : good = true := ok.1
   rcases List.mem_cons.mp hw with rfl | rest
   ·by_cases can : (was || (a.testBit p && b.testBit p)) = true
    ·have keep := ok.2
     simp only [can,Bool.not_true,Bool.false_or,Bool.and_eq_true] at keep
     apply mono good0
     ·cases aa : a.testBit p <;> simp_all
     ·cases bb : b.testBit p <;> simp_all
    ·have h0 : was = false ∧ (a.testBit p && b.testBit p) = false := by simpa using can
     intro on
     have off := zero h0.1 h0.2
     change z.testBit p = true at on
     rw [off] at on
     contradiction
   ·exact ih.2 good0 _ rest
def tagCheck (rev : List Pair) (tag : Nat) : Bool :=
 let p := tag / 36
 let n := tag % 36
 Nat.testBit 19101242972 p && !Nat.testBit 19101242972 n && (survey p n rev).2
theorem tag_excludes {rev : List Pair} {tag : Nat} (checked : tagCheck rev tag = true)
  {ws : List Nat} (g : Generated rev ws) : ¬ Closure ws 19101242972 := by
 intro final
 simp only [tagCheck,Bool.and_eq_true,Bool.not_eq_true'] at checked
 obtain ⟨⟨pos,neg⟩,good⟩ := checked
 have inc := (survey_sound g (tag / 36) (tag % 36)).2 good
 have yes := final.monoAt inc pos
 simp_all
end Board124577ProducerOrders
namespace Board124577ProducerWires
open SparseFoundation.Group4.Fanout
open Board124577Screen.Target Board124577ProducerOrders Finset
def bits (f : Nat → Bool) : Nat → Nat
 | 0 => 0
 | n+1 => bits f n ||| (if f n then 2^n else 0)
theorem bits_test (f : Nat → Bool) (n i : Nat) :
  (bits f n).testBit i = (decide (i < n) && f i) := by
 induction n with
 | zero => simp [bits]
 | succ n ih =>
  rw [bits,Nat.testBit_or,ih]
  rcases Nat.lt_trichotomy i n with h | h | h
  ·have h1 : i < n+1 := by omega
   have h2 : n ≠ i := by omega
   cases f n <;> simp [h,h1,h2]
  ·subst i
   cases f n <;> simp
  ·have h1 : ¬ i < n+1 := by omega
   have h0 : ¬ i < n := by omega
   have h2 : n ≠ i := by omega
   cases f n <;> simp [h1,h0,h2]
def packed (f : Fin 6 → Fin 6 → Bool) : Nat :=
 bits (fun k => f ⟨k / 6 % 6,Nat.mod_lt _ (by decide)⟩ ⟨k % 6,Nat.mod_lt _ (by decide)⟩) 36
theorem packed_or (f g : Fin 6 → Fin 6 → Bool) :
  packed (fun r c => f r c || g r c) = packed f ||| packed g := by
 apply Nat.eq_of_testBit_eq
 intro i
 simp only [packed,Nat.testBit_or,bits_test]
 cases decide (i < 36) <;> simp
theorem packed_and (f g : Fin 6 → Fin 6 → Bool) :
  packed (fun r c => f r c && g r c) = packed f &&& packed g := by
 apply Nat.eq_of_testBit_eq
 intro i
 simp only [packed,Nat.testBit_and,bits_test]
 cases decide (i < 36) <;> simp
theorem packed_zero : packed (fun _ _ => false) = 0 := by decide +kernel
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
def reading (w : Fin N) : Nat := packed (fun r c => D.value {K.row r,K.col c} w)
def raw (w : Fin N) : Nat := packed (fun r c => D.value {K.row r} w || D.value {K.col c} w)
theorem raw_reading (w : Fin N) : raw K w ||| reading K w = reading K w := by
 rw [raw,reading,←packed_or]
 congr 1
 funext r c
 have a : D.value {K.row r} w = true → D.value {K.row r,K.col c} w = true :=
  D.value_mono (by simp) w
 have b : D.value {K.col c} w = true → D.value {K.row r,K.col c} w = true :=
  D.value_mono (by simp) w
 cases h : D.value {K.row r} w <;> cases j : D.value {K.col c} w <;> simp_all
theorem raw_input {w : Fin N} (hw : w ∈ D.input) : raw K w = reading K w := by
 unfold raw reading
 congr 1
 funext r c
 simp [D.inputValue _ _ hw]
theorem output_raw : raw K S.output = 0 := by
 unfold raw
 convert packed_zero using 2
 funext r c
 simp [S.singletonFalse _ (K.wire_input _)]
theorem output_reading : reading K S.output = 19101242972 := by
 have eqn : (fun r c => D.value {K.row r,K.col c} S.output) =
   (fun r c => bitEdge r.val c.val) := by
  funext r c
  exact Bool.eq_iff_iff.mpr (K.table_agreement r c)
 rw [reading,eqn]
 decide +kernel
noncomputable def unoriented (w : Fin N) : Fin N × Fin N :=
 if h : w ∉ D.input then
  let ex := Finset.card_eq_two.mp (D.parentsCard w h)
  (ex.choose,ex.choose_spec.choose)
 else (w,w)
theorem unoriented_parents {w : Fin N} (hw : w ∉ D.input) :
  D.parents w = {(unoriented (D:=D) w).1,(unoriented (D:=D) w).2} := by
 simpa [unoriented,hw] using ((Finset.card_eq_two.mp (D.parentsCard w hw)).choose_spec.choose_spec).2
noncomputable def sides (w : Fin N) : Fin N × Fin N :=
 let p := unoriented (D:=D) w
 if raw K p.1 ≤ raw K p.2 then p else (p.2,p.1)
theorem sides_parents {w : Fin N} (hw : w ∉ D.input) :
  D.parents w = {(sides K w).1,(sides K w).2} := by
 by_cases h : raw K (unoriented (D:=D) w).1 ≤ raw K (unoriented (D:=D) w).2
 ·simpa [sides,h] using unoriented_parents (D:=D) hw
 ·simpa [sides,h,Finset.pair_comm] using unoriented_parents (D:=D) hw
theorem sides_sorted (w : Fin N) : raw K (sides K w).1 ≤ raw K (sides K w).2 := by
 by_cases h : raw K (unoriented (D:=D) w).1 ≤ raw K (unoriented (D:=D) w).2
 ·simpa [sides,h] using h
 ·simpa [sides,h] using le_of_not_ge h
noncomputable def pairWord (w : Fin N) : Pair := (raw K (sides K w).1,raw K (sides K w).2)
theorem op_value {w : Fin N} (hw : w ∉ D.input) (P : Finset (Fin N)) :
  D.value P w = if D.isOr w then D.value P (sides K w).1 || D.value P (sides K w).2
   else D.value P (sides K w).1 && D.value P (sides K w).2 := by
 rw [D.gateValue P w hw,sides_parents K hw]
 cases D.isOr w <;> simp
theorem reading_gate {w : Fin N} (hw : w ∉ D.input) :
  reading K w = if D.isOr w then reading K (sides K w).1 ||| reading K (sides K w).2
   else reading K (sides K w).1 &&& reading K (sides K w).2 := by
 cases form : D.isOr w
 ·change reading K w = reading K _ &&& reading K _
  simp only [reading,←packed_and]
  apply congrArg packed
  funext r c
  simpa only [form,Bool.false_eq_true,ite_false] using op_value K hw {K.row r,K.col c}
 ·change reading K w = reading K _ ||| reading K _
  simp only [reading,←packed_or]
  apply congrArg packed
  funext r c
  simpa only [form,ite_true] using op_value K hw {K.row r,K.col c}
theorem raw_or {w : Fin N} (hw : w ∉ D.input) (isOr : D.isOr w = true) :
  raw K w = raw K (sides K w).1 ||| raw K (sides K w).2 := by
 simp only [raw,←packed_or]
 congr 1
 funext r c
 simp only [op_value K hw,isOr,ite_true]
 ac_rfl
end Board124577ProducerWires
namespace Board124577Endpoints
open SparseFoundation.Group4.Fanout
open Finset
open scoped BigOperators
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
theorem joinsAndBoundary (T : Finset (Fin N)) {slack : Nat} (spends : S.excess ≤ T.card + slack)
  (branch : ∀ w ∈ T,2 ≤ D.outdeg w) {x : Fin N} (hx : x ∈ D.input)
  (J : Finset (Fin N)) (joins : ∀ w ∈ J,w ∈ (S.active x).erase x ∧
   2 ≤ (D.parents w ∩ S.active x).card) :
  (leaving D.parents (S.active x)).card + J.card ≤ 1 + (S.active x ∩ T).card + slack := by
 classical
 let A := S.active x
 let L := leaving D.parents A
 have memL (v : Fin N) : v ∈ L ↔ v ∉ A ∧ ∃ q ∈ A,q ∈ D.parents v := by simp [L,leaving]
 have root : x ∈ A := by simp [A,OrderedCircuit.Sparse.active,D.inputValue _ _ hx]
 have tally := sum_le_sum (s := (univ : Finset (Fin N)))
  (f := fun v => (if v ∈ A.erase x then 1 else 0) + (if v ∈ J then 1 else 0) +
    (if v ∈ L then 1 else 0)) (g := fun v => (D.parents v ∩ A).card) (by
   intro v _
   by_cases hv : v ∈ A.erase x
   ·have va := mem_of_mem_erase hv
    have notL : v ∉ L := fun h => ((memL v).mp h).1 va
    by_cases j : v ∈ J
    ·simpa [hv,j,notL] using (joins v j).2
    ·have pos := Finset.card_pos.mpr (S.active_parent hx v va (ne_of_mem_erase hv))
     simpa [hv,j,notL] using pos
   ·have nj : v ∉ J := fun j => hv (joins v j).1
    by_cases lv : v ∈ L
    ·obtain ⟨a,ha,hp⟩ := ((memL v).mp lv).2
     have pos : 0 < (D.parents v ∩ A).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨hp,ha⟩⟩
     simpa [hv,nj,lv] using pos
    ·simp [hv,nj,lv])
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem root] at tally
 rw [← sum_uses D.parents A] at tally
 change _ ≤ ∑ w ∈ A,D.outdeg w at tally
 have globalSplit := OrderedCircuit.Sparse.split_excess (D := D) univ T branch
 rw [univ_inter] at globalSplit
 change S.excess = _ at globalSplit
 have localSplit := OrderedCircuit.Sparse.split_excess (D := D) A T branch
 have fees := sum_le_sum_of_subset (f := OrderedCircuit.Sparse.otherExcess D T) (subset_univ A)
 have total : (∑ w ∈ A,D.outdeg w) ≤ A.card + (A ∩ T).card + slack := by
  have le : (∑ w ∈ A,D.outdeg w) ≤ ∑ w ∈ A,(1 + (D.outdeg w - 1)) := by
   exact sum_le_sum (fun w _ => by omega)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at le
  omega
 have nonempty : 0 < A.card := card_pos.mpr ⟨x,root⟩
 change L.card + J.card ≤ 1 + (A ∩ T).card + slack
 omega
theorem singletonHeredity {x y a h : Fin N} (trigger : D.value {y} (D.endWire x) = true)
  (parent : a ∈ D.parents h) (isAnd : D.isOr h = false)
  (active : D.value {x} a = true) : D.value {y} a = true := by
 classical
 by_cases path : D.orPath x a
 ·rcases D.end_or_follow (D.end_spec x) a path with eq | ⟨b,hb⟩
  ·rwa [eq]
  ·have hb' := D.unique_user hb.1 parent
   have impossible := hb.2
   rw [← hb',isAnd] at impossible
   contradiction
 ·have sup : ({x} : Finset (Fin N)) ⊆ {x,y} := by simp
  have sup' : ({y} : Finset (Fin N)) ⊆ {x,y} := by simp
  have eq : D.value {x,y} (D.endWire x) = D.value {y} (D.endWire x) := by
   rw [D.value_mono sup' _ trigger,trigger]
  have same := D.stable_off_end (P := {x,y}) (Q := {y}) (D.end_spec x)
   (fun z _ ne => by simp [ne]) eq path
  exact same ▸ D.value_mono sup _ active
end Board124577Endpoints
namespace Board124577ProducerWires
open SparseFoundation.Group4.Fanout
open SparseFoundation.Group4.Finite
open Board124577Screen.Target Board124577Endpoints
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
 ·apply singletonHeredity (D:=D) (x:=K.wire i) (y:=K.numbered.classWire (K.classIndex i)) _ parent isAnd
  rw [←ends]
  exact S.own_end (K.numbered.classWire_raw _)
 ·apply singletonHeredity (D:=D) (x:=K.numbered.classWire (K.classIndex i)) (y:=K.wire i) _ parent isAnd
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
end Board124577ProducerWires
namespace Board124577ProducerOrders
end Board124577ProducerOrders
namespace Board124577ProducerOrders
inductive Follows : List Pair → List Nat → List Nat → Prop where
 | done {ws} : Follows [] ws ws
 | next {more ws out a b u v} : Closure ws u → Closure ws v →
   Follows more (((a ||| u) &&& (b ||| v))::ws) out → Follows ((a,b)::more) ws out
theorem Follows.append {xs ys s h f} (l : Follows xs s h) (r : Follows ys h f) :
  Follows (xs ++ ys) s f := by
 induction l with
 | done => exact r
 | next hu hv _ ih => exact .next hu hv (ih r)
theorem Generated.forward {ps ws} (g : Generated ps ws) : Follows ps.reverse [] ws := by
 induction g with
 | nil => exact .done
 | gate _ hu hv ih =>
  rw [List.reverse_cons]
  exact ih.append (.next hu hv .done)
def aliasPairs (ws : List Nat) : List Pair := ws.map fun w => (w,w)
theorem aliasesGenerated (ws : List Nat) : Generated (aliasPairs ws) ws := by
 induction ws with
 | nil => exact .nil
 | cons w tail ih =>
  have h := Generated.gate (a:=w) (b:=w) ih .zero .zero
  simpa [aliasPairs] using h
theorem Follows.toGenerated {todo hist final} (h : Follows todo hist final) {prev}
  (gp : Generated prev hist) : Generated (todo.reverse ++ prev) final := by
 induction h generalizing prev with
 | done => simpa using gp
 | next hu hv _ ih =>
  rw [List.reverse_cons,List.append_assoc,List.singleton_append]
  exact ih (.gate gp hu hv)
def closedPool (ws pool : List Nat) : Bool :=
 pool.contains 0 && (ws.all pool.contains) &&
  pool.all fun x => pool.all fun y => pool.contains (x ||| y) && pool.contains (x &&& y)
theorem closureInPool {ws pool w} (yes : closedPool ws pool = true) (h : Closure ws w) : w ∈ pool := by
 simp only [closedPool,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at yes
 induction h with
 | zero => exact yes.1.1
 | prev h => exact yes.1.2 _ h
 | join _ _ hx hy => exact (yes.2 _ hx _ hy).1
 | meet _ _ hx hy => exact (yes.2 _ hx _ hy).2
def historyPool : List Nat → List Nat
 | [] => [0]
 | x::ws =>
  let prior := historyPool ws
  (prior.flatMap fun a => (a ||| x) :: prior.map (fun b => a ||| (x &&& b))).eraseDups
def suggested (todo : List Pair) (ws tags : List Nat) : Bool :=
 tags.any fun t => tagCheck (todo.reverse ++ aliasPairs ws) t
theorem suggestion_excludes {todo ws final} (h : Follows todo ws final) {tags : List Nat}
  (yes : suggested todo ws tags = true) : ¬ Closure final 19101242972 := by
 obtain ⟨t,_,ok⟩ := List.any_eq_true.mp yes
 exact tag_excludes ok (h.toGenerated (aliasesGenerated _))
def bitAt (w v : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight w v) 1) 1
theorem bitAt_eq (w v : Nat) : bitAt w v = w.testBit v := by
 have e : Nat.land (Nat.shiftRight w v) 1 = (w >>> v) % 2 := Nat.and_one_is_mod (w >>> v)
 unfold bitAt
 rw [e,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
 apply Bool.eq_iff_iff.mpr
 simp
theorem nat_beq (a b : Nat) : (a == b) = Nat.beq a b := by
 apply Bool.eq_iff_iff.mpr
 rw [beq_iff_eq,Nat.beq_eq]
def hasWord : List Nat → Nat → Bool
 | [],_ => false
 | a::as,w => match Nat.beq w a with
  | true => true
  | false => hasWord as w
theorem hasWord_eq (as : List Nat) (w : Nat) : hasWord as w = as.contains w := by
 induction as with
 | nil => rfl
 | cons a as ih =>
  rw [hasWord,List.contains_cons,nat_beq,ih]
  cases Nat.beq w a <;> rfl
def lone : List Nat → List Nat
 | [] => []
 | a::as => match hasWord as a with
  | true => lone as
  | false => a::lone as
theorem lone_eq (as : List Nat) : lone as = as.dedup := by
 induction as with
 | nil => rfl
 | cons a as ih =>
  rw [lone,hasWord_eq,ih]
  cases h : as.contains a
  ·have no : a ∉ as := fun m => by rw [List.contains_iff_mem.mpr m] at h; exact Bool.noConfusion h
   exact (List.dedup_cons_of_notMem no).symm
  ·exact (List.dedup_cons_of_mem (List.contains_iff_mem.mp h)).symm
theorem mem_lone {as : List Nat} {a : Nat} : a ∈ lone as ↔ a ∈ as := by
 rw [lone_eq]; exact List.mem_dedup
theorem closure_split {ws : List Nat} {z v : Nat} (h : Closure (z::ws) v) :
  ∃ a b,Closure ws a ∧ Closure ws b ∧ (v = a ||| (z &&& b) ∨ v = a ||| z) := by
 induction h with
 | zero => exact ⟨0,0,.zero,.zero,Or.inl (by simp)⟩
 | prev mem =>
  rcases List.mem_cons.mp mem with rfl | old
  ·exact ⟨0,0,.zero,.zero,Or.inr (by simp)⟩
  ·exact ⟨_,0,.prev old,.zero,Or.inl (by simp)⟩
 | join _ _ ih jh =>
  obtain ⟨a,b,ha,hb,e⟩ := ih
  obtain ⟨c,d,hc,hd,f⟩ := jh
  refine ⟨a ||| c,b ||| d,.join ha hc,.join hb hd,?_⟩
  rcases e with rfl | rfl <;> rcases f with rfl | rfl
  ·left; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or,Nat.testBit_and]
   cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> cases z.testBit i <;> rfl
  all_goals
   right; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or,Nat.testBit_and]
   cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> cases z.testBit i <;> rfl
 | meet _ _ ih jh =>
  obtain ⟨a,b,ha,hb,e⟩ := ih
  obtain ⟨c,d,hc,hd,f⟩ := jh
  rcases e with rfl | rfl <;> rcases f with rfl | rfl
  ·refine ⟨a &&& c,(a &&& d) ||| ((c &&& b) ||| (b &&& d)),.meet ha hc,
    .join (.meet ha hd) (.join (.meet hc hb) (.meet hb hd)),Or.inl ?_⟩
   apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or,Nat.testBit_and]
   cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> cases z.testBit i <;> rfl
  ·refine ⟨a &&& c,a ||| ((c &&& b) ||| b),.meet ha hc,.join ha (.join (.meet hc hb) hb),Or.inl ?_⟩
   apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or,Nat.testBit_and]
   cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases z.testBit i <;> rfl
  ·refine ⟨a &&& c,c ||| ((a &&& d) ||| d),.meet ha hc,.join hc (.join (.meet ha hd) hd),Or.inl ?_⟩
   apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or,Nat.testBit_and]
   cases a.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> cases z.testBit i <;> rfl
  ·refine ⟨a &&& c,0,.meet ha hc,.zero,Or.inr ?_⟩
   apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or,Nat.testBit_and]
   cases a.testBit i <;> cases c.testBit i <;> cases z.testBit i <;> rfl
def spread (pool : List Nat) (z : Nat) : List Nat :=
 lone (pool.flatMap fun a => Nat.lor a z :: pool.map fun b => Nat.lor a (Nat.land z b))
theorem spread_holds {ws pool : List Nat} {z : Nat} (good : ∀ v,Closure ws v → v ∈ pool) (v : Nat)
  (h : Closure (z::ws) v) : v ∈ spread pool z := by
 obtain ⟨a,b,ha,hb,e⟩ := closure_split h
 apply mem_lone.mpr
 apply List.mem_flatMap.mpr
 refine ⟨a,good a ha,?_⟩
 rcases e with rfl | rfl
 ·exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b,good b hb,rfl⟩)
 ·exact List.mem_cons_self
def live (m : Nat) : Bool := match Nat.beq (Nat.land m 49618233763) 0 with
 | true => false
 | false => true
theorem live_iff {m : Nat} (yes : live m = true) :
  ∃ n,m.testBit n = true ∧ Nat.testBit 19101242972 n = false := by
 by_contra none
 have e : Nat.land m 49618233763 = 0 := Nat.eq_of_testBit_eq fun i => by
  change (m &&& 49618233763).testBit i = _
  rw [Nat.zero_testBit,Nat.testBit_and]
  cases c : m.testBit i
  ·rfl
  ·cases d : Nat.testBit 19101242972 i
   ·exact absurd ⟨i,c,d⟩ none
   ·have z : (49618233763 &&& 19101242972 : Nat).testBit i = false := by
     rw [show (49618233763 &&& 19101242972 : Nat) = 0 by decide]; exact Nat.zero_testBit i
    rw [Nat.testBit_and,d,Bool.and_true] at z
    rw [z]; rfl
 unfold live at yes
 rw [e] at yes
 exact absurd yes Bool.false_ne_true
def outlasts (p : Nat) : List Pair → Bool → Nat → Bool
 | [],_,m => live m
 | q::t,was,m => match bitAt q.1 p with
  | true => match bitAt q.2 p with
   | true => outlasts p t true (Nat.land (Nat.land m q.1) q.2)
   | false => match was with
    | true => outlasts p t true (Nat.land m q.1)
    | false => outlasts p t false m
  | false => match bitAt q.2 p with
   | true => match was with
    | true => outlasts p t true (Nat.land m q.2)
    | false => outlasts p t false m
   | false => outlasts p t was m
def Probes (ws : List Nat) (e : Nat × Bool × Nat) : Prop :=
 Nat.testBit 19101242972 e.1 = true ∧ (∀ n,e.2.2.testBit n = true → ∀ w ∈ ws,w.testBit e.1 = true → w.testBit n = true) ∧
  ((∃ w ∈ ws,w.testBit e.1 = true) → e.2.1 = true)
theorem closure_on {ws : List Nat} {p v : Nat} (h : Closure ws v) (on : v.testBit p = true) : ∃ w ∈ ws,w.testBit p = true := by
 induction h with
 | zero => simp at on
 | prev mem => exact ⟨_,mem,on⟩
 | join _ _ ih jh =>
  rw [Nat.testBit_or,Bool.or_eq_true] at on
  exact on.elim ih jh
 | meet _ _ ih jh =>
  rw [Nat.testBit_and,Bool.and_eq_true] at on
  exact ih on.1
theorem probes_next {ws : List Nat} {p a b u v m M : Nat} {was now : Bool} (inv : Probes ws (p,was,m))
  (hu : Closure ws u) (hv : Closure ws v)
  (sub : ∀ n,M.testBit n = true → m.testBit n = true ∧ (now = true →
   (a.testBit p = true → a.testBit n = true) ∧ (b.testBit p = true → b.testBit n = true)))
  (flag : now = (was || (a.testBit p && b.testBit p))) : Probes (((a ||| u) &&& (b ||| v))::ws) (p,now,M) := by
 obtain ⟨pos,bits,mark⟩ := inv
 have lit : ((a ||| u) &&& (b ||| v)).testBit p = true → now = true := by
  intro on
  rw [flag]
  cases w : was
  ·have off (x : Nat) (hx : Closure ws x) : x.testBit p = false := by
    cases c : x.testBit p
    ·rfl
    ·have := mark (closure_on hx c); rw [w] at this; exact this.symm
   rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_or,off u hu,off v hv,Bool.or_false,Bool.or_false] at on
   exact on
  ·rfl
 refine ⟨pos,?_,?_⟩
 ·intro n hn
  obtain ⟨old,step⟩ := sub n hn
  have all := bits n old
  intro w hw on
  rcases List.mem_cons.mp hw with rfl | hw
  ·obtain ⟨ka,kb⟩ := step (lit on)
   have ku := hu.monoAt (p := p) (n := n) all
   have kv := hv.monoAt (p := p) (n := n) all
   rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true] at on ⊢
   exact ⟨on.1.imp ka ku,on.2.imp kb kv⟩
  ·exact all w hw on
 ·rintro ⟨w,hw,on⟩
  rcases List.mem_cons.mp hw with rfl | hw
  ·exact lit on
  ·have := mark ⟨w,hw,on⟩
   change was = true at this
   change now = true
   rw [flag,this]; rfl
theorem outlasts_excludes {todo : List Pair} {ws final : List Nat} (h : Follows todo ws final) {p m : Nat} {was : Bool}
  (inv : Probes ws (p,was,m)) (yes : outlasts p todo was m = true) : ¬ Closure final 19101242972 := by
 induction h generalizing was m with
 | done =>
  rw [outlasts] at yes
  obtain ⟨n,hn,neg⟩ := live_iff yes
  intro out
  have := out.monoAt (p := p) (n := n) (inv.2.1 n hn) inv.1
  rw [neg] at this
  exact Bool.noConfusion this
 | @next more ws out a b u v hu hv _ ih =>
  rw [outlasts.eq_def] at yes
  simp only [bitAt_eq] at yes
  have both (x y n : Nat) (h : (Nat.land x y).testBit n = true) : x.testBit n = true ∧ y.testBit n = true := by
   change (x &&& y).testBit n = true at h
   rwa [Nat.testBit_and,Bool.and_eq_true] at h
  cases ha : a.testBit p <;> cases hb : b.testBit p <;> rw [ha] at yes <;> simp only [hb] at yes
  ·exact ih (probes_next inv hu hv (fun n hn => ⟨hn,fun _ => by simp [ha,hb]⟩) (by simp [ha])) yes
  ·cases was
   ·exact ih (probes_next inv hu hv (fun n hn => ⟨hn,fun c => absurd c Bool.false_ne_true⟩) (by simp [ha])) yes
   ·exact ih (probes_next inv hu hv (fun n hn => ⟨(both _ _ n hn).1,fun _ => ⟨by simp [ha],fun _ => (both _ _ n hn).2⟩⟩) (by simp)) yes
  ·cases was
   ·exact ih (probes_next inv hu hv (fun n hn => ⟨hn,fun c => absurd c Bool.false_ne_true⟩) (by simp [hb])) yes
   ·exact ih (probes_next inv hu hv (fun n hn => ⟨(both _ _ n hn).1,fun _ => ⟨fun _ => (both _ _ n hn).2,by simp [hb]⟩⟩) (by simp)) yes
  ·exact ih (probes_next inv hu hv (fun n hn => ⟨(both _ _ n (both _ _ n hn).1).1,fun _ =>
    ⟨fun _ => (both _ _ n (both _ _ n hn).1).2,fun _ => (both _ _ n hn).2⟩⟩) (by simp [ha,hb])) yes
def advance (z : Nat) : List (Nat × Bool × Nat) → List (Nat × Bool × Nat)
 | [] => []
 | e::es => match bitAt z e.1 with
  | true => match live (Nat.land e.2.2 z) with
   | false => advance z es
   | true => (e.1,true,Nat.land e.2.2 z)::advance z es
  | false => e::advance z es
theorem advance_probes {ws : List Nat} {z : Nat} {st : List (Nat × Bool × Nat)}
  (inv : ∀ e ∈ st,Probes ws e ∧ live e.2.2 = true) : ∀ e ∈ advance z st,Probes (z::ws) e ∧ live e.2.2 = true := by
 induction st with
 | nil => intro e h; simp [advance] at h
 | cons s st ih =>
  have rest := ih fun e he => inv e (List.mem_cons_of_mem _ he)
  obtain ⟨⟨pos,bits,mark⟩,alive⟩ := inv s List.mem_cons_self
  intro e he
  rw [advance,bitAt_eq] at he
  cases on : z.testBit s.1
  ·rw [on] at he
   rcases List.mem_cons.mp he with rfl | he
   ·refine ⟨⟨pos,fun n hn w hw hp => ?_,fun ⟨w,hw,hp⟩ => ?_⟩,alive⟩
    ·rcases List.mem_cons.mp hw with rfl | hw
     ·rw [on] at hp; exact absurd hp Bool.false_ne_true
     ·exact bits n hn w hw hp
    ·rcases List.mem_cons.mp hw with rfl | hw
     ·rw [on] at hp; exact absurd hp Bool.false_ne_true
     ·exact mark ⟨w,hw,hp⟩
   ·exact rest e he
  ·rw [on] at he
   dsimp only at he
   cases ok : live (Nat.land s.2.2 z)
   ·rw [ok] at he; exact rest e he
   ·rw [ok] at he
    rcases List.mem_cons.mp he with rfl | he
    ·refine ⟨⟨pos,fun n hn w hw hp => ?_,fun _ => rfl⟩,ok⟩
     change (s.2.2 &&& z).testBit n = true at hn
     rw [Nat.testBit_and,Bool.and_eq_true] at hn
     rcases List.mem_cons.mp hw with rfl | hw
     ·exact hn.2
     ·exact bits n hn.1 w hw hp
    ·exact rest e he
def lift (a : Nat) : List (Nat × Bool × Nat) → Nat
 | [] => 0
 | e::es => match bitAt a e.1 with
  | true => lift a es
  | false => Nat.lor e.2.2 (lift a es)
theorem lift_below {ws : List Nat} {st : List (Nat × Bool × Nat)} {a u n : Nat} (inv : ∀ e ∈ st,Probes ws e)
  (hu : Closure ws u) (all : ∀ e ∈ st,(a ||| u).testBit e.1 = true)
  (hn : (Nat.lor a (lift a st)).testBit n = true) : (a ||| u).testBit n = true := by
 change (a ||| lift a st).testBit n = true at hn
 rw [Nat.testBit_or,Bool.or_eq_true] at hn ⊢
 rcases hn with h | h
 ·exact Or.inl h
 ·right
  induction st with
  | nil => simp [lift] at h
  | cons e st ih =>
   have rest := ih (fun f hf => inv f (List.mem_cons_of_mem _ hf)) (fun f hf => all f (List.mem_cons_of_mem _ hf))
   rw [lift,bitAt_eq] at h
   cases on : a.testBit e.1
   ·rw [on] at h
    change (e.2.2 ||| lift a st).testBit n = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    ·have up := all e List.mem_cons_self
     rw [Nat.testBit_or,on,Bool.false_or] at up
     exact hu.monoAt ((inv e List.mem_cons_self).2.1 n h) up
    ·exact rest h
   ·rw [on] at h; exact rest h
def lastStep (q : Pair) (st : List (Nat × Bool × Nat)) : Bool :=
 st.any fun e => live (Nat.land e.2.2 (Nat.land (Nat.lor q.1 (lift q.1 st)) (Nat.lor q.2 (lift q.2 st))))
theorem lastStep_excludes {ws : List Nat} {a b u v : Nat} {st : List (Nat × Bool × Nat)}
  (inv : ∀ e ∈ st,Probes ws e ∧ live e.2.2 = true) (hu : Closure ws u) (hv : Closure ws v)
  (yes : lastStep (a,b) st = true) : ¬ Closure (((a ||| u) &&& (b ||| v))::ws) 19101242972 := by
 have key : ∃ e ∈ st,∃ n,e.2.2.testBit n = true ∧ Nat.testBit 19101242972 n = false ∧
   (((a ||| u) &&& (b ||| v)).testBit e.1 = true → ((a ||| u) &&& (b ||| v)).testBit n = true) := by
  by_cases all : ∀ e ∈ st,((a ||| u) &&& (b ||| v)).testBit e.1 = true
  ·simp only [Nat.testBit_and,Bool.and_eq_true] at all
   obtain ⟨e,he,ok⟩ := List.any_eq_true.mp yes
   obtain ⟨n,hn,neg⟩ := live_iff ok
   change (e.2.2 &&& (Nat.lor a (lift a st) &&& Nat.lor b (lift b st))).testBit n = true at hn
   rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true] at hn
   refine ⟨e,he,n,hn.1,neg,fun _ => ?_⟩
   rw [Nat.testBit_and,Bool.and_eq_true]
   exact ⟨lift_below (fun e he => (inv e he).1) hu (fun e he => (all e he).1) hn.2.1,
    lift_below (fun e he => (inv e he).1) hv (fun e he => (all e he).2) hn.2.2⟩
  ·simp only [not_forall] at all
   obtain ⟨e,he,off⟩ := all
   obtain ⟨n,hn,neg⟩ := live_iff (inv e he).2
   exact ⟨e,he,n,hn,neg,fun on => absurd on off⟩
 obtain ⟨e,he,n,hn,neg,step⟩ := key
 intro out
 have := out.monoAt (p := e.1) (n := n) (fun w hw => by
  rcases List.mem_cons.mp hw with rfl | hw
  ·exact step
  ·exact (inv e he).1.2.1 n hn w hw) (inv e he).1.1
 rw [neg] at this
 exact Bool.noConfusion this
def swift : List Pair → List Nat → List (Nat × Bool × Nat) → Bool
 | [],_,st => st.any fun e => outlasts e.1 [] e.2.1 e.2.2
 | q::t,pool,st => match st.any fun e => outlasts e.1 (q::t) e.2.1 e.2.2 with
  | true => true
  | false => match t with
   | [] => lastStep q st
   | _::_ => (lone (pool.map (Nat.lor q.1))).all fun x => (lone (pool.map (Nat.lor q.2))).all fun y =>
    swift t (spread pool (Nat.land x y)) (advance (Nat.land x y) st)
theorem swift_excludes {todo : List Pair} {ws final : List Nat} (h : Follows todo ws final) {pool : List Nat}
  {st : List (Nat × Bool × Nat)} (good : ∀ v,Closure ws v → v ∈ pool)
  (inv : ∀ e ∈ st,Probes ws e ∧ live e.2.2 = true)
  (yes : swift todo pool st = true) : ¬ Closure final 19101242972 := by
 induction h generalizing pool st with
 | done =>
  obtain ⟨e,he,ok⟩ := List.any_eq_true.mp yes
  exact outlasts_excludes .done (inv e he).1 ok
 | @next more ws out a b u v hu hv follow ih =>
  rw [swift.eq_def] at yes
  dsimp only at yes
  cases now : st.any fun e => outlasts e.1 ((a,b)::more) e.2.1 e.2.2
  ·rw [now] at yes
   cases more with
   | nil =>
    cases follow
    exact lastStep_excludes inv hu hv yes
   | cons r more =>
    have mx : a ||| u ∈ lone (pool.map (Nat.lor a)) := mem_lone.mpr (List.mem_map.mpr ⟨u,good u hu,rfl⟩)
    have my : b ||| v ∈ lone (pool.map (Nat.lor b)) := mem_lone.mpr (List.mem_map.mpr ⟨v,good v hv,rfl⟩)
    exact ih (spread_holds good) (advance_probes inv) (List.all_eq_true.mp (List.all_eq_true.mp yes _ mx) _ my)
  ·obtain ⟨e,he,ok⟩ := List.any_eq_true.mp now
   exact outlasts_excludes (.next hu hv follow) (inv e he).1 ok
theorem closure_empty {v : Nat} (h : Closure [] v) : v = 0 := by
 induction h with
 | zero => rfl
 | prev mem => simp at mem
 | join _ _ ih jh => rw [ih,jh]; rfl
 | meet _ _ ih jh => rw [ih,jh]; rfl
theorem probes_start {ps : List (Nat × Bool × Nat)}
  (ok : (ps.all fun e => Nat.testBit 19101242972 e.1 && live e.2.2) = true) :
  ∀ e ∈ ps,Probes [] e ∧ live e.2.2 = true := by
 intro e he
 obtain ⟨pos,alive⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok e he)
 exact ⟨⟨pos,fun n hn w hw => by simp at hw,fun ⟨w,hw,_⟩ => by simp at hw⟩,alive⟩
def probes : List (Nat × Bool × Nat) := [(30,false,68719476735),(34,false,68719476735),(9,false,68719476735),(2,false,68719476735),(25,false,68719476735),(18,false,68719476735)]
def famCheck (fam : List Pair) : Bool :=
 fam.permutations'.all fun order => swift order [0] probes
end Board124577ProducerOrders
namespace Board124577ProducerOrders
def familyBatch0 : List (List Pair) := [[(258048,34905260000),(258111,4363141380),(2130972737,68501372914),(26189071896,68191256575)],
[(258048,34905260000),(258111,30551164700),(2130972737,19645932690),(27917129305,68191256544)],
[(258111,4363141380),(2130972737,68501372914),(26189071896,68191256575),(34905133024,34905133024)],
[(258111,30541989660),(17464886288,36499357665),(27907167833,68225335266)],
[(258111,30551164700),(2130972737,19645932690),(27917129305,68191256544),(34905133024,34905133024)],
[(258111,30551164700),(2130976705,19645932690),(27917129305,68191256544)],
[(1057222656,54542729202),(1091039359,30551164700),(27279595097,68191256544)],
[(2130972737,68501372914),(4363145156,34905260031),(26189071896,68191256575),(34905258016,34905258016)],
[(2130972737,68501372914),(26189071896,68191256544),(34905260031,65447907324)],
[(2130976705,54542728370),(27917129305,67645738944),(30551164700,34905258047)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch0Passed : familyBatch0.all famCheck = true := by decide +kernel
def familyBatch1 : List (List Pair) := [[(0,258048),(262143,8726282760),(2130972737,68501372914),(21826979092,68191256575)],
[(0,258048),(2130972737,68501372914),(8726282760,34905260031),(21826979092,68191256575)],
[(0,262080),(258111,30551164700),(2130972737,68501372914),(26189071896,68191256544)],
[(0,34905258016),(2130972737,68501372914),(4363145156,34905260031),(26189071896,68191256575)],
[(4032,262080),(258111,4363141380),(2130972737,68501372914),(26189071896,68191256575)],
[(4032,27917129305),(258111,30551164700),(2130972737,19646117010),(27917129305,68191127584)],
[(258048,258048),(262143,4363145156),(2130972737,68501372914),(26189071896,68191256575)],
[(258111,30551164700),(2131226689,19645932690),(27917129305,68191256544)],
[(258111,30551166940),(2130972737,19645932690),(27917129305,68191256544)],
[(262143,30551166940),(2130972737,68501372914),(26189231640,68191256544)],
[(2130972737,68501372914),(26189071896,68191129568),(34905260031,65447907324)],
[(2130972737,68501372914),(26189071896,68191256544),(30551164700,34905258047),(34905258016,34905258016)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch1Passed : familyBatch1.all famCheck = true := by decide +kernel
def familyBatch2 : List (List Pair) := [[(0,34905258016),(2130972737,68501372914),(26189071896,68191256544),(30551164700,34905258047)],
[(258048,258048),(258111,4363141380),(2130972737,68501372914),(26189071896,68191256575)],
[(258048,258048),(258111,30551164700),(2130972737,19645932690),(27917129305,68191256544)],
[(258048,262080),(258111,30551164700),(2130972737,68501372914),(26189231640,68191256544)],
[(258111,30551164700),(2130972737,19646117010),(27917129305,68191129568),(34905133024,34905133024)],
[(258111,30551164700),(2130972737,68501372914),(26189071896,68191256544),(34905260000,34905260000)],
[(258111,30551164700),(2130976705,19646117010),(27917129305,68191129568)],
[(258111,30551164700),(2131226689,19646117010),(27917129305,68191256544)],
[(258111,30551164700),(27917129305,68191129568),(36499234785,54542729202)],
[(262143,4363145156),(2130972737,68501372914),(26189071896,68191256575)],
[(2130972737,68501372914),(4363145156,34905260031),(26189071896,68191256575)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch2Passed : familyBatch2.all famCheck = true := by decide +kernel
def familyBatch3 : List (List Pair) := [[(0,4032),(258111,30551164700),(2130972737,68501372914),(26189231640,68191256544)],
[(0,4032),(2130972737,19645932690),(27917129305,68191256544),(30551164700,34905258047)],
[(0,4032),(2130972737,68501372914),(4363141380,34905258047),(26189071896,68191256575)],
[(4032,27279595097),(2130972737,54542728370),(27279595097,67645734912),(30551164700,34905258047)],
[(4032,27917129305),(2130972737,54542728370),(27917129305,67645734912),(30551164700,34905258047)],
[(258111,4363141380),(2130972737,68501372914),(26189071896,68191256575)],
[(258111,30551164700),(2130972737,19645932690),(27917129305,68191256544)],
[(258111,30551166940),(2130972737,19646117010),(27917129305,68191129568)],
[(2130972737,54542728370),(27279595097,67645738944),(30551164700,34905258047)],
[(2130972737,54542728370),(27917129305,67645738944),(30551164700,34905258047)],
[(2130972737,68501372914),(26189071896,68191256544),(30551164700,34905258047)],
[(17464886288,38647365603),(27907167833,68225335266),(30541989660,34905258047)],
[(27917129305,68191256544),(30551164700,34905258047),(36499355745,54542729202)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch3Passed : familyBatch3.all famCheck = true := by decide +kernel
def familyBatch4 : List (List Pair) := [[(258048,34905260000),(258111,30551164700),(2130972737,68501372914),(26189071896,68191256544)],
[(258111,30541989660),(17465078800,36499357665),(27907167833,68225335266)],
[(258111,30551164700),(2130972737,19645932690),(27917129305,34905133024),(27917129305,67645992960)],
[(258111,30551164700),(2130972737,19646117010),(27917129305,68191256544)],
[(258111,30551164700),(2130972737,19646117010),(27917284953,68191256544)],
[(258111,30551164700),(2130972737,68501372914),(26189071896,68191256544),(34905133024,34905133024)],
[(27917129305,68191256544),(30551164700,34905258047),(36499357665,54542729202)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch4Passed : familyBatch4.all famCheck = true := by decide +kernel
def familyBatch5 : List (List Pair) := [[(258048,258048),(2130972737,68501372914),(26189071896,68191256575),(34905260031,39268274148)],
[(258111,30551164700),(2130972737,19646117010),(27917129305,68191129568)],
[(258111,30551164700),(2130972737,54542675954),(27279595097,68191256544)],
[(258111,30551164700),(2130972737,54542675954),(27917129305,68191256544)],
[(258111,30551164700),(2130972737,68501372914),(26189071896,68191129568),(34905133024,34905133024)],
[(258111,30551166940),(2130972737,68501372914),(26189071896,68191256544)],
[(262143,30551166940),(2130972737,19645932690),(27917129305,68191256544)],
[(2130972737,19645932690),(27917129305,68191256544),(30551164700,34905258047),(34905258016,34905260000)],
[(2130972737,19645932690),(27917129305,68191256544),(30551166940,34905260031)],
[(2130972737,68501372914),(4363141380,34905258047),(26189071896,68191256575),(34905258016,34905260000)],
[(2130972737,68501372914),(4363141380,34905260031),(26189071896,68191256575),(34905258016,34905258016)],
[(2130972737,68501372914),(30551164700,34905258047),(34905260000,34905260000),(61085843000,68191256544)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch5Passed : familyBatch5.all famCheck = true := by decide +kernel
def familyBatch6 : List (List Pair) := [[(0,34905258016),(2130972737,68501372914),(4363141380,34905260031),(26189071896,68191256575)],
[(0,34905260000),(258111,30551164700),(2130972737,68501372914),(26189231640,68191256544)],
[(0,34905260000),(2130972737,19645932690),(27917129305,68191256544),(30551164700,34905258047)],
[(0,34905260000),(2130972737,68501372914),(4363141380,34905258047),(26189071896,68191256575)],
[(258048,258048),(258111,30551164700),(2130972737,68501372914),(26189071896,68191256544)],
[(258048,258048),(262143,4363141380),(2130972737,68501372914),(26189071896,68191256575)],
[(258048,258048),(2130972737,68501372914),(4363141380,34905260031),(26189071896,68191256575)],
[(258048,262080),(258111,4363141380),(2130972737,68501372914),(26189071896,68191256575)],
[(258048,262080),(258111,30551164700),(2130972737,19645932690),(27917129305,68191256544)],
[(258111,30551164700),(262080,262080),(2130972737,68501372914),(26189231640,68191256544)],
[(258111,30551166940),(2130972737,68501372914),(26189071896,68191129568)],
[(1057222656,54539321330),(1091039359,30551164700),(27279595097,68191256544)],
[(2130972737,68501372914),(26189071896,68191256575),(34905260031,39268274148)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch6Passed : familyBatch6.all famCheck = true := by decide +kernel
def familyBatch7 : List (List Pair) := [[(0,4032),(258111,4363141380),(2130972737,68501372914),(26189071896,68191256575)],
[(0,4032),(258111,30551164700),(2130972737,19645932690),(27917129305,68191256544)],
[(0,4032),(2130972737,54542728370),(27279595097,67645738944),(30551164700,34905258047)],
[(0,4032),(2130972737,54542728370),(27917129305,67645738944),(30551164700,34905258047)],
[(0,4032),(2130972737,68501372914),(26189071896,68191256544),(30551164700,34905258047)],
[(0,34905133024),(258111,30551164700),(2130972737,68501372914),(26189231640,68191256544)],
[(4032,4032),(258111,30551164700),(2130972737,68501372914),(26189231640,68191256544)],
[(4032,4032),(2130972737,19645932690),(27917129305,68191256544),(30551164700,34905258047)],
[(4032,4032),(2130972737,68501372914),(4363141380,34905258047),(26189071896,68191256575)],
[(258111,30551164700),(2130972737,68501372914),(26189071896,68191256544)],
[(262143,4363141380),(2130972737,68501372914),(26189071896,68191256575)],
[(262143,30551166940),(2130972737,19646117010),(27917129305,68191129568)],
[(2130972737,54542729202),(30551164700,34905258047),(62176362105,68191256544)],
[(2130972737,68501372914),(4363141380,34905260031),(26189071896,68191256575)],
[(2130976705,19645935570),(27917129305,68191256544),(30551164700,34905258047)],
[(2181820607,30541989660),(17464886288,36499234785),(27907167833,68225335266)],
[(27917129305,68191256544),(30551164700,34905258047),(36499355745,54542728370)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch7Passed : familyBatch7.all famCheck = true := by decide +kernel
def familyBatch8 : List (List Pair) := [[(0,258048),(258111,30551164700),(2130972737,68501372914),(26189231640,68191256544)],
[(258111,30551164700),(2130972737,68501372914),(26189071896,68191129568)],
[(258111,30551164700),(19645932690,36499234785),(27917129305,68191256544)],
[(258111,30551164700),(27917129305,68191256544),(36499357665,54542729202)],
[(2130972737,68501372914),(30551164700,34905258047),(34905258016,34905258016),(61085843000,68191256544)],
[(27917129305,68191256544),(30551164700,34905258047),(36499357665,54542728370)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch8Passed : familyBatch8.all famCheck = true := by decide +kernel
def familyBatch9 : List (List Pair) := [[(0,4032),(258111,30551164700),(2130972737,19646117010),(27917129305,68191129568)],
[(0,34905258016),(2130972737,68501372914),(30551164700,34905258047),(61085843000,68191256544)],
[(258111,30551164700),(262080,27917129305),(2130972737,19645932690),(27917129305,68191127584)],
[(262143,30551166940),(2130972737,68501372914),(26189071896,68191256544)],
[(2130972737,19645932690),(27917129305,34905260000),(27917129305,67645734912),(30551164700,34905258047)],
[(2130972737,54542728370),(27279595097,67645738944),(30551166940,34905260031)],
[(2130972737,54542728370),(27917129305,67645738944),(30551166940,34905260031)],
[(2130972737,68501372914),(8726282760,34905260031),(21826979092,68191256575),(34905258016,34905258016)],
[(2130972737,68501372914),(26189071896,68191256544),(30551164700,34905258047),(34905258016,34905260000)],
[(2130972737,68501372914),(26189071896,68191256544),(30551166940,34905260031)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch9Passed : familyBatch9.all famCheck = true := by decide +kernel
def familyBatch10 : List (List Pair) := [[(0,34905258016),(2130972737,68501372914),(8726282760,34905260031),(21826979092,68191256575)],
[(0,34905260000),(258111,4363141380),(2130972737,68501372914),(26189071896,68191256575)],
[(0,34905260000),(258111,30551164700),(2130972737,19645932690),(27917129305,68191256544)],
[(0,34905260000),(2130972737,68501372914),(26189071896,68191256544),(30551164700,34905258047)],
[(4032,34905260000),(2130972737,68501372914),(4363141380,34905258047),(26189071896,68191256575)],
[(258048,258048),(262143,8726282760),(2130972737,68501372914),(21826979092,68191256575)],
[(258048,258048),(2130972737,68501372914),(8726282760,34905260031),(21826979092,68191256575)],
[(258048,262080),(258111,30551164700),(2130972737,68501372914),(26189071896,68191256544)],
[(258111,4363141380),(262080,262080),(2130972737,68501372914),(26189071896,68191256575)],
[(258111,30551164700),(262080,262080),(2130972737,19645932690),(27917129305,68191256544)],
[(258111,30551164700),(2131230657,19646119890),(27917129305,68191256544)],
[(258111,30551164700),(19646117010,36499234785),(27917129305,68191129568)],
[(258111,30551164700),(27917129305,68191256544),(36499234785,54542675954)],
[(262143,30551166940),(2130972737,68501372914),(26189071896,68191129568)],
[(1056964608,54542728370),(27279595097,68191256544),(30551164700,35996039295)],
[(2130972737,19645935570),(27917129305,68191256544),(30551164700,34905258047)],
[(2130972737,68501372914),(26189071896,67645738944),(30551164700,34905258047)],
[(2130972737,68501372914),(30551164700,34905258047),(61085843000,68191256544)],
[(19645932690,36499355745),(27917129305,68191256544),(30551164700,34905258047)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch10Passed : familyBatch10.all famCheck = true := by decide +kernel
def familyBatch11 : List (List Pair) := [[(0,4032),(258111,30551164700),(2130972737,68501372914),(26189071896,68191256544)],
[(0,258048),(262143,4363145156),(2130972737,68501372914),(26189071896,68191256575)],
[(0,34905133024),(258111,4363141380),(2130972737,68501372914),(26189071896,68191256575)],
[(0,34905133024),(258111,30551164700),(2130972737,19645932690),(27917129305,68191256544)],
[(4032,4032),(258111,4363141380),(2130972737,68501372914),(26189071896,68191256575)],
[(4032,4032),(258111,30551164700),(2130972737,19645932690),(27917129305,68191256544)],
[(4032,4032),(2130972737,54542728370),(27279595097,67645738944),(30551164700,34905258047)],
[(4032,4032),(2130972737,54542728370),(27917129305,67645738944),(30551164700,34905258047)],
[(4032,4032),(2130972737,68501372914),(26189071896,68191256544),(30551164700,34905258047)],
[(258111,30551164700),(2130976705,19645935570),(27917129305,68191256544)],
[(262143,8726282760),(2130972737,68501372914),(21826979092,68191256575)],
[(2130972737,54542728370),(30551164700,34905258047),(62176362105,68191256544)],
[(2130972737,54542729202),(27279595097,68191256544),(30551164700,34905258047)],
[(2130972737,54542729202),(27917129305,68191256544),(30551164700,34905258047)],
[(2130972737,54542729202),(30551164700,34905258047),(62277025401,68191256544)],
[(2130972737,68501372914),(8726282760,34905260031),(21826979092,68191256575)],
[(2130972737,68501372914),(26189231640,68191256544),(34905260031,65447907324)],
[(19645932690,36499357665),(27917129305,68191256544),(30551164700,34905258047)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch11Passed : familyBatch11.all famCheck = true := by decide +kernel
def familyBatch12 : List (List Pair) := [[(0,4032),(258111,30551164700),(2130972737,68501372914),(26189071896,68191129568)],
[(0,258048),(258111,4363141380),(2130972737,68501372914),(26189071896,68191256575)],
[(0,258048),(258111,30551164700),(2130972737,19645932690),(27917129305,68191256544)],
[(0,262080),(258111,30551164700),(2130972737,68501372914),(26189231640,68191256544)],
[(258111,30541989660),(17464886288,36499234785),(27907167833,68225335266)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch12Passed : familyBatch12.all famCheck = true := by decide +kernel
def familyBatch13 : List (List Pair) := [[(0,34905133024),(258111,30551164700),(2130972737,19646117010),(27917129305,68191129568)],
[(4032,4032),(258111,30551164700),(2130972737,19646117010),(27917129305,68191129568)],
[(258111,30551164700),(2130972737,19645932690),(27917129305,34905260000),(27917129305,67645734912)],
[(258111,30551164700),(2130972737,68501372914),(26189231640,68191256544),(34905260000,34905260000)],
[(258111,30551164700),(2130976705,19646119890),(27917129305,68191129568)],
[(258111,30551164700),(2131226689,19646119890),(27917129305,68191256544)],
[(258111,30551164700),(2131226689,54542729202),(27279595097,68191256544)],
[(258111,30551164700),(2131226689,54542729202),(27917129305,68191256544)],
[(2130972737,19645932690),(27917129305,68191256544),(30551164700,34905258047),(34905260000,34905260000)],
[(2130972737,68501372914),(4363141380,34905258047),(26189071896,68191256575),(34905260000,34905260000)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch13Passed : familyBatch13.all famCheck = true := by decide +kernel
def familyBatch14 : List (List Pair) := [[(0,4032),(2130972737,68501372914),(26189071896,67645738944),(30551164700,34905258047)],
[(0,4032),(2130972737,68501372914),(30551164700,34905258047),(61085843000,68191256544)],
[(0,34905260000),(258111,30551164700),(2130972737,68501372914),(26189071896,68191256544)],
[(4032,27917129305),(2130972737,19645932690),(27917129305,68191254560),(30551164700,34905258047)],
[(258111,30551164700),(262080,262080),(2130972737,68501372914),(26189071896,68191256544)],
[(258111,30551164700),(2130972737,19645935570),(27917129305,68191256544)],
[(17464886288,36499355745),(27907167833,68225335266),(30541989660,34905258047)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch14Passed : familyBatch14.all famCheck = true := by decide +kernel
def familyBatch15 : List (List Pair) := [[(0,258048),(2130972737,68501372914),(26189071896,68191256575),(34905260031,39268274148)],
[(0,34905133024),(258111,30551164700),(2130972737,68501372914),(26189071896,68191256544)],
[(4032,4032),(258111,30551164700),(2130972737,68501372914),(26189071896,68191256544)],
[(258048,34905260000),(258111,30551164700),(2130972737,68501372914),(26189231640,68191256544)],
[(258111,30551164700),(2130972737,19646117010),(27917129305,34905133024),(27917129305,67645734912)],
[(258111,30551164700),(2130972737,19646119890),(27917129305,68191256544)],
[(258111,30551164700),(2130972737,19646119890),(27917284953,68191256544)],
[(258111,30551164700),(2130972737,54542729202),(27279595097,68191256544)],
[(258111,30551164700),(2130972737,54542729202),(27279750745,68191256544)],
[(258111,30551164700),(2130972737,54542729202),(27917129305,68191256544)],
[(258111,30551164700),(2130972737,54542729202),(27917284953,68191256544)],
[(258111,30551164700),(2130972737,68501372914),(26189231640,68191256544),(34905133024,34905133024)],
[(258111,30551164700),(19645932690,36499357665),(27917129305,68191256544)],
[(2130972737,19645932690),(27917129305,68191256544),(34905260031,65447907324)],
[(2130972737,54542728370),(27279595097,68191256544),(30551164700,34905258047)],
[(2130972737,54542728370),(27917129305,68191256544),(30551164700,34905258047)],
[(2130972737,54542728370),(30551164700,34905258047),(62277025401,68191256544)],
[(2130976705,19645932690),(27917129305,68191256544),(30551164700,34905258047)],
[(2130976705,54542729202),(27279595097,67645738944),(30551164700,34905258047)],
[(2130976705,54542729202),(27917129305,67645738944),(30551164700,34905258047)],
[(17464886288,36499357665),(27907167833,68225335266),(30541989660,34905258047)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch15Passed : familyBatch15.all famCheck = true := by decide +kernel
def familyBatch16 : List (List Pair) := [[(0,258048),(258111,30551164700),(2130972737,68501372914),(26189071896,68191256544)],
[(0,258048),(262143,4363141380),(2130972737,68501372914),(26189071896,68191256575)],
[(0,258048),(2130972737,68501372914),(4363141380,34905260031),(26189071896,68191256575)],
[(0,262080),(258111,4363141380),(2130972737,68501372914),(26189071896,68191256575)],
[(0,262080),(258111,30551164700),(2130972737,19645932690),(27917129305,68191256544)],
[(0,34905133024),(258111,30551164700),(2130972737,68501372914),(26189071896,68191129568)],
[(4032,4032),(258111,30551164700),(2130972737,68501372914),(26189071896,68191129568)],
[(258111,30551164700),(2130972737,19646119890),(27917129305,68191129568)],
[(258111,30551164700),(2130972737,54542729202),(27279595097,68191129568)],
[(258111,30551164700),(2130972737,54542729202),(27917129305,68191129568)],
[(258111,30551164700),(19646117010,36499357665),(27917129305,68191256544)],
[(258111,30551166940),(2130972737,68501372914),(26189231640,68191256544)],
[(1056964608,54539320498),(27269633625,68191256544),(30551164700,35996039295)],
[(1056964608,54539320498),(27279595097,68191256544),(30551164700,35996039295)],
[(2130972737,19645932690),(27917129305,68191256544),(30551164700,34905258047),(34905258016,34905258016)],
[(2130972737,68501372914),(4363141380,34905258047),(26189071896,68191256575),(34905258016,34905258016)],
[(2130972737,68501372914),(26189071896,67645738944),(30551166940,34905260031)],
[(2130972737,68501372914),(30551164700,34905258047),(34905258016,34905260000),(61085843000,68191256544)],
[(2130972737,68501372914),(30551166940,34905260031),(61085843000,68191256544)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch16Passed : familyBatch16.all famCheck = true := by decide +kernel
def familyBatch17 : List (List Pair) := [[(0,34905258016),(2130972737,19645932690),(27917129305,68191256544),(30551164700,34905258047)],
[(0,34905258016),(2130972737,68501372914),(4363141380,34905258047),(26189071896,68191256575)],
[(0,34905260000),(2130972737,68501372914),(30551164700,34905258047),(61085843000,68191256544)],
[(258048,258048),(258111,30551164700),(2130972737,68501372914),(26189231640,68191256544)],
[(258111,4363141380),(2130972737,68501372914),(26189071896,68191256575),(34905260000,34905260000)],
[(258111,4363145156),(2130972737,68501372914),(26189071896,68191256575)],
[(258111,30551164700),(2130972737,19645932690),(27917129305,68191256544),(34905260000,34905260000)],
[(258111,30551164700),(2131230657,19645932690),(27917129305,68191256544)],
[(2130972737,19646117010),(27917129305,68191129568),(34905260031,65447907324)],
[(2130972737,68501372914),(26189071896,68191256544),(30551164700,34905258047),(34905260000,34905260000)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch17Passed : familyBatch17.all famCheck = true := by decide +kernel
def familyBatch18 : List (List Pair) := [[(4032,4032),(2130972737,68501372914),(26189071896,67645738944),(30551164700,34905258047)],
[(4032,4032),(2130972737,68501372914),(30551164700,34905258047),(61085843000,68191256544)],
[(4032,27917129305),(258111,30551164700),(2130972737,19645932690),(27917129305,68191254560)],
[(258111,4363141380),(2130972737,68501372914),(26189071896,68191256575),(34905133024,34905260000)],
[(258111,30551164700),(2130972737,68501372914),(26189231640,68191256544)],
[(258111,30551164700),(2131230657,19646117010),(27917129305,68191256544)],
[(2130972737,19645932690),(27917129305,68191256544),(30551164700,34905258047)],
[(2130972737,54542729202),(27279595097,67645738944),(30551164700,34905258047)],
[(2130972737,54542729202),(27917129305,67645738944),(30551164700,34905258047)],
[(2130972737,68501372914),(4363141380,34905258047),(26189071896,68191256575)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem familyBatch18Passed : familyBatch18.all famCheck = true := by decide +kernel
def families : List (List Pair) := familyBatch0 ++ familyBatch1 ++ familyBatch2 ++ familyBatch3 ++ familyBatch4 ++ familyBatch5 ++ familyBatch6 ++ familyBatch7 ++ familyBatch8 ++ familyBatch9 ++ familyBatch10 ++ familyBatch11 ++ familyBatch12 ++ familyBatch13 ++ familyBatch14 ++ familyBatch15 ++ familyBatch16 ++ familyBatch17 ++ familyBatch18
theorem checked : families.all famCheck = true := by
 simp only [families,List.all_append,familyBatch0Passed,familyBatch1Passed,familyBatch2Passed,familyBatch3Passed,familyBatch4Passed,familyBatch5Passed,familyBatch6Passed,familyBatch7Passed,familyBatch8Passed,familyBatch9Passed,familyBatch10Passed,familyBatch11Passed,familyBatch12Passed,familyBatch13Passed,familyBatch14Passed,familyBatch15Passed,familyBatch16Passed,familyBatch17Passed,familyBatch18Passed,Bool.and_self]
theorem excludes_family {family chronological : List Pair} (hf : family ∈ families)
  (order : chronological.Perm family) {words : List Nat} (g : Generated chronological.reverse words) :
  ¬ Closure words 19101242972 := by
 have ok := List.all_eq_true.mp checked _ hf
 exact swift_excludes (by simpa using g.forward) (fun v h => by simp [closure_empty h]) (probes_start (by decide))
  (List.all_eq_true.mp ok _ (List.mem_permutations'.mpr order))
end Board124577ProducerOrders
namespace Board124577ProducerWires
open SparseFoundation.Group4.Fanout
open Board124577Screen.Target Board124577ProducerOrders Finset
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def producers : Finset (Fin N) :=
 univ.filter fun w => w ∉ D.input ∧ D.isOr w = false ∧
  (raw K (sides K w).1 ≠ 0 ∨ raw K (sides K w).2 ≠ 0)
noncomputable def reverseWires : List (Fin N) := (producers K).sort (· ≥ ·)
noncomputable def chronological : List Pair := ((reverseWires K).map (pairWord K)).reverse
theorem sides_earlier {w : Fin N} (hw : w ∉ D.input) :
  (sides K w).1 < w ∧ (sides K w).2 < w := by
 constructor <;> apply D.earlier <;> rw [sides_parents K hw] <;> simp
theorem enriched (w : Fin N) (history : List (Fin N))
  (covers : ∀ i ∈ producers K,i ≤ w → i ∈ history) :
  ∃ x,Closure (history.map (reading K)) x ∧ reading K w = raw K w ||| x := by
 induction w using (measure (fun v : Fin N => v.val)).wf.induction with
 | h w ih =>
  by_cases input : w ∈ D.input
  ·exact ⟨0,.zero,by simp [raw_input K input]⟩
  by_cases used : w ∈ producers K
  ·exact ⟨_,.prev (List.mem_map.mpr ⟨_,covers w used le_rfl,rfl⟩),(raw_reading K w).symm⟩
  let a := (sides K w).1
  let b := (sides K w).2
  have ea : a < w := (sides_earlier K input).1
  have eb : b < w := (sides_earlier K input).2
  obtain ⟨x,cx,ax⟩ := ih a ea (fun i hi hle => covers i hi (hle.trans ea.le))
  obtain ⟨y,cy,byy⟩ := ih b eb (fun i hi hle => covers i hi (hle.trans eb.le))
  cases op : D.isOr w
  ·have empty : raw K a = 0 ∧ raw K b = 0 := by
    simpa [producers,input,op,a,b] using used
   have val : reading K w = x &&& y := by
    rw [reading_gate K input]
    simp only [op,Bool.false_eq_true,ite_false]
    change reading K a &&& reading K b = _
    rw [ax,byy,empty.1,empty.2,Nat.zero_or,Nat.zero_or]
   refine ⟨_,.meet cx cy,?_⟩
   rw [←val]
   exact (raw_reading K w).symm
  ·refine ⟨_,.join cx cy,?_⟩
   rw [reading_gate K input,raw_or K input op]
   simp only [op,ite_true]
   change reading K a ||| reading K b = (raw K a ||| raw K b) ||| (x ||| y)
   rw [ax,byy]
   ac_rfl
theorem generated_aux (ws : List (Fin N))
  (all : ∀ w ∈ ws,w ∈ producers K) (sorted : ws.Pairwise (· > ·))
  (initial : ∀ w ∈ ws,∀ j ∈ producers K,j < w → j ∈ ws) :
  Generated (ws.map (pairWord K)) (ws.map (reading K)) := by
 induction ws with
 | nil => exact .nil
 | cons w rest ih =>
  have known := all w (by simp)
  have spec : w ∉ D.input ∧ D.isOr w = false ∧
    (raw K (sides K w).1 ≠ 0 ∨ raw K (sides K w).2 ≠ 0) := by
   simpa [producers] using known
  obtain ⟨below,ord⟩ := List.pairwise_cons.mp sorted
  have earlier (j : Fin N) (hj : j ∈ producers K) (lt : j < w) : j ∈ rest := by
   rcases List.mem_cons.mp (initial w (by simp) j hj lt) with eq | mem
   ·exact (lt.ne eq).elim
   ·exact mem
  have prior := ih (fun v hv => all v (by simp [hv])) ord (fun v hv j hj hlt =>
   earlier j hj (hlt.trans (below v hv)))
  have left := (sides_earlier K spec.1).1
  have right := (sides_earlier K spec.1).2
  obtain ⟨x,cx,ax⟩ := enriched K (sides K w).1 rest (fun j hj hle => earlier j hj (lt_of_le_of_lt hle left))
  obtain ⟨y,cy,byy⟩ := enriched K (sides K w).2 rest (fun j hj hle => earlier j hj (lt_of_le_of_lt hle right))
  have value := reading_gate K spec.1
  simp only [spec.2.1,Bool.false_eq_true,ite_false,ax,byy] at value
  simp only [List.map_cons,pairWord,value]
  exact Generated.gate prior cx cy
theorem generated : Generated (chronological K).reverse ((reverseWires K).map (reading K)) := by
 rw [chronological,List.reverse_reverse]
 apply generated_aux
 ·intro w hw
  simpa [reverseWires] using hw
 ·exact (producers K).sortedGT_sort.pairwise
 ·intro w hw j hj lt
  simpa [reverseWires] using hj
theorem final_in_closure : Closure ((reverseWires K).map (reading K)) 19101242972 := by
 obtain ⟨x,cx,eq⟩ := enriched K S.output (reverseWires K)
  (fun j hj _ => by simpa [reverseWires] using hj)
 rw [output_raw,output_reading,Nat.zero_or] at eq
 exact eq ▸ cx
theorem impossible (family : List Pair) (listed : family ∈ families)
  (perm : (chronological K).Perm family) : False :=
 excludes_family listed perm (generated K) (final_in_closure K)
end Board124577ProducerWires
namespace Board124577Screen
open SparseFoundation
namespace Target
open Group4.Fanout OrderedCircuit
open Group4.Finite
def Extends {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Numbered S n)
  (g z : Graph) : Prop :=
 g.length = n ∧ z.length = n ∧
 (∀ i j,arc g i j = true → arc K.actualGraph i j = true) ∧
 (∀ i j,arc z i j = true → arc (complement K.actualGraph) i j = true)
section PartialGraph
variable {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} {K : Numbered S n}
variable {g z : Graph}
theorem Extends.on (fit : Extends K g z) (v w : Fin n) (hit : arc g v.val w.val = true) :
  K.classAdj v w :=
 (K.graph_bit v w).mp (fit.2.2.1 _ _ hit)
theorem Extends.off (fit : Extends K g z) (v w : Fin n) (hit : arc z v.val w.val = true) :
  ¬ K.classAdj v w :=
 (K.complement_graph_bit v w).mp (fit.2.2.2 _ _ hit)
theorem Extends.outside (fit : Extends K g z) (v : Fin n) (j : Nat) (hj : g.length ≤ j) :
  arc g v.val j = false := by
 apply Bool.eq_false_iff.mpr
 intro hit
 have h := fit.2.2.1 _ _ hit
 have out := K.graph_off_scope v j (fit.1 ▸ hj)
 rw [show arc K.actualGraph v.val j = false from out] at h
 contradiction
theorem Extends.payment (fit : Extends K g z) {cap : Nat} (bound : S.excess ≤ cap) :
  pays g z K.unbranchMask cap = true :=
 pays_relax (fit.1.trans K.graph_length.symm) fit.2.2.1 fit.2.2.2 (K.actual_pays bound)
theorem classExit_unique (K : Numbered S n) {v w r : Fin n}
  (hv : ¬ S.Branch (K.classWire v)) (hw : ¬ S.Branch (K.classWire w))
  (hr : ¬ S.Branch (K.classWire r)) (hvw : K.classAdj v w) (hvr : K.classAdj v r) :
  w = r := by
 obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
 obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
 obtain ⟨_,rg⟩ := S.find_and_exit (K.classWire_raw r) hr (K.classWire_raw v) (S.adj_symm hvr)
 apply K.classWire_end_injective
 exact S.unbranch_neighbors_same_end (K.classWire_raw v) (K.classWire_raw w)
  (K.classWire_raw r) hvw hvr vg wg rg
theorem classExit_cross (K : Numbered S n) {v w a b : Fin n}
  (hv : ¬ S.Branch (K.classWire v)) (hw : ¬ S.Branch (K.classWire w))
  (hvw : K.classAdj v w) (hva : K.classAdj v a) (hwb : K.classAdj w b) :
  K.classAdj a b := by
 obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
 obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
 exact S.unbranch_neighbors_cross (K.classWire_raw v) (K.classWire_raw w) hvw vg wg
  (K.classWire_raw a) (K.classWire_raw b) hva hwb
def singleSpill (g z : Graph) (u : Nat) : Bool :=
 let us := members g.length u
 us.all fun a => us.all fun b =>
  !pairConflict g z a b &&
   (!arc g a b || us.all fun c => !arc g a c || c == b)
theorem Extends.spill (fit : Extends K g z) : singleSpill g z K.unbranchMask = true := by
 unfold singleSpill
 apply List.all_eq_true.mpr
 intro a ha
 obtain ⟨ha,ua⟩ := members_mem.mp ha
 let A : Fin n := ⟨a,fit.1 ▸ ha⟩
 have AUn := (K.unbranch_mask_bit A).mp ua
 apply List.all_eq_true.mpr
 intro b hb
 obtain ⟨hb,ub⟩ := members_mem.mp hb
 let B : Fin n := ⟨b,fit.1 ▸ hb⟩
 have BUn := (K.unbranch_mask_bit B).mp ub
 apply Bool.and_eq_true_iff.mpr
 constructor
 ·rw [Bool.not_eq_true']
  apply pairConflict_false (fit.outside B)
  intro hit i j hi hj hai hbj
  let I : Fin n := ⟨i,fit.1 ▸ hi⟩
  let J : Fin n := ⟨j,fit.1 ▸ hj⟩
  have cross := classExit_cross K AUn BUn (fit.on A B hit) (fit.on A I hai) (fit.on B J hbj)
  constructor
  ·exact Bool.eq_false_iff.mpr fun off => fit.off I J off cross
  ·intro same
   have eq : I = J := Fin.ext same
   exact K.not_class_loop J (eq ▸ cross)
 ·by_cases hit : arc g a b = true
  ·simp only [hit,Bool.not_true,Bool.false_or]
   apply List.all_eq_true.mpr
   intro c hc
   obtain ⟨hc,uc⟩ := members_mem.mp hc
   let C : Fin n := ⟨c,fit.1 ▸ hc⟩
   have CUn := (K.unbranch_mask_bit C).mp uc
   by_cases other : arc g a c = true
   ·have same := classExit_unique K AUn BUn CUn (fit.on A B hit) (fit.on A C other)
    have eq : c = b := congrArg Fin.val same.symm
    simp [other,eq]
   ·simp [Bool.eq_false_iff.mpr other]
  ·simp [Bool.eq_false_iff.mpr hit]
def addEdge (g : Graph) (a b : Nat) : Graph :=
 g.zipWith (· ||| ·) (arcMasks g.length [(a,b)])
@[simp] theorem addEdge_length (g : Graph) (a b : Nat) :
  (addEdge g a b).length = g.length := by
 simp [addEdge,arcMasks]
theorem arc_add_cases {a b i j : Nat} (hit : arc (addEdge g a b) i j = true) :
  arc g i j = true ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
 let h := arcMasks g.length [(a,b)]
 have len : h.length = g.length := by simp [h,arcMasks]
 have domain : i < g.length := by
  by_contra! out
  unfold arc neighborhoods at hit
  rw [List.getD_eq_default _ _ (n := i) (by simpa using out),
   Nat.zero_testBit] at hit
  contradiction
 have bit : arc g i j = true ∨ arc h i j = true := by
  unfold arc neighborhoods at hit ⊢
  change ((g.zipWith (· ||| ·) h).getD i 0).testBit j = true at hit
  rw [List.getD_eq_getElem _ _ (by simp [len,domain]),List.getElem_zipWith,
   Nat.testBit_or,Bool.or_eq_true] at hit
  rwa [List.getD_eq_getElem _ _ domain,List.getD_eq_getElem _ _ (by simpa [len] using domain)]
 rcases bit with yes | added
 ·exact Or.inl yes
 ·have ⟨e,mem,same⟩ := (arcs_testBit [(a,b)] domain).mp added
  obtain rfl := List.mem_singleton.mp mem
  exact Or.inr (same.imp (fun p => ⟨p.1.symm,p.2.symm⟩)
   (fun p => ⟨p.1.symm,p.2.symm⟩))
theorem Extends.split (fit : Extends K g z) {a b : Nat} (ha : a < g.length) (hb : b < g.length) :
  Extends K g (addEdge z a b) ∨ Extends K (addEdge g a b) z := by
 let A : Fin n := ⟨a,fit.1 ▸ ha⟩
 let B : Fin n := ⟨b,fit.1 ▸ hb⟩
 by_cases e : K.classAdj A B
 ·apply Or.inr
  refine ⟨by simp [fit.1],fit.2.1,?_,fit.2.2.2⟩
  intro i j h
  rcases arc_add_cases h with yes | ⟨hia,hjb⟩ | ⟨hib,hja⟩
  ·exact fit.2.2.1 _ _ yes
  ·rw [hia,hjb]
   exact (K.graph_bit A B).mpr e
  ·rw [hib,hja]
   exact (K.graph_bit B A).mpr ((K.class_adj_symm _ _).mp e)
 ·apply Or.inl
  refine ⟨fit.1,by simp [fit.2.1],fit.2.2.1,?_⟩
  intro i j h
  rcases arc_add_cases h with no | ⟨hia,hjb⟩ | ⟨hib,hja⟩
  ·exact fit.2.2.2 _ _ no
  ·rw [hia,hjb]
   exact (K.complement_graph_bit A B).mpr e
  ·rw [hib,hja]
   exact (K.complement_graph_bit B A).mpr (fun h' => e ((K.class_adj_symm _ _).mp h'))
end PartialGraph
theorem Realization.extends_forced {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
  (K : Realization S) : Extends K.numbered (forcedGraph K.matching true)
   (forcedGraph K.matching false) := by
 refine ⟨forcedGraph_length _ _,forcedGraph_length _ _,?_,?_⟩
 ·intro a b h
  obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
  exact K.forced_arc_correct (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) h
 ·intro a b h
  obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
  let v : K.Class := ⟨a,ha⟩
  let w : K.Class := ⟨b,hb⟩
  apply (K.numbered.complement_graph_bit v w).mpr
  intro adj
  have no := K.forced_arc_correct (v := v) (w := w) h
  have yes := (K.numbered.graph_bit v w).mpr adj
  rw [no] at yes
  contradiction
end Target
namespace Target
open Group4.Fanout
open Group4.Finite Group4.CutCheck
open OrderedCircuit Finset
open scoped BigOperators
theorem count_range_mask (n : Nat) (p : Nat → Bool) :
  (List.range n).countP p = ((univ : Finset (Fin n)).filter (fun v => p v.val = true)).card := by
 let marks := (List.range n).filter p
 let indices := (univ : Finset (Fin n)).filter (fun v => p v.val = true)
 have eq : marks.toFinset = indices.image Fin.val := by
  ext j
  rw [List.mem_toFinset,mem_image]
  constructor
  ·intro h
   obtain ⟨h1,h2⟩ : j < n ∧ p j = true := by simpa [marks] using h
   exact ⟨⟨j,h1⟩,by simp [indices,h2],rfl⟩
  ·rintro ⟨j,h,rfl⟩
   have k : p j.val = true := (mem_filter.mp h).2
   simp [marks,j.isLt,k]
 have unique : marks.Nodup := (List.nodup_range (n := n)).filter _
 calc
  (List.range n).countP p = marks.length := by simp [marks,List.countP_eq_length_filter]
  _ = marks.toFinset.card := (List.toFinset_card_of_nodup unique).symm
  _ = (indices.image Fin.val).card := by rw [eq]
  _ = indices.card := card_image_of_injective _ Fin.val_injective
def capOverride (n : Nat) (caps : List Nat) (v replacement : Nat) : List Nat :=
 (List.range n).map fun i => if i = v then replacement else caps.getD i 0
theorem getCapOverride {n i : Nat} (caps : List Nat) (v replacement : Nat) (inside : i < n) :
  (capOverride n caps v replacement).getD i 0 =
   if i = v then replacement else caps.getD i 0 := by
 rw [List.getD_eq_getElem _ _ (by simpa [capOverride] using inside)]
 simp [capOverride]
noncomputable def actualModel {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
  {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
  (neighbors : ∀ a : Fin n,∃ b : Fin n,K.classAdj a b)
  (within : S.excess ≤ certificateCap) :=
 numberedRootModel S K.classWire K.classWire_raw K.classWire_end_injective neighbors
  g z K.unbranchMask certificateCap fit.on fit.off K.unbranch_mask_bit within
theorem actualFeasible {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
  {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
  (neighbors : ∀ a : Fin n,∃ b : Fin n,K.classAdj a b)
  (within : S.excess ≤ certificateCap) :
  Feasible (actualModel fit neighbors within) (rootCuts n g z K.unbranchMask) :=
 rootCuts_feasible S K.classWire K.classWire_raw K.classWire_end_injective neighbors
  g z K.unbranchMask certificateCap fit.on fit.off K.unbranch_mask_bit within
theorem demand_from_cut {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
  {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
  (neighbors : ∀ a : Fin n,∃ b : Fin n,K.classAdj a b) (within : S.excess ≤ certificateCap) (v : Fin n) (trace : List Nat)
  (replay :
   let board := canonical (rootCuts n g z K.unbranchMask)
   let caps := rootCaps n certificateCap g z K.unbranchMask
   Group4.CutCheck.check (capOverride n caps v.val ((caps.getD v.val 0) - 1)) (board.length+1) board trace = some []) :
  (rootCaps n certificateCap g z K.unbranchMask).getD v.val 0 ≤
   (leaving D.parents (S.active (K.classWire v))).card := by
 by_contra! small
 let caps := rootCaps n certificateCap g z K.unbranchMask
 let model : Model (capOverride n caps v.val ((caps.getD v.val 0) - 1)) := {
  side := actualSide S K.classWire
  opposite := actualSide_opposite S K.classWire
  capacity := actualSide_capacity S K.classWire _ (by
   intro w gates counted
   rw [getCapOverride caps _ _ w.isLt]
   by_cases equal : w.val = v.val
   ·have same : w = v := Fin.ext equal
    subst w
    rw [if_pos rfl]
    have sub : gates ⊆ leaving D.parents (S.active (K.classWire v)) := by
     intro g hg
     obtain ⟨a,on⟩ := counted g hg
     exact S.onSide_boundary on
    have small' : (leaving D.parents (S.active (K.classWire v))).card < caps.getD v.val 0 := small
    exact (card_le_card sub).trans (by omega)
   ·rw [if_neg equal]
    exact root_capacity S K.classWire K.classWire_raw
     K.classWire_end_injective neighbors g z K.unbranchMask
     certificateCap fit.on fit.off K.unbranch_mask_bit within w gates counted)
 }
 have possible : Feasible model (rootCuts n g z K.unbranchMask) := by
  intro cut member
  obtain ⟨bare,witness,paint⟩ := actualFeasible fit neighbors within cut member
  exact ⟨bare,witness,⟨paint.left,paint.right,paint.forbidsLeft,paint.forbidsRight⟩⟩
 exact model_excluded replay model (feasible_canonical possible)
theorem tagged_caps {cap : List Nat} (i : Nat) :
  cap.getD i 0 ≤ (cap ++ [1]).getD i 0 := by
 by_cases h : i < cap.length
 ·rw [List.getD_eq_getElem _ _ h,List.getD_eq_getElem _ _
   (by simp; omega : i < (cap ++ [1]).length)]
  rw [List.getElem_append_left h]
 ·rw [List.getD_eq_default _ _ (by omega : cap.length ≤ i)]
  exact Nat.zero_le _
theorem tagged_cap {cap : List Nat} :
  (cap ++ [1]).getD cap.length 0 = 1 := by
 rw [List.getD_eq_getElem _ _ (by simp)]
 simp [List.getElem_append_right]
def taggedModel {cap : List Nat} (M : Model cap) (gate : Nat) (color : Bool) :
  Model (cap ++ [1]) where
 side := fun g v b => if v = cap.length then decide (g = gate ∧ b = color) else M.side g v b
 opposite := by
  intro g v on
  by_cases h : v = cap.length
  ·simp [h] at on ⊢
   simp [on.2.symm]
  ·simpa [h] using M.opposite g v (by simpa [h] using on)
 capacity := by
  intro v gates unique hit
  by_cases last : v = cap.length
  ·rw [last,tagged_cap]
   have subset : gates.toFinset ⊆ {gate} := by
    intro g hg
    obtain ⟨b,on⟩ := hit g (List.mem_toFinset.mp hg)
    simp [last] at on
    simpa using on.1
   simpa [List.toFinset_card_of_nodup unique] using card_le_card subset
  ·exact (M.capacity v gates unique (by simpa [last] using hit)).trans (tagged_caps v)
theorem oneBit_hit {a v : Nat} (h : (1 <<< a).testBit v = true) : v = a := by
 rw [Group4.Finite.one_shift_test] at h
 exact of_decide_eq_true h
theorem rootCutInRange {n : Nat} {graph zeros : Graph} {u : Nat} {c : Cut}
  (h : c ∈ rootCuts n graph zeros u) (v : Nat) (out : n ≤ v) :
  c.posA.testBit v = false ∧ c.posB.testBit v = false ∧
   c.negA.testBit v = false ∧ c.negB.testBit v = false := by
 rcases rootCuts_cases h with ⟨a,b,_,rfl⟩ | ⟨a,_,rfl⟩
 ·have neA : v ≠ a.val := by have := a.isLt; omega
  have neB : v ≠ b.val := by have := b.isLt; omega
  have hA : (1 <<< a.val).testBit v = false := Bool.eq_false_iff.mpr (neA ∘ oneBit_hit)
  have hB : (1 <<< b.val).testBit v = false := Bool.eq_false_iff.mpr (neB ∘ oneBit_hit)
  exact ⟨hA,hB,Nat.zero_testBit v,Nat.zero_testBit v⟩
 ·have neA : v ≠ a.val := by have := a.isLt; omega
  have masks (p : Nat → Bool) : (rootMask n p).testBit v = false :=
   Bool.eq_false_iff.mpr (fun yes => (not_lt_of_ge out) (rootMask_bit.mp yes).1)
  have hA : (1 <<< a.val).testBit v = false := Bool.eq_false_iff.mpr (neA ∘ oneBit_hit)
  exact ⟨hA,masks _,masks _,Nat.zero_testBit v⟩
theorem taggedFeasible {n : Nat} {graph zeros : Graph} {u : Nat} {caps : List Nat}
  (M : Model caps) (size : caps.length = n) (gate : Nat) (color : Bool)
  (positive : Feasible M (rootCuts n graph zeros u)) :
  Feasible (taggedModel M gate color) (rootCuts n graph zeros u) := by
 intro c hc
 obtain ⟨bare,witness,paint⟩ := positive c hc
 have noTag := rootCutInRange hc caps.length (by omega)
 refine ⟨bare,witness,⟨?_,?_,?_,?_⟩⟩
 ·intro v h
  have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.1.symm.trans (eq ▸ h))
  simpa [taggedModel,ne] using paint.left v h
 ·intro v h
  have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.1.symm.trans (eq ▸ h))
  simpa [taggedModel,ne] using paint.right v h
 ·intro v h
  have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.2.1.symm.trans (eq ▸ h))
  simpa [taggedModel,ne] using paint.forbidsLeft v h
 ·intro v h
  have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.2.2.symm.trans (eq ▸ h))
  simpa [taggedModel,ne] using paint.forbidsRight v h
def positiveTag (n mask : Nat) : Cut := ⟨mask ||| (1 <<< n),0,0,0,0,0⟩
def negativeTag (n mask : Nat) : Cut := ⟨mask,0,1 <<< n,0,0,0⟩
theorem sharedCuts_feasible {n mask : Nat} {graph zeros : Graph} {u : Nat} {caps : List Nat}
  (M : Model caps) (size : caps.length = n)
  (scope : ∀ v,mask.testBit v = true → v < n)
  (positive : Feasible M (rootCuts n graph zeros u)) {g h : Nat} (different : g ≠ h)
  {colorG colorH : Bool}
  (sharedG : ∀ v,mask.testBit v = true → M.side g v colorG = true)
  (sharedH : ∀ v,mask.testBit v = true → M.side h v colorH = true) :
  Feasible (taggedModel M g colorG)
   (positiveTag n mask :: negativeTag n mask :: rootCuts n graph zeros u) := by
 intro c hc
 rcases List.mem_cons.mp hc with rfl | tail
 ·refine ⟨⟨rfl,rfl⟩,⟨g,colorG⟩,⟨?_,?_,?_,?_⟩⟩
  ·intro v bit
   rw [positiveTag,Nat.testBit_or,Bool.or_eq_true] at bit
   rcases bit with original | tag
   ·have ne : v ≠ caps.length := by have := scope v original; omega
    simpa [taggedModel,ne] using sharedG v original
   ·have equal : v = n := oneBit_hit tag
    simp [taggedModel,equal,size]
  ·simp [positiveTag]
  ·simp [positiveTag]
  ·simp [positiveTag]
 ·rcases List.mem_cons.mp tail with rfl | rest
  ·refine ⟨⟨rfl,rfl⟩,⟨h,colorH⟩,⟨?_,?_,?_,?_⟩⟩
   ·intro v bit
    have ne : v ≠ caps.length := by have := scope v bit; omega
    simpa [taggedModel,ne] using sharedH v bit
   ·simp [negativeTag]
   ·intro v bit
    have equal : v = n := oneBit_hit bit
    simp [taggedModel,equal,size,Ne.symm different]
   ·simp [negativeTag]
  ·exact taggedFeasible M size g colorG positive c rest
structure DemandTrace where
 vertex : Nat
 trace : List Nat
structure SharedCore where
 source : Nat
 demands : List DemandTrace
 trace : List Nat
def SharedCore.mask (c : SharedCore) : Nat := maskOf (c.demands.map DemandTrace.vertex)
def transferMask (n : Nat) (g z : Graph) (u : Nat)
  (demands : List DemandTrace) (original : Nat) : Nat :=
 original ||| maskOf ((demands.filter fun e =>
  (List.range n).any fun j => original.testBit j && rootEligible n g z u e.vertex j).map
   DemandTrace.vertex)
def transferCut (n : Nat) (g z : Graph) (u : Nat)
  (demands : List DemandTrace) (cut : Cut) : Cut :=
 ⟨transferMask n g z u demands cut.posA,transferMask n g z u demands cut.posB,
  cut.negA,cut.negB,cut.pinA,cut.pinB⟩
theorem transferFeasible {n : Nat} {g z : Graph} {u : Nat} {caps : List Nat}
  {M : Model caps} {board : List Cut} {demands : List DemandTrace}
  (positive : Feasible M board)
  (move : ∀ e ∈ demands,∀ j < n,rootEligible n g z u e.vertex j = true →
   ∀ gate side,M.side gate j side = true → M.side gate e.vertex side = true) :
  Feasible M (board.map (transferCut n g z u demands)) := by
 intro c hc
 obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
 obtain ⟨bare,key,paint⟩ := positive b hb
 have extra {mask gate : Nat} {side : Bool}
   (base : ∀ v,mask.testBit v = true → M.side gate v side = true)
   (v : Nat) (on : (transferMask n g z u demands mask).testBit v = true) :
   M.side gate v side = true := by
  rw [transferMask,Nat.testBit_or,Bool.or_eq_true] at on
  rcases on with hit | hit
  ·exact base v hit
  ·rw [maskOf_bit,decide_eq_true_eq] at hit
   obtain ⟨e,he,eq⟩ := List.mem_map.mp hit
   subst v
   obtain ⟨j,hj,ok⟩ := List.any_eq_true.mp (List.mem_filter.mp he).2
   exact move e (List.mem_filter.mp he).1 j (List.mem_range.mp hj)
    (Bool.and_eq_true_iff.mp ok).2 gate side (base j (Bool.and_eq_true_iff.mp ok).1)
 exact ⟨bare,key,⟨extra paint.left,extra paint.right,paint.forbidsLeft,paint.forbidsRight⟩⟩
def consistent (cut : Cut) : Bool :=
 (cut.posA &&& cut.posB == 0) && (cut.posA &&& cut.negA == 0) &&
  (cut.posB &&& cut.negB == 0)
theorem all_consistent {caps : List Nat} {M : Model caps} {board : List Cut}
  (feasible : Feasible M board) : board.all consistent = true := by
 apply List.all_eq_true.mpr
 intro c hc
 obtain ⟨_,⟨g,side⟩,paint⟩ := feasible c hc
 simp only [consistent,Bool.and_eq_true,beq_iff_eq]
 exact ⟨⟨noOverlap (fun v l r => noDouble M (paint.left v l) (paint.right v r)),
  noOverlap (fun v l r => Bool.false_ne_true ((paint.forbidsLeft v r).symm.trans (paint.left v l)))⟩,
  noOverlap (fun v l r => Bool.false_ne_true ((paint.forbidsRight v r).symm.trans (paint.right v l)))⟩
def SharedCore.check (g z : Graph) (u : Nat) (c : SharedCore) : Bool :=
 let n := g.length
 let board := rootCuts n g z u
 let caps := rootCaps n certificateCap g z u
 let basic := canonical board
 let tagged := canonical (positiveTag n c.mask :: negativeTag n c.mask :: board)
 (if c.source = n then decide (rootBranchCount n u < certificateCap)
  else decide (c.source < n ∨ c.source = n + 1)) &&
  !c.demands.isEmpty &&
  c.demands.all (fun e => decide (e.vertex < n) && !u.testBit e.vertex &&
   (decide (n ≤ c.source) || rootEligible n g z u e.vertex c.source) &&
   Group4.CutCheck.check (capOverride n caps e.vertex (caps.getD e.vertex 0 - 1))
    (basic.length+1) basic e.trace == some []) &&
  (if c.source = n + 1 then
   let moved := canonical (board.map (transferCut n g z u c.demands))
   !moved.all consistent ||
    Group4.CutCheck.check caps (moved.length+1) moved c.trace == some []
  else Group4.CutCheck.check (caps ++ [1]) (tagged.length+1) tagged c.trace == some [])
set_option maxHeartbeats 1500000 in
theorem SharedCore.excluded {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
  (c : SharedCore) {K : Numbered S n} {G Z : Graph} (fit : Extends K G Z)
  (neighbors : ∀ a : Fin n,∃ b : Fin n,K.classAdj a b)
  (within : S.excess ≤ certificateCap)
  (good : c.check G Z K.unbranchMask = true) : False := by
 classical
 have width := fit.1
 subst n
 cases c with
 | mk source demands trace =>
  dsimp only [SharedCore.check] at good
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at good
  obtain ⟨⟨⟨sourceOk,nonempty⟩,tests⟩,done⟩ := good
  let B : Finset (Fin G.length) := univ.filter fun a => !K.unbranchMask.testBit a.val = true
  let terminal (a : Fin G.length) := D.endWire (K.classWire a)
  let T := B.image terminal
  let mask := maskOf (demands.map DemandTrace.vertex)
  let indices : Finset (Fin G.length) := univ.filter fun a => mask.testBit a.val = true
  let X : Finset (Fin N) := indices.image K.classWire
  have inj : Function.Injective terminal := fun a b same => K.classWire_end_injective same
  have cardT : T.card = rootBranchCount G.length K.unbranchMask := by
   change (B.image terminal).card = _
   rw [card_image_of_injective B inj]
   exact (count_range_mask G.length (fun a => !K.unbranchMask.testBit a)).symm
  have branch (q : Fin N) (hq : q ∈ T) : 2 ≤ D.outdeg q := by
   obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
   have no : !K.unbranchMask.testBit a.val = true := (mem_filter.mp ha).2
   by_contra! small
   have un : ¬ S.Branch (K.classWire a) := by
    unfold Sparse.Branch
    exact not_le.mpr small
   rw [(K.unbranch_mask_bit a).mpr un] at no
   contradiction
  let eligible (x : Fin G.length) := rootEligible G.length G Z K.unbranchMask x.val
  let choices (x : Fin G.length) := (univ : Finset (Fin G.length)).filter fun a => eligible x a.val = true
  have limited (x : Fin G.length) :
    S.active (K.classWire x) ∩ T ⊆ (choices x).image terminal := by
   intro q hq
   obtain ⟨active,hit⟩ := mem_inter.mp hq
   obtain ⟨a,ha,rfl⟩ := mem_image.mp hit
   have on := S.active_eq.mp active
   apply mem_image.mpr
   refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
   unfold eligible rootEligible
   apply Bool.and_eq_true_iff.mpr
   refine ⟨(mem_filter.mp ha).2,List.all_eq_true.mpr ?_⟩
   intro j hj
   let y : Fin G.length := ⟨j,List.mem_range.mp hj⟩
   by_cases edge : rootEdge G a.val y.val = true
   ·apply Bool.or_eq_true_iff.mpr
    right
    cases off : knownZero Z x.val y.val
    ·rfl
    exfalso
    have hit := S.support_dominates (K.classWire_raw a) on _ (fit.on a y edge)
    rcases Bool.or_eq_true_iff.mp off with same | known
    ·have eq : x = y := Fin.ext (beq_iff_eq.mp same)
     exact S.not_loop (K.classWire_raw y) (eq ▸ hit)
    ·exact fit.off x y known hit
   ·simp [show rootEdge G a.val j = false from Bool.eq_false_iff.mpr edge]
  have demandInfo (e : DemandTrace) (he : e ∈ demands) :
    e.vertex < G.length ∧ K.unbranchMask.testBit e.vertex = false ∧
    (G.length ≤ source ∨ rootEligible G.length G Z K.unbranchMask e.vertex source = true) ∧
    let board := canonical (rootCuts G.length G Z K.unbranchMask)
    let caps := rootCaps G.length certificateCap G Z K.unbranchMask
    Group4.CutCheck.check (capOverride G.length caps e.vertex (caps.getD e.vertex 0 - 1))
     (board.length+1) board e.trace = some [] := by
   have he' := List.all_eq_true.mp tests e he
   simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',
    Bool.or_eq_true] at he'
   rcases he' with ⟨⟨⟨inside,forked⟩,origin⟩,replay⟩
   exact ⟨inside,forked,origin,replay⟩
  have toDemand (v : Nat) (h : mask.testBit v = true) :
    ∃ e ∈ demands,e.vertex = v := by
   change (maskOf (demands.map DemandTrace.vertex)).testBit v = true at h
   rw [maskOf_bit,decide_eq_true_eq] at h
   exact List.mem_map.mp h
  have nonemptyX : X.Nonempty := by
   cases demands with
   | nil => simp at nonempty
   | cons head tail =>
    have h : head ∈ head :: tail := List.mem_cons_self
    let a : Fin G.length := ⟨head.vertex,(demandInfo head h).1⟩
    refine ⟨K.classWire a,mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩⟩
    change (maskOf ((head :: tail).map DemandTrace.vertex)).testBit head.vertex = true
    rw [maskOf_bit,decide_eq_true_eq]
    exact List.mem_map_of_mem h
  have hasDemand (a : Fin G.length) (ha : a ∈ indices) :
    ∃ e ∈ demands,e.vertex = a.val := toDemand _ (mem_filter.mp ha).2
  have input : ∀ x ∈ X,S.LiveInput x := by
   intro x hx
   obtain ⟨a,_,rfl⟩ := mem_image.mp hx
   exact K.classWire_raw a
  have saturated (a : Fin G.length) (ha : a ∈ indices) :
    S.TightBoundary (K.classWire a) ∧
    (choices a).image terminal ⊆ S.active (K.classWire a) ∧
    ∑ w ∈ S.active (K.classWire a),Sparse.otherExcess D T w = certificateCap - T.card := by
   obtain ⟨e,he,equal⟩ := hasDemand a ha
   obtain ⟨_,forked,_,replay⟩ := demandInfo e he
   have enough := demand_from_cut fit neighbors within a e.trace (equal ▸ replay)
   rw [rootCaps_get _ _ _ _ a.isLt] at enough
   have forkedAt : K.unbranchMask.testBit a.val = false := equal ▸ forked
   simp only [rootCap,forkedAt,Bool.false_eq_true,if_false] at enough
   have size : ((choices a).image terminal).card =
     (List.range G.length).countP (eligible a) := by
    rw [card_image_of_injective _ inj]
    exact (count_range_mask G.length (eligible a)).symm
   apply S.saturated_boundary T _ within branch (K.classWire_raw a) (limited a)
   rw [size,cardT]
   simpa only [eligible,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using enough
  by_cases transfer : source = G.length + 1
  ·rw [if_pos transfer] at done
   let M := actualModel fit neighbors within
   have moved := feasible_canonical (transferFeasible (actualFeasible fit neighbors within)
    (demands := demands) (fun e he j hj permitted gate side on => by
     let a : Fin G.length := ⟨e.vertex,(demandInfo e he).1⟩
     let b : Fin G.length := ⟨j,hj⟩
     have aIn : a ∈ indices := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simp only [mask,maskOf_bit,decide_eq_true_eq]
      exact List.mem_map_of_mem he
     have supported := (saturated a aIn).2.1
      (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,permitted⟩ : b ∈ choices a))
     have gOk := (actualSide_bounds S K.classWire on).1
     let g' : Fin N := ⟨gate,gOk⟩
     obtain ⟨p,paints,color⟩ := (actualSide_iff S K.classWire g' b side).mp on
     have live := input _ (mem_image_of_mem _ aIn)
     have shifted := S.onSide_transfer live (saturated a aIn).1 (S.active_eq.mp supported) paints
     exact (actualSide_iff S K.classWire g' a side).mpr ⟨p,shifted,color⟩))
   rcases Bool.or_eq_true_iff.mp done with impossible | checked
   ·simp [all_consistent moved] at impossible
   ·exact model_excluded (beq_iff_eq.mp checked) M moved
  rw [if_neg transfer] at done
  have origin : ∃ p,2 ≤ D.outdeg p ∧ ∀ x ∈ X,p ∈ S.active x ∧ S.TightBoundary x := by
   by_cases extra : source = G.length
   ·have count : T.card < certificateCap := by
     rw [cardT]
     simpa [extra] using sourceOk
    apply S.common_residual_branch T X count within branch nonemptyX
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ⟨(saturated a ha).1,(saturated a ha).2.2⟩
   ·have sourceValid : source < G.length ∨ source = G.length + 1 := by
     simpa [extra] using sourceOk
    have inside := sourceValid.resolve_right transfer
    let j : Fin G.length := ⟨source,inside⟩
    have select (a : Fin G.length) (ha : a ∈ indices) : j ∈ choices a := by
     obtain ⟨e,he,equal⟩ := hasDemand a ha
     have hit := ((demandInfo e he).2.2.1).resolve_left (by omega)
     rw [equal] at hit
     exact mem_filter.mpr ⟨mem_univ _,hit⟩
    obtain ⟨x,hx⟩ := nonemptyX
    obtain ⟨a,ha,_⟩ := mem_image.mp hx
    have jB : j ∈ B := mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp (select a ha)).2).1⟩
    refine ⟨terminal j,branch _ (mem_image_of_mem _ jB),?_⟩
    intro v hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    have info := saturated b hb
    exact ⟨info.2.1 (mem_image_of_mem _ (select b hb)),info.1⟩
  obtain ⟨shared,big,each⟩ := origin
  obtain ⟨g,h,different,⟨a,onG⟩,⟨b,onH⟩⟩ :=
   S.tight_group_boundaries X shared nonemptyX input big each
  let M := actualModel fit neighbors within
  let caps := rootCaps G.length certificateCap G Z K.unbranchMask
  have size : caps.length = G.length := by simp [caps,rootCaps]
  have scope (v : Nat) (bit : mask.testBit v = true) : v < G.length := by
   obtain ⟨e,he,rfl⟩ := toDemand v bit
   exact (demandInfo e he).1
  let colorG := wireColor D g a
  let colorH := wireColor D h b
  have sharedG (v : Nat) (bit : mask.testBit v = true) : M.side g.val v colorG = true := by
   let q : Fin G.length := ⟨v,scope v bit⟩
   have hit : K.classWire q ∈ X := mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,bit⟩,rfl⟩
   exact (actualSide_iff S K.classWire g q colorG).mpr ⟨a,onG _ hit,rfl⟩
  have sharedH (v : Nat) (bit : mask.testBit v = true) : M.side h.val v colorH = true := by
   let q : Fin G.length := ⟨v,scope v bit⟩
   have hit : K.classWire q ∈ X := mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,bit⟩,rfl⟩
   exact (actualSide_iff S K.classWire h q colorH).mpr ⟨b,onH _ hit,rfl⟩
  have positive := sharedCuts_feasible M size scope (actualFeasible fit neighbors within)
   (fun eq => different (Fin.ext eq)) sharedG sharedH
  exact model_excluded (by simpa only [beq_iff_eq,SharedCore.mask,mask] using done)
   _ (feasible_canonical positive)
end Target
namespace Target
open Group4.Fanout Group4.Finite Group4.CutCheck
theorem line_neighbors_row : ∀ r : Fin 6,∃ c : Fin 6,
  bitEdge r.val c.val = true := by decide +kernel
theorem line_neighbors_col : ∀ c : Fin 6,∃ r : Fin 6,
  bitEdge r.val c.val = true := by decide +kernel
theorem Realization.neighbors {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
  (K : Realization S) (a : K.Class) : ∃ b : K.Class,K.numbered.classAdj a b := by
 let v := K.classRaw a
 have eq : K.classIndex v = a := K.classIndex_raw a
 by_cases isRow : v.val < 6
 ·let r : Fin 6 := ⟨v.val,isRow⟩
  have vr : v = Fin.castAdd 6 r := Fin.ext rfl
  obtain ⟨c,edge⟩ := line_neighbors_row r
  refine ⟨K.classIndex (Fin.natAdd 6 c),?_⟩
  rw [← eq,vr]
  exact (K.class_adj_on_original _ _).mpr ((K.table_agreement r c).mpr edge)
 ·let c : Fin 6 := ⟨v.val-6,by have := v.isLt; omega⟩
  have vc : v = Fin.natAdd 6 c := by
   apply Fin.ext
   simp [c]
   omega
  obtain ⟨r,edge⟩ := line_neighbors_col c
  refine ⟨K.classIndex (Fin.castAdd 6 r),?_⟩
  rw [← eq,vc]
  exact (K.class_adj_on_original _ _).mpr (S.adj_symm ((K.table_agreement r c).mpr edge))
structure CutCore where
 cuts : List Cut
 trace : List Nat
def CutCore.check (g z : Graph) (u : Nat) (c : CutCore) : Bool :=
 c.cuts.all (fun cut => (canonical (rootCuts g.length g z u)).contains cut) &&
  (Group4.CutCheck.check (rootCaps g.length certificateCap g z u)
   (c.cuts.length + 1) c.cuts c.trace == some [])
theorem CutCore.excludes {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
  {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
  (neighbors : ∀ a : Fin n,∃ b : Fin n,K.classAdj a b)
  (bound : S.excess ≤ certificateCap) {core : CutCore}
  (checked : core.check g z K.unbranchMask = true) : False := by
 have width := fit.1
 subst n
 let separate := K.classWire_end_injective
 let pos := fun a b h => fit.on a b h
 let neg := fun a b h => fit.off a b h
 let label := fun a => K.unbranch_mask_bit a
 let model := numberedRootModel S K.classWire K.classWire_raw separate neighbors g z
  K.unbranchMask certificateCap pos neg label bound
 have good : Feasible model (rootCuts g.length g z K.unbranchMask) :=
  rootCuts_feasible S K.classWire K.classWire_raw separate neighbors g z
   K.unbranchMask certificateCap pos neg label bound
 have checks := Bool.and_eq_true_iff.mp checked
 have subset (c : Cut) (hc : c ∈ core.cuts) :
   c ∈ canonical (rootCuts g.length g z K.unbranchMask) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp checks.1 c hc)
 have base := feasible_canonical good
 have reduced : Feasible model core.cuts := fun c hc => base c (subset c hc)
 exact model_excluded (beq_iff_eq.mp checks.2) model reduced
inductive Coverage where
 | rootTrace (trace : List Nat)
 | blocked
 | cut (core : CutCore)
 | shared (core : SharedCore)
 | split (a b : Nat) (negative positive : Coverage)
def Coverage.check (g z : Graph) (u : Nat) : Coverage → Bool
 | .blocked => !(singleSpill g z u && pays g z u certificateCap)
 | .rootTrace t => (CutCore.mk (canonical (rootCuts g.length g z u)) t).check g z u
 | .cut core => core.check g z u
 | .shared core => core.check g z u
 | .split a b no yes =>
  decide (a < g.length ∧ b < g.length) &&
   (no.check g (addEdge z a b) u && yes.check (addEdge g a b) z u)
theorem Coverage.excludes {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
  {K : Numbered S n} (bound : S.excess ≤ certificateCap)
  (neighbors : ∀ a : Fin n,∃ b : Fin n,K.classAdj a b)
  (tree : Coverage) {g z : Graph} (fit : Extends K g z)
  (checked : tree.check g z K.unbranchMask = true) : False := by
 induction tree generalizing g z with
 | blocked => simp [Coverage.check,fit.spill,fit.payment bound] at checked
 | rootTrace t => exact CutCore.excludes fit neighbors bound checked
 | cut core => exact CutCore.excludes fit neighbors bound checked
 | shared core => exact core.excluded fit neighbors bound checked
 | split a b no yes noSound yesSound =>
  simp only [Coverage.check,Bool.and_eq_true,decide_eq_true_eq] at checked
  rcases fit.split checked.1.1 checked.1.2 with left | right
  ·exact noSound left checked.2.1
  ·exact yesSound right checked.2.2
structure CutRow where
 key : EndpointCase
 pos : Graph
 neg : Graph
 tree : Coverage
def CutRow.check (r : CutRow) : Bool := decide (forcedGraph r.key.1 true = r.pos ∧
  forcedGraph r.key.1 false = r.neg) && r.tree.check r.pos r.neg r.key.2
theorem CutRow.contradicts {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
  (hcap : S.excess ≤ 5) {r : CutRow} (eq : r.key = (K.matching,K.numbered.unbranchMask))
  (ok : r.check = true) : False := by
 simp only [CutRow.check,Bool.and_eq_true,decide_eq_true_eq] at ok
 have pos := ok.1.1
 have neg := ok.1.2
 rw [eq] at pos neg
 have support := K.extends_forced
 rw [pos,neg] at support
 have cert := ok.2
 rw [eq] at cert
 exact r.tree.excludes hcap K.neighbors support cert
end Target
end Board124577Screen
namespace Board124577Screen.Target
open SparseFoundation.Group4.Fanout
def cutAt (p : EndpointCase) (t : Coverage) : CutRow :=
 ⟨p,forcedGraph p.1 true,forcedGraph p.1 false,t⟩
def cutBatch0 : List CutRow := [(cutAt ([(3,4),(4,0),(5,5)],452) (.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,8,0,0,0,0⟩,⟨2,64,0,398,0,0⟩,⟨3,4,0,459,0,0⟩,⟨40,128,0,366,0,0⟩,⟨56,256,0,254,0,0⟩],[0,1,3]⟩)),
(cutAt ([(3,4),(4,0),(5,5)],216) (.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨8,385,471,0,0,0⟩,⟨16,259,463,0,0,0⟩,⟨40,128,0,126,0,0⟩],[0,1]⟩))]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem cutBatch0Passed : cutBatch0.all CutRow.check = true := by decide +kernel
def cutBatch1 : List CutRow := [(cutAt ([(2,5)],446) (.cut ⟨[⟨1,64,0,0,0,0⟩,⟨2,1792,1980,0,0,0⟩,⟨3,256,0,255,0,0⟩,⟨4,1600,2042,0,0,0⟩,⟨8,65,503,0,0,0⟩,⟨16,1153,1455,0,0,0⟩,⟨32,1088,1502,0,0,0⟩],[0,6]⟩)),
(cutAt ([(2,5)],442) (.cut ⟨[⟨1,64,0,0,0,0⟩,⟨2,1792,1980,0,0,0⟩,⟨3,256,0,255,0,0⟩,⟨8,65,503,0,0,0⟩,⟨16,1153,1455,0,0,0⟩,⟨32,1088,1498,0,0,0⟩],[0,6]⟩))]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem cutBatch1Passed : cutBatch1.all CutRow.check = true := by decide +kernel
def cutBatch2 : List CutRow := [(cutAt ([(2,5),(4,0),(5,1)],124) (.shared ⟨9,[⟨0,[3,1,1,1,8,0,0,0,0,0,0,0,0,0,0,0,0,0,1,8,0,0,0,0,0,0,0,0,0,0,0,0,0,1,8,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨1,[3,1,1,1,1,1,1,1,1,1]⟩],[3,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩)),
(cutAt ([(2,5),(4,0),(5,1)],228) (.cut ⟨[⟨2,256,0,0,0,0⟩,⟨3,32,0,223,0,0⟩,⟨4,258,490,0,0,0⟩,⟨8,256,0,0,0,0⟩,⟨9,64,0,191,0,0⟩,⟨25,128,0,127,0,0⟩],[1,8,3]⟩))]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem cutBatch2Passed : cutBatch2.all CutRow.check = true := by decide +kernel
def cutBatch3 : List CutRow := [(cutAt ([(2,5),(3,2)],190) (.shared ⟨10,[⟨0,[1,4,6,9,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨6,[1,4,6,6,6]⟩],[1,4,9,6,6,6,0,0,0,0,0,6,0,0,0,0,0,6,6,0,0,0,0,0,6,0,0,0,0,0,6,6,6,0,0,0,0,0,6,0,0,0,0,0,6,6,0,0,0,0,0,6,0,0,0,0,0,6,6,6,0,0,0,0,0,6,0,0,0,0,0,6,0,0,0,0,0,6,0,0,0,0,0,6,6,6,6,6,6,0,0,0,0,6,0,0,0,0,6,6,0,0,0,0,6,6,0,0,0,0,6,6,0,0,0,0,6,0,0,0,0,6,6,0,0,0,0,6,6,0,0,0,0,6,6,6,6,6,0,0,0,0,6,0,0,0,0,6,0,0,0,0,6,0,0,0,0,0,0,0,6,6,0,6,6,6,6,6,0,6,6,6,6,6,0,0,0,0,6,0,0,0,0,0,6,0,0,0,0,0,6,0,0,0,0,0,0,6,6,0,6,6,6,6,6,0,6,6,6,6,6,0,0,0,0,6,0,0,0,0,0,6,0,0,0,0,0,6,0,0,0,0,0,0,6,6,6,0,6,6,6,0,6,6,6,6,6,6,0,0,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,0,6,6,6,6,6,6,0,0,6,6,6,0,6,6,6,0,6,6,6,6,6,6,0,0,6,6,6,0,6,6,6,0,6,6,6,6,6,6]⟩)),
(cutAt ([(2,5),(3,3)],444) (.shared ⟨10,[⟨0,[2,4,6,1,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0]⟩,⟨6,[2,4,6,6,6,6]⟩],[2,4,9,1,0,0,0,6,0,6,6,6,6,0,6,6,6,0,0,6,0,6,6,6,6,0,6,6,6,0,0,6,0,6,6,6,6,0,6,6,6,0,0,6,0,6,6,6,6,0,6,6,6,0,0,6,6,6,6,0,6,6,6,6,0,6,6,6,6,0,6,6,6,6,0,6,6,6,6,6,6,0,0,6,6,6,0,6,6,6,0,6,6,6,6,6,6,0,0,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,6,6,6,6,0,6,6,6,0,0,6,0,0,6,6,6,0,6,6,6,6,0,0,6,0,6,6,6,6,0,6,6,6,0,0,6,0,0,6,6,6,0,6,6,6,6,0,0,0,0,0,6,6,6,0,6,6,6,0,6,6,6,6,6,6,0,0,6,6,6,6,0,6,6,6,6,0,6,6,6,6,0,6,6,6,6,0,6,6,6,6,6,6,1,6,6,6,0,0,6,0,0,6,6,6,0,0,6,0,0,6,6,0,0,6,0,0,6,6,6,0,0,6,0,0,6,6,0,0,6,0,0,6,0,0,6,0,0,6,6,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,6,6,0,0,0,6,0,0,0,6,6,0,0,0,6,0,0,0,6,6,6,0,0,0,6,0,0,0,6,6,0,0,0,6,0,0,0,6,6,6,0,0,0,6,0,0,0,6,0,0,0,6,0,0,0,6,6,6,1,6,6,6,0,0,6,6,0,0,6,6,0,0,6,0,0,6,6,0,0,6,6,0,0,6,6,0,0,6,0,0,6,6,6,6,6,0,0,6,0,0,6,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,6,6,0,0,0,6,0,0,0,6,6,0,0,0,6,6,0,0,0,6,6,0,0,0,6,0,0,0,6,6,0,0,0,6,6,0,0,0,6,6,6,6,6,0,0,0,6,0,0,0,6,0,0,0,6,0,0,0]⟩))]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem cutBatch3Passed : cutBatch3.all CutRow.check = true := by decide +kernel
def cutBatch4 : List CutRow := [(cutAt ([(2,5),(3,4),(4,0)],216) (.cut ⟨[⟨2,4,0,0,0,0⟩,⟨2,32,0,0,0,0⟩,⟨4,32,0,0,0,0⟩,⟨8,386,502,0,0,0⟩,⟨9,128,0,125,0,0⟩,⟨16,262,494,0,0,0⟩],[1,2]⟩)),
(cutAt ([(2,5),(3,4),(4,0)],480) (.cut ⟨[⟨2,4,0,0,0,0⟩,⟨2,8,0,0,0,0⟩,⟨4,64,0,428,0,0⟩,⟨6,32,0,462,0,0⟩,⟨9,128,0,381,0,0⟩,⟨25,256,0,253,0,0⟩],[1,2,3]⟩))]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem cutBatch4Passed : cutBatch4.all CutRow.check = true := by decide +kernel
def cutBatch5 : List CutRow := [(cutAt ([(1,1),(2,5)],188) (.cut ⟨[⟨2,64,0,0,0,0⟩,⟨4,896,953,0,0,0⟩,⟨6,128,0,127,0,0⟩,⟨8,66,247,0,0,0⟩,⟨16,515,687,0,0,0⟩,⟨32,576,732,0,0,0⟩],[1,6]⟩)),
(cutAt ([(1,1),(2,5),(4,0)],121) (.shared ⟨9,[⟨1,[3,2,2,8,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,8,1,1,1,1,1,1,1,1,1,1,1,1,1,2,8,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩,⟨2,[3,2,2,2,2,2,2,2,2,2]⟩],[3,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩))]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem cutBatch5Passed : cutBatch5.all CutRow.check = true := by decide +kernel
def cutBatch6 : List CutRow := [(cutAt ([(1,1),(2,5),(4,0)],240) (.cut ⟨[⟨4,256,0,0,0,0⟩,⟨6,16,0,239,0,0⟩,⟨8,256,0,0,0,0⟩,⟨10,64,0,191,0,0⟩,⟨11,128,0,127,0,0⟩,⟨32,260,476,0,0,0⟩],[2,8,3]⟩)),
(cutAt ([(1,5)],442) (.cut ⟨[⟨1,64,0,0,0,0⟩,⟨2,1792,1977,0,0,0⟩,⟨6,256,0,255,0,0⟩,⟨8,65,503,0,0,0⟩,⟨16,1153,1455,0,0,0⟩,⟨32,1088,1498,0,0,0⟩],[0,6]⟩))]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem cutBatch6Passed : cutBatch6.all CutRow.check = true := by decide +kernel
def cutBatch7 : List CutRow := [(cutAt ([(1,5),(3,4),(4,0)],201) (.cut ⟨[⟨1,262,494,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨2,32,0,0,0,0⟩,⟨4,32,0,0,0,0⟩,⟨8,386,487,0,0,0⟩,⟨24,128,0,93,0,0⟩],[1,2]⟩)),
(cutAt ([(1,5),(3,4),(4,0)],480) (.cut ⟨[⟨2,4,0,0,0,0⟩,⟨2,8,0,0,0,0⟩,⟨4,64,0,428,0,0⟩,⟨6,32,0,462,0,0⟩,⟨24,128,0,381,0,0⟩,⟨25,256,0,253,0,0⟩],[1,2,3]⟩))]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem cutBatch7Passed : cutBatch7.all CutRow.check = true := by decide +kernel
def cutBatch8 : List CutRow := [(cutAt ([(1,5),(2,1)],188) (.cut ⟨[⟨1,64,0,0,0,0⟩,⟨4,896,953,0,0,0⟩,⟨8,65,247,0,0,0⟩,⟨16,515,687,0,0,0⟩,⟨32,576,732,0,0,0⟩],[0,6]⟩))]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem cutBatch8Passed : cutBatch8.all CutRow.check = true := by decide +kernel
def cutRows := cutBatch0 ++ cutBatch1 ++ cutBatch2 ++ cutBatch3 ++ cutBatch4 ++ cutBatch5 ++ cutBatch6 ++ cutBatch7 ++ cutBatch8
theorem cutsChecked : cutRows.all CutRow.check = true := by
 simp only [cutRows,List.all_append,cutBatch0Passed,cutBatch1Passed,cutBatch2Passed,cutBatch3Passed,cutBatch4Passed,cutBatch5Passed,cutBatch6Passed,cutBatch7Passed,cutBatch8Passed,Bool.and_self]
def residualCases : List EndpointCase := [([(3,4),(4,0),(5,5)],202),
([(3,4),(4,0),(5,5)],450),
([(3,4),(4,0),(5,5)],220),
([(3,4),(4,0),(5,5)],204),
([(2,5),(4,0),(5,1)],108),
([(2,5),(3,2)],182),
([(2,5),(3,3)],436),
([(2,5),(3,4)],444),
([(2,5),(3,4)],436),
([(2,5),(3,4),(4,0)],204),
([(2,5),(3,4),(4,0)],452),
([(2,5),(3,4),(4,0)],248),
([(2,5),(3,4),(4,0)],232),
([(1,1),(2,5),(4,0)],120),
([(1,1),(2,5),(3,2)],60),
([(1,5),(4,0),(5,1)],108),
([(1,5),(3,3)],436),
([(1,5),(3,4)],436),
([(1,5),(3,4),(4,0)],233),
([(1,5),(3,4),(4,0)],204),
([(1,5),(3,4),(4,0)],452),
([(1,5),(3,4),(4,0)],232),
([(1,5),(2,1),(4,0)],120)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem allListed : cases.all (fun k => (cutRows.map CutRow.key).contains k || residualCases.contains k) = true := by decide +kernel
theorem twelveResidual {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
  (cap : S.excess ≤ 5) : (K.matching,K.numbered.unbranchMask) ∈ residualCases := by
 have listed := List.all_eq_true.mp allListed _ (coversAll K cap)
 simp only [Bool.or_eq_true,List.contains_iff_mem] at listed
 rcases listed with covered | residual
 ·obtain ⟨r,hr,e⟩ := List.mem_map.mp covered
  exact (r.contradicts K cap e (List.all_eq_true.mp cutsChecked _ hr)).elim
 ·exact residual
end Board124577Screen.Target
namespace Board124577Screen
open SparseFoundation
namespace Target
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout OrderedBridge Finset
abbrev Table (i j : Fin 6) : Bool := Nat.testBit 19101242972 (6 * i.val + j.val)
theorem raw_iff {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C}
  {w : Wire 12 C} : w ∈ (toOrdered 12 C mono binary).input ↔ w.val < 12 := by
 change w ∈ univ.filter (fun x : Wire 12 C => x.val < 12) ↔ _
 simp
theorem lifted_input {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C}
  (v : Fin 12) : inputLift C v ∈ (toOrdered 12 C mono binary).input :=
 raw_iff.mpr v.isLt
theorem raw_inputs_count {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C} :
  (toOrdered 12 C mono binary).input.card = 12 := by
 have e : (toOrdered 12 C mono binary).input = (univ : Finset (Fin 12)).image (inputLift C) := by
  ext w
  rw [raw_iff,mem_image]
  simp only [mem_univ,true_and]
  exact ⟨fun h => ⟨⟨w.val,h⟩,Fin.ext rfl⟩,fun ⟨v,eq⟩ => eq ▸ v.isLt⟩
 rw [e,card_image_of_injective]
 ·simp
 ·exact fun _ _ eq => Fin.ext (congrArg (fun w : Wire 12 C => w.val) eq)
def targetWord : BitVec 36 := 19101242972
def roots : List (BitVec 36) :=
 [63,4032,258048,16515072,1056964608,67645734912,
  1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def atSample (p : Fin 36) (i : Fin 12) : Bool :=
 decide (i.val = p.val / 6 ∨ i.val = 6 + p.val % 6)
def sample (r c : Fin 6) : Fin 36 :=
 ⟨6*r.val+c.val,by omega⟩
theorem reprBit : ∀ (r c : Fin 6),
  Group4.Sized.readBit (sample r c).val targetWord = Table r c := by decide +kernel
theorem filters_at : ∀ (r c : Fin 6),List.ofFn (atSample (sample r c)) = oneEach r c := by
 decide +kernel
theorem rootsRead : ∀ p : Fin 36,
  roots.map (Group4.Sized.readBit p.val) = List.ofFn (atSample p) := by decide +kernel
theorem sampleHits (p : Fin 36) : ∃ (r c : Fin 6),sample r c = p := by
 let r : Fin 6 := ⟨p.val / 6,by omega⟩
 let c : Fin 6 := ⟨p.val % 6,by omega⟩
 refine ⟨r,c,Fin.ext ?_⟩
 change 6*(p.val/6)+p.val % 6 = p.val
 omega
theorem exactSamples {C : Circuit} :
  Group4.Sized.represents atSample targetWord C ↔ Represents Table C := by
 constructor
 ·intro good r c
  have value := good (sample r c)
  rwa [filters_at,reprBit] at value
 ·intro good p
  obtain ⟨r,c,rfl⟩ := sampleHits p
  rw [filters_at,reprBit]
  exact good r c
theorem normal {C : Circuit} (h : Monotone2 C) (correct : Represents Table C) :
  ∃ D : Circuit,Monotone2 D ∧ Represents Table D ∧ D.size ≤ C.size ∧
   earlierBinary 12 D ∧ D.output + 1 = 12+D.size ∧
   ∀ E : Circuit,Monotone2 E → Represents Table E → D.size ≤ E.size := by
 obtain ⟨D,legal,answer,budget,binary,last,best⟩ :=
  Group4.Sized.normalizeSamples atSample roots (by decide +kernel) rootsRead targetWord
   (by decide +kernel) h (exactSamples.mpr correct)
 exact ⟨D,legal,exactSamples.mp answer,budget,binary,last,
  fun E hm hr => best E hm (exactSamples.mpr hr)⟩
namespace InputProof
open Group4.Fanout.OrderedBridge PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents Finset
theorem value_ignore {N : ℕ} (D : OrderedCircuit N) {v : Fin N}
  (no : ∀ t,v ∉ D.parents t) {P Q : Finset (Fin N)}
  (same : ∀ w,w ≠ v → (w ∈ P ↔ w ∈ Q)) :
  ∀ w,w ≠ v → D.value P w = D.value Q w := by
 intro w
 induction w using (measure (fun v : Fin N => v.val)).wf.induction with
 | h w ih =>
  intro ne
  by_cases h : w ∈ D.input
  ·rw [D.inputValue _ _ h,D.inputValue _ _ h,decide_eq_decide]
   exact same w ne
  ·apply D.gate_congr h
   intro u hu
   exact ih u (D.earlier hu) (fun e => no w (e ▸ hu))
theorem raw_mem {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
  (w : Wire 12 C) (small : w.val < 12) : w ∈ (toOrdered 12 C hm hs).input := by
 change w ∈ Finset.univ.filter (fun t : Wire 12 C => t.val < 12)
 simp [small]
theorem physical_parent {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
  {w t : Wire 12 C} (h : w ∈ (toOrdered 12 C hm hs).parents t) :
  w.val ∈ (gateAt C (t.val - 12)).inputs := by
 change w ∈ (if t.val < 12 then ∅
  else Finset.univ.filter (fun v : Wire 12 C => v.val ∈ (gateAt C (t.val - 12)).inputs)) at h
 split at h
 ·simp at h
 ·simpa using h
theorem every_input {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
  (hm : Monotone2 C) (hs : earlierBinary 12 C)
  (ho : C.output < 12 + C.size)
  (rep : Represents A C)
  (rowOff : ∀ r,∃ c,A r c = false) (colOff : ∀ c,∃ r,A r c = false)
  (rowOn : ∀ r,∃ c,A r c = true) (colOn : ∀ c,∃ r,A r c = true)
  (w : ℕ) (small : w < 12) (wo : w ≠ C.output) :
  ∃ j < C.gates.length,w ∈ (gateAt C j).inputs := by
 let D := toOrdered 12 C hm hs
 let v : Wire 12 C := ⟨w,by omega⟩
 let o : Wire 12 C := ⟨C.output,ho⟩
 have ne : o ≠ v := fun e => wo (congrArg Fin.val e).symm
 have one := output_singleton_false hm hs ho rep rowOff colOff
 by_contra! hn
 have no : ∀ t,v ∉ D.parents t := by
  intro t hit
  have ht : ¬ t.val < 12 := by
   intro h
   rw [D.inputParents _ (raw_mem t h)] at hit
   simp at hit
  have hit' := physical_parent (hm := hm) (hs := hs) hit
  have lim := t.isLt
  change t.val < 12 + C.gates.length at lim
  exact hn _ (by omega) hit'
 have compare (a b : Wire 12 C) (h1 : v = a) :
   D.value {a,b} o = D.value {b} o := by
  apply value_ignore D no _ o ne
  intro u hu
  have ux : u ≠ a := fun eq => hu (eq.trans h1.symm)
  simp [ux]
 by_cases r : w < 6
 ·let i : Fin 6 := ⟨w,r⟩
  obtain ⟨j,yes⟩ := rowOn i
  have val := output_on_pair hm hs ho i j
  rw [rep,yes] at val
  have sing := one (colLift C j) (raw_mem _ (by simp [colLift,inputLift]; omega))
  have same := compare (rowLift C i) (colLift C j) (Fin.ext rfl)
  exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
 ·let j : Fin 6 := ⟨w-6,by omega⟩
  obtain ⟨i,yes⟩ := colOn j
  have val := output_on_pair hm hs ho i j
  rw [rep,yes] at val
  have sing := one (rowLift C i) (raw_mem _ (by simp [rowLift,inputLift]; omega))
  have e : v = colLift C j := Fin.ext (by simp [v,colLift,inputLift,j]; omega)
  have same := compare (colLift C j) (rowLift C i) e
  have perm : ({colLift C j,rowLift C i} : Finset (Wire 12 C)) =
    {rowLift C i,colLift C j} := by rw [Finset.pair_comm]
  rw [perm] at same
  exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
end InputProof
def ResidualClassified : Prop := ∀ {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S),S.excess ≤ 5 → (K.matching,K.numbered.unbranchMask) ∈ residualCases →
 ∃ fam ∈ Board124577ProducerOrders.families,(Board124577ProducerWires.chronological K).Perm fam
set_option maxHeartbeats 800000 in
theorem lower (classify : ResidualClassified) {C : Circuit} (mono : Monotone2 C) (rep : Represents Table C) : 17 ≤ C.size := by
 obtain ⟨D,legal,answer,size,binary,last,minimal⟩ := normal mono rep
 have used : ∀ w < 12 + D.size,w ≠ D.output →
   ∃ j < D.gates.length,w ∈ (gateAt D j).inputs := by
  refine NoDeadWire.all_used_of_minimal legal binary last (P := Represents Table) ?_ ?_ ?_
  ·exact InputProof.every_input legal binary (by omega) answer
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  ·intro E same r c
   exact (same _ (by simp [oneEach])).symm.trans (answer r c)
  ·intro E hm _ _ hE
   exact minimal E hm hE
 let S := toSparse legal binary last used answer (by decide +kernel) (by decide +kernel)
 let K : Realization S := {
  wire := inputLift D
  wire_input := lifted_input
  table_agreement := by
   intro r c
   change (toOrdered 12 D legal binary).value {rowLift D r,colLift D c}
    ⟨D.output,by omega⟩ = true ↔ bitEdge r.val c.val = true
   rw [output_on_pair legal binary,answer r c]
   rfl
 }
 have bound : 5 < S.excess := by
  by_contra! small
  obtain ⟨fam,hf,hp⟩ := classify K small (twelveResidual K small)
  exact Board124577ProducerWires.impossible K fam hf hp
 have count := S.excess_count (by omega : 0 < 12 + D.size)
 rw [raw_inputs_count] at count
 omega
end Target
end Board124577Screen
namespace Board124577ProducerNormalForm
open SparseFoundation.Group4.Fanout
open Finset
variable {N : Nat} (D : OrderedCircuit N)
end Board124577ProducerNormalForm
namespace Board124577Coverage
open SparseFoundation.Group4
open CutCheck
theorem noDouble {cap : List Nat} (M : Model cap)
  {g v : Nat} {o : Bool} (a : M.side g v o = true)
  (b : M.side g v (!o) = true) : False := by
 cases o
 ·exact Bool.false_ne_true ((M.opposite g v a).symm.trans b)
 ·exact Bool.false_ne_true ((M.opposite g v b).symm.trans a)
theorem paintedFlip {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
  {c : Cut} (h : Paints M c g o) : Paints M (CutCheck.flip c) g (!o) := by
 refine ⟨h.right,?_,h.forbidsRight,?_⟩
 ·simpa [CutCheck.flip] using h.left
 ·simpa [CutCheck.flip] using h.forbidsLeft
theorem noOverlap {p q : Nat}
  (separate : ∀ v,p.testBit v = true → q.testBit v = true → False) :
  p &&& q = 0 := by
 apply Nat.eq_of_testBit_eq
 intro v
 simp only [Nat.testBit_and,Nat.zero_testBit]
 cases hp : p.testBit v <;> cases hq : q.testBit v <;> first
 | rfl
 | exact False.elim (separate v hp hq)
theorem paintedMerge {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
  {a b : Cut} (ha : Paints M a g o) (hb : Paints M b g o)
  (pa : Bare a) (pb : Bare b) : ∃ r,merge a b = some r ∧ Bare r ∧ Paints M r g o := by
 let r : Cut := ⟨a.posA ||| b.posA,a.posB ||| b.posB,a.negA ||| b.negA,
  a.negB ||| b.negB,a.pinA ||| b.pinA,a.pinB ||| b.pinB⟩
 have all : Paints M r g o := by
  constructor
  ·intro v h
   simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
   exact h.elim (ha.left v) (hb.left v)
  ·intro v h
   simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
   exact h.elim (ha.right v) (hb.right v)
  ·intro v h
   simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
   exact h.elim (ha.forbidsLeft v) (hb.forbidsLeft v)
  ·intro v h
   simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
   exact h.elim (ha.forbidsRight v) (hb.forbidsRight v)
 have cross : r.posA &&& r.posB = 0 := noOverlap
  (fun v x y => noDouble M (all.left v x) (all.right v y))
 have absentA : r.posA &&& r.negA = 0 := noOverlap
  (fun v x y => Bool.false_ne_true ((all.forbidsLeft v y).symm.trans (all.left v x)))
 have absentB : r.posB &&& r.negB = 0 := noOverlap
  (fun v x y => Bool.false_ne_true ((all.forbidsRight v y).symm.trans (all.right v x)))
 refine ⟨r,?_,?_,all⟩
 ·change
   (if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
    (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
   then none else some r) = some r
  simp [cross,absentA,absentB,pa.1,pa.2]
 ·simp [r,Bare,pa.1,pa.2,pb.1,pb.2]
theorem collision {α β : Type} [DecidableEq β] (f : α → β) (l : List α)
  (duplicated : ¬(l.map f).Nodup) :
  ∃ pre mid post a b,l = pre ++ a :: (mid ++ b :: post) ∧ f a = f b := by
 induction l with
 | nil => exact False.elim (duplicated List.nodup_nil)
 | cons a old ih =>
  by_cases ha : f a ∈ old.map f
  ·obtain ⟨b,inB,eq⟩ := List.mem_map.mp ha
   obtain ⟨mid,post,form⟩ := List.append_of_mem inB
   exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
  ·have rest : ¬List.Nodup (old.map f) := by
    intro yes
    exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
   obtain ⟨pre,mid,post,b,c,form,eq⟩ := ih rest
   exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩
def Identified {cap : List Nat} (M : Model cap) (board : List Cut) : Prop :=
 ∃ code : Cut → Nat × Bool,(board.map (fun c => (code c).1)).Nodup ∧
  ∀ c ∈ board,Bare c ∧ Paints M c (code c).1 (code c).2
def coalesce (board : List Cut) : List (List Cut) :=
 (selectPairs board).flatMap fun (a,b,tail) =>
  [b,CutCheck.flip b].filterMap (fun v => (merge a v).map fun w => canonical (w :: tail))
theorem coalesce_or_distinct {cap : List Nat} {M : Model cap} {board : List Cut}
  (possible : Feasible M board) : Identified M board ∨
  ∃ child ∈ coalesce board,child.length < board.length ∧ Feasible M child := by
 classical
 let code (c : Cut) : Nat × Bool :=
  if hc : c ∈ board then (possible c hc).2.choose else (0,false)
 have paint (c : Cut) (mem : c ∈ board) : Paints M c (code c).1 (code c).2 := by
  simpa [code,mem] using (possible c mem).2.choose_spec
 by_cases sep : (board.map (fun c => (code c).1)).Nodup
 ·exact Or.inl ⟨code,sep,fun c m => ⟨(possible c m).1,paint c m⟩⟩
 right
 obtain ⟨pre,mid,post,a,b,shape,same⟩ := collision _ _ sep
 let tail := pre ++ mid ++ post
 have ma : a ∈ board := by simp [shape]
 have mb : b ∈ board := by simp [shape]
 have rest {v : Cut} (h : v ∈ tail) : v ∈ board := by simp [tail] at h; simp [shape]; tauto
 have common : ∃ z ∈ [b,CutCheck.flip b],Bare z ∧ Paints M z (code a).1 (code a).2 := by
  by_cases eq : (code a).2 = (code b).2
  ·exact ⟨b,by simp,(possible b mb).1,same.symm ▸ eq.symm ▸ paint b mb⟩
  ·have opp : (!(code b).2) = (code a).2 := by cases A : (code a).2 <;> cases B : (code b).2 <;> simp_all
   exact ⟨CutCheck.flip b,by simp,⟨(possible b mb).1.2,(possible b mb).1.1⟩,
    same.symm ▸ opp ▸ paintedFlip (paint b mb)⟩
 obtain ⟨z,mz,bare,pz⟩ := common
 obtain ⟨w,mer,bw,pw⟩ := paintedMerge (paint a ma) pz (possible a ma).1 bare
 refine ⟨canonical (w::tail),List.mem_flatMap.mpr ⟨(a,b,tail),?_,?_⟩,?_,?_⟩
 ·rw [shape]
  exact selectPairs_complete pre mid post a b
 ·apply List.mem_filterMap.mpr
  exact ⟨z,mz,by simpa [mer]⟩
 ·have ins (x : Cut) (l : List Cut) : (CutCheck.insert x l).length = l.length + 1 := by
   induction l with
   | nil => rfl
   | cons a l ih =>
    unfold CutCheck.insert; split <;> simp [ih]
  have can (l : List Cut) : (canonical l).length = l.length := by
   induction l with
   | nil => rfl
   | cons a l ih => simpa [canonical,ins] using ih
  simp [can,shape,tail,List.length_append]
  omega
 ·apply feasible_canonical
  intro c mc
  rcases List.mem_cons.mp mc with rfl|h
  ·exact ⟨bw,code a,pw⟩
  ·exact possible c (rest h)
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open CutCheck
def overloaded (cap : List Nat) (b : List Cut) : Option Nat :=
 ((List.range cap.length).filter fun v => excessAt cap b v != 0).foldl (fun best v =>
  match best with
  | none => some v
  | some w => if (CutCheck.next v b).length < (CutCheck.next w b).length then some v else best) none
def firstStep (cap : List Nat) (b : List Cut) : List (List Cut) :=
 match overloaded cap b with
 | none => [b]
 | some v => if excessAt cap b v = 0 then [b] else (CutCheck.next v b).map canonical
theorem firstStep_cover {cap : List Nat} (M : Model cap) {b : List Cut} (possible : Feasible M b) :
  ∃ c ∈ firstStep cap b,Feasible M c := by
 unfold firstStep
 split
 ·exact ⟨b,by simp,possible⟩
 ·split
  ·exact ⟨b,by simp,possible⟩
  ·rename_i x h
   obtain ⟨c,hc,feas⟩ := stepCovers M possible (Nat.pos_of_ne_zero h)
   exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,feasible_canonical feas⟩
def frontier (cap : List Nat) : Nat → List (List Cut) → List (List Cut)
 | 0,bs => bs
 | k+1,bs =>
  let next := (bs.flatMap (firstStep cap)).eraseDups
  if next == bs then bs else frontier cap k next
theorem frontier_cover {cap : List Nat} (M : Model cap) (k : Nat) {bs : List (List Cut)}
  (candidate : ∃ b ∈ bs,Feasible M b) : ∃ c ∈ frontier cap k bs,Feasible M c := by
 induction k generalizing bs with
 | zero => exact candidate
 | succ k ih =>
  unfold frontier
  dsimp only
  split
  ·exact candidate
  ·obtain ⟨b,hb,possible⟩ := candidate
   obtain ⟨c,hc,feas⟩ := firstStep_cover M possible
   exact ih ⟨c,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨b,hb,hc⟩),feas⟩
def largestBoard : List (List Cut) → Nat
 | [] => 0
 | b::bs => max b.length (largestBoard bs)
theorem boardRoom {q : List Cut} {bs : List (List Cut)} (mem : q ∈ bs) : q.length ≤ largestBoard bs := by
 induction bs with
 | nil => simp at mem
 | cons b tail ih =>
  rcases List.mem_cons.mp mem with rfl | rest
  ·exact Nat.le_max_left _ _
  ·exact (ih rest).trans (Nat.le_max_right _ _)
def closureLayers : Nat → List (List Cut) → List (List Cut)
 | 0,bs => bs
 | n+1,bs =>
  if bs.isEmpty then [] else
   bs ++ closureLayers n ((bs.flatMap coalesce).eraseDups)
theorem closureLayers_cover {cap : List Nat} {M : Model cap} (k : Nat) (bs : List (List Cut))
  {q : List Cut} (present : q ∈ bs) (room : q.length ≤ k) (p : Feasible M q) :
  ∃ r ∈ closureLayers k bs,Identified M r := by
 induction k generalizing bs q with
 | zero =>
  have eq : q = [] := List.length_eq_zero_iff.mp (by omega)
  subst q
  exact ⟨[],present,fun _ => (0,false),by simp,by simp⟩
 | succ k ih =>
  have nz : bs.isEmpty = false := by cases bs <;> simp_all
  simp only [closureLayers,nz,Bool.false_eq_true,ite_false,List.mem_append]
  rcases coalesce_or_distinct p with id | ⟨c,mc,lt,feas⟩
  ·exact ⟨q,Or.inl present,id⟩
  ·obtain ⟨r,mr,id⟩ := ih ((bs.flatMap coalesce).eraseDups)
    (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨q,present,mc⟩)) (by omega) feas
   exact ⟨r,Or.inr mr,id⟩
def seeds (cap : List Nat) (b : List Cut) : List (List Cut) :=
 let bs := frontier cap b.length [canonical b]
 (closureLayers (largestBoard bs) bs).eraseDups
theorem seeds_cover {cap : List Nat} (M : Model cap) {b : List Cut} (p : Feasible M b) :
  ∃ q ∈ seeds cap b,Identified M q := by
 obtain ⟨q,hq,pq⟩ := frontier_cover M b.length (bs:=[canonical b]) ⟨canonical b,by simp,feasible_canonical p⟩
 obtain ⟨r,hr,id⟩ := closureLayers_cover _ _ hq (boardRoom hq) pq
 exact ⟨r,List.mem_eraseDups.mpr hr,id⟩
end Board124577Coverage
namespace Board124577Coverage
open Finset
open SparseFoundation.Group4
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
def column (v : Nat) : List Constraint → Nat → List (List Nat)
 | [],_ => [[]]
 | c :: more,k =>
  (List.range 4).flatMap fun x =>
   if allows c v x && (x==0 || k>0) then
    (column v more (if x==0 then k else k-1)).map (x :: ·)
   else []
def used : List Nat → Nat
 | [] => 0
 | x::xs => (if x==0 then 0 else 1)+used xs
theorem column_complete {v k : Nat} {rows : List Constraint} {xs : List Nat}
  (fit : List.Forall₂ (fun c x => x < 4 ∧ allows c v x = true) rows xs)
  (budget : used xs ≤ k) : xs ∈ column v rows k := by
 induction fit generalizing k with
 | nil => simp [column]
 | @cons c x cs xs ok tail ih =>
  simp only [used] at budget
  have has : x=0 ∨ k>0 := by by_cases eq : x = 0 <;> simp_all <;> omega
  have rest : used xs ≤ (if x==0 then k else k-1) := by by_cases eq : x = 0 <;> simp_all <;> omega
  apply List.mem_flatMap.mpr
  refine ⟨x,List.mem_range.mpr ok.1,?_⟩
  have yes : (allows c v x && (x==0 || decide (k>0))) = true := by simpa [ok.2] using has
  simp only [yes,ite_true]
  exact List.mem_map.mpr ⟨xs,ih rest,rfl⟩
def allColumns (rows : List Constraint) : List (Nat × Nat) → List (List (List Nat))
 | [] => [[]]
 | vk::others => (column vk.1 rows vk.2).flatMap fun c =>
  (allColumns rows others).map (c :: ·)
theorem columns_complete {rows : List Constraint} {caps : List (Nat × Nat)} {cs : List (List Nat)}
  (fit : List.Forall₂ (fun vk c => c ∈ column vk.1 rows vk.2) caps cs) :
  cs ∈ allColumns rows caps := by
 induction fit with
 | nil => simp [allColumns]
 | cons ok _ ih =>
  exact List.mem_flatMap.mpr ⟨_,ok,List.mem_map.mpr ⟨_,ih,rfl⟩⟩
def allowedArcs (arcs : List (Nat × Nat)) (cols : List (List Nat)) : Bool :=
 arcs.all fun (i,j) => (cols.getD j []).zip (cols.getD i []) |>.all fun (a,b) =>
  a &&& b == a
def nonemptyRows (m : Nat) (cols : List (List Nat)) : Bool :=
 (List.range m).all fun w => cols.any fun col => col.getD w 0 != 0
def completed (caps : List (Nat × Nat)) (arcs : List (Nat × Nat)) (seed : List Constraint)
  (slack : Nat) : List (List (List Nat)) :=
 (List.range (slack+1)).flatMap fun extra =>
  let rows := seed ++ List.replicate extra Constraint.empty
  (allColumns rows caps).filter (fun mat => allowedArcs arcs mat && nonemptyRows rows.length mat)
theorem completed_cover {caps arcs seed slack extra cs}
  (size : extra ≤ slack)
  (fits : List.Forall₂ (fun vk c => c ∈ column vk.1 (seed ++ List.replicate extra Constraint.empty) vk.2) caps cs)
  (arcsOk : allowedArcs arcs cs = true) (bits : nonemptyRows (seed.length+extra) cs = true) :
  cs ∈ completed caps arcs seed slack := by
 apply List.mem_flatMap.mpr
 refine ⟨extra,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨columns_complete fits,?_⟩⟩
 simpa [arcsOk] using bits
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open CutCheck
open Board124577Screen.Target
open Board124577ProducerOrders
abbrev Arcs := List (Nat × Nat)
def inheritMask (n : Nat) (arcs : Arcs) (bits : Nat) : Nat :=
 bits ||| rootMask n (fun v => arcs.any fun vw => vw.1==v && bits.testBit vw.2)
def term (n : Nat) (arcs : Arcs) (c : Cut) : Constraint :=
 ⟨inheritMask n arcs c.posA,inheritMask n arcs c.posB,c.posA,c.posB,c.negA,c.negB⟩
def spare (n u : Nat) : Nat :=
 if n*4096+u == 37084 then 1 else
 if n*4096+u == 37097 then 1 else
 if n*4096+u == 37112 then 1 else
 if n*4096+u == 41404 then 1 else
 0
def actualCap (n u : Nat) (arcs : Arcs) (v : Nat) :=
 (if u.testBit v then 1 else 2 + spare n u) + arcs.countP (fun vw=>vw.1==v)
def demand (qs : List Constraint) (v : Nat) := qs.countP (fun c => (c.posL ||| c.posR).testBit v)
def decodeRow (cols : List (List Nat)) (j : Nat) : Pair :=
 (rootMask cols.length (fun v => ((cols.getD v []).getD j 0).testBit 0),
  rootMask cols.length (fun v => ((cols.getD v []).getD j 0).testBit 1))
def knownRaw (m : Finite.Matching) (mask : Nat) : Nat :=
 rootMask 36 fun i => mask.testBit (Finite.locate (classes m) (i/6)) ||
  mask.testBit (Finite.locate (classes m) (6+(i % 6)))
def canonicalPair (p : Pair) : Pair := (min p.1 p.2,max p.1 p.2)
def insertPair (x : Pair) : List Pair → List Pair
 | [] => [x]
 | y::ys => if x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2) then x::y::ys
   else y::insertPair x ys
def sortedFamily (ps : List Pair) : List Pair := ps.foldr insertPair []
theorem insertPair_perm (x : Pair) (ps : List Pair) : (insertPair x ps).Perm (x::ps) := by
 induction ps with
 | nil => exact .refl _
 | cons y ys ih =>
  unfold insertPair
  split
  ·exact .refl _
  ·exact (List.Perm.cons y ih).trans (List.Perm.swap _ _ _)
theorem sortedFamily_perm (ps : List Pair) : (sortedFamily ps).Perm ps := by
 induction ps with
 | nil => exact .refl _
 | cons x tail ih => exact (insertPair_perm x (sortedFamily tail)).trans (List.Perm.cons x ih)
def physical (m : Finite.Matching) (cols : List (List Nat)) : List Pair :=
 let rows := (cols.head?.getD []).length
 sortedFamily ((List.range rows).map fun j =>
  let (a,b) := decodeRow cols j
  canonicalPair (knownRaw m a,knownRaw m b))
def pureCount (xs : List Nat) : Nat := xs.countP (fun x => x == 1 || x == 2)
def critical (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) (v : Nat) : Bool :=
 !u.testBit v && decide (actualCap n u arcs v ≤ pureCount (cols.getD v []))
def supportedSource (n u : Nat) (a : Arcs) (v s : Nat) : Bool :=
 if s == n then decide (0 < spare n u) else s == v || a.contains (v,s)
def criticalGroup (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) (s : Nat) : List Nat :=
 (List.range n).filter fun v => critical n u arcs cols v && supportedSource n u arcs v s
def paintsGroup (vs : List Nat) (cols : List (List Nat)) (j : Nat) : Bool :=
 [1,2].any fun color => vs.all fun v => (cols.getD v []).getD j 0 == color
def sharedColumns (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) : Bool :=
 let rows := (cols.head?.getD []).length
 (List.range (n+1)).all fun s =>
  let vs := criticalGroup n u arcs cols s
  vs.isEmpty || decide (∃ i : Fin rows,∃ j : Fin rows,i ≠ j ∧
   paintsGroup vs cols i.val = true ∧ paintsGroup vs cols j.val = true)
def touchGroup (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) (s : Nat) : List Nat :=
 (List.range n).filter fun v => (!u.testBit v &&
  decide (actualCap n u arcs v ≤ used (cols.getD v []))) && supportedSource n u arcs v s
def paintsTouch (vs : List Nat) (cols : List (List Nat)) (j : Nat) (bit : Bool) : Bool :=
 vs.all fun v => ((cols.getD v []).getD j 0).testBit (if bit then 1 else 0)
def touchColumns (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) : Bool :=
 let rows := (cols.head?.getD []).length
 (List.range (n+1)).all fun s =>
  let vs := touchGroup n u arcs cols s
  vs.isEmpty || decide (∃ i : Fin rows,∃ a : Bool,∃ j : Fin rows,∃ b : Bool,
   (i ≠ j ∨ a ≠ b) ∧ paintsTouch vs cols i.val a = true ∧ paintsTouch vs cols j.val b = true)
def maskStock (n : Nat) := (List.range n).map (fun i => 2^i)
def maskRows (cols : List (List Nat)) := (List.range (cols.head?.getD []).length).map (decodeRow cols)
def freshMeet (p : Nat × Nat) : Bool := (p.1 &&& p.2) != p.1 && (p.1 &&& p.2) != p.2
def maskSeeds (n : Nat) (rows : List (Nat × Nat)) := 0 :: (maskStock n ++ (rows.filter freshMeet).map (fun p => p.1 &&& p.2))
def maskNeeds (n : Nat) (rows : List (Nat × Nat)) :=
 ((rows.flatMap (fun p => [p.1,p.2])).filter (fun w => !(maskSeeds n rows).contains w)).dedup
def twoLive (p : Nat × Nat) : Bool := p.1 != 0 && p.2 != 0 && (p.1 &&& p.2) == 0
def readyParts (pool : List Nat) (w : Nat) : Bool :=
 let ps := pool.filter fun a => decide (a < w) && (a ||| w) == w
 ps.any fun a => ps.any fun b => (a ||| b) == w
def pairUnions : List Nat → List Nat
 | [] => []
 | c::cs => cs.map (fun d => c ||| d) ++ pairUnions cs
def growUnions : Nat → List Nat → List Nat → Bool
 | _,_,[] => true
 | 0,_,_::_ => false
 | room+1,pool,w::more =>
  let inside := if room == 0 then more.foldl (fun x y => x &&& y) w else w
  let parts := pool.filter fun a => (a ||| inside) == inside && (a != w && a != 0)
  ((pairUnions parts).eraseDups.filter fun x => x != w && !pool.contains x).any fun x =>
   growUnions room (x::pool) ((w::more).filter fun v => !(v != x && pool.any fun a => a != v && (a ||| x) == v))
def feasibleUnions (seeds : List Nat) (budget : Nat) (_fuel : Nat) (known : List Nat) : Bool :=
 decide (known.length ≤ budget) &&
  growUnions (budget - known.length) (seeds ++ known) (known.filter fun w => !readyParts (seeds ++ known) w)
open Finset
theorem pairUnions_mem {cs : List Nat} {c d : Nat} (hc : c ∈ cs) (hd : d ∈ cs) (ne : c ≠ d) :
  c ||| d ∈ pairUnions cs := by
 induction cs with
 | nil => simp at hc
 | cons a t ih =>
  rw [pairUnions,List.mem_append]
  rcases List.mem_cons.mp hc with ec | tc
  ·rcases List.mem_cons.mp hd with ed | td
   ·exact (ne (ec.trans ed.symm)).elim
   ·exact Or.inl (List.mem_map.mpr ⟨d,td,by rw [ec]⟩)
  ·rcases List.mem_cons.mp hd with ed | td
   ·exact Or.inl (List.mem_map.mpr ⟨c,tc,by rw [ed]; exact Nat.or_comm _ _⟩)
   ·exact Or.inr (ih tc td)
theorem or_sub_left {a b w : Nat} (h : a ||| b = w) : a ||| w = w := by
 rw [←h,←Nat.or_assoc,Nat.or_self]
theorem or_sub_trans {a b w : Nat} (h : a ||| b = b) (k : b ||| w = w) : a ||| w = w := by
 rw [←k,←Nat.or_assoc,h]
theorem freshUnion {seeds pool : List Nat} {U : Finset Nat}
  (joins : ∀ w ∈ U,∃ a ∈ seeds.toFinset ∪ U,∃ b ∈ seeds.toFinset ∪ U,a<w ∧ b<w ∧ a ||| b = w)
  (base : ∀ a ∈ seeds,a ∈ pool) (v : Nat) (hv : v ∈ U) (out : v ∉ pool) :
  ∃ x ∈ U,x ∉ pool ∧ x ||| v = v ∧ ∃ c ∈ pool,∃ d ∈ pool,c < x ∧ d < x ∧ c ||| d = x := by
 induction v using Nat.strong_induction_on with
 | ind v ih =>
  obtain ⟨a,ma,b,mb,la,lb,val⟩ := joins v hv
  have inU {t : Nat} (m : t ∈ seeds.toFinset ∪ U) (no : t ∉ pool) : t ∈ U :=
   (mem_union.mp m).resolve_left fun s => no (base _ (List.mem_toFinset.mp s))
  by_cases pa : a ∈ pool
  ·by_cases pb : b ∈ pool
   ·exact ⟨v,hv,out,Nat.or_self v,a,pa,b,pb,la,lb,val⟩
   ·obtain ⟨x,xu,xo,xs,rest⟩ := ih b lb (inU mb pb) pb
    exact ⟨x,xu,xo,or_sub_trans xs (or_sub_left ((Nat.or_comm b a).trans val)),rest⟩
  ·obtain ⟨x,xu,xo,xs,rest⟩ := ih a la (inU ma pa) pa
   exact ⟨x,xu,xo,or_sub_trans xs (or_sub_left val),rest⟩
theorem inside_fold {x : Nat} (l : List Nat) (w : Nat) (hw : x ||| w = w) (all : ∀ v ∈ l,x ||| v = v) :
  x ||| l.foldl (fun x y => x &&& y) w = l.foldl (fun x y => x &&& y) w := by
 induction l generalizing w with
 | nil => exact hw
 | cons a t ih =>
  apply ih (w &&& a)
  ·rw [Nat.or_and_distrib_left,hw,all a (by simp)]
  ·exact fun v hv => all v (by simp [hv])
theorem growUnions_sound {seeds : List Nat} {U : Finset Nat}
  (joins : ∀ w ∈ U,∃ a ∈ seeds.toFinset ∪ U,∃ b ∈ seeds.toFinset ∪ U,a<w ∧ b<w ∧ a ||| b = w)
  (room : Nat) (pool un : List Nat) (base : ∀ a ∈ seeds,a ∈ pool)
  (count : (U \ pool.toFinset).card ≤ room) (inU : ∀ w ∈ un,w ∈ U ∧ w ∈ pool)
  (unready : ∀ w ∈ un,∀ a ∈ pool,∀ b ∈ pool,a < w → b < w → a ||| b ≠ w) :
  growUnions room pool un = true := by
 induction room generalizing pool un with
 | zero =>
  cases un with
  | nil => simp [growUnions]
  | cons w more =>
   exfalso
   obtain ⟨wu,wp⟩ := inU w (by simp)
   obtain ⟨a,ma,b,mb,la,lb,val⟩ := joins w wu
   have none : U \ pool.toFinset = ∅ := card_eq_zero.mp (by omega)
   have getIn {t : Nat} (m : t ∈ seeds.toFinset ∪ U) : t ∈ pool := by
    rcases mem_union.mp m with s | u
    ·exact base _ (List.mem_toFinset.mp s)
    ·by_contra no
     have : t ∈ U \ pool.toFinset := mem_sdiff.mpr ⟨u,fun h => no (List.mem_toFinset.mp h)⟩
     simp [none] at this
   exact unready w (by simp) a (getIn ma) b (getIn mb) la lb val
 | succ room ih =>
  cases un with
  | nil => simp [growUnions]
  | cons w more =>
   have step (v : Nat) (hv : v ∈ w::more) : ∃ x ∈ U,x ∉ pool ∧ x ||| v = v ∧
     ∃ c ∈ pool,∃ d ∈ pool,c < x ∧ d < x ∧ c ||| d = x := by
    obtain ⟨vu,vp⟩ := inU v hv
    obtain ⟨a,ma,b,mb,la,lb,val⟩ := joins v vu
    have inner {t : Nat} (m : t ∈ seeds.toFinset ∪ U) (no : t ∉ pool) : t ∈ U :=
     (mem_union.mp m).resolve_left fun s => no (base _ (List.mem_toFinset.mp s))
    by_cases pa : a ∈ pool
    ·by_cases pb : b ∈ pool
     ·exact (unready v hv a pa b pb la lb val).elim
     ·obtain ⟨x,xu,xo,xs,rest⟩ := freshUnion joins base b (inner mb pb) pb
      exact ⟨x,xu,xo,or_sub_trans xs (or_sub_left ((Nat.or_comm b a).trans val)),rest⟩
    ·obtain ⟨x,xu,xo,xs,rest⟩ := freshUnion joins base a (inner ma pa) pa
     exact ⟨x,xu,xo,or_sub_trans xs (or_sub_left val),rest⟩
   obtain ⟨x,xu,xo,xs,c,hc,d,hd,lc,ld,val⟩ := step w (by simp)
   have wp := (inU w (by simp)).2
   have xw : x ≠ w := fun e => xo (e ▸ wp)
   have xle : x ≤ w := by rw [←xs]; exact Nat.left_le_or
   unfold growUnions
   apply List.any_eq_true.mpr
   refine ⟨x,?_,?_⟩
   ·apply List.mem_filter.mpr
    refine ⟨List.mem_eraseDups.mpr ?_,by simp [xw,xo]⟩
    have within : x ||| (if room == 0 then more.foldl (fun x y => x &&& y) w else w) =
      (if room == 0 then more.foldl (fun x y => x &&& y) w else w) := by
     split
     next z =>
      have z0 : room = 0 := by simpa using z
      apply inside_fold _ _ xs
      intro v hv
      obtain ⟨y,yu,yo,ys,_⟩ := step v (by simp [hv])
      have one := card_le_one.mp (by omega : (U \ pool.toFinset).card ≤ 1)
      have eq := one x (mem_sdiff.mpr ⟨xu,fun h => xo (List.mem_toFinset.mp h)⟩)
       y (mem_sdiff.mpr ⟨yu,fun h => yo (List.mem_toFinset.mp h)⟩)
      exact eq ▸ ys
     next => exact xs
    have part {t : Nat} (ht : t ∈ pool) (lt : t < x) (sub : t ||| x = x) (other : t ≠ 0) :
      t ∈ pool.filter fun a => (a ||| (if room == 0 then more.foldl (fun x y => x &&& y) w else w)) ==
       (if room == 0 then more.foldl (fun x y => x &&& y) w else w) && (a != w && a != 0) := by
     apply List.mem_filter.mpr
     refine ⟨ht,?_⟩
     have tw : t ≠ w := by omega
     simp only [or_sub_trans sub within,beq_self_eq_true,Bool.true_and]
     simp [tw,other]
    have c0 : c ≠ 0 := by rintro rfl; rw [Nat.zero_or] at val; omega
    have d0 : d ≠ 0 := by rintro rfl; rw [Nat.or_zero] at val; omega
    have cd : c ≠ d := by rintro rfl; rw [Nat.or_self] at val; omega
    rw [←val]
    rw [←val] at lc ld
    exact pairUnions_mem (part hc (val ▸ lc) (or_sub_left val) c0)
     (part hd (val ▸ ld) (or_sub_left ((Nat.or_comm d c).trans val)) d0) cd
   ·apply ih
    ·exact fun a ha => List.mem_cons_of_mem _ (base a ha)
    ·have less : U \ (x::pool).toFinset ⊂ U \ pool.toFinset := by
      apply (ssubset_iff_of_subset ?_).mpr
      ·exact ⟨x,mem_sdiff.mpr ⟨xu,fun h => xo (List.mem_toFinset.mp h)⟩,by simp⟩
      ·intro t ht
       simp only [mem_sdiff,List.toFinset_cons,mem_insert,not_or] at ht ⊢
       exact ⟨ht.1,ht.2.2⟩
     have := card_lt_card less
     omega
    ·intro v hv
     obtain ⟨m,_⟩ := List.mem_filter.mp hv
     exact ⟨(inU v m).1,List.mem_cons_of_mem _ (inU v m).2⟩
    ·intro v hv a ha b hb la lb eq
     obtain ⟨m,test⟩ := List.mem_filter.mp hv
     have fails (t : Nat) (ht : t ∈ pool) (lt : t < v) (xlt : x < v) (e : t ||| x = v) : False := by
      have hit : (v != x && pool.any fun a => a != v && (a ||| x) == v) = true := by
       apply Bool.and_eq_true_iff.mpr
       refine ⟨by simp; omega,List.any_eq_true.mpr ⟨t,ht,?_⟩⟩
       simp [e]; omega
      rw [hit] at test
      simp at test
     rcases List.mem_cons.mp ha with ea | ta
     ·rcases List.mem_cons.mp hb with eb | tb
      ·rw [ea,eb,Nat.or_self] at eq; omega
      ·exact fails b tb lb (ea ▸ la) (by rw [←ea,Nat.or_comm]; exact eq)
     ·rcases List.mem_cons.mp hb with eb | tb
      ·exact fails a ta la (eb ▸ lb) (by rw [←eb]; exact eq)
      ·exact unready v m a ta b tb la lb eq
theorem feasible_sound (seeds : List Nat) (U : Finset Nat) (budget : Nat) (bound : U.card ≤ budget)
  (joins : ∀ w ∈ U,∃ a ∈ seeds.toFinset ∪ U,∃ b ∈ seeds.toFinset ∪ U,a<w ∧ b<w ∧ a ||| b = w) :
  ∀ fuel known,known.Nodup → known.toFinset ⊆ U → feasibleUnions seeds budget fuel known = true := by
 intro fuel known nd sub
 have len : known.length ≤ U.card := by
  rw [←List.toFinset_card_of_nodup nd]; exact card_le_card sub
 unfold feasibleUnions
 apply Bool.and_eq_true_iff.mpr
 refine ⟨decide_eq_true (len.trans bound),growUnions_sound joins _ _ _ (fun a ha => List.mem_append_left _ ha) ?_ ?_ ?_⟩
 ·have small : U \ (seeds ++ known).toFinset ⊆ U \ known.toFinset := by
   intro t ht
   simp only [mem_sdiff,List.toFinset_append,mem_union,not_or] at ht ⊢
   exact ⟨ht.1,ht.2.2⟩
  have c := card_le_card small
  rw [card_sdiff_of_subset sub,List.toFinset_card_of_nodup nd] at c
  omega
 ·intro w hw
  have m := (List.mem_filter.mp hw).1
  exact ⟨sub (List.mem_toFinset.mpr m),List.mem_append_right _ m⟩
 ·intro w hw a ha b hb la lb eq
  obtain ⟨_,test⟩ := List.mem_filter.mp hw
  have hit : readyParts (seeds ++ known) w = true := by
   have p {t s : Nat} (ht : t ∈ seeds ++ known) (lt : t < w) (e : t ||| s = w) :
     t ∈ (seeds ++ known).filter fun a => decide (a < w) && (a ||| w) == w :=
    List.mem_filter.mpr ⟨ht,by simp [lt,or_sub_left e]⟩
   exact List.any_eq_true.mpr ⟨a,p ha la eq,List.any_eq_true.mpr ⟨b,p hb lb ((Nat.or_comm b a).trans eq),by simp [eq]⟩⟩
  rw [hit] at test
  simp at test
def massReplay (cap n : Nat) (cols : List (List Nat)) : Bool :=
 let rows := maskRows cols
 let base := rows.length + rows.countP twoLive
 let known := maskNeeds n rows
 decide (base + known.length ≤ cap+n) &&
  (if cap+n < base + known.length + 4 then
    feasibleUnions (maskSeeds n rows) (cap+n-base) 4 known else true)
def carrierFamilyList : List (List Pair) := [[(1056964608,54539268082),(1091039359,30551164700),(27279595097,68191256544)],
[(1056964608,54539321330),(1091039359,30551164700),(27279595097,68191256544)],
[(1056964608,54539321330),(27269633625,68191256544),(30551164700,35996039295)],
[(1056964608,54539321330),(27269633625,68225335266),(30551164700,35996039295)],
[(1056964608,54539321330),(27279595097,68191256544),(30551164700,35996039295)],
[(1056964608,54542675954),(1091039359,30551164700),(27279595097,68191256544)],
[(1056964608,54542729202),(1091039359,30551164700),(27279595097,68191256544)],
[(1056964608,54542729202),(27279595097,68191256544),(30551164700,35996039295)]]
theorem prefix_getD {α : Type} (a b : List α) {v : Nat} (hv : v < a.length) (d : α) :
  (a++b).getD v d = a.getD v d := by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hv]
theorem fits_allColumns {rows : List Constraint} {caps : List (Nat × Nat)} {cs}
  (h : cs ∈ allColumns rows caps) : List.Forall₂ (fun xs c => c ∈ xs)
   (caps.map (fun p => column p.1 rows p.2)) cs := by
 induction caps generalizing cs with
 | nil => simp [allColumns] at h; subst cs; exact .nil
 | cons v rest ih =>
  obtain ⟨x,hx,hcs⟩ := List.mem_flatMap.mp h
  obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hcs
  exact .cons hx (ih ht)
def sources (n u : Nat) (arcs : Arcs) : List Nat :=
 ((if spare n u == 0 then [] else [n]) ++ arcs.map Prod.snd).eraseDups.filter fun s => decide (s < n+1)
theorem sources_in {n u : Nat} {arcs : Arcs} {s : Nat} (h : s ∈ sources n u arcs) : s ∈ List.range (n+1) :=
 List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp h).2)
def fastShared (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) : Bool :=
 (sources n u arcs).all fun s =>
  let vs := criticalGroup n u arcs cols s
  vs.isEmpty || decide (2 ≤ (List.range (cols.head?.getD []).length).countP fun i => paintsGroup vs cols i)
theorem two_count {p : Nat → Bool} {k i j : Nat} (hi : i < k) (hj : j < k) (ne : i ≠ j) (pi : p i = true)
  (pj : p j = true) : 2 ≤ (List.range k).countP p := by
 rw [List.countP_eq_length_filter]
 have nd : ((List.range k).filter p).Nodup := List.nodup_range.filter _
 rw [←List.toFinset_card_of_nodup nd]
 have sub : ({i,j} : Finset Nat) ⊆ ((List.range k).filter p).toFinset := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  ·exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hi,pi⟩)
  ·rw [Finset.mem_singleton.mp h]
   exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hj,pj⟩)
 have := Finset.card_le_card sub
 rwa [Finset.card_pair ne] at this
theorem fast_shared {n u : Nat} {arcs : Arcs} {cols : List (List Nat)} (h : sharedColumns n u arcs cols = true) :
  fastShared n u arcs cols = true := by
 apply List.all_eq_true.mpr
 intro s hs
 have t := List.all_eq_true.mp h s (sources_in hs)
 rcases Bool.or_eq_true_iff.mp t with e | e
 ·exact Bool.or_eq_true_iff.mpr (Or.inl e)
 ·obtain ⟨i,j,ne,pi,pj⟩ := of_decide_eq_true e
  exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (two_count i.isLt j.isLt (fun q => ne (Fin.ext q)) pi pj)))
def touchCell (vs : List Nat) (cols : List (List Nat)) (k : Nat) : Bool :=
 paintsTouch vs cols (k / 2) (k % 2 == 1)
def fastTouch (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) : Bool :=
 (sources n u arcs).all fun s =>
  let vs := touchGroup n u arcs cols s
  vs.isEmpty || decide (2 ≤ (List.range (2*(cols.head?.getD []).length)).countP fun k => touchCell vs cols k)
theorem cell_code (vs : List Nat) (cols : List (List Nat)) (i : Nat) (a : Bool) :
  touchCell vs cols (2*i+a.toNat) = paintsTouch vs cols i a := by
 cases a
 ·simp [touchCell]
 ·have d : (2*i+1)/2 = i := by omega
  have m : (2*i+1)%2 = 1 := by omega
  simp [touchCell,d,m]
theorem fast_touch {n u : Nat} {arcs : Arcs} {cols : List (List Nat)} (h : touchColumns n u arcs cols = true) :
  fastTouch n u arcs cols = true := by
 apply List.all_eq_true.mpr
 intro s hs
 have t := List.all_eq_true.mp h s (sources_in hs)
 rcases Bool.or_eq_true_iff.mp t with e | e
 ·exact Bool.or_eq_true_iff.mpr (Or.inl e)
 ·obtain ⟨i,a,j,b,ne,pi,pj⟩ := of_decide_eq_true e
  have li := i.isLt
  have lj := j.isLt
  apply Bool.or_eq_true_iff.mpr
  right
  apply decide_eq_true
  apply two_count (i := 2*i.val+a.toNat) (j := 2*j.val+b.toNat)
  ·cases a <;> simp <;> omega
  ·cases b <;> simp <;> omega
  ·rcases ne with q | q
   ·have q' : i.val ≠ j.val := fun e => q (Fin.ext e)
    cases a <;> cases b <;> simp <;> omega
   ·cases a <;> cases b <;> simp at q ⊢ <;> omega
  ·exact (cell_code _ _ _ _).trans pi
  ·exact (cell_code _ _ _ _).trans pj
def gridMask : Nat → Nat
 | 0 => 0
 | r+1 => (gridMask r <<< 24) ||| 4097
theorem gridMask_bit {R k : Nat} (h : (gridMask R).testBit k = true) :
  ∃ r < R,∃ s < 2,k = 24*r+12*s := by
 induction R generalizing k with
 | zero => simp [gridMask] at h
 | succ R ih =>
  rw [gridMask,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h | h
  ·rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at h
   obtain ⟨r,hr,s,hs,e⟩ := ih h.2
   have := of_decide_eq_true h.1
   exact ⟨r+1,by omega,s,hs,by omega⟩
  ·have small : k < 13 := by
    by_contra big
    have z : Nat.testBit 4097 k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 4097 < 2^13) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [z] at h; exact Bool.false_ne_true h
   have table : ∀ k < 13,Nat.testBit 4097 k = true → k = 0 ∨ k = 12 := by decide
   rcases table k small h with rfl | rfl
   ·exact ⟨0,by omega,0,by omega,rfl⟩
   ·exact ⟨0,by omega,1,by omega,rfl⟩
def cellWord (x : Nat) : Nat := [0,1,4096,4097].getD x 0
def packCol : List Nat → Nat
 | [] => 0
 | x::t => (packCol t <<< 24) ||| cellWord x
theorem cellWord_low : ∀ x < 4,∀ s < 2,∀ i < 12,
  (cellWord x).testBit (12*s+i) = (decide (i = 0) && x.testBit s) := by decide
theorem cellWord_high {x k : Nat} (hx : x < 4) (hk : 24 ≤ k) : (cellWord x).testBit k = false := by
 have small : ∀ x < 4,cellWord x < 2^24 := by decide
 exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (small x hx) (Nat.pow_le_pow_right (by norm_num) hk))
theorem packCol_bit (xs : List Nat) (small : ∀ x ∈ xs,x < 4) (r s i : Nat) (hs : s < 2) (hi : i < 12) :
  (packCol xs).testBit (24*r+12*s+i) = (decide (i = 0) && (xs.getD r 0).testBit s) := by
 induction xs generalizing r with
 | nil => simp [packCol]
 | cons x t ih =>
  have hx := small x (by simp)
  rw [packCol,Nat.testBit_or,Nat.testBit_shiftLeft]
  cases r with
  | zero =>
   have low : ¬ 24 ≤ 24*0+12*s+i := by omega
   have e : 24*0+12*s+i = 12*s+i := by omega
   rw [e] at low ⊢
   simp only [low,decide_false,Bool.false_and,Bool.false_or,List.getD_cons_zero]
   exact cellWord_low x hx s hs i hi
  | succ r =>
   have hk : 24 ≤ 24*(r+1)+12*s+i := by omega
   have e : 24*(r+1)+12*s+i-24 = 24*r+12*s+i := by omega
   simp only [hk,decide_true,Bool.true_and,e,cellWord_high hx hk,Bool.or_false,List.getD_cons_succ]
   exact ih (fun y hy => small y (by simp [hy])) r
theorem packCol_shift (xs : List Nat) (small : ∀ x ∈ xs,x < 4) (v r s i : Nat) (hv : v < 12) (hs : s < 2)
  (hi : i < 12) : (packCol xs <<< v).testBit (24*r+12*s+i) = (decide (i = v) && (xs.getD r 0).testBit s) := by
 rw [Nat.testBit_shiftLeft]
 by_cases le : v ≤ i
 ·have hk : v ≤ 24*r+12*s+i := by omega
  have e : 24*r+12*s+i-v = 24*r+12*s+(i-v) := by omega
  rw [e,packCol_bit xs small r s (i-v) hs (by omega)]
  have q : (i - v = 0) ↔ (i = v) := by omega
  simp [hk,q]
 ·have ne : i ≠ v := by omega
  simp only [ne,decide_false,Bool.false_and,Bool.and_eq_false_iff]
  by_cases hk : v ≤ 24*r+12*s+i
  ·right
   by_cases one : s = 1
   ·have e : 24*r+12*s+i-v = 24*r+12*0+(12+i-v) := by omega
    have nz : ¬ (12+i-v = 0) := by omega
    rw [e,packCol_bit xs small r 0 (12+i-v) (by omega) (by omega)]
    simp [nz]
   ·have r0 : 0 < r := by omega
    have e : 24*r+12*s+i-v = 24*(r-1)+12*1+(12+i-v) := by omega
    have nz : ¬ (12+i-v = 0) := by omega
    rw [e,packCol_bit xs small (r-1) 1 (12+i-v) (by omega) (by omega)]
    simp [nz]
  ·left; simpa using hk
def packFrom : Nat → List (List Nat) → Nat → Nat
 | _,[],W => W
 | v,c::cs,W => packFrom (v+1) cs (W ||| (packCol c <<< v))
theorem packFrom_bit (cs : List (List Nat)) (small : ∀ c ∈ cs,∀ x ∈ c,x < 4) (v W r s i : Nat)
  (hv : v + cs.length ≤ 12) (hs : s < 2) (hi : i < 12) :
  (packFrom v cs W).testBit (24*r+12*s+i) =
   (W.testBit (24*r+12*s+i) || (decide (v ≤ i) && ((cs.getD (i-v) []).getD r 0).testBit s)) := by
 induction cs generalizing v W with
 | nil => simp [packFrom]
 | cons c t ih =>
  simp only [List.length_cons] at hv
  rw [packFrom,ih (fun d hd => small d (by simp [hd])) (v+1) _ (by omega),Nat.testBit_or,
   packCol_shift c (small c (by simp)) v r s i (by omega) hs hi,Bool.or_assoc]
  congr 1
  by_cases e : i = v
  ·subst e
   have a : ¬ i+1 ≤ i := by omega
   simp [a]
  ·by_cases l : v ≤ i
   ·have a : v+1 ≤ i := by omega
    have b : i - v = (i-(v+1))+1 := by omega
    simp only [e,l,a,b,decide_false,decide_true,Bool.false_and,Bool.false_or,Bool.true_and,List.getD_cons_succ]
   ·have a : ¬ v+1 ≤ i := by omega
    simp [e,l,a]
def rowsOf (R W : Nat) : List (Nat × Nat) :=
 (List.range R).map fun r => (Nat.mod (Nat.shiftRight W (24*r)) 4096,Nat.mod (Nat.shiftRight W (24*r+12)) 4096)
theorem rowsOf_pack (cs : List (List Nat)) (small : ∀ c ∈ cs,∀ x ∈ c,x < 4) (len : cs.length ≤ 12) :
  rowsOf (cs.head?.getD []).length (packFrom 0 cs 0) = maskRows cs := by
 have part (r s : Nat) (hs : s < 2) : Nat.mod (Nat.shiftRight (packFrom 0 cs 0) (24*r+12*s)) 4096 =
   rootMask cs.length (fun v => ((cs.getD v []).getD r 0).testBit s) := by
  change (packFrom 0 cs 0 >>> (24*r+12*s)) % 2^12 = _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  apply Bool.eq_iff_iff.mpr
  rw [rootMask_bit]
  by_cases hi : i < 12
  ·rw [packFrom_bit cs small 0 0 r s i (by omega) hs hi]
   by_cases inside : i < cs.length
   ·simp [hi,inside]
   ·have out : cs.getD i [] = [] := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : cs.length ≤ i)]
    simp [inside,out]
  ·have : ¬ i < cs.length := by omega
   simp [hi,this]
 unfold rowsOf maskRows decodeRow
 apply List.map_congr_left
 intro r _
 apply Prod.ext
 ·simpa using part r 0 (by omega)
 ·simpa using part r 1 (by omega)
def barred (c : Constraint) : Nat × Nat × Nat × Nat :=
 (c.posL ||| c.posR ||| c.pureL ||| c.pureR,c.posR ||| c.pureR ||| c.negL,
  c.posL ||| c.pureL ||| c.negR,c.pureL ||| c.pureR)
theorem barred_allows (c : Constraint) (v : Nat) :
  allows c v 0 = !(barred c).1.testBit v ∧ allows c v 1 = !(barred c).2.1.testBit v ∧
  allows c v 2 = !(barred c).2.2.1.testBit v ∧ allows c v 3 = !(barred c).2.2.2.testBit v := by
 simp only [allows,barred,Nat.testBit_or]
 generalize c.posL.testBit v = a
 generalize c.posR.testBit v = b
 generalize c.pureL.testBit v = d
 generalize c.pureR.testBit v = e
 generalize c.negL.testBit v = f
 generalize c.negR.testBit v = g
 revert a b d e f g
 decide
def blockIf (b : Bool) (xs : List Nat) : List Nat := match b with
 | true => []
 | false => xs
def colWords (v : Nat) : List (Nat × Nat × Nat × Nat) → Nat → List Nat
 | [],_ => [0]
 | f::more,k =>
  blockIf (bitAt f.1 v) ((colWords v more k).map fun w => Nat.lor (Nat.shiftLeft w 24) 0) ++
  match k with
  | 0 => []
  | k+1 =>
   blockIf (bitAt f.2.1 v) ((colWords v more k).map fun w => Nat.lor (Nat.shiftLeft w 24) 1) ++
   (blockIf (bitAt f.2.2.1 v) ((colWords v more k).map fun w => Nat.lor (Nat.shiftLeft w 24) 4096) ++
    blockIf (bitAt f.2.2.2 v) ((colWords v more k).map fun w => Nat.lor (Nat.shiftLeft w 24) 4097))
theorem colWords_mem {v : Nat} {rows : List Constraint} {k : Nat} {xs : List Nat} (h : xs ∈ column v rows k) :
  packCol xs ∈ colWords v (rows.map barred) k := by
 induction rows generalizing k xs with
 | nil =>
  simp only [column,List.mem_singleton] at h
  simp [h,packCol,colWords]
 | cons c more ih =>
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
  have x4 := List.mem_range.mp hx
  split at h
  next ok =>
   obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
   simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
   have q := ih ht
   obtain ⟨a0,a1,a2,a3⟩ := barred_allows c v
   rw [packCol,List.map_cons,colWords.eq_def]
   dsimp only
   interval_cases x
   ·apply List.mem_append_left
    have off : bitAt (barred c).1 v = false := by rw [bitAt_eq]; simpa [a0] using ok.1
    rw [off]
    exact List.mem_map.mpr ⟨_,by simpa using q,rfl⟩
   ·apply List.mem_append_right
    cases k with
    | zero => simp at ok
    | succ k =>
     simp only [Nat.reduceBEq,Bool.false_eq_true,ite_false,Nat.add_sub_cancel] at q
     dsimp only
     apply List.mem_append_left
     have off : bitAt (barred c).2.1 v = false := by rw [bitAt_eq]; simpa [a1] using ok.1
     rw [off]
     exact List.mem_map.mpr ⟨_,q,rfl⟩
   ·apply List.mem_append_right
    cases k with
    | zero => simp at ok
    | succ k =>
     simp only [Nat.reduceBEq,Bool.false_eq_true,ite_false,Nat.add_sub_cancel] at q
     dsimp only
     apply List.mem_append_right
     apply List.mem_append_left
     have off : bitAt (barred c).2.2.1 v = false := by rw [bitAt_eq]; simpa [a2] using ok.1
     rw [off]
     exact List.mem_map.mpr ⟨_,q,rfl⟩
   ·apply List.mem_append_right
    cases k with
    | zero => simp at ok
    | succ k =>
     simp only [Nat.reduceBEq,Bool.false_eq_true,ite_false,Nat.add_sub_cancel] at q
     dsimp only
     apply List.mem_append_right
     apply List.mem_append_right
     have off : bitAt (barred c).2.2.2 v = false := by rw [bitAt_eq]; simpa [a3] using ok.1
     rw [off]
     exact List.mem_map.mpr ⟨_,q,rfl⟩
  next => simp at h
theorem column_small {v : Nat} {rows : List Constraint} {k : Nat} {xs : List Nat} (h : xs ∈ column v rows k) :
  xs.length = rows.length ∧ ∀ x ∈ xs,x < 4 := by
 induction rows generalizing k xs with
 | nil =>
  simp only [column,List.mem_singleton] at h
  simp [h]
 | cons c more ih =>
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
  split at h
  next =>
   obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
   obtain ⟨l,s⟩ := ih ht
   refine ⟨by simp [l],?_⟩
   intro y hy
   rcases List.mem_cons.mp hy with rfl | hy
   ·exact List.mem_range.mp hx
   ·exact s y hy
  next => simp at h
def arcsHold (arcs : Arcs) (M v W : Nat) : Bool :=
 arcs.all fun ij => match Nat.beq (Nat.max ij.1 ij.2) v with
  | false => true
  | true => Nat.beq (Nat.land (Nat.land (Nat.shiftRight W ij.2) (Nat.shiftRight W ij.1)) M)
    (Nat.land (Nat.shiftRight W ij.2) M)
def walkWords (arcs : Arcs) (M : Nat) : Nat → List (List Nat) → Nat → List Nat
 | _,[],W => [W]
 | v,opts::rest,W => opts.flatMap fun c =>
  match arcsHold arcs M v (Nat.lor W (Nat.shiftLeft c v)) with
  | true => walkWords arcs M (v+1) rest (Nat.lor W (Nat.shiftLeft c v))
  | false => []
theorem packFrom_append (a b : List (List Nat)) (v W : Nat) :
  packFrom v (a++b) W = packFrom (v+a.length) b (packFrom v a W) := by
 induction a generalizing v W with
 | nil => simp [packFrom]
 | cons c t ih =>
  rw [List.cons_append,packFrom,packFrom,ih]
  congr 1
  simp only [List.length_cons]; omega
theorem zip_cell {A B : List Nat} {r R : Nat} (la : A.length = R) (lb : B.length = R) (hr : r < R) :
  (A.getD r 0,B.getD r 0) ∈ A.zip B := by
 have hz : r < (A.zip B).length := by rw [List.length_zip,la,lb]; omega
 have m := List.getElem_mem hz
 rw [List.getElem_zip] at m
 rw [List.getD_eq_getElem A 0 (by omega),List.getD_eq_getElem B 0 (by omega)]
 exact m
theorem arcs_prefix {arcs : Arcs} {pre post : List (List Nat)} {R : Nat}
  (small : ∀ c ∈ pre,c.length = R ∧ ∀ x ∈ c,x < 4) (len : pre.length ≤ 12)
  (h : allowedArcs arcs (pre++post) = true) (v : Nat) (hv : v+1 = pre.length) :
  arcsHold arcs (gridMask R) v (packFrom 0 pre 0) = true := by
 apply List.all_eq_true.mpr
 intro ij mem
 cases e : Nat.beq (Nat.max ij.1 ij.2) v
 ·rfl
 ·have top : Nat.max ij.1 ij.2 = v := Nat.eq_of_beq_eq_true e
  have hi : ij.1 < pre.length := by have : ij.1 ≤ Nat.max ij.1 ij.2 := Nat.le_max_left _ _; omega
  have hj : ij.2 < pre.length := by have : ij.2 ≤ Nat.max ij.1 ij.2 := Nat.le_max_right _ _; omega
  have ok := List.all_eq_true.mp h ij mem
  simp only [prefix_getD pre post hi,prefix_getD pre post hj] at ok
  apply (Nat.beq_eq).mpr
  change ((packFrom 0 pre 0 >>> ij.2) &&& (packFrom 0 pre 0 >>> ij.1)) &&& gridMask R =
   (packFrom 0 pre 0 >>> ij.2) &&& gridMask R
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and,Nat.testBit_shiftRight]
  cases g : (gridMask R).testBit k
  ·simp
  ·obtain ⟨r,hr,s,hs,rfl⟩ := gridMask_bit g
   have cell (t : Nat) (ht : t < pre.length) : (packFrom 0 pre 0).testBit (t+(24*r+12*s)) =
     ((pre.getD t []).getD r 0).testBit s := by
    rw [Nat.add_comm,packFrom_bit pre (fun c hc => (small c hc).2) 0 0 r s t (by omega) hs (by omega)]
    simp
   rw [cell _ hi,cell _ hj]
   have li : (pre.getD ij.1 []).length = R := by
    rw [List.getD_eq_getElem _ _ hi]; exact (small _ (List.getElem_mem hi)).1
   have lj : (pre.getD ij.2 []).length = R := by
    rw [List.getD_eq_getElem _ _ hj]; exact (small _ (List.getElem_mem hj)).1
   have pair := zip_cell lj li hr
   have sub := beq_iff_eq.mp (List.all_eq_true.mp ok _ pair)
   have b := congrArg (fun w => Nat.testBit w s) sub
   simp only [Nat.testBit_and] at b
   rw [b]
theorem walkWords_mem {arcs : Arcs} {R : Nat} (pre cs : List (List Nat)) (dom : List (List Nat))
  (fit : List.Forall₂ (fun opts c => packCol c ∈ opts) dom cs)
  (small : ∀ c ∈ pre++cs,c.length = R ∧ ∀ x ∈ c,x < 4) (len : (pre++cs).length ≤ 12)
  (h : allowedArcs arcs (pre++cs) = true) :
  packFrom 0 (pre++cs) 0 ∈ walkWords arcs (gridMask R) pre.length dom (packFrom 0 pre 0) := by
 induction fit generalizing pre with
 | nil => simp [walkWords]
 | @cons opts c rest tail hc ht ih =>
  apply List.mem_flatMap.mpr
  refine ⟨packCol c,hc,?_⟩
  have shape : pre++c::tail = (pre++[c])++tail := by simp
  have word : Nat.lor (packFrom 0 pre 0) (Nat.shiftLeft (packCol c) pre.length) = packFrom 0 (pre++[c]) 0 := by
   rw [packFrom_append,Nat.zero_add]; rfl
  have ok : arcsHold arcs (gridMask R) pre.length (packFrom 0 (pre++[c]) 0) = true := by
   apply arcs_prefix (post := tail) (fun d hd => small d (by rw [shape]; exact List.mem_append_left _ hd))
   ·have := len; simp only [List.length_append,List.length_cons,List.length_nil] at this ⊢; omega
   ·rw [←shape]; exact h
   ·simp
  rw [word,ok]
  have next := ih (pre++[c]) (by rw [←shape]; exact small) (by rw [←shape]; exact len) (by rw [←shape]; exact h)
  rw [shape]
  simpa using next
def completedRows (caps : List (Nat × Nat)) (arcs : Arcs) (seed : List Constraint) (slack : Nat) :
  List (List (Nat × Nat)) :=
 (List.range (slack+1)).flatMap fun extra =>
  let rows := (seed ++ List.replicate extra Constraint.empty).map barred
  ((walkWords arcs (gridMask rows.length) 0 (caps.map fun p => colWords p.1 rows p.2) 0).map
   (rowsOf rows.length)).filter fun rs => rs.all fun p => !Nat.beq (Nat.lor p.1 p.2) 0
theorem completed_rows_ok {caps : List (Nat × Nat)} {arcs : Arcs} {seed : List Constraint} {slack : Nat}
  {cs : List (List Nat)} (h : cs ∈ completed caps arcs seed slack) (some : 0 < cs.length) (len : cs.length ≤ 12) :
  maskRows cs ∈ completedRows caps arcs seed slack := by
 obtain ⟨extra,hx,h⟩ := List.mem_flatMap.mp h
 obtain ⟨inside,bits⟩ := List.mem_filter.mp h
 obtain ⟨arcsOk,rowsOk⟩ := Bool.and_eq_true_iff.mp bits
 have fit := fits_allColumns inside
 let rows := seed ++ List.replicate extra Constraint.empty
 have each : ∀ c ∈ cs,c.length = rows.length ∧ ∀ x ∈ c,x < 4 := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hc
  have l := fit.length_eq
  have m := (List.forall₂_iff_get.mp fit).2 i (by omega) hi
  simp only [List.get_eq_getElem,List.getElem_map] at m
  exact column_small m
 have height : (cs.head?.getD []).length = rows.length := by
  cases cs with
  | nil => simp at some
  | cons c t => simpa using (each c (by simp)).1
 have dom : List.Forall₂ (fun opts c => packCol c ∈ opts)
   (caps.map fun p => colWords p.1 (rows.map barred) p.2) cs := by
  rw [List.forall₂_map_left_iff] at fit ⊢
  exact fit.imp fun _ _ m => colWords_mem m
 have walk := walkWords_mem (R := rows.length) [] cs _ dom each len arcsOk
 apply List.mem_flatMap.mpr
 refine ⟨extra,hx,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨packFrom 0 cs 0,?_,?_⟩,?_⟩⟩
 ·simpa [rows,packFrom] using walk
 ·have e := rowsOf_pack cs (fun c hc => (each c hc).2) len
  rw [height] at e
  simpa [rows] using e
 ·apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  rw [height] at hr
  obtain ⟨c,hc,nz⟩ := List.any_eq_true.mp (List.all_eq_true.mp rowsOk r hr)
  obtain ⟨v,hv,rfl⟩ := List.getElem_of_mem hc
  have x4 : cs[v].getD r 0 < 4 := by
   rw [List.getD_eq_getElem _ _ (by rw [(each _ hc).1]; exact List.mem_range.mp hr)]
   exact (each _ hc).2 _ (List.getElem_mem _)
  have live : ∀ x < 4,x ≠ 0 → (x.testBit 0 = true ∨ x.testBit 1 = true) := by decide
  have get : cs.getD v [] = cs[v] := List.getD_eq_getElem _ _ hv
  cases z : Nat.beq (Nat.lor (decodeRow cs r).1 (decodeRow cs r).2) 0
  ·rfl
  ·exfalso
   have zero : (decodeRow cs r).1 ||| (decodeRow cs r).2 = 0 := Nat.eq_of_beq_eq_true z
   have b := congrArg (fun w => Nat.testBit w v) zero
   simp only [Nat.testBit_or,Nat.zero_testBit,Bool.or_eq_false_iff] at b
   rcases live _ x4 (by simpa using nz) with q | q
   ·have : (decodeRow cs r).1.testBit v = true := rootMask_bit.mpr ⟨hv,by rw [get]; exact q⟩
    rw [b.1] at this; exact Bool.false_ne_true this
   ·have : (decodeRow cs r).2.testBit v = true := rootMask_bit.mpr ⟨hv,by rw [get]; exact q⟩
    rw [b.2] at this; exact Bool.false_ne_true this
theorem completed_shape {caps : List (Nat × Nat)} {arcs : Arcs} {seed : List Constraint} {slack : Nat}
  {cs : List (List Nat)} (h : cs ∈ completed caps arcs seed slack) :
  cs.length = caps.length ∧ ∃ R,∀ c ∈ cs,c.length = R ∧ ∀ x ∈ c,x < 4 := by
 obtain ⟨extra,hx,h⟩ := List.mem_flatMap.mp h
 have fit := fits_allColumns (List.mem_filter.mp h).1
 refine ⟨by simpa using fit.length_eq.symm,(seed ++ List.replicate extra Constraint.empty).length,?_⟩
 intro c hc
 obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hc
 have l := fit.length_eq
 have m := (List.forall₂_iff_get.mp fit).2 i (by omega) hi
 simp only [List.get_eq_getElem,List.getElem_map] at m
 exact column_small m
def allSupports (m : Finite.Matching) (u : Nat) (arcs : Arcs) (qs : List Cut) : List (List Pair) :=
 let n := (classes m).length
 let tags := qs.map (term n arcs)
 let caps := (List.range n).map (fun v => (v,actualCap n u arcs v))
 if tags.any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
  caps.any (fun (v,c) => demand tags v > c) then []
 else
  let spare := (caps.map (fun (v,c) => c - demand tags v)).sum
  ((completed caps arcs tags spare).filter (fun cols => (fastShared n u arcs cols && fastTouch n u arcs cols) && massReplay 5 n cols && ((!carrierFamilyList.contains (physical m cols)) || massReplay 4 n cols))).map (physical m)
def cellOf (a b : Bool) : Nat := match a,b with
 | false,false => 0
 | true,false => 1
 | false,true => 2
 | true,true => 3
theorem cellOf_bits : ∀ x < 4,cellOf (x.testBit 0) (x.testBit 1) = x := by decide
def colsOf (n : Nat) (rows : List (Nat × Nat)) : List (List Nat) :=
 (List.range n).map fun v => rows.map fun p => cellOf (bitAt p.1 v) (bitAt p.2 v)
theorem colsOf_mask {cs : List (List Nat)} {R : Nat} (some : 0 < cs.length)
  (each : ∀ c ∈ cs,c.length = R ∧ ∀ x ∈ c,x < 4) : colsOf cs.length (maskRows cs) = cs := by
 have height : (cs.head?.getD []).length = R := by
  cases cs with
  | nil => simp at some
  | cons c t => simpa using (each c (by simp)).1
 apply List.ext_getElem (by simp [colsOf])
 intro v h1 hv
 obtain ⟨l,s⟩ := each cs[v] (List.getElem_mem hv)
 simp only [colsOf,List.getElem_map,List.getElem_range]
 apply List.ext_getElem (by simp [maskRows,height,l])
 intro r h2 hr
 have get : cs.getD v [] = cs[v] := List.getD_eq_getElem _ _ hv
 have cell : (cs[v]).getD r 0 = cs[v][r] := List.getD_eq_getElem _ _ hr
 have b (s : Nat) : (rootMask cs.length fun v => ((cs.getD v []).getD r 0).testBit s).testBit v = (cs[v][r]).testBit s := by
  apply Bool.eq_iff_iff.mpr
  rw [rootMask_bit,get,cell]
  simp [hv]
 simp only [maskRows,List.getElem_map,List.getElem_range,decodeRow,bitAt_eq,b]
 exact cellOf_bits _ (s _ (List.getElem_mem hr))
def rawOf : List Nat → Nat → Nat → Nat
 | [],_,_ => 0
 | l::ls,v,w => match bitAt w v with
  | true => Nat.lor l (rawOf ls (v+1) w)
  | false => rawOf ls (v+1) w
theorem rawOf_bit (ls : List Nat) (v w i : Nat) :
  (rawOf ls v w).testBit i = true ↔ ∃ k < ls.length,w.testBit (v+k) = true ∧ (ls.getD k 0).testBit i = true := by
 induction ls generalizing v with
 | nil => simp [rawOf]
 | cons l ls ih =>
  have split : (∃ k < (l::ls).length,w.testBit (v+k) = true ∧ ((l::ls).getD k 0).testBit i = true) ↔
    (w.testBit v = true ∧ l.testBit i = true) ∨
    ∃ k < ls.length,w.testBit (v+1+k) = true ∧ (ls.getD k 0).testBit i = true := by
   constructor
   ·rintro ⟨k,hk,a,b⟩
    cases k with
    | zero => exact Or.inl ⟨by simpa using a,by simpa using b⟩
    | succ k => exact Or.inr ⟨k,by simpa using hk,by rw [show v+1+k = v+(k+1) by omega]; exact a,by simpa using b⟩
   ·rintro (⟨a,b⟩ | ⟨k,hk,a,b⟩)
    ·exact ⟨0,by simp,by simpa using a,by simpa using b⟩
    ·exact ⟨k+1,by simpa using hk,by rw [show v+(k+1) = v+1+k by omega]; exact a,by simpa using b⟩
  rw [split,←ih (v+1),rawOf,bitAt_eq]
  cases h : w.testBit v
  ·simp
  ·change (l ||| rawOf ls (v+1) w).testBit i = true ↔ _
   rw [Nat.testBit_or,Bool.or_eq_true]
   simp
def lineTable (m : Finite.Matching) : List Nat :=
 (List.range (classes m).length).map fun v =>
  rootMask 36 fun i => Nat.beq (Finite.locate (classes m) (i/6)) v || Nat.beq (Finite.locate (classes m) (6+(i % 6))) v
theorem locate_lt {cs : List Nat} (some : 0 < cs.length) (v : Nat) : Finite.locate cs v < cs.length := by
 unfold Finite.locate
 cases h : cs.findIdx? (fun s => s.testBit v) with
 | none => simpa using some
 | some k => exact (List.findIdx?_eq_some_iff_getElem.mp h).1
theorem rawOf_known {m : Finite.Matching} (some : 0 < (classes m).length) (w : Nat) :
  rawOf (lineTable m) 0 w = knownRaw m w := by
 apply Nat.eq_of_testBit_eq
 intro i
 apply Bool.eq_iff_iff.mpr
 rw [rawOf_bit,knownRaw,rootMask_bit]
 have entry (k : Nat) (hk : k < (classes m).length) : (lineTable m).getD k 0 =
   rootMask 36 fun i => Nat.beq (Finite.locate (classes m) (i/6)) k || Nat.beq (Finite.locate (classes m) (6+(i % 6))) k := by
  rw [List.getD_eq_getElem _ _ (by simpa [lineTable] using hk)]
  simp [lineTable]
 have len : (lineTable m).length = (classes m).length := by simp [lineTable]
 rw [len]
 constructor
 ·rintro ⟨k,hk,a,b⟩
  rw [entry k hk,rootMask_bit,Bool.or_eq_true] at b
  rw [Nat.zero_add] at a
  refine ⟨b.1,Bool.or_eq_true_iff.mpr ?_⟩
  rcases b.2 with e | e
  ·left; rw [Nat.eq_of_beq_eq_true e]; exact a
  ·right; rw [Nat.eq_of_beq_eq_true e]; exact a
 ·rintro ⟨hi,h⟩
  rcases Bool.or_eq_true_iff.mp h with a | a
  ·refine ⟨_,locate_lt some (i/6),by rw [Nat.zero_add]; exact a,?_⟩
   rw [entry _ (locate_lt some _),rootMask_bit]
   exact ⟨hi,Bool.or_eq_true_iff.mpr (Or.inl (Nat.beq_refl _))⟩
  ·refine ⟨_,locate_lt some (6+(i % 6)),by rw [Nat.zero_add]; exact a,?_⟩
   rw [entry _ (locate_lt some _),rootMask_bit]
   exact ⟨hi,Bool.or_eq_true_iff.mpr (Or.inr (Nat.beq_refl _))⟩
def famOf (lines : List Nat) (rows : List (Nat × Nat)) : List Pair :=
 sortedFamily (rows.map fun p => canonicalPair (rawOf lines 0 p.1,rawOf lines 0 p.2))
theorem famOf_mask {m : Finite.Matching} (some : 0 < (classes m).length) (cs : List (List Nat)) :
  famOf (lineTable m) (maskRows cs) = physical m cs := by
 simp only [famOf,maskRows,physical,List.map_map,rawOf_known some]
 rfl
def sameFam : List Pair → List Pair → Bool
 | [],[] => true
 | p::ps,q::qs => match Nat.beq p.2 q.2 with
  | true => match Nat.beq p.1 q.1 with
   | true => sameFam ps qs
   | false => false
  | false => false
 | [],_::_ => false
 | _::_,[] => false
theorem sameFam_eq {a b : List Pair} (h : sameFam a b = true) : a = b := by
 induction a generalizing b with
 | nil => cases b with
  | nil => rfl
  | cons => simp [sameFam] at h
 | cons p ps ih => cases b with
  | nil => simp [sameFam] at h
  | cons q qs =>
   rw [sameFam] at h
   cases x : Nat.beq p.2 q.2 <;> rw [x] at h
   ·exact absurd h Bool.false_ne_true
   ·cases y : Nat.beq p.1 q.1 <;> rw [y] at h
    ·exact absurd h Bool.false_ne_true
    ·rw [ih h,Prod.ext (Nat.eq_of_beq_eq_true y) (Nat.eq_of_beq_eq_true x)]
def massRows (cap n : Nat) (rows : List (Nat × Nat)) : Bool :=
 let base := rows.length + rows.countP twoLive
 let known := maskNeeds n rows
 decide (base + known.length ≤ cap+n) &&
  (if cap+n < base + known.length + 4 then
    feasibleUnions (maskSeeds n rows) (cap+n-base) 4 known else true)
theorem massRows_eq (cap n : Nat) (cs : List (List Nat)) : massRows cap n (maskRows cs) = massReplay cap n cs := rfl
def joins : List Nat → Nat → Nat → Bool
 | [],_,_ => false
 | a::as,x,v => match Nat.beq (Nat.lor a x) v with
  | true => match Nat.beq a v with
   | true => joins as x v
   | false => true
  | false => joins as x v
theorem joins_eq (as : List Nat) (x v : Nat) :
  joins as x v = as.any fun a => a != v && (a ||| x) == v := by
 induction as with
 | nil => rfl
 | cons a as ih =>
  rw [joins,List.any_cons,ih]
  have e : (a != v && (a ||| x) == v) = (!Nat.beq a v && Nat.beq (Nat.lor a x) v) := by
   rw [bne,nat_beq,nat_beq]; rfl
  rw [e]
  cases Nat.beq (Nat.lor a x) v <;> cases Nat.beq a v <;> simp
def within : List Nat → Nat → Nat → List Nat
 | [],_,_ => []
 | a::as,inside,w => match Nat.beq (Nat.lor a inside) inside with
  | true => match Nat.beq a w with
   | true => within as inside w
   | false => match Nat.beq a 0 with
    | true => within as inside w
    | false => a::within as inside w
  | false => within as inside w
theorem within_eq (as : List Nat) (inside w : Nat) :
  within as inside w = as.filter fun a => (a ||| inside) == inside && (a != w && a != 0) := by
 induction as with
 | nil => rfl
 | cons a as ih =>
  rw [within,List.filter_cons,ih]
  have e : ((a ||| inside) == inside && (a != w && a != 0)) =
    (Nat.beq (Nat.lor a inside) inside && (!Nat.beq a w && !Nat.beq a 0)) := by
   rw [bne,bne,nat_beq,nat_beq,nat_beq]; rfl
  rw [e]
  cases Nat.beq (Nat.lor a inside) inside <;> cases Nat.beq a w <;> cases Nat.beq a 0 <;> simp
def unready : List Nat → Nat → List Nat → List Nat
 | [],_,_ => []
 | v::vs,x,pool => match Nat.beq v x with
  | true => v::unready vs x pool
  | false => match joins pool x v with
   | true => unready vs x pool
   | false => v::unready vs x pool
theorem unready_eq (vs : List Nat) (x : Nat) (pool : List Nat) :
  unready vs x pool = vs.filter fun v => !(v != x && pool.any fun a => a != v && (a ||| x) == v) := by
 induction vs with
 | nil => rfl
 | cons v vs ih =>
  rw [unready,List.filter_cons,ih,joins_eq]
  have e : (v != x) = !Nat.beq v x := by rw [bne,nat_beq]
  rw [e]
  cases Nat.beq v x <;> cases (pool.any fun a => a != v && (a ||| x) == v) <;> simp
def tryPairs (go : Nat → Bool) (w : Nat) (pool : List Nat) (c : Nat) : List Nat → Bool
 | [] => false
 | d::ds => match Nat.beq (Nat.lor c d) w with
  | true => tryPairs go w pool c ds
  | false => match hasWord pool (Nat.lor c d) with
   | true => tryPairs go w pool c ds
   | false => match go (Nat.lor c d) with
    | true => true
    | false => tryPairs go w pool c ds
def tryAll (go : Nat → Bool) (w : Nat) (pool : List Nat) : List Nat → Bool
 | [] => false
 | c::cs => match tryPairs go w pool c cs with
  | true => true
  | false => tryAll go w pool cs
theorem tryPairs_eq (go : Nat → Bool) (w : Nat) (pool : List Nat) (c : Nat) (ds : List Nat) :
  tryPairs go w pool c ds = (ds.map fun d => c ||| d).any fun x => (x != w && !pool.contains x) && go x := by
 induction ds with
 | nil => rfl
 | cons d ds ih =>
  rw [tryPairs,List.map_cons,List.any_cons,ih,hasWord_eq]
  have e : ((c ||| d) != w) = !Nat.beq (Nat.lor c d) w := by rw [bne,nat_beq]; rfl
  rw [e]
  change _ = ((!Nat.beq (Nat.lor c d) w && !pool.contains (Nat.lor c d)) && go (Nat.lor c d) || _)
  cases Nat.beq (Nat.lor c d) w <;> cases pool.contains (Nat.lor c d) <;> cases go (Nat.lor c d) <;> simp
theorem tryAll_eq (go : Nat → Bool) (w : Nat) (pool cs : List Nat) :
  tryAll go w pool cs = ((pairUnions cs).eraseDups.filter fun x => x != w && !pool.contains x).any go := by
 have plain : tryAll go w pool cs = (pairUnions cs).any fun x => (x != w && !pool.contains x) && go x := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
   rw [tryAll,pairUnions,List.any_append,ih,tryPairs_eq]
   cases (cs.map fun d => c ||| d).any fun x => (x != w && !pool.contains x) && go x <;> simp
 rw [plain,List.any_filter]
 apply Bool.eq_iff_iff.mpr
 simp only [List.any_eq_true,List.mem_eraseDups]
def growWords : Nat → List Nat → List Nat → Bool
 | _,_,[] => true
 | 0,_,_::_ => false
 | room+1,pool,w::more =>
  tryAll (fun x => growWords room (x::pool) (unready (w::more) x pool)) w pool
   (within pool (match room with
    | 0 => more.foldl Nat.land w
    | _+1 => w) w)
theorem growWords_eq (room : Nat) (pool need : List Nat) : growWords room pool need = growUnions room pool need := by
 induction room generalizing pool need with
 | zero => cases need <;> simp [growWords,growUnions]
 | succ room ih =>
  cases need with
  | nil => simp [growWords,growUnions]
  | cons w more =>
   rw [growWords.eq_def,growUnions]
   dsimp only
   rw [tryAll_eq,within_eq]
   simp only [ih,unready_eq]
   cases room <;> rfl
def massWords (cap n : Nat) (rows : List (Nat × Nat)) : Bool :=
 let seeds := maskSeeds n rows
 let known := lone ((rows.flatMap fun p => [p.1,p.2]).filter fun w => !hasWord seeds w)
 match Nat.ble (rows.length + rows.countP twoLive + known.length) (cap+n) with
 | false => false
 | true => match Nat.ble (rows.length + rows.countP twoLive + known.length + 4) (cap+n) with
  | true => true
  | false =>
   growWords (cap+n-(rows.length + rows.countP twoLive)-known.length) (seeds ++ known)
    (known.filter fun w => !readyParts (seeds ++ known) w)
theorem massWords_ok {cap n : Nat} {rows : List (Nat × Nat)} (h : massRows cap n rows = true) :
  massWords cap n rows = true := by
 have known : lone ((rows.flatMap fun p => [p.1,p.2]).filter fun w => !hasWord (maskSeeds n rows) w) =
   maskNeeds n rows := by
  rw [lone_eq]
  simp only [hasWord_eq,maskNeeds]
 unfold massWords
 dsimp only
 rw [known]
 unfold massRows at h
 dsimp only at h
 obtain ⟨fits,rest⟩ := Bool.and_eq_true_iff.mp h
 rw [Nat.ble_eq_true_of_le (of_decide_eq_true fits)]
 dsimp only
 cases big : Nat.ble (rows.length + rows.countP twoLive + (maskNeeds n rows).length + 4) (cap+n)
 ·have small : cap+n < rows.length + rows.countP twoLive + (maskNeeds n rows).length + 4 := by
   by_contra no
   rw [Nat.ble_eq_true_of_le (by omega)] at big
   exact Bool.noConfusion big
  rw [ite_eq_left small] at rest
  unfold feasibleUnions at rest
  dsimp only
  rw [growWords_eq]
  exact (Bool.and_eq_true_iff.mp rest).2
 ·rfl
def familyTable : List (List (List Pair)) := [familyBatch0,familyBatch1,familyBatch2,familyBatch3,familyBatch4,familyBatch5,familyBatch6,familyBatch7,familyBatch8,familyBatch9,familyBatch10,familyBatch11,familyBatch12,familyBatch13,familyBatch14,familyBatch15,familyBatch16,familyBatch17,familyBatch18]
def famKey (fam : List Pair) : Nat := Nat.mod (fam.foldl (fun s p => Nat.add (Nat.add s p.1) p.2) 0) 19
theorem familyTable_mem {k : Nat} {f : List Pair} (h : f ∈ familyTable.getD k []) : f ∈ families := by
 have flat : families = familyTable.flatten := by
  simp only [families,familyTable,List.flatten_cons,List.flatten_nil,List.append_assoc,List.append_nil]
 rw [flat]
 by_cases hk : k < familyTable.length
 ·rw [List.getD_eq_getElem _ _ hk] at h
  exact List.mem_flatten.mpr ⟨_,List.getElem_mem hk,h⟩
 ·rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)] at h
  simp at h
def quickRows (lines : List Nat) (n u : Nat) (arcs : Arcs) (rows : List (Nat × Nat)) : Bool :=
 (familyTable.getD (famKey (famOf lines rows)) []).any (sameFam (famOf lines rows)) ||
  !(massWords 5 n rows && ((!carrierFamilyList.contains (famOf lines rows)) || massWords 4 n rows) &&
   (fastShared n u arcs (colsOf n rows) && fastTouch n u arcs (colsOf n rows)))
def quickSupports (m : Finite.Matching) (u : Nat) (arcs : Arcs) (qs : List Cut) : Bool :=
 let n := (classes m).length
 let tags := qs.map (term n arcs)
 let caps := (List.range n).map (fun v => (v,actualCap n u arcs v))
 if tags.any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
  caps.any (fun (v,c) => demand tags v > c) then true
 else
  let spare := (caps.map (fun (v,c) => c - demand tags v)).sum
  decide (0 < n ∧ n ≤ 12) && (completedRows caps arcs tags spare).all (quickRows (lineTable m) n u arcs)
theorem quick_ok {m : Finite.Matching} {u : Nat} {arcs : Arcs} {qs : List Cut} (h : quickSupports m u arcs qs = true) :
  (allSupports m u arcs qs).all families.contains = true := by
 apply List.all_eq_true.mpr
 intro fam mem
 unfold allSupports at mem
 unfold quickSupports at h
 dsimp only at mem h
 split at mem
 ·simp at mem
 next guard =>
  rw [if_neg guard,Bool.and_eq_true] at h
  obtain ⟨size,all⟩ := h
  obtain ⟨some,len⟩ := of_decide_eq_true size
  obtain ⟨cs,hc,rfl⟩ := List.mem_map.mp mem
  obtain ⟨inside,pass⟩ := List.mem_filter.mp hc
  obtain ⟨csLen,R,each⟩ := completed_shape inside
  have csn : cs.length = (classes m).length := by simpa using csLen
  have ok := List.all_eq_true.mp all _ (completed_rows_ok inside (by omega) (by omega))
  unfold quickRows at ok
  have back := colsOf_mask (by omega) each
  rw [csn] at back
  rw [back,famOf_mask some] at ok
  rcases Bool.or_eq_true_iff.mp ok with hit | no
  ·obtain ⟨f,hf,e⟩ := List.any_eq_true.mp hit
   rw [sameFam_eq e]
   exact List.contains_iff_mem.mpr (familyTable_mem hf)
  ·exfalso
   simp only [Bool.and_eq_true] at pass
   obtain ⟨⟨columns,mass⟩,carry⟩ := pass
   have m5 := massWords_ok (massRows_eq 5 _ cs ▸ mass)
   have side : ((!carrierFamilyList.contains (physical m cs)) || massWords 4 (classes m).length (maskRows cs)) = true := by
    rcases Bool.or_eq_true_iff.mp carry with a | a
    ·exact Bool.or_eq_true_iff.mpr (Or.inl a)
    ·exact Bool.or_eq_true_iff.mpr (Or.inr (massWords_ok (massRows_eq 4 _ cs ▸ a)))
   rw [m5,side,Bool.and_eq_true_iff.mpr columns] at no
   exact absurd no (by decide)
def certifiedSeeds (m : Finite.Matching) (u : Nat) (arcs : Arcs) : List (List Cut) :=
 let n := (classes m).length
 seeds ((List.range n).map (actualCap n u arcs)) (rootCuts n (forcedGraph m true) (forcedGraph m false) u)
def screen (m : Finite.Matching) (u : Nat) (arcs : Arcs) : Bool :=
 (certifiedSeeds m u arcs).all fun qs => (allSupports m u arcs qs).all families.contains
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Fanout Finset Board124577Endpoints
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
def RawTouch (x g : Fin N) : Prop :=
 D.isOr g = false ∧ ∃ p ∈ D.parents g,D.value {x} p = true
theorem rawGate {x g : Fin N} (hit : RawTouch (D:=D) x g) : g ∉ D.input := by
 intro inp
 obtain ⟨_,p,mem,_⟩ := hit
 simp [D.inputParents g inp] at mem
theorem countsRaw (T : Finset (Fin N)) {slack : Nat} (sat : S.excess ≤ T.card + slack)
  (forks : ∀ t ∈ T,2 ≤ D.outdeg t) {x : Fin N} (inp : x ∈ D.input) (gates : Finset (Fin N))
  (hit : ∀ g ∈ gates,RawTouch (D:=D) x g) :
  gates.card ≤ 1+(S.active x ∩ T).card + slack := by
 classical
 let A := S.active x
 let J := gates ∩ A
 let L := leaving D.parents A
 have meets (g : Fin N) (mem : g ∈ J) :
   g ∈ (S.active x).erase x ∧ 2 ≤ (D.parents g ∩ S.active x).card := by
  obtain ⟨mg,inside⟩ := mem_inter.mp mem
  have h := hit g mg
  have notInput := rawGate h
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
  simpa [L,leaving] using (show g ∉ A ∧ ∃ p ∈ A,p ∈ D.parents g from ⟨off,p,S.active_eq.mpr on,mp⟩)
 have less := card_le_card leaves
 have total := Finset.card_sdiff_add_card_inter gates A
 change L.card + (gates ∩ A).card ≤ _ at budget
 omega
theorem unbranchRaw {x g w : Fin N} (inp : x ∈ D.input) (exit : D.AndExit x w)
  (hit : RawTouch (D:=D) x g) : g=w := by
 obtain ⟨op,p,mp,on⟩ := hit
 have path := (D.unbranch_singleton inp exit p).mp on
 rcases D.end_or_follow (D.end_spec x) p path with last|⟨q,mq⟩
 ·rw [last] at mp
  exact D.unique_user exit.1 mp
 ·have eq := D.unique_user mq.1 mp
  rw [eq,mq.2] at op
  contradiction
theorem countsUnbranch {x w : Fin N} (inp : x ∈ D.input) (exit : D.AndExit x w)
  (gs : Finset (Fin N)) (h : ∀ g ∈ gs,RawTouch (D:=D) x g) : gs.card ≤ 1 := by
 have sub : gs ⊆ {w} := by intro g mem; simpa using unbranchRaw inp exit (h g mem)
 simpa using Finset.card_le_card sub
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Fanout Finset Board124577Endpoints
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
def Trigger (x y : Fin N) : Prop := D.value {x} (D.endWire y)=true
theorem activeAfter {x : Fin N} (inp : x ∈ D.input) (w : Fin N) (on : w ∈ S.active x) :
  D.orPath x w ∨ D.endWire x ≤ w := by
 induction w using (measure (fun y : Fin N => y.val)).wf.induction with
 | h w ih =>
  by_cases eq : w=x
  ·exact Or.inl (eq ▸ .refl)
  obtain ⟨p,mem⟩ := S.active_parent inp w on eq
  obtain ⟨mp,act⟩ := mem_inter.mp mem
  rcases ih p (D.earlier mp) act with path | le
  ·rcases D.end_or_follow (D.end_spec x) p path with eqEnd|⟨g,hg⟩
   ·exact Or.inr (eqEnd ▸ (D.earlier mp).le)
   ·exact Or.inl (path.tail ((D.unique_user hg.1 mp) ▸ hg))
  ·exact Or.inr (le.trans (D.earlier mp).le)
include S in
theorem triggerOrder {x y : Fin N} (inp : x ∈ D.input)
  (on : Trigger (D:=D) x y) : D.endWire x ≤ D.endWire y := by
 rcases activeAfter S inp _ (S.active_eq.mpr on) with path|le
 ·exact le_of_eq (D.paths_join_at_end path (D.end_spec y).1)
 ·exact le
theorem triggerTrans {x y z : Fin N} (xy : Trigger (D:=D) x y) (yz : Trigger (D:=D) y z) :
  Trigger (D:=D) x z := by
 by_cases path : D.orPath y (D.endWire z)
 ·have eq := D.paths_join_at_end path (D.end_spec z).1
  simpa [Trigger,←eq] using xy
 ·have xp : ({x} : Finset (Fin N)) ⊆ {x,y} := by simp
  have yp : ({y} : Finset (Fin N)) ⊆ {x,y} := by simp
  have agree : D.value {x,y} (D.endWire y) = D.value {x} (D.endWire y) :=
   (D.value_mono xp _ xy).trans xy.symm
  have eq := D.stable_off_end (P:={x,y}) (Q:={x}) (D.end_spec y)
   (fun v _ ne => by simp [ne]) agree path
  exact eq.symm.trans (D.value_mono yp _ yz)
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124577Screen.Target
def opportunities (n : Nat) (g z : Finite.Graph) (u : Nat) : Arcs :=
 (List.range n).flatMap fun v => (List.range n).filterMap fun w =>
  if v != w && !u.testBit v && rootEligible n g z u v w then some (v,w) else none
def consistent (arcs : Arcs) : Bool :=
 arcs.all fun (v,w) => !(arcs.contains (w,v)) && arcs.all (fun (x,y) => x != w || arcs.contains (v,y))
def options (m : Finite.Matching) (u : Nat) : List Arcs :=
 (opportunities (classes m).length (forcedGraph m true) (forcedGraph m false) u).sublists.filter consistent
theorem chance {n g z u v w} :
  (v,w) ∈ opportunities n g z u ↔ v<n ∧ w<n ∧ v ≠ w ∧ u.testBit v=false ∧
   rootEligible n g z u v w = true := by
 simp only [opportunities,List.mem_flatMap,List.mem_filterMap,List.mem_range]
 constructor
 ·rintro ⟨a,ha,b,hb,entry⟩
  split at entry
  next hit =>
   obtain ⟨rfl,rfl⟩ : a=v ∧ b=w := by simpa using entry
   have good := hit
   simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at good
   exact ⟨ha,hb,good.1.1,good.1.2,good.2⟩
  next => contradiction
 ·rintro ⟨ha,hb,ne,un,eligible⟩
  exact ⟨v,ha,w,hb,by simp [ne,un,eligible]⟩
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
abbrev BranchClass (a : K.Class) := S.Branch (K.numbered.classWire a)
abbrev Activate (a b : K.Class) := Trigger (D:=D) (K.numbered.classWire a) (K.numbered.classWire b)
theorem branching {v : K.Class} : K.numbered.unbranchMask.testBit v.val = false ↔ BranchClass K v := by
 classical
 have bit := K.numbered.unbranch_mask_bit v
 cases h : K.numbered.unbranchMask.testBit v.val <;> simp_all [BranchClass]
theorem eligible {a b : K.Class} (branch : BranchClass K b) (act : Activate K a b) :
  rootEligible (classes K.matching).length (forcedGraph K.matching true) (forcedGraph K.matching false)
   K.numbered.unbranchMask a.val b.val = true := by
 have un : (!K.numbered.unbranchMask.testBit b.val) = true := by
  simp [(branching K).mpr branch]
 apply Bool.and_eq_true_iff.mpr ⟨un,List.all_eq_true.mpr ?_⟩
 intro j mem
 let t : K.Class := ⟨j,List.mem_range.mp mem⟩
 by_cases on : rootEdge (forcedGraph K.matching true) b.val j=true
 ·have edge := (K.numbered.graph_bit b t).mp (K.forced_arc_correct (w:=t) on)
  have dom : K.numbered.classAdj a t :=
   S.support_dominates (K.numbered.classWire_raw b) act _ edge
  have ne : a.val ≠ j := by
   intro h
   have eq : a=t := Fin.ext h
   exact S.not_loop (K.numbered.classWire_raw a) (eq ▸ dom)
  have off : rootEdge (forcedGraph K.matching false) a.val j = false := by
   apply Bool.eq_false_iff.mpr
   intro z
   have h := K.forced_arc_correct (label:=false) (v:=a) (w:=t) z
   rw [(K.numbered.graph_bit a t).mpr dom] at h
   contradiction
  simp [on,knownZero,ne,off]
 ·simp [on]
noncomputable def actualArcs : Arcs := by
 classical
 let n := (classes K.matching).length
 exact (opportunities n (forcedGraph K.matching true) (forcedGraph K.matching false) K.numbered.unbranchMask).filter fun (v,w) =>
  if vi : v<n then if wi : w<n then decide (Activate K ⟨v,vi⟩ ⟨w,wi⟩) else false else false
theorem actual_arc {a b : K.Class} : (a.val,b.val) ∈ actualArcs K ↔
  a≠b ∧ BranchClass K a ∧ BranchClass K b ∧ Activate K a b := by
 classical
 simp only [actualArcs,List.mem_filter,chance,dif_pos a.isLt,dif_pos b.isLt,decide_eq_true_eq]
 have ua := K.numbered.unbranch_mask_bit a
 have ub := K.numbered.unbranch_mask_bit b
 constructor
 ·rintro ⟨⟨_,_,ne,un,el⟩,active⟩
  have notB := (Bool.and_eq_true_iff.mp el).1
  exact ⟨fun eq => ne (congrArg Fin.val eq),(branching K).mp un,(branching K).mp (by simpa using notB),active⟩
 ·rintro ⟨ne,ba,bb,act⟩
  exact ⟨⟨a.isLt,b.isLt,fun eq => ne (Fin.ext eq),(branching K).mpr ba,eligible K bb act⟩,act⟩
theorem actual_bounds {v w : Nat} (h : (v,w) ∈ actualArcs K) :
  v < (classes K.matching).length ∧ w < (classes K.matching).length := by
 obtain ⟨ch,_⟩ := List.mem_filter.mp h
 have bounds := chance.mp ch
 exact ⟨bounds.1,bounds.2.1⟩
theorem actual_option : actualArcs K ∈ options K.matching K.numbered.unbranchMask := by
 classical
 apply List.mem_filter.mpr
 constructor
 ·exact List.mem_sublists.mpr (List.filter_sublist ..)
 ·apply List.all_eq_true.mpr
  rintro ⟨v,w⟩ edge
  obtain ⟨vb,wb⟩ := actual_bounds K edge
  let a : K.Class := ⟨v,vb⟩
  let b : K.Class := ⟨w,wb⟩
  obtain ⟨ne,ba,bb,act⟩ := (actual_arc K (a:=a) (b:=b)).mp edge
  have slt {x y : K.Class} (h : Activate K x y) (diff : x ≠ y) :
    D.endWire (K.numbered.classWire x) < D.endWire (K.numbered.classWire y) :=
   lt_of_le_of_ne (triggerOrder S (K.numbered.classWire_raw x) h)
    (fun eq => diff (K.numbered.classWire_end_injective eq))
  apply Bool.and_eq_true_iff.mpr
  constructor
  ·simp only [Bool.not_eq_true',Bool.eq_false_iff]
   intro mem
   obtain ⟨_,_,_,other⟩ := (actual_arc K (a:=b) (b:=a)).mp (List.contains_iff_mem.mp mem)
   exact (not_lt_of_ge (slt act ne).le) (slt other ne.symm)
  ·apply List.all_eq_true.mpr
   rintro ⟨x,y⟩ elem
   by_cases eq : x=w
   ·subst x
    obtain ⟨_,yb⟩ := actual_bounds K elem
    let c : K.Class := ⟨y,yb⟩
    obtain ⟨diff,_,bc,second⟩ := (actual_arc K (a:=b) (b:=c)).mp elem
    have neq : a ≠ c := by
     intro e
     exact (ne_of_lt ((slt act ne).trans (slt second diff))) (congrArg (fun t : K.Class => D.endWire (K.numbered.classWire t)) e)
    have secondHit := (actual_arc K (a:=a) (b:=c)).mpr ⟨neq,ba,bc,triggerTrans act second⟩
    simpa using (List.contains_iff_mem.mpr secondHit)
   ·simp [eq]
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124577Screen.Target
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def forkClasses : Finset K.Class := by classical exact univ.filter (BranchClass K)
noncomputable def exits : Finset (Fin N) := (forkClasses K).image (D.endWire ∘ K.numbered.classWire)
theorem allExits {t : Fin N} (m : t ∈ exits K) : 2 ≤ D.outdeg t := by
 classical
 obtain ⟨v,vt,rfl⟩ := mem_image.mp m
 exact (mem_filter.mp vt).2
theorem sixBranches : residualCases.all (fun (m,u) => decide (5 ≤ rootBranchCount (classes m).length u + spare (classes m).length u)) = true := by decide +kernel
theorem exits_card (bound : S.excess ≤ 5) : 5 ≤ (exits K).card + spare (classes K.matching).length K.numbered.unbranchMask := by
 classical
 let n := (classes K.matching).length
 let p (i : Nat) := !K.numbered.unbranchMask.testBit i
 let marks := (List.range n).filter p
 have eq : marks.toFinset = (forkClasses K).image Fin.val := by
  ext i
  constructor
  ·intro h
   have inR := List.mem_filter.mp (List.mem_toFinset.mp h : i ∈ marks)
   let q : K.Class := ⟨i,List.mem_range.mp inR.1⟩
   apply mem_image.mpr
   refine ⟨q,mem_filter.mpr ⟨mem_univ _,(branching K).mp ?_⟩,rfl⟩
   simpa [p,q] using inR.2
  ·intro h
   obtain ⟨q,m,rfl⟩ := mem_image.mp h
   apply List.mem_toFinset.mpr
   apply List.mem_filter.mpr
   exact ⟨List.mem_range.mpr q.isLt,by simp [p,(branching K).mpr (mem_filter.mp m).2]⟩
 have nodup : marks.Nodup := (List.nodup_range (n:=n)).filter _
 have count := of_decide_eq_true (List.all_eq_true.mp sixBranches _ (twelveResidual K bound))
 change 5 ≤ (List.range n).countP p + spare (classes K.matching).length K.numbered.unbranchMask at count
 rw [List.countP_eq_length_filter] at count
 change 5 ≤ marks.length + spare (classes K.matching).length K.numbered.unbranchMask at count
 rw [←List.toFinset_card_of_nodup nodup,eq,card_image_of_injective _ Fin.val_injective] at count
 simpa only [exits,card_image_of_injective _ K.numbered.classWire_end_injective] using count
def neighborsAt (m : Finite.Matching) : Bool :=
 let n := (classes m).length
 (List.range n).all fun v => (List.range n).any (rootEdge (forcedGraph m true) v)
theorem haveNeighbors : residualCases.all (fun p => neighborsAt p.1) = true := by decide +kernel
theorem hasNeighbor (cap : S.excess ≤ 5) (a : K.Class) : ∃ b : K.Class,K.numbered.classAdj a b := by
 have yes := List.all_eq_true.mp haveNeighbors _ (twelveResidual K cap)
 obtain ⟨i,inside,off⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes a.val (List.mem_range.mpr a.isLt))
 let b : K.Class := ⟨i,List.mem_range.mp inside⟩
 exact ⟨b,(K.numbered.graph_bit a b).mp (K.forced_arc_correct (label:=true) (v:=a) (w:=b) off)⟩
theorem rowCapacity (cap : S.excess ≤ 5) (a : K.Class) (gates : Finset (Fin N))
  (hit : ∀ g ∈ gates,RawTouch (D:=D) (K.numbered.classWire a) g) :
  gates.card ≤ actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) a.val := by
 classical
 by_cases ba : BranchClass K a
 ·let W : Finset K.Class := (forkClasses K).filter fun b => Activate K a b
  have same : S.active (K.numbered.classWire a) ∩ exits K = W.image (D.endWire ∘ K.numbered.classWire) := by
   ext w
   constructor
   ·intro m
    obtain ⟨v,mv,rfl⟩ := mem_image.mp (mem_inter.mp m).2
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mv,S.active_eq.mp (mem_inter.mp m).1⟩,rfl⟩
   ·intro m
    obtain ⟨v,hv,rfl⟩ := mem_image.mp m
    obtain ⟨f,on⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨S.active_eq.mpr on,mem_image.mpr ⟨v,f,rfl⟩⟩
  have within := countsRaw S (exits K) (cap.trans (exits_card K cap)) (fun _ h => allExits K h)
   (K.numbered.classWire_raw a) gates hit
  rw [same,card_image_of_injective _ K.numbered.classWire_end_injective] at within
  let ls := (actualArcs K).filter fun vw => vw.1==a.val
  have sub : (W.erase a).image (fun b => (a.val,b.val)) ⊆ ls.toFinset := by
   intro p h
   obtain ⟨b,hb,rfl⟩ := mem_image.mp h
   obtain ⟨ne,inW⟩ := mem_erase.mp hb
   obtain ⟨br,active⟩ := mem_filter.mp inW
   have arc := (actual_arc K (a:=a) (b:=b)).mpr ⟨ne.symm,ba,(mem_filter.mp br).2,active⟩
   exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨arc,by simp⟩)
  have inject : Function.Injective (fun b : K.Class => (a.val,b.val)) := fun _ _ h => Fin.ext (congrArg Prod.snd h)
  have le := (card_le_card sub).trans ls.toFinset_card_le
  rw [card_image_of_injective _ inject] at le
  have compare : W.card ≤ (W.erase a).card+1 := by
   by_cases ha : a ∈ W <;> simp [ha,Finset.card_erase_of_mem] <;> omega
  unfold actualCap
  rw [(branching K).mpr ba,List.countP_eq_length_filter]
  change gates.card ≤ 2 + spare (classes K.matching).length K.numbered.unbranchMask + ls.length
  omega
 ·have no : K.numbered.unbranchMask.testBit a.val=true := (K.numbered.unbranch_mask_bit a).mpr ba
  have someNeighbor := hasNeighbor K cap a
  obtain ⟨b,adj⟩ := someNeighbor
  obtain ⟨e,ex⟩ := S.find_and_exit (K.numbered.classWire_raw a) ba (K.numbered.classWire_raw b) adj
  have le := countsUnbranch (K.numbered.classWire_raw a) ex gates hit
  simp [actualCap,no]
  omega
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124577Screen.Target
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def capList := (List.range (classes K.matching).length).map (actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K))
theorem capAt (a : K.Class) : (capList K).getD a.val 0 =
  actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) a.val := by
 rw [List.getD_eq_getElem _ _ (by simpa [capList] using a.isLt)]
 simp [capList]
noncomputable def exactModel (bound : S.excess ≤ 5) : Model (capList K) where
 side := actualSide S K.numbered.classWire
 opposite := actualSide_opposite S K.numbered.classWire
 capacity := actualSide_capacity S K.numbered.classWire (capList K) (by
  intro v gs hit
  rw [capAt]
  apply rowCapacity K bound v gs
  intro g mem
  obtain ⟨p,h⟩ := hit g mem
  exact ⟨h.1,p,h.2.1,h.2.2.1⟩)
theorem physicalSeed (bound : S.excess ≤ 5) :
  ∃ q ∈ certifiedSeeds K.matching K.numbered.unbranchMask (actualArcs K),Identified (exactModel K bound) q := by
 let rep := K.numbered.classWire
 let neighbor (v : K.Class) := hasNeighbor K bound v
 let G := forcedGraph K.matching true
 let Z := forcedGraph K.matching false
 have on (a b : K.Class) (h : rootEdge G a.val b.val = true) : S.Adj (rep a) (rep b) :=
  (K.numbered.graph_bit a b).mp (K.forced_arc_correct (label:=true) (v:=a) (w:=b) h)
 have off (a b : K.Class) (h : rootEdge Z a.val b.val = true) : ¬ S.Adj (rep a) (rep b) := by
  intro e
  have y := (K.numbered.graph_bit a b).mpr e
  rw [K.forced_arc_correct (label:=false) (v:=a) (w:=b) h] at y
  contradiction
 have weak := rootCuts_feasible S rep K.numbered.classWire_raw K.numbered.classWire_end_injective
  neighbor G Z K.numbered.unbranchMask 5 on off K.numbered.unbranch_mask_bit bound
 apply seeds_cover (exactModel K bound)
 intro c mem
 obtain ⟨bare,code,p⟩ := weak c mem
 exact ⟨bare,code,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Board124577Screen.Target
open Board124577ProducerWires (packed bits raw pairWord sides sides_parents)
open Fanout
theorem physical_eq_known (m : Finite.Matching) (b : Nat) :
  Board124577ProducerWires.physical m b = knownRaw m b := by
 apply Nat.eq_of_testBit_eq
 intro i
 apply Bool.eq_iff_iff.mpr
 rw [knownRaw,CutCheck.rootMask_bit]
 simp only [Board124577ProducerWires.physical,packed,Board124577ProducerWires.bits_test,
  Bool.and_eq_true,decide_eq_true_eq]
 by_cases lt : i < 36
 ·have sm : i / 6 < 6 := by omega
  simp [lt,Nat.mod_eq_of_lt sm]
 ·simp [lt]
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem raw_known {g p : Fin N} (par : p ∈ D.parents g) (op : D.isOr g = false)
  (b : Nat) (bs : ∀ q : K.Class,b.testBit q.val = D.value {K.numbered.classWire q} p) :
  raw K p = knownRaw K.matching b :=
 (Board124577ProducerWires.raw_of_mask K par op b bs).trans (physical_eq_known _ _)
theorem packed_nonzero (f : Fin 6 → Fin 6 → Bool) :
  packed f ≠ 0 ↔ ∃ r c,f r c = true := by
 constructor
 ·contrapose!
  intro none
  have eq : f = fun _ _ => false := by funext r c; simpa using none r c
  rw [eq]
  exact Board124577ProducerWires.packed_zero
 ·rintro ⟨r,c,yes⟩ no
  let k := 6*r.val+c.val
  have bit := congrArg (fun n : Nat => n.testBit k) no
  have bound : k < 36 := by dsimp [k]; omega
  have rr : (⟨k/6 % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = r := by ext; dsimp [k]; omega
  have cc : (⟨k % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = c := by ext; dsimp [k]; omega
  simp only [packed,Board124577ProducerWires.bits_test,Nat.zero_testBit,bound,
   decide_true,Bool.true_and,rr,cc,yes] at bit
  contradiction
theorem raw_nonzero {g p : Fin N} (par : p ∈ D.parents g) (op : D.isOr g = false) :
  raw K p ≠ 0 ↔ ∃ q : K.Class,D.value {K.numbered.classWire q} p = true := by
 rw [raw,packed_nonzero]
 constructor
 ·rintro ⟨r,c,on⟩
  simp only [Bool.or_eq_true] at on
  rcases on with a | b
  ·exact ⟨_,(Board124577ProducerWires.parent_class_value K par op (Fin.castAdd 6 r)).symm.trans a⟩
  ·exact ⟨_,(Board124577ProducerWires.parent_class_value K par op (Fin.natAdd 6 c)).symm.trans b⟩
 ·rintro ⟨q,on⟩
  let j := K.classRaw q
  have val : D.value {K.wire j} p = true := on
  by_cases lt : j.val < 6
  ·let r := (⟨j.val,lt⟩ : Fin 6)
   have e : Fin.castAdd 6 r = j := Fin.ext rfl
   exact ⟨r,0,Bool.or_eq_true_iff.mpr (Or.inl (by simpa [Realization.row,e] using val))⟩
  ·let c := (⟨j.val-6,by have := j.isLt; omega⟩ : Fin 6)
   have e : Fin.natAdd 6 c = j := by apply Fin.ext; simp [c]; omega
   refine ⟨0,c,Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
   change D.value {K.wire (Fin.natAdd 6 c)} p = true
   rw [e]
   exact val
theorem producer_iff_touch (g : Fin N) :
  g ∈ Board124577ProducerWires.producers K ↔ ∃ q : K.Class,RawTouch (D:=D) (K.numbered.classWire q) g := by
 simp only [Board124577ProducerWires.producers,Finset.mem_filter,Finset.mem_univ,true_and]
 constructor
 ·rintro ⟨gate,op,h⟩
  have pr := sides_parents K gate
  rcases h with h | h
  ·have hp : (sides K g).1 ∈ D.parents g := by rw [pr]; simp
   obtain ⟨q,on⟩ := (raw_nonzero K hp op).mp h
   exact ⟨q,op,_,hp,on⟩
  ·have hp : (sides K g).2 ∈ D.parents g := by rw [pr]; simp
   obtain ⟨q,on⟩ := (raw_nonzero K hp op).mp h
   exact ⟨q,op,_,hp,on⟩
 ·rintro ⟨q,h⟩
  have gate := rawGate h
  obtain ⟨op,p,hp,on⟩ := h
  have nz := (raw_nonzero K hp op).mpr ⟨q,on⟩
  refine ⟨gate,op,?_⟩
  rw [sides_parents K gate] at hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  ·exact Or.inl nz
  ·exact Or.inr nz
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124577Screen.Target Board124577ProducerWires
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def chosen (g : Fin N) (o : Bool) : Fin N :=
 let lr := sides K g
 if wireColor D g lr.1 = o then lr.1 else lr.2
theorem chosen_spec {g : Fin N} (inp : g ∉ D.input) (o : Bool) :
  chosen K g o ∈ D.parents g ∧ wireColor D g (chosen K g o) = o ∧
  chosen K g (!o) ≠ chosen K g o ∧ D.parents g = {chosen K g o,chosen K g (!o)} := by
 classical
 let a := (sides K g).1
 let b := (sides K g).2
 have pars : D.parents g={a,b} := sides_parents K inp
 have diff : a ≠ b := by
  intro eq
  have count := D.parentsCard g inp
  simp [pars,eq] at count
 have wa : a ∈ D.parents g := by rw [pars]; simp
 have wb : b ∈ D.parents g := by rw [pars]; simp
 have color := wireColor_other (D:=D) wa wb diff
 change (if wireColor D g a = o then a else b) ∈ D.parents g ∧ _
 cases x : wireColor D g a <;> cases o <;>
  simp [chosen,←show (sides K g).1=a from rfl,←show (sides K g).2=b from rfl] at *
 all_goals first | exact ⟨wa,(by simpa [a] using x),diff.symm,pars⟩ | skip
 all_goals simp_all [a,b,Finset.pair_comm]
 all_goals exact fun e => diff e.symm
theorem pure_eq {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false) (v : K.Class) (o : Bool) :
  actualSide S K.numbered.classWire g.val v.val o = true ↔
   D.value {K.numbered.classWire v} (chosen K g o)=true ∧
   D.value {K.numbered.classWire v} (chosen K g (!o))=false := by
 rw [actualSide_iff]
 have ⟨pa,ca,ne,parents⟩ := chosen_spec K inp o
 have ⟨pb,cb,_,_⟩ := chosen_spec K inp (!o)
 constructor
 ·rintro ⟨p,h,code⟩
  have mem := h.2.1
  rw [parents,Finset.mem_insert,Finset.mem_singleton] at mem
  have eq : p=chosen K g o := mem.resolve_right (by intro e; rw [e,cb] at code; cases o <;> contradiction)
  subst p
  exact ⟨h.2.2.1,h.2.2.2 _ pb ne⟩
 ·rintro ⟨yes,no⟩
  refine ⟨_,⟨op,pa,yes,?_⟩,ca⟩
  intro p mem diff
  rw [parents,Finset.mem_insert,Finset.mem_singleton] at mem
  exact (mem.resolve_left diff) ▸ no
def binaryLabel (a b : Bool) : Nat := (if a then 1 else 0) + (if b then 2 else 0)
noncomputable def label (g : Fin N × Bool) (v : K.Class) : Nat :=
 binaryLabel (D.value {K.numbered.classWire v} (chosen K g.1 g.2))
  (D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)))
theorem label_bits (g : Fin N × Bool) (v : K.Class) :
  (label K g v).testBit 0 = D.value {K.numbered.classWire v} (chosen K g.1 g.2) ∧
  (label K g v).testBit 1 = D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) ∧ label K g v < 4 := by
 unfold label
 cases D.value {K.numbered.classWire v} (chosen K g.1 g.2) <;>
  cases D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) <;> decide
theorem pureLabels {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false) (v : K.Class) (o : Bool) :
  (actualSide S K.numbered.classWire g.val v.val o = true ↔ label K (g,o) v = 1) ∧
  (actualSide S K.numbered.classWire g.val v.val (!o) = true ↔ label K (g,o) v = 2) := by
 rw [pure_eq K inp op v o,pure_eq K inp op v (!o)]
 simp only [Bool.not_not,label]
 cases D.value {K.numbered.classWire v} (chosen K g o) <;>
  cases D.value {K.numbered.classWire v} (chosen K g (!o)) <;> decide
theorem labelTouch {g : Fin N × Bool} (inp : g.1 ∉ D.input) (op : D.isOr g.1=false) (v : K.Class) :
  label K g v ≠ 0 ↔ RawTouch (D:=D) (K.numbered.classWire v) g.1 := by
 obtain ⟨pl,_,_,ps⟩ := chosen_spec K inp g.2
 unfold RawTouch label
 simp only [op,true_and,ps,Finset.mem_insert,Finset.mem_singleton]
 constructor
 ·intro h
  by_cases l : D.value {K.numbered.classWire v} (chosen K g.1 g.2)=true
  ·exact ⟨_,Or.inl rfl,l⟩
  ·refine ⟨_,Or.inr rfl,?_⟩
   cases r : D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) <;> simp_all [binaryLabel]
 ·rintro ⟨p,eq,on⟩
  rcases eq with rfl|rfl <;> simp [binaryLabel,on]
  all_goals split <;> decide
theorem inherited {b : Nat} {v : K.Class} {g : Fin N} {p : Fin N}
  (par : p ∈ D.parents g) (op : D.isOr g=false)
  (base : ∀ a : K.Class,b.testBit a.val = true → D.value {K.numbered.classWire a} p = true)
  (yes : (inheritMask (classes K.matching).length (actualArcs K) b).testBit v.val=true) :
  D.value {K.numbered.classWire v} p = true := by
 rcases Bool.or_eq_true_iff.mp (by simpa only [inheritMask,Nat.testBit_or] using yes) with own|prev
 ·exact base v own
 ·obtain ⟨_,matchAny⟩ := rootMask_bit.mp prev
  obtain ⟨⟨i,j⟩,arc,hit⟩ := List.any_eq_true.mp matchAny
  obtain ⟨src,hitTarget⟩ := Bool.and_eq_true_iff.mp hit
  have iv : i=v.val := beq_iff_eq.mp src
  subst i
  let w : K.Class := ⟨j,(actual_bounds K arc).2⟩
  have activation := ((actual_arc K (a:=v) (b:=w)).mp arc).2.2.2
  exact Board124577Endpoints.singletonHeredity activation par op (base w hitTarget)
theorem rowAllows {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false)
  {u : Bool} {bound : S.excess ≤ 5} {c : Cut} (h : Paints (exactModel K bound) c g.val u) (v : K.Class) :
  allows (term (classes K.matching).length (actualArcs K) c) v.val (label K (g,u) v) = true := by
 let n := (classes K.matching).length
 have p1 (w : K.Class) (p : c.posA.testBit w.val = true) : label K (g,u) w=1 :=
  (pureLabels K inp op w u).1.mp (h.left _ p)
 have p2 (w : K.Class) (p : c.posB.testBit w.val = true) : label K (g,u) w=2 :=
  (pureLabels K inp op w u).2.mp (h.right _ p)
 have left (p : (inheritMask n (actualArcs K) c.posA).testBit v.val = true) :
   (label K (g,u) v).testBit 0 = true := by
  rw [(label_bits K (g,u) v).1]
  apply inherited K (chosen_spec K inp u).1 op _ p
  intro w hw
  rw [←(label_bits K (g,u) w).1,p1 w hw]
  decide
 have right (p : (inheritMask n (actualArcs K) c.posB).testBit v.val = true) :
   (label K (g,u) v).testBit 1 = true := by
  rw [(label_bits K (g,u) v).2.1]
  apply inherited K (chosen_spec K inp (!u)).1 op _ p
  intro w hw
  rw [←(label_bits K (g,u) w).2.1,p2 w hw]
  decide
 have nl (p : c.negA.testBit v.val = true) : label K (g,u) v ≠ 1 := by
  intro eq
  have y := (pureLabels K inp op v u).1.mpr eq
  exact Bool.false_ne_true ((h.forbidsLeft _ p).symm.trans y)
 have nr (p : c.negB.testBit v.val = true) : label K (g,u) v ≠ 2 := by
  intro eq
  exact Bool.false_ne_true ((h.forbidsRight _ p).symm.trans ((pureLabels K inp op v u).2.mpr eq))
 simp only [allows,term,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne]
 simp only [n] at left right
 grind
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124577Screen.Target Board124577ProducerWires Board124577ProducerOrders
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def encode (rs : List (Fin N × Bool)) : List (List Nat) :=
 List.ofFn (fun v : K.Class => rs.map fun g => label K g v)
theorem encodeAt (rs : List (Fin N × Bool)) (v : K.Class) :
  (encode K rs).getD v.val [] = rs.map (fun g => label K g v) := by
 rw [List.getD_eq_getElem _ _ (by simpa [encode] using v.isLt)]
 simp [encode]
theorem encodeBit (rs : List (Fin N × Bool)) (v : K.Class) (j : Fin rs.length) :
  ((encode K rs).getD v.val []).getD j.val 0 = label K rs[j.val] v := by
 rw [encodeAt,List.getD_eq_getElem _ _ (by simpa using j.isLt)]
 simp
theorem encodeHeight (rs : List (Fin N × Bool)) : ((encode K rs).head?.getD []).length = rs.length := by
 have pos := (K.classIndex 0).isLt
 have n0 : 0 < (classes K.matching).length := by omega
 have e := encodeAt K rs ⟨0,n0⟩
 simpa [List.getD_eq_getElem?_getD,List.head?_eq_getElem?] using congrArg List.length e
theorem encodePhysical (rs : List (Fin N × Bool))
  (valid : ∀ g ∈ rs,g.1 ∈ producers K) :
  (Board124577Coverage.physical K.matching (encode K rs)).Perm (rs.map (fun g => pairWord K g.1)) := by
 let cols := encode K rs
 have same (j : Fin rs.length) :
   (let (a,b) := decodeRow cols j.val; canonicalPair (knownRaw K.matching a,knownRaw K.matching b)) =
   pairWord K rs[j.val].1 := by
  let g := rs[j.val].1
  let o := rs[j.val].2
  have isProd := valid rs[j.val] (List.getElem_mem j.isLt)
  obtain ⟨inp,op,_⟩ := (Finset.mem_filter.mp isProd).2
  let dl := (decodeRow cols j.val).1
  let dr := (decodeRow cols j.val).2
  have sz : cols.length = (classes K.matching).length := by simp [cols,encode]
  have lc : raw K (chosen K g o) = knownRaw K.matching dl := by
   apply raw_known K (chosen_spec K inp o).1 op
   intro v
   apply Bool.eq_iff_iff.mpr
   change (rootMask cols.length _).testBit v.val = true ↔ _
   rw [rootMask_bit,sz,encodeBit]
   simp [v.isLt,(label_bits K rs[j.val] v).1,g,o]
  have rc : raw K (chosen K g (!o)) = knownRaw K.matching dr := by
   apply raw_known K (chosen_spec K inp (!o)).1 op
   intro v
   apply Bool.eq_iff_iff.mpr
   change (rootMask cols.length _).testBit v.val = true ↔ _
   rw [rootMask_bit,sz,encodeBit]
   simp [v.isLt,(label_bits K rs[j.val] v).2.1,g,o]
  change canonicalPair (knownRaw K.matching dl,knownRaw K.matching dr) = pairWord K g
  rw [←lc,←rc]
  have ord := sides_sorted K g
  by_cases h : wireColor D g (sides K g).1=o
  ·have ne : wireColor D g (sides K g).1 ≠ !o := by rw [h]; cases o <;> decide
   simp [canonicalPair,pairWord,chosen,h,ne,min_eq_left ord,max_eq_right ord]
  ·have yes : wireColor D g (sides K g).1 = !o := by
    have gen (x y : Bool) : x ≠ y → x = !y := by cases x <;> cases y <;> decide
    exact gen _ _ h
   simp [canonicalPair,pairWord,chosen,h,yes,min_eq_right ord,max_eq_left ord]
 unfold Board124577Coverage.physical
 rw [encodeHeight]
 apply (sortedFamily_perm _).trans
 apply List.Perm.of_eq
 apply List.ext_getElem
 ·simp
 ·intro j hj hj'
  have inR : j<rs.length := by simpa using hj'
  simpa [List.getElem_map,cols] using same ⟨j,inR⟩
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Fanout CutCheck Board124577Screen.Target Board124577ProducerWires Board124577Endpoints
theorem labelSubset (a b c d : Bool) (ac : a = true → c = true) (bd : b = true → d = true) :
  binaryLabel a b &&& binaryLabel c d = binaryLabel a b := by
 revert a b c d
 decide +kernel
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem matrices_arcs (rs : List (Fin N × Bool)) (valid : ∀ g ∈ rs,g.1 ∈ producers K) :
  allowedArcs (actualArcs K) (encode K rs) = true := by
 apply List.all_eq_true.mpr
 rintro ⟨i,j⟩ arc
 let a : K.Class := ⟨i,(actual_bounds K arc).1⟩
 let b : K.Class := ⟨j,(actual_bounds K arc).2⟩
 have act := ((actual_arc K (a:=a) (b:=b)).mp arc).2.2.2
 change (((encode K rs).getD b.val []).zip ((encode K rs).getD a.val [])).all _ = true
 rw [encodeAt,encodeAt]
 induction rs with
 | nil => simp
 | cons gate others ih =>
  have mem := valid gate (by simp)
  obtain ⟨inp,op,_⟩ := (Finset.mem_filter.mp mem).2
  have one := singletonHeredity act (chosen_spec K inp gate.2).1 op
  have two := singletonHeredity act (chosen_spec K inp (!gate.2)).1 op
  have step : label K gate b &&& label K gate a = label K gate b := labelSubset _ _ _ _ one two
  have rest := ih (fun g hg => valid g (by simp [hg]))
  simp [step,rest]
theorem matrices_nonempty (rs : List (Fin N × Bool)) (valid : ∀ g ∈ rs,g.1 ∈ producers K) :
  nonemptyRows rs.length (encode K rs) = true := by
 apply List.all_eq_true.mpr
 intro j hj
 have hj' := List.mem_range.mp hj
 let gate := rs[j]'hj'
 have mem : gate.1 ∈ producers K := valid gate (List.getElem_mem hj')
 obtain ⟨q,hq⟩ := (producer_iff_touch K gate.1).mp mem
 have inp := rawGate hq
 obtain ⟨_,p,par,yes⟩ := hq
 have pair := (chosen_spec K inp gate.2).2.2.2
 rw [pair,Finset.mem_insert,Finset.mem_singleton] at par
 let col := rs.map fun g => label K g q
 have isin : col ∈ encode K rs := List.mem_ofFn.mpr ⟨q,rfl⟩
 apply List.any_eq_true.mpr
 refine ⟨col,isin,?_⟩
 have elem : col.getD j 0 = label K gate q := by
  rw [List.getD_eq_getElem _ _ (by simpa [col] using hj')]
  simp [col,gate]
 rw [elem]
 apply bne_iff_ne.mpr
 intro zero
 rcases par with left | right
 ·rw [left] at yes
  have e := (label_bits K gate q).1
  rw [yes,zero] at e
  contradiction
 ·rw [right] at yes
  have e := (label_bits K gate q).2.1
  rw [yes,zero] at e
  contradiction
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124577Screen.Target Board124577ProducerWires
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem used_filter {A : Type} (f : A → Nat) (xs : List A) : used (xs.map f) = (xs.filter (fun a => f a != 0)).length := by
 induction xs with
 | nil => rfl
 | cons a xs ih =>
  by_cases zero : f a=0 <;> simp [used,zero,ih,Nat.add_comm]
theorem used_append (xs ys : List Nat) : used (xs++ys)=used xs+used ys := by
 induction xs with
 | nil => simp [used]
 | cons a xs ih => simp [used,ih,Nat.add_assoc]
theorem columnCap (bound : S.excess ≤ 5) (rs : List (Fin N × Bool))
  (nd : (rs.map Prod.fst).Nodup) (prods : ∀ g ∈ rs,g.1 ∈ producers K) (v : K.Class) :
  used (rs.map (fun g => label K g v)) ≤ actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val := by
 classical
 let ls := (rs.filter (fun g => label K g v != 0)).map Prod.fst
 have unique : ls.Nodup := nd.sublist (List.filter_sublist.map Prod.fst)
 have good (g : Fin N) (mem : g ∈ ls.toFinset) : RawTouch (D:=D) (K.numbered.classWire v) g := by
  obtain ⟨p,hit,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem : g ∈ ls)
  obtain ⟨mr,on⟩ := List.mem_filter.mp hit
  obtain ⟨ni,op,_⟩ := (Finset.mem_filter.mp (prods p mr)).2
  exact (labelTouch K ni op v).mp (bne_iff_ne.mp on)
 have h := rowCapacity K bound v ls.toFinset good
 rw [List.toFinset_card_of_nodup unique] at h
 simpa [used_filter,ls] using h
def requiredAt (c : Constraint) (v : Nat) : Bool := (c.posL ||| c.posR).testBit v
theorem payment (v : Nat) {ts : List Constraint} {xs : List Nat}
  (ok : List.Forall₂ (fun t x => allows t v x = true) ts xs) :
  demand ts v ≤ used xs := by
 induction ok with
 | nil => simp [demand,used]
 | @cons a x as xs hit rest ih =>
  have claim : requiredAt a v = true → x≠0 := by
   intro att zero
   subst x
   simp [allows] at hit
   simp [requiredAt,Nat.testBit_or,hit] at att
  change (a::as).countP (fun c => requiredAt c v) ≤ _
  simp only [List.countP_cons,used]
  change as.countP (fun c => requiredAt c v) ≤ _ at ih
  by_cases empty : x=0
  ·have no : requiredAt a v=false := Bool.eq_false_iff.mpr (fun h => claim h empty)
   simp [no,empty,ih]
  ·cases w : requiredAt a v <;> simp [empty,w] <;> omega
theorem extraPaid (rs : List (Fin N × Bool)) (prods : ∀ g ∈ rs,g.1 ∈ producers K) :
  rs.length ≤ ((List.ofFn fun v : K.Class => used (rs.map (fun g => label K g v))) : List Nat).sum := by
 induction rs with
 | nil => simp [used]
 | cons g rs ih =>
  have pg := prods g List.mem_cons_self
  obtain ⟨v,hit⟩ := (producer_iff_touch K _).mp pg
  obtain ⟨ni,op,_⟩ := (Finset.mem_filter.mp pg).2
  have nonzero := (labelTouch K ni op v).mpr hit
  have old := ih (fun x h => prods x (List.mem_cons_of_mem _ h))
  simp only [List.length_cons,List.map_cons,used,List.sum_ofFn] at old ⊢
  rw [Finset.sum_add_distrib]
  have cost : (1 : Nat) ≤ ∑ i : K.Class,if label K g i==0 then 0 else 1 := by
   exact le_trans (by simp [nonzero] : 1 ≤ (if label K g v==0 then 0 else 1))
    (Finset.single_le_sum (f:=fun i => if label K g i==0 then 0 else 1) (fun _ _ => Nat.zero_le _) (mem_univ v))
  simpa [Nat.add_comm] using Nat.add_le_add cost old
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124577Screen.Target Board124577ProducerWires
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
structure Roster (cuts : List Cut) where
 first : List (Fin N × Bool)
 more : List (Fin N × Bool)
 nodups : ((first ++ more).map Prod.fst).Nodup
 sameGates : ((first ++ more).map Prod.fst).Perm (reverseWires K)
 producers : ∀ g ∈ first ++ more,g.1 ∈ Board124577ProducerWires.producers K
 painted : ∀ v : K.Class,
  List.Forall₂ (fun c g => allows (term (classes K.matching).length (actualArcs K) c) v.val (label K g v)=true) cuts first
theorem roster {cap : S.excess ≤ 5} {cuts : List Cut} (ids : Identified (exactModel K cap) cuts)
  (inScope : ∀ c∈cuts,∃ v : K.Class,touches v.val c = true) : Nonempty (Roster K cuts) := by
 classical
 obtain ⟨code,separate,paint⟩ := ids
 have inGate (c : Cut) (mc : c ∈ cuts) :
   ∃ g : Fin N,g.val=(code c).1 ∧ g∈producers K := by
  obtain ⟨v,took⟩ := inScope c mc
  have pa := (paint c mc).2
  have active : ∃ o,actualSide S K.numbered.classWire (code c).1 v.val o = true := by
   rcases Bool.or_eq_true_iff.mp (by simpa only [touches,Nat.testBit_or] using took) with l|r
   ·exact ⟨_,pa.left _ l⟩
   ·exact ⟨_,pa.right _ r⟩
  obtain ⟨o,h⟩ := active
  let g : Fin N := ⟨(code c).1,(actualSide_bounds S K.numbered.classWire h).1⟩
  obtain ⟨p,side,_⟩ := (actualSide_iff S K.numbered.classWire g v o).mp h
  exact ⟨g,rfl,(producer_iff_touch K _).mpr ⟨v,side.1,p,side.2.1,side.2.2.1⟩⟩
 let tag (c : Cut) : Fin N × Bool :=
  (if h : c∈cuts then (inGate c h).choose else K.wire 0,(code c).2)
 have ident (c : Cut) (h : c∈cuts) : (tag c).1.val = (code c).1 ∧ (tag c).1∈producers K := by
  simpa [tag,h] using (inGate c h).choose_spec
 let front := cuts.map tag
 let gs := front.map Prod.fst
 have distinct : gs.Nodup := by
  apply List.Nodup.of_map Fin.val
  rw [show gs.map Fin.val = cuts.map (fun c => (code c).1) by
   simp only [gs,front,List.map_map]; exact List.map_congr_left fun c h => (ident c h).1]
  exact separate
 have present {g : Fin N} (mem : g∈gs) : g∈producers K := by
  obtain ⟨p,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp hit
  exact (ident c mc).2
 let extras := ((producers K) \ gs.toFinset).sort (· ≤ ·)
 let longer := extras.map (fun g => (g,false))
 have allgs : (front++longer).map Prod.fst = gs++extras := by simp [gs,longer,Function.comp_def]
 have newMem (g : Fin N) : g∈extras ↔ g∈producers K ∧ g∉gs := by simp [extras]
 have nd : (gs++extras).Nodup := by
  apply List.nodup_append.mpr
  exact ⟨distinct,Finset.sort_nodup _ _,fun x hx y hy eq => ((newMem _).mp hy).2 (eq ▸ hx)⟩
 have same : (gs++extras).Perm (reverseWires K) := by
  apply (List.perm_ext_iff_of_nodup nd (Finset.sort_nodup _ _)).mpr
  intro x
  simp only [List.mem_append,reverseWires,Finset.mem_sort,newMem]
  tauto
 refine ⟨⟨front,longer,allgs ▸ nd,allgs ▸ same,?_,?_⟩⟩
 ·intro g m
  have hit := (same.mem_iff).mp (show g.1∈gs++extras by rw [←allgs]; exact List.mem_map.mpr ⟨_,m,rfl⟩)
  simpa [reverseWires] using hit
 ·intro v
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [front],?_⟩
  intro i hi hr
  let c := cuts[i]
  have cm : c∈cuts := List.getElem_mem hi
  have p := (paint c cm).2
  have real := ident c cm
  obtain ⟨gate,op,_⟩ := (mem_filter.mp real.2).2
  have p' : Paints (exactModel K cap) c (tag c).1.val (tag c).2 := real.1 ▸ p
  simpa [front,c] using rowAllows K gate op p' v
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124577Screen.Target Board124577ProducerWires
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem noOverlapNat {a b : Nat} (h : ∀ i,a.testBit i=true → b.testBit i=true → False) :
  a &&& b = 0 := by
 apply Nat.eq_of_testBit_eq
 intro i
 simp only [Nat.testBit_and,Nat.zero_testBit]
 cases l : a.testBit i <;> cases r : b.testBit i <;> first | rfl | exact (h _ l r).elim
theorem price {qs : List Cut} (bound : S.excess ≤ 5) (r : Roster K qs) (v : K.Class) :
  demand (qs.map (term (classes K.matching).length (actualArcs K))) v.val ≤
   actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val := by
 have allowed := r.painted v
 have hp := payment v.val (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr allowed) :
  List.Forall₂ (fun t x => allows t v.val x = true) (qs.map (term _ _)) (r.first.map fun g => label K g v))
 have cap := columnCap K bound _ r.nodups r.producers v
 rw [List.map_append,used_append] at cap
 omega
theorem conflictsClear {cap : S.excess ≤ 5} {qs : List Cut} (ids : Identified (exactModel K cap) qs) :
  ((qs.map (term (classes K.matching).length (actualArcs K))).any (fun t =>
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
   (base : ∀ i,pos.testBit i=true → actualSide S K.numbered.classWire (code c).1 i o = true)
   (single : ∀ i,pure.testBit i=true → actualSide S K.numbered.classWire (code c).1 i co = true)
   (opposite : co = !o) : inheritMask n (actualArcs K) pos &&& pure = 0 := by
  apply noOverlapNat
  intro i inheritedI own
  have real := single i own
  obtain ⟨gi,vi⟩ := actualSide_bounds S K.numbered.classWire real
  let g : Fin N := ⟨(code c).1,gi⟩
  let v : K.Class := ⟨i,vi⟩
  obtain ⟨q,pureSide,_⟩ := (actualSide_iff S K.numbered.classWire g v co).mp real
  have ni := rawGate (D:=D) (x:=K.numbered.classWire v) ⟨pureSide.1,q,pureSide.2.1,pureSide.2.2.1⟩
  have conj := (pure_eq K ni pureSide.1 v co).mp real
  have refute : D.value {K.numbered.classWire v} (chosen K g o)=false := by
   simpa [opposite] using conj.2
  have yep : D.value {K.numbered.classWire v} (chosen K g o)=true := by
   apply inherited K (chosen_spec K ni o).1 pureSide.1 _ inheritedI
   intro a hit
   exact ((pure_eq K ni pureSide.1 a o).mp (base a.val hit)).1
  exact Bool.false_ne_true (refute.symm.trans yep)
 have l := no c.posA c.posB _ _ h.left h.right rfl
 have r := no c.posB c.posA _ _ h.right h.left (by simp)
 simpa [term,n,l,r] using wrong
theorem fullBudgetGuard {qs : List Cut} (bound : S.excess ≤ 5) (r : Roster K qs) :
  (((List.range (classes K.matching).length).map (fun v => (v,actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v))).any
   (fun (v,c) => demand (qs.map (term (classes K.matching).length (actualArcs K))) v > c)) = false := by
 apply Bool.eq_false_iff.mpr
 intro wrong
 obtain ⟨_,inR,greater⟩ := List.any_eq_true.mp wrong
 obtain ⟨v,mem,rfl⟩ := List.mem_map.mp inR
 exact Nat.not_lt_of_ge (price K bound r ⟨v,List.mem_range.mp mem⟩) (of_decide_eq_true greater)
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124577Screen.Target Board124577ProducerWires
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) {qs : List Cut}
noncomputable def rowCaps {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) :=
 (List.range (classes K.matching).length).map (fun v => (v,actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v))
noncomputable def rowTerms {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) (qs : List Cut) :=
 qs.map (term (classes K.matching).length (actualArcs K))
def clear {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) (qs : List Cut) :=
 ((rowTerms K qs).any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
  (rowCaps K).any (fun (v,c) => demand (rowTerms K qs) v > c)) = false
theorem fitsFirst (R : Roster K qs) (v : K.Class) :
  List.Forall₂ (fun t x => x < 4 ∧ allows t v.val x = true)
   (rowTerms K qs) (R.first.map (fun g => label K g v)) := by
 have p := R.painted v
 apply List.forall₂_iff_get.mpr
 refine ⟨by simpa [rowTerms] using p.length_eq,?_⟩
 intro i a b
 have iq : i < qs.length := by simpa [rowTerms] using a
 have ir : i < R.first.length := by simpa using b
 have good := p.get iq ir
 simpa [rowTerms] using And.intro (label_bits K R.first[i] v).2.2 good
theorem fitsMore (v : K.Class) (xs : List (Fin N × Bool)) :
  List.Forall₂ (fun t x => x < 4 ∧ allows t v.val x = true)
   (List.replicate xs.length Constraint.empty) (xs.map (fun g => label K g v)) := by
 induction xs with
 | nil => exact .nil
 | cons g xs ih =>
  simp only [List.length_cons,List.replicate_succ,List.map_cons]
  apply List.Forall₂.cons _ ih
  exact ⟨(label_bits K g v).2.2,by simp [allows,Constraint.empty]⟩
theorem roster_completed (R : Roster K qs) (bound : S.excess ≤ 5) :
  encode K (R.first++R.more) ∈ completed (rowCaps K) (actualArcs K) (rowTerms K qs)
   (((rowCaps K).map (fun (v,c) => c - demand (rowTerms K qs) v)).sum) := by
 let rs := R.first++R.more
 have lengths : qs.length = R.first.length := (R.painted (K.classIndex 0)).length_eq
 have cap (v : K.Class) := columnCap K bound rs R.nodups R.producers v
 have fee (v : K.Class) : demand (rowTerms K qs) v.val ≤ used (R.first.map (fun g => label K g v)) :=
  payment v.val ((fitsFirst K R v).imp fun _ _ ⟨_,h⟩ => h)
 have spare (v : K.Class) : used (R.more.map (fun g => label K g v)) ≤
   actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val - demand (rowTerms K qs) v.val := by
  have total := cap v
  rw [show rs = R.first ++ R.more from rfl,List.map_append,used_append] at total
  have owed := fee v
  omega
 have slack_eq : ((rowCaps K).map (fun (v,c) => c - demand (rowTerms K qs) v)) =
   List.ofFn (fun v : K.Class => actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val - demand (rowTerms K qs) v.val) := by
  apply List.ext_getElem <;> simp [rowCaps]
 have extra := extraPaid K R.more (fun g hg => R.producers g (by simp [hg]))
 apply completed_cover (extra := R.more.length)
 ·rw [slack_eq,List.sum_ofFn]
  rw [List.sum_ofFn] at extra
  exact extra.trans (Finset.sum_le_sum (fun i _ => spare i))
 ·apply List.forall₂_iff_get.mpr
  refine ⟨by simp [encode,rowCaps],?_⟩
  intro i h₁ h₂
  have hi : i < (classes K.matching).length := by simpa [rowCaps] using h₁
  let v : K.Class := ⟨i,hi⟩
  have f := List.rel_append (fitsFirst K R v) (fitsMore K v R.more)
  have cf := column_complete f (k := actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val)
   (by simpa [rs] using cap v)
  simpa [rowCaps,encode,rs,v] using cf
 ·exact matrices_arcs K rs R.producers
 ·simpa [rowTerms,lengths,rs] using matrices_nonempty K rs R.producers
open OrderedCircuit
theorem pure_boundary (R : Roster K qs) (v : K.Class) :
  pureCount ((encode K (R.first ++ R.more)).getD v.val []) ≤
   (leaving D.parents (S.active (K.numbered.classWire v))).card := by
 classical
 let rs := R.first ++ R.more
 let keep (p : Fin N × Bool) := label K p v == 1 || label K p v == 2
 let ls := (rs.filter keep).map Prod.fst
 have unique : ls.Nodup := R.nodups.sublist (List.filter_sublist.map Prod.fst)
 have incl : ls.toFinset ⊆ leaving D.parents (S.active (K.numbered.classWire v)) := by
  intro g hg
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg : g ∈ ls)
  obtain ⟨pr,yes⟩ := List.mem_filter.mp hp
  obtain ⟨ni,op,_⟩ := (mem_filter.mp (R.producers p pr)).2
  have lab := pureLabels K ni op v p.2
  have side : ∃ o,actualSide S K.numbered.classWire p.1.val v.val o = true := by
   rcases Bool.or_eq_true_iff.mp yes with one | two
   ·exact ⟨p.2,lab.1.mpr (beq_iff_eq.mp one)⟩
   ·exact ⟨!p.2,lab.2.mpr (beq_iff_eq.mp two)⟩
  obtain ⟨o,ho⟩ := side
  obtain ⟨a,pa,_⟩ := (actualSide_iff S K.numbered.classWire p.1 v o).mp ho
  exact S.onSide_boundary pa
 have bound := card_le_card incl
 rw [List.toFinset_card_of_nodup unique] at bound
 rw [encodeAt,pureCount,List.countP_map,List.countP_eq_length_filter]
 simpa only [ls,rs,keep,Function.comp_def,List.length_map] using bound
theorem activated_card (v : K.Class) (ba : BranchClass K v) :
  (S.active (K.numbered.classWire v) ∩ exits K).card ≤
   1 + (actualArcs K).countP (fun vw => vw.1 == v.val) := by
 classical
 let W := (forkClasses K).filter (Activate K v)
 have same : S.active (K.numbered.classWire v) ∩ exits K = W.image (D.endWire ∘ K.numbered.classWire) := by
  ext w
  constructor
  ·intro m
   obtain ⟨i,mi,rfl⟩ := mem_image.mp (mem_inter.mp m).2
   exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mi,S.active_eq.mp (mem_inter.mp m).1⟩,rfl⟩
  ·intro m
   obtain ⟨i,hi,rfl⟩ := mem_image.mp m
   obtain ⟨f,on⟩ := mem_filter.mp hi
   exact mem_inter.mpr ⟨S.active_eq.mpr on,mem_image.mpr ⟨i,f,rfl⟩⟩
 let ls := (actualArcs K).filter fun vw => vw.1 == v.val
 have sub : (W.erase v).image (fun b => (v.val,b.val)) ⊆ ls.toFinset := by
  intro p h
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h
  obtain ⟨ne,inW⟩ := mem_erase.mp hb
  obtain ⟨br,act⟩ := mem_filter.mp inW
  have edge := (actual_arc K (a:=v) (b:=b)).mpr ⟨ne.symm,ba,(mem_filter.mp br).2,act⟩
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨edge,by simp⟩)
 have inj : Function.Injective (fun b : K.Class => (v.val,b.val)) := fun _ _ e => Fin.ext (congrArg Prod.snd e)
 have le := (card_le_card sub).trans ls.toFinset_card_le
 rw [card_image_of_injective _ inj] at le
 have compare : W.card ≤ (W.erase v).card+1 := by
  by_cases h : v ∈ W <;> simp [h,Finset.card_erase_of_mem] <;> omega
 rw [same,card_image_of_injective _ K.numbered.classWire_end_injective,List.countP_eq_length_filter]
 change W.card ≤ 1 + ls.length
 omega
theorem critical_saturated (R : Roster K qs) (cap : S.excess ≤ 5) (v : K.Class)
  (crit : critical (classes K.matching).length K.numbered.unbranchMask (actualArcs K) (encode K (R.first ++ R.more)) v.val = true) :
  S.TightBoundary (K.numbered.classWire v) ∧
  ∑ w ∈ S.active (K.numbered.classWire v),(D.outdeg w - 1 - (if w ∈ exits K then 1 else 0)) =
   (exits K).card + spare (classes K.matching).length K.numbered.unbranchMask - (exits K).card := by
 classical
 obtain ⟨fork,enough⟩ := Bool.and_eq_true_iff.mp crit
 have off : K.numbered.unbranchMask.testBit v.val = false := by simpa using fork
 have bound := (of_decide_eq_true enough).trans (pure_boundary K R v)
 have ac := activated_card K v ((branching K).mp off)
 simp only [actualCap,off,Bool.false_eq_true,ite_false] at bound
 have sat := S.saturated_boundary (exits K) (S.active (K.numbered.classWire v) ∩ exits K)
  (cap.trans (exits_card K cap)) (fun _ h => allExits K h) (K.numbered.classWire_raw v)
  (Finset.Subset.rfl) (by omega)
 exact ⟨sat.1,sat.2.2⟩
theorem locate_painted (R : Roster K qs) {vs : List Nat} (scope : ∀ v ∈ vs,v < (classes K.matching).length)
  {g p : Fin N} (nonempty : vs ≠ [])
  (paint : ∀ (v : K.Class),v.val ∈ vs → S.OnSide g (K.numbered.classWire v) p) :
  ∃ i : Fin (R.first ++ R.more).length,((R.first ++ R.more)[i.val]).1 = g ∧
   paintsGroup vs (encode K (R.first ++ R.more)) i.val = true := by
 classical
 let rs := R.first ++ R.more
 obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil vs nonempty
 let a : K.Class := ⟨v,scope v hv⟩
 have side := paint a hv
 have prod := (producer_iff_touch K g).mpr ⟨a,side.1,p,side.2.1,side.2.2.1⟩
 have mem : g ∈ rs.map Prod.fst := R.sameGates.mem_iff.mpr (by simpa [reverseWires] using prod)
 obtain ⟨w,hw,eq⟩ := List.mem_map.mp mem
 obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
 change rs[i.val] = w at hi
 refine ⟨i,(congrArg Prod.fst hi).trans eq,?_⟩
 obtain ⟨ni,op,_⟩ := (mem_filter.mp prod).2
 let color := wireColor D g p
 have pure (v : K.Class) (mem : v.val ∈ vs) : actualSide S K.numbered.classWire g.val v.val color = true :=
  (actualSide_iff S K.numbered.classWire g v color).mpr ⟨p,paint v mem,rfl⟩
 have test (v : Nat) (hv : v ∈ vs) : ((encode K rs).getD v []).getD i.val 0 =
   (if color = w.2 then 1 else 2) := by
  let x : K.Class := ⟨v,scope v hv⟩
  change ((encode K rs).getD x.val []).getD i.val 0 = _
  rw [encodeBit,hi]
  have eqw : (g,w.2) = w := Prod.ext eq.symm rfl
  rw [←eqw]
  have pl := pureLabels K ni op x w.2
  have pos := pure x hv
  by_cases c : color = w.2
  ·simp [c,pl.1.mp (c ▸ pos)]
  ·have co : color = !w.2 := (show ∀ a b : Bool,a ≠ b → a = !b by decide) color w.2 c
   simpa only [if_neg c] using pl.2.mp (co ▸ pos)
 unfold paintsGroup
 apply List.any_eq_true.mpr
 refine ⟨if color=w.2 then 1 else 2,by split <;> simp,?_⟩
 exact List.all_eq_true.mpr (fun x hx => beq_iff_eq.mpr (test x hx))
theorem shared_columns_ok (R : Roster K qs) (cap : S.excess ≤ 5) :
  sharedColumns (classes K.matching).length K.numbered.unbranchMask (actualArcs K)
   (encode K (R.first ++ R.more)) = true := by
 classical
 let n := (classes K.matching).length
 let u := K.numbered.unbranchMask
 let rs := R.first ++ R.more
 let cols := encode K rs
 apply List.all_eq_true.mpr
 intro s hs
 let vs := criticalGroup n u (actualArcs K) cols s
 apply Bool.or_eq_true_iff.mpr
 by_cases empty : vs = []
 ·left; change vs.isEmpty = true; simp [empty]
 right
 change decide (∃ i : Fin (cols.head?.getD []).length,∃ j : Fin (cols.head?.getD []).length,i ≠ j ∧ paintsGroup vs cols i.val = true ∧ paintsGroup vs cols j.val = true) = true
 apply decide_eq_true
 have detail (v : Nat) (h : v ∈ vs) : v < n ∧ critical n u (actualArcs K) cols v = true ∧
   supportedSource n u (actualArcs K) v s = true := by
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
  critical_saturated K R cap a (detail _ (mem_filter.mp h).2).2.1
 have origin : ∃ p,2 ≤ D.outdeg p ∧ ∀ x ∈ X,p ∈ S.active x ∧ S.TightBoundary x := by
  by_cases extra : s = n
  ·have sp : 0 < spare n u := by
    simpa [supportedSource,extra] using (detail _ vh).2.2
   apply S.common_residual_branch (exits K) X (cap := (exits K).card + spare n u) (by omega)
    (cap.trans (exits_card K cap)) (fun _ h => allExits K h) nonempty
   intro x hx
   obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
   exact info a ha
  ·have sb : s < n := by have := List.mem_range.mp hs; change s < n+1 at this; omega
   let j : K.Class := ⟨s,sb⟩
   have supported (a : K.Class) (h : a.val ∈ vs) :
     BranchClass K j ∧ Activate K a j := by
    have src := (detail _ h).2.2
    simp only [supportedSource,beq_iff_eq,extra,ite_false,Bool.or_eq_true,List.contains_iff_mem] at src
    rcases src with same | arc
    ·have e : j = a := Fin.ext same
     subst a
     have ua := Bool.and_eq_true_iff.mp (detail _ h).2.1
     exact ⟨(branching K).mp (by simpa using ua.1),S.own_end (K.numbered.classWire_raw j)⟩
    ·have b := (actual_arc K (a:=a) (b:=j)).mp arc
     exact ⟨b.2.2.1,b.2.2.2⟩
   refine ⟨D.endWire (K.numbered.classWire j),(supported a0 vh).1,?_⟩
   intro x hx
   obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
   exact ⟨S.active_eq.mpr (supported a (mem_filter.mp ha).2).2,(info a ha).1⟩
 obtain ⟨p,big,each⟩ := origin
 obtain ⟨g,h,diff,⟨pg,onG⟩,⟨ph,onH⟩⟩ := S.tight_group_boundaries X p nonempty input big each
 obtain ⟨i,gi,ci⟩ := locate_painted K R (vs:=vs) (fun v hv => (detail v hv).1) empty
  (fun a ha => onG _ (inX a ha))
 obtain ⟨j,hj,cj⟩ := locate_painted K R (vs:=vs) (fun v hv => (detail v hv).1) empty
  (fun a ha => onH _ (inX a ha))
 have height := encodeHeight K rs
 let ii : Fin (cols.head?.getD []).length := ⟨i.val,height.symm ▸ i.isLt⟩
 let jj : Fin (cols.head?.getD []).length := ⟨j.val,height.symm ▸ j.isLt⟩
 refine ⟨ii,jj,?_,ci,cj⟩
 intro eq
 have ij : i = j := Fin.ext (show ii.val = jj.val from congrArg Fin.val eq)
 exact diff (gi.symm.trans (ij ▸ hj))
def residualFee {N : Nat} (D : OrderedCircuit N) (T : Finset (Fin N)) (w : Fin N) : Nat :=
 D.outdeg w - 1 - (if w ∈ T then 1 else 0)
theorem residualSum {N : Nat} {D : OrderedCircuit N} (A T : Finset (Fin N)) (hT : ∀ w ∈ T,2 ≤ D.outdeg w) :
  (∑ w ∈ A,(D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A,residualFee D T w := by
 have split (w : Fin N) : (D.outdeg w - 1) =
   (if w ∈ T then 1 else 0) + residualFee D T w := by
  by_cases hit : w ∈ T
  ·have pos := hT w hit
   simp only [residualFee,hit,ite_true]
   omega
  ·simp [residualFee,hit]
 simp_rw [split]
 rw [sum_add_distrib]
 simp
theorem countWireEdges {N : Nat} {D : OrderedCircuit N} (A : Finset (Fin N)) (used : ∀ w ∈ A,1 ≤ D.outdeg w) :
  (∑ g : Fin N,(D.parents g ∩ A).card) =
   (∑ w ∈ A,(D.outdeg w - 1)) + A.card := by
 rw [← sum_uses D.parents A]
 change (∑ w ∈ A,D.outdeg w) = _
 rw [card_eq_sum_ones A,← sum_add_distrib]
 exact sum_congr rfl fun w hw => (Nat.sub_add_cancel (used w hw)).symm
theorem localJoins {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) {x : Fin N} (hx : x ∈ D.input)
  (J : Finset (Fin N)) (joins : ∀ w ∈ J,w ∈ (S.active x).erase x ∧
   2 ≤ (D.parents w ∩ S.active x).card) :
  (leaving D.parents (S.active x)).card + J.card ≤ 1 + S.activeExcess x := by
 classical
 let A := S.active x
 let L := leaving D.parents A
 have memL (v : Fin N) : v ∈ L ↔ v ∉ A ∧ ∃ q ∈ A,q ∈ D.parents v := by simp [L,leaving]
 have root : x ∈ A := by simp [A,OrderedCircuit.Sparse.active,D.inputValue _ _ hx]
 have tally := sum_le_sum (s := (univ : Finset (Fin N)))
  (f := fun v => (if v ∈ A.erase x then 1 else 0) + (if v ∈ J then 1 else 0) +
    (if v ∈ L then 1 else 0)) (g := fun v => (D.parents v ∩ A).card) (by
   intro v _
   by_cases hv : v ∈ A.erase x
   ·have va := mem_of_mem_erase hv
    have notL : v ∉ L := fun h => ((memL v).mp h).1 va
    by_cases j : v ∈ J
    ·simpa [hv,j,notL] using (joins v j).2
    ·have pos := Finset.card_pos.mpr (S.active_parent hx v va (ne_of_mem_erase hv))
     simpa [hv,j,notL] using pos
   ·have nj : v ∉ J := fun j => hv (joins v j).1
    by_cases lv : v ∈ L
    ·obtain ⟨a,ha,hp⟩ := ((memL v).mp lv).2
     have pos : 0 < (D.parents v ∩ A).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨hp,ha⟩⟩
     simpa [hv,nj,lv] using pos
    ·simp [hv,nj,lv])
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem root] at tally
 rw [← sum_uses D.parents A] at tally
 change _ ≤ ∑ w ∈ A,D.outdeg w at tally
 have total : (∑ w ∈ A,D.outdeg w) ≤ A.card + S.activeExcess x := by
  have le : (∑ w ∈ A,D.outdeg w) ≤ ∑ w ∈ A,(1 + (D.outdeg w - 1)) := by
   exact sum_le_sum (fun w _ => by omega)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at le
  exact le
 have nonempty : 0 < A.card := card_pos.mpr ⟨x,root⟩
 change L.card + J.card ≤ 1 + S.activeExcess x
 omega
theorem touchBudget {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) {x : Fin N}
  (inp : x ∈ D.input) (gates H : Finset (Fin N))
  (hit : ∀ g ∈ gates,RawTouch (D:=D) x g)
  (ors : ∀ g ∈ H,D.isOr g = true ∧ g ∈ (S.active x).erase x ∧
    2 ≤ (D.parents g ∩ S.active x).card) :
  gates.card + H.card ≤ 1 + S.activeExcess x := by
 classical
 let A := S.active x
 let J := gates ∩ A
 let L := leaving D.parents A
 have meets (g : Fin N) (mem : g ∈ J) :
   g ∈ (S.active x).erase x ∧ 2 ≤ (D.parents g ∩ S.active x).card := by
  obtain ⟨mg,inside⟩ := mem_inter.mp mem
  have h := hit g mg
  have notInput := rawGate h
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
  contradiction
 have budget := localJoins S inp (J ∪ H) (fun w h => (mem_union.mp h).elim
  (meets w) (fun e => (ors w e).2))
 rw [card_union_of_disjoint dis] at budget
 have leaves : gates \ A ⊆ L := by
  intro g mg
  obtain ⟨atG,off⟩ := mem_sdiff.mp mg
  obtain ⟨_,p,mp,on⟩ := hit g atG
  simpa [L,leaving] using (show g ∉ A ∧ ∃ p ∈ A,p ∈ D.parents g from ⟨off,p,S.active_eq.mpr on,mp⟩)
 have less := card_le_card leaves
 have total := Finset.card_sdiff_add_card_inter gates A
 change L.card + ((gates ∩ A).card + H.card) ≤ _ at budget
 omega
theorem touchCommon {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) {P : Fin N → Prop} (T X : Finset (Fin N)) {cap : Nat} (count : T.card < cap)
  (within : S.excess ≤ cap) (hT : ∀ w ∈ T,2 ≤ D.outdeg w)
  (nonempty : X.Nonempty)
  (each : ∀ v ∈ X,P v ∧
   ∑ w ∈ S.active v,residualFee D T w = cap - T.card) :
  ∃ p,2 ≤ D.outdeg p ∧ ∀ v ∈ X,p ∈ S.active v ∧ P v := by
 obtain ⟨a,ha⟩ := nonempty
 have globalSplit := residualSum univ T hT
 rw [univ_inter] at globalSplit
 change S.excess = _ at globalSplit
 have paid : ∃ p ∈ S.active a,0 < residualFee D T p := by
  by_contra! none
  have zero : ∑ w ∈ S.active a,residualFee D T w = 0 :=
   sum_eq_zero fun w hw => Nat.eq_zero_of_le_zero (none w hw)
  have := (each a ha).2
  omega
 obtain ⟨p,_,positive⟩ := paid
 refine ⟨p,by unfold residualFee at positive; omega,?_⟩
 intro v hv
 refine ⟨?_,(each v hv).1⟩
 by_contra absent
 have spent := sum_le_sum_of_subset (f := residualFee D T)
  (subset_univ (insert p (S.active v)))
 rw [sum_insert absent,(each v hv).2] at spent
 omega
def unmergedOr {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (x : Fin N) : Prop :=
 ∀ g : Fin N,D.isOr g = true → (D.parents g ∩ S.active x).card ≤ 1
theorem saturatedTouch (R : Roster K qs) (cap : S.excess ≤ 5) (v : K.Class)
  (fork : K.numbered.unbranchMask.testBit v.val = false)
  (enough : actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val ≤
   used ((encode K (R.first ++ R.more)).getD v.val [])) :
  unmergedOr S (K.numbered.classWire v) ∧
   ∑ w ∈ S.active (K.numbered.classWire v),residualFee D (exits K) w =
    (exits K).card + spare (classes K.matching).length K.numbered.unbranchMask - (exits K).card := by
 classical
 let rs := R.first ++ R.more
 let ls := (rs.filter (fun g => label K g v != 0)).map Prod.fst
 have unique : ls.Nodup := R.nodups.sublist (List.filter_sublist.map Prod.fst)
 let x := K.numbered.classWire v
 let A := S.active x
 let T := exits K
 have good (g : Fin N) (mem : g ∈ ls.toFinset) : RawTouch (D:=D) x g := by
  obtain ⟨p,hit,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem : g ∈ ls)
  obtain ⟨mr,on⟩ := List.mem_filter.mp hit
  obtain ⟨ni,op,_⟩ := (mem_filter.mp (R.producers p mr)).2
  exact (labelTouch K ni op v).mp (bne_iff_ne.mp on)
 have size : actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val ≤ ls.toFinset.card := by
  rw [List.toFinset_card_of_nodup unique]
  rw [encodeAt,used_filter] at enough
  simpa only [ls,List.length_map,rs] using enough
 simp only [actualCap,fork,Bool.false_eq_true,ite_false] at size
 have paid := activated_card K v ((branching K).mp fork)
 change (A ∩ T).card ≤ _ at paid
 have br (w : Fin N) (h : w ∈ T) := allExits K h
 have global := residualSum (D:=D) univ T br
 rw [univ_inter] at global
 change S.excess = _ at global
 have loc := residualSum (D:=D) A T br
 change S.activeExcess x = _ at loc
 have fees := sum_le_sum_of_subset (f:=residualFee D T) (subset_univ A)
 have high := cap.trans (exits_card K cap)
 change S.excess ≤ T.card + spare (classes K.matching).length K.numbered.unbranchMask at high
 have inp : x ∈ D.input := K.numbered.classWire_raw v
 have raw := touchBudget S inp ls.toFinset ∅ good (by simp)
 simp only [card_empty,Nat.add_zero] at raw
 constructor
 ·intro g isOr
  by_contra! big
  change 1 < (D.parents g ∩ A).card at big
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (D.parents g ∩ A).card by omega)
  obtain ⟨read,active⟩ := mem_inter.mp hp
  have ni : g ∉ D.input := by intro ig; simp [D.inputParents g ig] at read
  have on : g ∈ A := S.active_eq.mpr (D.gate_true ni ⟨p,read,S.active_eq.mp active⟩ (by simp [isOr]))
  have extra := touchBudget S inp ls.toFinset {g} good (by
   intro h mh
   obtain rfl := mem_singleton.mp mh
   exact ⟨isOr,mem_erase.mpr ⟨fun e => ni (e ▸ inp),on⟩,big⟩)
  simp only [card_singleton] at extra
  omega
 ·change (∑ w ∈ A,residualFee D T w) = T.card + spare (classes K.matching).length K.numbered.unbranchMask - T.card
  omega
theorem sharedTouches (X : Finset (Fin N)) (p : Fin N) (nonempty : X.Nonempty)
  (inputs : ∀ x ∈ X,x ∈ D.input) (branch : 2 ≤ D.outdeg p)
  (each : ∀ x ∈ X,p ∈ S.active x ∧ unmergedOr S x) :
  ∃ (e f : Fin N × Fin N),e ≠ f ∧
   (D.isOr e.1 = false ∧ e.2 ∈ D.parents e.1 ∧ ∀ x ∈ X,e.2 ∈ S.active x) ∧
   (D.isOr f.1 = false ∧ f.2 ∈ D.parents f.1 ∧ ∀ x ∈ X,f.2 ∈ S.active x) := by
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
 have ors (g : Fin N) : (if D.isOr g then F g else 0) ≤ if g ∈ A.erase first then 1 else 0 := by
  split
  next isOr =>
   by_cases pos : 0 < F g
   ·obtain ⟨w,hw⟩ := card_pos.mp pos
    obtain ⟨read,wa⟩ := mem_inter.mp hw
    have ni : g ∉ D.input := by intro ig; simp [D.inputParents g ig] at read
    have inside : g ∈ A := mem_filter.mpr ⟨mem_univ _,fun x hx => S.active_eq.mpr
     (D.gate_true ni ⟨w,read,S.active_eq.mp (parts wa x hx)⟩ (by simp [isOr]))⟩
    have neq : g ≠ first := by intro e; rw [e,zero] at pos; omega
    rw [if_pos (mem_erase.mpr ⟨neq,inside⟩)]
    have sub : D.parents g ∩ A ⊆ D.parents g ∩ S.active seed := by
     intro w hw
     exact mem_inter.mpr ⟨(mem_inter.mp hw).1,parts (mem_inter.mp hw).2 seed seedIn⟩
    exact (card_le_card sub).trans ((each seed seedIn).2 g isOr)
   ·have : F g = 0 := by omega
    simp [this]
  next => exact Nat.zero_le _
 have orSum := Finset.sum_le_sum (s := (univ : Finset (Fin N))) (fun w _ => ors w)
 simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem firstIn] at orSum
 have expense : 1 ≤ ∑ w ∈ A,(D.outdeg w - 1) := by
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
  cases h : D.isOr w <;> simp [h]
 let E := (univ : Finset (Fin N × Fin N)).filter fun e => D.isOr e.1 = false ∧ e.2 ∈ D.parents e.1 ∩ A
 have card : E.card = ∑ g : Fin N,if D.isOr g then 0 else F g := by
  calc
   E.card = ∑ e : Fin N × Fin N,if D.isOr e.1 = false ∧ e.2 ∈ D.parents e.1 ∩ A then 1 else 0 := by simp [E]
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
noncomputable def gateAddress (slot : Fin N × Bool) (other : Bool) : Fin N × Fin N :=
 (slot.1,chosen K slot.1 (if other then !slot.2 else slot.2))
theorem locateTouch (R : Roster K qs) {vs : List Nat} (scope : ∀ v ∈ vs,v < (classes K.matching).length)
  {g p : Fin N} (nonempty : vs ≠ []) (op : D.isOr g = false) (read : p ∈ D.parents g)
  (paint : ∀ (v : K.Class),v.val ∈ vs → p ∈ S.active (K.numbered.classWire v)) :
  ∃ i : Fin (R.first ++ R.more).length,∃ bit : Bool,
   gateAddress K ((R.first ++ R.more)[i.val]) bit = (g,p) ∧
   paintsTouch vs (encode K (R.first ++ R.more)) i.val bit = true := by
 classical
 let rs := R.first ++ R.more
 obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil vs nonempty
 let a : K.Class := ⟨v,scope v hv⟩
 have prod := (producer_iff_touch K g).mpr ⟨a,op,p,read,S.active_eq.mp (paint a hv)⟩
 have mem : g ∈ rs.map Prod.fst := R.sameGates.mem_iff.mpr (by simpa [reverseWires] using prod)
 obtain ⟨w,hw,eq⟩ := List.mem_map.mp mem
 obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
 change rs[i.val] = w at hi
 obtain ⟨ni,_,_⟩ := (mem_filter.mp prod).2
 obtain ⟨_,_,_,pars⟩ := chosen_spec K ni w.2
 rw [pars,Finset.mem_insert,Finset.mem_singleton] at read
 have same : (g,w.2) = w := Prod.ext eq.symm rfl
 rcases read with left | right
 ·refine ⟨i,false,?_,?_⟩
  ·change gateAddress K (rs[i.val]) false = _
   rw [hi,←same]
   exact Prod.ext rfl left.symm
  ·apply List.all_eq_true.mpr
   intro v hv
   let x : K.Class := ⟨v,scope v hv⟩
   change (((encode K rs).getD x.val []).getD i.val 0).testBit 0 = true
   rw [encodeBit,hi,←same,(label_bits K (g,w.2) x).1,←left]
   exact S.active_eq.mp (paint x hv)
 ·refine ⟨i,true,?_,?_⟩
  ·change gateAddress K (rs[i.val]) true = _
   rw [hi,←same]
   exact Prod.ext rfl right.symm
  ·apply List.all_eq_true.mpr
   intro v hv
   let x : K.Class := ⟨v,scope v hv⟩
   change (((encode K rs).getD x.val []).getD i.val 0).testBit 1 = true
   rw [encodeBit,hi,←same,(label_bits K (g,w.2) x).2.1,←right]
   exact S.active_eq.mp (paint x hv)
theorem touch_columns_ok (R : Roster K qs) (cap : S.excess ≤ 5) :
  touchColumns (classes K.matching).length K.numbered.unbranchMask (actualArcs K)
   (encode K (R.first ++ R.more)) = true := by
 classical
 let n := (classes K.matching).length
 let u := K.numbered.unbranchMask
 let rs := R.first ++ R.more
 let cols := encode K rs
 apply List.all_eq_true.mpr
 intro s hs
 let vs := touchGroup n u (actualArcs K) cols s
 apply Bool.or_eq_true_iff.mpr
 by_cases empty : vs = []
 ·left; change vs.isEmpty = true; simp [empty]
 right
 change decide (∃ i : Fin (cols.head?.getD []).length,∃ a : Bool,∃ j : Fin (cols.head?.getD []).length,∃ b : Bool,(i ≠ j ∨ a ≠ b) ∧ paintsTouch vs cols i.val a = true ∧ paintsTouch vs cols j.val b = true) = true
 apply decide_eq_true
 have detail (v : Nat) (h : v ∈ vs) : v < n ∧ (!u.testBit v && decide (actualCap n u (actualArcs K) v ≤ used (cols.getD v []))) = true ∧
   supportedSource n u (actualArcs K) v s = true := by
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
 have origin : ∃ p,2 ≤ D.outdeg p ∧ ∀ x ∈ X,p ∈ S.active x ∧ unmergedOr S x := by
  by_cases extra : s = n
  ·have sp : 0 < spare n u := by
    simpa [supportedSource,extra] using (detail _ vh).2.2
   apply touchCommon S (exits K) X (cap := (exits K).card + spare n u) (by omega)
    (cap.trans (exits_card K cap)) (fun _ h => allExits K h) nonempty
   intro x hx
   obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
   exact info a ha
  ·have sb : s < n := by have := List.mem_range.mp hs; change s < n+1 at this; omega
   let j : K.Class := ⟨s,sb⟩
   have supported (a : K.Class) (h : a.val ∈ vs) :
     BranchClass K j ∧ Activate K a j := by
    have src := (detail _ h).2.2
    simp only [supportedSource,beq_iff_eq,extra,ite_false,Bool.or_eq_true,List.contains_iff_mem] at src
    rcases src with same | arc
    ·have e : j = a := Fin.ext same
     subst a
     have ua := Bool.and_eq_true_iff.mp (detail _ h).2.1
     exact ⟨(branching K).mp (by simpa using ua.1),S.own_end (K.numbered.classWire_raw j)⟩
    ·have b := (actual_arc K (a:=a) (b:=j)).mp arc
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
 have height := encodeHeight K rs
 let ii : Fin (cols.head?.getD []).length := ⟨i.val,height.symm ▸ i.isLt⟩
 let jj : Fin (cols.head?.getD []).length := ⟨j.val,height.symm ▸ j.isLt⟩
 refine ⟨ii,a,jj,b,?_,ci,cj⟩
 by_contra! same
 obtain ⟨ij,ab⟩ := same
 have eq : i = j := Fin.ext (show ii.val = jj.val from congrArg Fin.val ij)
 subst j
 subst b
 exact ne (ie.symm.trans jf)
noncomputable def footprint (w : Fin N) : Nat :=
 rootMask (classes K.matching).length fun i => if h : i < (classes K.matching).length then
  D.value {K.numbered.classWire ⟨i,h⟩} w else false
theorem footprint_bit (w : Fin N) (v : K.Class) :
  (footprint K w).testBit v.val = D.value {K.numbered.classWire v} w := by
 apply Bool.eq_iff_iff.mpr
 simp [footprint,rootMask_bit,v.isLt]
theorem footprint_outside (w : Fin N) {i : Nat} (hi : ¬ i < (classes K.matching).length) :
  (footprint K w).testBit i = false := by
 apply Bool.eq_false_iff.mpr
 intro on
 exact hi (rootMask_bit.mp on).1
theorem footprint_ne (w : Fin N) : footprint K w ≠ 0 ↔
  ∃ v : K.Class,D.value {K.numbered.classWire v} w = true := by
 constructor
 ·intro non
  by_contra! no
  apply non
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < (classes K.matching).length
  ·let v : K.Class := ⟨i,h⟩
   simpa using (footprint_bit K w v).trans (Bool.eq_false_iff.mpr (no v))
  ·simpa using footprint_outside K w h
 ·rintro ⟨v,on⟩ zero
  have e := (footprint_bit K w v).trans on
  simp [zero] at e
noncomputable def signals (g : Fin N × Bool) : Nat × Nat :=
 (footprint K (chosen K g.1 g.2),footprint K (chosen K g.1 (!g.2)))
theorem footprint_gate {g : Fin N} (ni : g ∉ D.input) (o : Bool) :
  footprint K g = if D.isOr g then (signals K (g,o)).1 ||| (signals K (g,o)).2
   else (signals K (g,o)).1 &&& (signals K (g,o)).2 := by
 obtain ⟨_,_,_,pars⟩ := chosen_spec K ni o
 apply Nat.eq_of_testBit_eq
 intro i
 by_cases inside : i < (classes K.matching).length
 ·let v : K.Class := ⟨i,inside⟩
  cases op : D.isOr g <;> simp only [op,Bool.false_eq_true,Bool.true_eq,ite_true,ite_false,
   signals,Nat.testBit_or,Nat.testBit_and]
  all_goals
   change (footprint K g).testBit v.val = _
   rw [footprint_bit]
   simp only [show i = v.val from rfl,footprint_bit,D.gateValue _ _ ni,op,pars]
  all_goals cases l : D.value {K.numbered.classWire v} (chosen K g o) <;>
   cases r : D.value {K.numbered.classWire v} (chosen K g (!o)) <;> simp [l,r]
 ·cases op : D.isOr g <;> simp [op,signals,footprint_outside K _ inside,Nat.testBit_or,Nat.testBit_and]
theorem input_footprint {w : Fin N} (iw : w ∈ D.input) (raw : footprint K w ≠ 0) :
  ∃ v : K.Class,w = K.numbered.classWire v ∧ footprint K w = 2^v.val := by
 obtain ⟨v,on⟩ := (footprint_ne K w).mp raw
 have e : w = K.numbered.classWire v := by simpa [D.inputValue _ _ iw] using on
 refine ⟨v,e,?_⟩
 apply Nat.eq_of_testBit_eq
 intro i
 by_cases h : i < (classes K.matching).length
 ·let j : K.Class := ⟨i,h⟩
  change (footprint K w).testBit j.val = _
  rw [footprint_bit,D.inputValue _ _ iw]
  by_cases same : j = v
  ·subst v
   simp [e,Nat.testBit_two_pow,j]
  ·have diff : w ≠ K.numbered.classWire j := by
    intro wj
    exact same (K.numbered.classWire_injective (wj.symm.trans e))
   have neq : v.val ≠ i := fun vi => same (Fin.ext vi.symm)
   simp [diff,Nat.testBit_two_pow,neq,Ne.symm neq]
 ·have ne : v.val ≠ i := by have := v.isLt; omega
  simp [footprint_outside K w h,Nat.testBit_two_pow,ne,Ne.symm ne]
theorem decode_signals (rs : List (Fin N × Bool)) (j : Fin rs.length) :
  decodeRow (encode K rs) j.val = signals K rs[j.val] := by
 have size : (encode K rs).length = (classes K.matching).length := by simp [encode]
 apply Prod.ext
 all_goals apply Nat.eq_of_testBit_eq; intro i; apply Bool.eq_iff_iff.mpr
 all_goals simp only [decodeRow,signals,rootMask_bit,size]
 ·by_cases hi : i < (classes K.matching).length
  ·let v : K.Class := ⟨i,hi⟩
   change (_ ∧ (((encode K rs).getD v.val []).getD j.val 0).testBit 0 = true) ↔
    (footprint K _).testBit v.val = true
   rw [encodeBit,footprint_bit,(label_bits K rs[j.val] v).1]
   simp [hi]
  ·simp [hi,footprint_outside K _ hi]
 ·by_cases hi : i < (classes K.matching).length
  ·let v : K.Class := ⟨i,hi⟩
   change (_ ∧ (((encode K rs).getD v.val []).getD j.val 0).testBit 1 = true) ↔
    (footprint K _).testBit v.val = true
   rw [encodeBit,footprint_bit,(label_bits K rs[j.val] v).2.1]
   simp [hi]
  ·simp [hi,footprint_outside K _ hi]
theorem roster_masks (rs : List (Fin N × Bool)) : maskRows (encode K rs) = rs.map (signals K) := by
 unfold maskRows
 rw [encodeHeight]
 apply List.ext_getElem
 ·simp
 ·intro i h1 h2
  have h : i < rs.length := by simpa using h1
  simpa using decode_signals K rs ⟨i,h⟩
theorem gate_membership {w : Fin N} (ni : w ∉ D.input) (o : Bool) :
  w ∈ producers K ↔ D.isOr w = false ∧ ((signals K (w,o)).1 ≠ 0 ∨ (signals K (w,o)).2 ≠ 0) := by
 obtain ⟨l,_,_,ps⟩ := chosen_spec K ni o
 have r : chosen K w (!o) ∈ D.parents w := by simp [ps]
 rw [producer_iff_touch]
 constructor
 ·rintro ⟨v,op,p,par,h⟩
  refine ⟨op,?_⟩
  rw [ps,Finset.mem_insert,Finset.mem_singleton] at par
  rcases par with rfl | rfl
  ·exact Or.inl ((footprint_ne K _).mpr ⟨v,h⟩)
  ·exact Or.inr ((footprint_ne K _).mpr ⟨v,h⟩)
 ·rintro ⟨op,h⟩
  rcases h with left | right
  ·obtain ⟨v,on⟩ := (footprint_ne K _).mp left
   exact ⟨v,op,_,l,on⟩
  ·obtain ⟨v,on⟩ := (footprint_ne K _).mp right
   exact ⟨v,op,_,r,on⟩
noncomputable def strictGates : Finset (Fin N) := by
 classical
 exact univ.filter fun w => w ∉ D.input ∧ D.isOr w = true ∧
  (signals K (w,false)).1 ≠ footprint K w ∧ (signals K (w,false)).2 ≠ footprint K w
noncomputable def emptyJoins : Finset (Fin N) := by
 classical exact (producers K).filter (fun w => twoLive (signals K (w,false)))
theorem mass_account :
  (strictGates K).card + (producers K).card + (emptyJoins K).card ≤ S.excess + (classes K.matching).length := by
 classical
 let A := univ.filter fun w => footprint K w = 0
 let I := D.input
 let F (w : Fin N) := (D.parents w ∩ A).card
 have zeroUse (w : Fin N) :
   (if w ∈ strictGates K then 1 else 0) + (if w ∈ producers K then 1 else 0) +
   (if w ∈ emptyJoins K then 1 else 0) + F w ≤
   (if w ∈ (univ \ I) then 1 else 0) + (if w ∈ (A \ I) then 1 else 0) := by
  by_cases iw : w ∈ I
  ·have off : w ∉ producers K := by intro p; exact (mem_filter.mp p).2.1 iw
   simp [F,emptyJoins,strictGates,I,show w ∈ D.input from iw,off,D.inputParents _ iw]
  have ni : w ∉ D.input := iw
  obtain ⟨_,_,diff,pars⟩ := chosen_spec K ni false
  let a := (signals K (w,false)).1
  let b := (signals K (w,false)).2
  have read : F w = (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) := by
   have neq : chosen K w false ≠ chosen K w true := diff.symm
   change ((D.parents w) ∩ A).card = _
   rw [pars]
   by_cases h : a = 0 <;> by_cases k : b = 0
   all_goals
    simp only [a,b,signals,Bool.not_false] at h k
    simp [A,h,k,Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,Finset.singleton_inter_of_mem,
     Finset.singleton_inter_of_notMem,neq,a,b,signals]
  have p := gate_membership K ni false
  change w ∈ producers K ↔ D.isOr w = false ∧ (a≠0 ∨ b≠0) at p
  have value := footprint_gate K ni false
  change footprint K w = if D.isOr w then a ||| b else a &&& b at value
  have st : w ∈ strictGates K ↔ D.isOr w = true ∧ a ≠ footprint K w ∧ b ≠ footprint K w := by
   simp [strictGates,ni,a,b]
  have ej : w ∈ emptyJoins K ↔ w ∈ producers K ∧ a ≠ 0 ∧ b ≠ 0 ∧ a &&& b = 0 := by
   simp [emptyJoins,twoLive,a,b,and_assoc]
  simp only [mem_sdiff,mem_univ,true_and,iw,not_false_eq_true,and_true,ite_true,mem_filter,
   A,read,st,ej,p]
  cases op : D.isOr w <;> by_cases az : a = 0 <;> by_cases bz : b = 0
  all_goals simp_all
  all_goals split_ifs <;> omega
 have all := sum_le_sum (s := (univ : Finset (Fin N))) (fun w _ => zeroUse w)
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at all
 have uses : A.card ≤ (∑ w : Fin N,F w) + 1 := by
  have lt := Finset.sum_le_sum (s := A.erase S.output) (f := fun _ => 1) (g := D.outdeg)
   (fun w h => S.everyWireUsed w (ne_of_mem_erase h))
  have subset := sum_le_sum_of_subset (f := D.outdeg) (erase_subset S.output A)
  have count : (∑ w ∈ A,D.outdeg w) = ∑ w : Fin N,F w := sum_uses D.parents A
  have erase : A.card - 1 ≤ (A.erase S.output).card := Finset.pred_card_le_card_erase
  simp only [←card_eq_sum_ones] at lt
  omega
 have inputs : (I \ A).card ≤ (classes K.matching).length := by
  have sub : I \ A ⊆ (univ : Finset K.Class).image K.numbered.classWire := by
   intro w hw
   obtain ⟨iw,off⟩ := mem_sdiff.mp hw
   have raw : footprint K w ≠ 0 := fun h => off (mem_filter.mpr ⟨mem_univ _,h⟩)
   obtain ⟨v,e,_⟩ := input_footprint K iw raw
   exact mem_image.mpr ⟨v,mem_univ _,e.symm⟩
  exact (card_le_card sub).trans (by simpa using (card_image_le (s:=(univ : Finset K.Class)) (f:=K.numbered.classWire)))
 have total := S.excess_count (Nat.zero_lt_of_lt S.output.isLt)
 change S.excess + (N-1) = 2*(N - I.card) at total
 have ia := card_sdiff_add_card_inter I A
 have ai := card_sdiff_add_card_inter A I
 rw [inter_comm A I] at ai
 rw [Finset.card_sdiff_of_subset (subset_univ I),card_univ,Fintype.card_fin] at all
 have iBound : I.card ≤ N := by simpa using card_le_card (subset_univ I)
 have nonzero := S.output.isLt
 omega
theorem counted_joins (R : Roster K qs) :
  (maskRows (encode K (R.first ++ R.more))).countP twoLive = (emptyJoins K).card := by
 classical
 let rs := R.first ++ R.more
 let ls := (rs.filter (fun p => twoLive (signals K p))).map Prod.fst
 have unique : ls.Nodup := R.nodups.sublist (List.filter_sublist.map Prod.fst)
 have orient (p : Fin N × Bool) : twoLive (signals K p) = twoLive (signals K (p.1,false)) := by
  rcases p with ⟨g,o⟩
  cases o <;> simp [signals,twoLive,Nat.and_comm,Bool.and_comm,Bool.and_left_comm,Bool.and_assoc]
 have eq : ls.toFinset = emptyJoins K := by
  ext g
  simp only [ls,List.mem_toFinset,List.mem_map,emptyJoins,mem_filter]
  constructor
  ·rintro ⟨p,h,rfl⟩
   obtain ⟨pr,on⟩ := List.mem_filter.mp h
   exact ⟨R.producers p pr,(orient p) ▸ on⟩
  ·rintro ⟨pr,on⟩
   have m := R.sameGates.mem_iff.mpr (by simpa [reverseWires] using pr)
   obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
   exact ⟨p,List.mem_filter.mpr ⟨hp,(orient p).symm ▸ on⟩,rfl⟩
 rw [←eq,List.toFinset_card_of_nodup unique,roster_masks,List.countP_map,List.countP_eq_length_filter]
 simp only [ls,rs,Function.comp_def,List.length_map]
theorem projected_size (R : Roster K qs) :
  (maskRows (encode K (R.first ++ R.more))).length = (producers K).card := by
 have h := R.sameGates.length_eq
 simpa [roster_masks,reverseWires] using h
set_option maxHeartbeats 1500000 in
theorem actual_decomposition (R : Roster K qs) (cap : S.excess ≤ 5) :
  let n := (classes K.matching).length
  let rows := maskRows (encode K (R.first ++ R.more))
  let seeds := (maskSeeds n rows).toFinset
  ∃ U : Finset Nat,(maskNeeds n rows).toFinset ⊆ U ∧
   rows.length + rows.countP twoLive + U.card ≤ 5+n ∧
   ∀ w ∈ U,∃ a ∈ seeds ∪ U,∃ b ∈ seeds ∪ U,a<w ∧ b<w ∧ a ||| b = w := by
 classical
 let n := (classes K.matching).length
 let rs := R.first ++ R.more
 let rows := maskRows (encode K rs)
 let seeds := (maskSeeds n rows).toFinset
 let V := (univ : Finset (Fin N)).image (footprint K)
 let U := V \ seeds
 have before (w : Fin N) : footprint K w ∈ seeds ∪ U := by
  by_cases hit : footprint K w ∈ seeds
  ·exact mem_union_left _ hit
  ·exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ w),hit⟩)
 have prodSeed {g : Fin N} (p : g ∈ producers K) (dl : footprint K (chosen K g false) ≠ footprint K g)
   (dr : footprint K (chosen K g true) ≠ footprint K g) : footprint K g ∈ seeds := by
  have mem := R.sameGates.mem_iff.mpr (by simpa [reverseWires] using p)
  obtain ⟨slot,hw,hg⟩ := List.mem_map.mp mem
  have gw : signals K slot ∈ rows := by simpa [rows,rs,roster_masks] using List.mem_map_of_mem (f:=signals K) hw
  obtain ⟨ni,op,_⟩ := (mem_filter.mp p).2
  have out := footprint_gate K ni slot.2
  have eqw : (g,slot.2) = slot := Prod.ext hg.symm rfl
  simp only [op,Bool.false_eq_true,ite_false,eqw] at out
  apply List.mem_toFinset.mpr
  simp only [maskSeeds,List.mem_cons,List.mem_append]
  right; right
  have fresh : freshMeet (signals K slot) = true := by
   simp only [freshMeet,Bool.and_eq_true,bne_iff_ne,ne_eq]
   rw [←out,←eqw]
   cases slot.2
   ·exact ⟨Ne.symm dl,Ne.symm dr⟩
   ·exact ⟨Ne.symm dr,Ne.symm dl⟩
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨gw,fresh⟩,out.symm⟩
 have generation (w : Nat) (hw : w ∈ U) :
   ∃ g ∈ strictGates K,footprint K g = w ∧
   ∃ a ∈ seeds ∪ U,∃ b ∈ seeds ∪ U,a<w ∧ b<w ∧ a ||| b=w := by
  obtain ⟨known,off⟩ := mem_sdiff.mp hw
  obtain ⟨v,_,xv⟩ := mem_image.mp known
  let occursAt := (univ : Finset (Fin N)).filter fun g => footprint K g = w
  have yes : occursAt.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,xv⟩⟩
  let g := occursAt.min' yes
  have eq := (mem_filter.mp (occursAt.min'_mem yes)).2
  change footprint K g = w at eq
  have nz : w ≠ 0 := by intro e; exact off (by simp [seeds,maskSeeds,e])
  have ni : g ∉ D.input := by
   intro inp
   obtain ⟨v,_,h⟩ := input_footprint K inp (eq ▸ nz)
   apply off
   apply List.mem_toFinset.mpr
   simp only [maskSeeds,List.mem_cons,List.mem_append]
   right;left
   exact List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,h.symm.trans eq⟩
  have a := (chosen_spec K ni false)
  let l := chosen K g false
  let r := chosen K g true
  have left : l ∈ D.parents g := a.1
  have right : r ∈ D.parents g := by simp [a.2.2.2,r]
  have diff {p : Fin N} (read : p ∈ D.parents g) : footprint K p ≠ w := by
   intro h
   have bound := occursAt.min'_le p (mem_filter.mpr ⟨mem_univ _,h⟩)
   exact (not_lt_of_ge bound) (D.earlier read)
  have nonprod : g ∉ producers K := fun p => off (eq ▸ prodSeed p (by rw [eq]; exact diff left) (by rw [eq]; exact diff right))
  have val := footprint_gate K ni false
  change footprint K g = if D.isOr g then footprint K l ||| footprint K r else footprint K l &&& footprint K r at val
  have op : D.isOr g = true := by
   cases h : D.isOr g
   ·have ns := (gate_membership K ni false).not.mp nonprod
    simp only [h,true_and,not_or,ne_eq,not_not] at ns
    change footprint K l = 0 ∧ footprint K r = 0 at ns
    simp [h,ns.1,ns.2,eq,nz] at val
   ·rfl
  rw [op,if_pos rfl,eq] at val
  have live : g ∈ strictGates K := mem_filter.mpr ⟨mem_univ _,ni,op,
   (by change footprint K l ≠ footprint K g; rw [eq]; exact diff left),
   (by change footprint K r ≠ footprint K g; rw [eq]; exact diff right)⟩
  refine ⟨g,live,eq,_,before l,_,before r,?_,?_,val.symm⟩
  ·rw [val]
   exact lt_of_le_of_ne Nat.left_le_or (fun e => diff left (e.trans val.symm))
  ·rw [val]
   exact lt_of_le_of_ne Nat.right_le_or (fun e => diff right (e.trans val.symm))
 have sub : U ⊆ (strictGates K).image (footprint K) := by
  intro w hw
  obtain ⟨g,mg,eq,_⟩ := generation w hw
  exact mem_image.mpr ⟨g,mg,eq⟩
 have bound := (card_le_card sub).trans card_image_le
 have ac := mass_account K
 have sz := projected_size K R
 have two := counted_joins K R
 change rows.length = _ at sz
 change rows.countP twoLive = _ at two
 refine ⟨U,?_,by change rows.length + rows.countP twoLive + U.card ≤ 5+n; dsimp [n]; omega,?_⟩
 ·intro w hw
  obtain ⟨mw,hno⟩ := List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hw))
  obtain ⟨p,pr,h⟩ := List.mem_flatMap.mp mw
  obtain ⟨slot,mr,rfl⟩ := List.mem_map.mp (show p ∈ rs.map (signals K) by simpa only [rows,roster_masks] using pr)
  have av : w ∈ V := by
   rcases List.mem_cons.mp h with e|h
   ·exact mem_image.mpr ⟨chosen K slot.1 slot.2,mem_univ _,e.symm⟩
   ·have e := List.mem_singleton.mp h
    exact mem_image.mpr ⟨chosen K slot.1 (!slot.2),mem_univ _,e.symm⟩
  refine mem_sdiff.mpr ⟨av,?_⟩
  intro hit
  have yes := List.contains_iff_mem.mpr (List.mem_toFinset.mp hit)
  change (!(maskSeeds n rows).contains w) = true at hno
  change (maskSeeds n rows).contains w = true at yes
  rw [yes] at hno
  contradiction
 ·intro w hw
  obtain ⟨_,_,_,out⟩ := generation w hw
  exact out
theorem mass_ok (R : Roster K qs) (cap : S.excess ≤ 5) :
  massReplay 5 (classes K.matching).length (encode K (R.first ++ R.more)) = true := by
 classical
 obtain ⟨U,sub,bound,joins⟩ := actual_decomposition K R cap
 let rows := maskRows (encode K (R.first ++ R.more))
 let n := (classes K.matching).length
 let need := maskNeeds n rows
 have nd : need.Nodup := List.nodup_dedup _
 have small := card_le_card sub
 change need.toFinset.card ≤ U.card at small
 rw [List.toFinset_card_of_nodup nd] at small
 change rows.length + rows.countP twoLive + U.card ≤ 5+n at bound
 unfold massReplay
 apply Bool.and_eq_true_iff.mpr
 constructor
 ·apply decide_eq_true
  change rows.length + rows.countP twoLive + need.length ≤ 5+n
  omega
 ·split
  ·apply feasible_sound _ U _ _ joins _ need nd sub
   change U.card ≤ 5+n-(rows.length+rows.countP twoLive)
   omega
  ·rfl
open Board124577ProducerOrders
abbrev carrierWalk (x y : Fin N) :=
 Relation.ReflTransGen (fun a b : Fin N => a ∈ D.parents b ∧ b ∉ producers K) x y
theorem raw_nonzero_step {a b : Fin N} (p : a ∈ D.parents b) (free : b ∉ producers K)
  (live : raw K a ≠ 0) : D.isOr b = true := by
 have ni : b ∉ D.input := by intro h; simpa [D.inputParents b h] using p
 cases op : D.isOr b
 ·have off : raw K (sides K b).1 = 0 ∧ raw K (sides K b).2 = 0 := by
   simpa [producers,ni,op] using free
  rw [sides_parents K ni] at p
  rcases Finset.mem_insert.mp p with rfl | mem
  ·exact (live off.1).elim
  ·exact (live ((Finset.mem_singleton.mp mem) ▸ off.2)).elim
 ·rfl
theorem raw_keep_step {a b : Fin N} (p : a ∈ D.parents b) (free : b ∉ producers K)
  (live : raw K a ≠ 0) : raw K a ||| raw K b = raw K b := by
 have ni : b ∉ D.input := by intro h; simpa [D.inputParents b h] using p
 rw [raw_or K ni (raw_nonzero_step K p free live)]
 rw [sides_parents K ni] at p
 rcases Finset.mem_insert.mp p with rfl | mem
 ·rw [←Nat.or_assoc,Nat.or_self]
 ·rw [Finset.mem_singleton.mp mem,Nat.or_left_comm,Nat.or_self]
theorem raw_keep_walk {a b : Fin N} (path : carrierWalk K a b)
  (live : raw K a ≠ 0) : raw K a ||| raw K b = raw K b := by
 induction path with
 | refl => exact Nat.or_self _
 | @tail b c h s ih =>
  have nz : raw K b ≠ 0 := fun eq => live (by simpa [eq] using ih)
  have step := raw_keep_step K s.1 s.2 nz
  calc
   _ = raw K a ||| (_ ||| _) := congrArg (fun x => raw K a ||| x) step.symm
   _ = _ := by rw [←Nat.or_assoc,ih,step]
def rawLines : List Nat :=
  (List.ofFn (fun r : Fin 6 => packed (fun x _ => decide (x = r)))) ++
  (List.ofFn (fun c : Fin 6 => packed (fun _ x => decide (x = c))))
theorem raw_has_line {w : Fin N} (pos : raw K w ≠ 0) :
  ∃ mark ∈ rawLines,mark ||| raw K w = raw K w := by
 obtain ⟨r,c,h⟩ := (packed_nonzero _).mp pos
 rcases Bool.or_eq_true_iff.mp h with left | right
 ·refine ⟨packed (fun x _ => decide (x = r)),List.mem_append_left _ (List.mem_ofFn.mpr ⟨r,rfl⟩),?_⟩
  rw [raw,←packed_or]
  congr 1
  funext x y
  by_cases b : x = r <;> simp_all
 ·refine ⟨packed (fun _ x => decide (x = c)),List.mem_append_right _ (List.mem_ofFn.mpr ⟨c,rfl⟩),?_⟩
  rw [raw,←packed_or]
  congr 1
  funext x y
  by_cases b : y = c <;> simp_all
theorem carrier_mark (unique : ∀ w : Fin N,raw K w = 0 → D.outdeg w ≤ 1) (x : Fin N) :
  ∃ mark ∈ rawLines,∀ w,carrierWalk K x w → raw K w ≠ 0 → mark ||| raw K w = raw K w := by
 classical
 induction x using (measure (fun v : Fin N => N-v.val)).wf.induction with
 | h x ih =>
  by_cases live : raw K x ≠ 0
  ·obtain ⟨m,hm,hit⟩ := raw_has_line K live
   refine ⟨m,hm,fun w path _ => ?_⟩
   have step := raw_keep_walk K path live
   calc
    _ = m ||| (raw K x ||| raw K w) := congrArg (fun v => m ||| v) step.symm
    _ = _ := by rw [←Nat.or_assoc,hit,step]
  simp only [ne_eq,not_not] at live
  by_cases out : ∃ y,x ∈ D.parents y
  ·obtain ⟨y,hy⟩ := out
   have xy := D.earlier hy
   obtain ⟨m,hm,keeps⟩ := ih y (show N-y.val < N-x.val by have := y.isLt; change x.val < y.val at xy; omega)
   refine ⟨m,hm,fun w path nw => ?_⟩
   rcases path.cases_head with rfl | ⟨z,hz,rest⟩
   ·exact (nw live).elim
   have one := Finset.card_le_one.mp (unique x live)
   have eq : z = y := one z (D.mem_users.mpr hz.1) y (D.mem_users.mpr hy)
   exact keeps w (eq ▸ rest) nw
  ·refine ⟨_,List.mem_append_left _ (List.mem_ofFn.mpr ⟨(0 : Fin 6),rfl⟩),fun w path nw => ?_⟩
   rcases path.cases_head with rfl | ⟨z,hz,_⟩
   ·exact (nw live).elim
   ·exact (out ⟨z,hz.1⟩).elim
theorem pathEnriched (w : Fin N) (history : List (Fin N))
  (covers : ∀ i ∈ producers K,i ≤ w → carrierWalk K i w → i ∈ history) :
  ∃ x,Closure (history.map (reading K)) x ∧ reading K w = raw K w ||| x := by
 induction w using (measure (fun v : Fin N => v.val)).wf.induction with
 | h w ih =>
  by_cases input : w ∈ D.input
  ·exact ⟨0,.zero,by simp [raw_input K input]⟩
  by_cases used : w ∈ producers K
  ·exact ⟨_,.prev (List.mem_map.mpr ⟨_,covers w used le_rfl .refl,rfl⟩),(raw_reading K w).symm⟩
  let a := (sides K w).1
  let b := (sides K w).2
  have ea : a < w := (sides_earlier K input).1
  have eb : b < w := (sides_earlier K input).2
  obtain ⟨x,cx,ax⟩ := ih a ea (fun i hi hle walk => covers i hi (hle.trans ea.le) (walk.tail ⟨by rw [sides_parents K input]; simp [a],used⟩))
  obtain ⟨y,cy,byy⟩ := ih b eb (fun i hi hle walk => covers i hi (hle.trans eb.le) (walk.tail ⟨by rw [sides_parents K input]; simp [b],used⟩))
  cases op : D.isOr w
  ·have empty : raw K a = 0 ∧ raw K b = 0 := by
    simpa [producers,input,op,a,b] using used
   have val : reading K w = x &&& y := by
    rw [reading_gate K input]
    simp only [op,Bool.false_eq_true,ite_false]
    change reading K a &&& reading K b = _
    rw [ax,byy,empty.1,empty.2,Nat.zero_or,Nat.zero_or]
   refine ⟨_,.meet cx cy,?_⟩
   rw [←val]
   exact (raw_reading K w).symm
  ·refine ⟨_,.join cx cy,?_⟩
   rw [reading_gate K input,raw_or K input op]
   simp only [op,ite_true]
   change reading K a ||| reading K b = (raw K a ||| raw K b) ||| (x ||| y)
   rw [ax,byy]
   ac_rfl
theorem closure_sub {xs ys : List Nat} (sub : ∀ a ∈ xs,a ∈ ys) {w : Nat} (h : Closure xs w) : Closure ys w := by
 induction h with
 | zero => exact .zero
 | prev m => exact .prev (sub _ m)
 | join _ _ a b => exact .join a b
 | meet _ _ a b => exact .meet a b
def fitsMark (mark operand : Nat) : Bool := operand == 0 || (mark ||| operand) == operand
def admitted (operand : Nat) (hs : List (Nat × Nat)) : List Nat :=
 (hs.filter fun p => fitsMark p.2 operand).map Prod.fst
inductive Marked : List Pair → List (Nat × Nat) → List (Nat × Nat) → Prop where
 | done {hs} : Marked [] hs hs
 | next {more hs out a b u v m} : m ∈ rawLines → Closure (admitted a hs) u → Closure (admitted b hs) v →
   Marked more ((((a ||| u) &&& (b ||| v)),m)::hs) out → Marked ((a,b)::more) hs out
theorem Marked.append {xs ys s h f} (l : Marked xs s h) (r : Marked ys h f) : Marked (xs ++ ys) s f := by
 induction l with
 | done => exact r
 | next hm hu hv _ ih => exact .next hm hu hv (ih r)
theorem admitted_sub (a : Nat) (hs : List (Nat × Nat)) : ∀ w ∈ admitted a hs,w ∈ hs.map Prod.fst := by
 intro w hw
 obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
 exact List.mem_map.mpr ⟨p,(List.mem_filter.mp hp).1,rfl⟩
theorem Marked.follows {todo hs out} (h : Marked todo hs out) :
  Follows todo (hs.map Prod.fst) (out.map Prod.fst) := by
 induction h with
 | done => exact .done
 | next _ hu hv _ ih => exact .next (closure_sub (admitted_sub _ _) hu) (closure_sub (admitted_sub _ _) hv) ih
theorem marked_gen (mk : Fin N → Nat) (line : ∀ i,mk i ∈ rawLines)
  (keep : ∀ i w,carrierWalk K i w → raw K w ≠ 0 → mk i ||| raw K w = raw K w)
  (ws : List (Fin N)) (all : ∀ w ∈ ws,w ∈ producers K) (sorted : ws.Pairwise (· > ·))
  (initial : ∀ w ∈ ws,∀ j ∈ producers K,j < w → j ∈ ws) :
  Marked (ws.map (pairWord K)).reverse [] (ws.map fun w => (reading K w,mk w)) := by
 classical
 induction ws with
 | nil => exact .done
 | cons w rest ih =>
  have known := all w (by simp)
  have spec : w ∉ D.input ∧ D.isOr w = false ∧
    (raw K (sides K w).1 ≠ 0 ∨ raw K (sides K w).2 ≠ 0) := by simpa [producers] using known
  obtain ⟨below,ord⟩ := List.pairwise_cons.mp sorted
  have earlier (j : Fin N) (hj : j ∈ producers K) (lt : j < w) : j ∈ rest := by
   rcases List.mem_cons.mp (initial w (by simp) j hj lt) with eq | mem
   ·exact (lt.ne eq).elim
   ·exact mem
  have prior := ih (fun v hv => all v (by simp [hv])) ord (fun v hv j hj lt =>
   earlier j hj (lt.trans (below v hv)))
  have one (p : Fin N) (pw : p < w) : ∃ v,
    Closure (admitted (raw K p) (rest.map fun w => (reading K w,mk w))) v ∧
    reading K p = raw K p ||| v := by
   obtain ⟨x,cx,ex⟩ := pathEnriched K p (rest.filter fun i => decide (carrierWalk K i p))
    (fun i hi le path => List.mem_filter.mpr ⟨earlier i hi (lt_of_le_of_lt le pw),decide_eq_true path⟩)
   refine ⟨x,closure_sub ?_ cx,ex⟩
   intro a ha
   obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
   obtain ⟨ir,path⟩ := List.mem_filter.mp hi
   refine List.mem_map.mpr ⟨(reading K i,mk i),List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i,ir,rfl⟩,?_⟩,rfl⟩
   by_cases z : raw K p = 0
   ·simp [fitsMark,z]
   ·simp [fitsMark,keep i p (of_decide_eq_true path) z]
  obtain ⟨x,cx,ax⟩ := one _ (sides_earlier K spec.1).1
  obtain ⟨y,cy,byy⟩ := one _ (sides_earlier K spec.1).2
  have value := reading_gate K spec.1
  simp only [spec.2.1,Bool.false_eq_true,ite_false,ax,byy] at value
  rw [List.map_cons,List.reverse_cons]
  refine prior.append ?_
  simp only [List.map_cons,pairWord,value]
  exact .next (line w) cx cy .done
theorem marked_generated (unique : ∀ w : Fin N,raw K w = 0 → D.outdeg w ≤ 1) :
  ∃ mk : Fin N → Nat,Marked (chronological K) [] ((reverseWires K).map fun w => (reading K w,mk w)) := by
 classical
 choose mk line keep using carrier_mark K unique
 refine ⟨mk,?_⟩
 have g := marked_gen K mk line keep (reverseWires K)
  (fun w hw => by simpa [reverseWires] using hw) ((producers K).sortedGT_sort.pairwise)
  (fun w hw j hj lt => by simpa [reverseWires] using hj)
 exact g
def markSig (m : Nat) : List Pair → List Bool
 | [] => []
 | (a,b)::more => fitsMark m a :: fitsMark m b :: markSig m more
def sigs (todo : List Pair) : List (List Bool) := (rawLines.map fun m => markSig m todo).eraseDups
def pickAt (k : Nat) (st : List (Nat × List Bool)) : List Nat :=
 (st.filter fun p => p.2.getD k false).map Prod.fst
def markedReplay (tags : List Nat) : List Pair → List (Nat × List Bool) → Bool
 | [],st => suggested [] (st.map Prod.fst) tags
 | (a,b)::todo,st =>
  suggested ((a,b)::todo) (st.map Prod.fst) tags ||
   ((closedPool (pickAt 0 st) (historyPool (pickAt 0 st)) && closedPool (pickAt 1 st) (historyPool (pickAt 1 st))) &&
    (((historyPool (pickAt 0 st)).flatMap fun x => (historyPool (pickAt 1 st)).map fun y =>
     (a ||| x) &&& (b ||| y)).eraseDups.all fun z =>
      (sigs todo).all fun s => markedReplay tags todo ((z,s)::st.map fun p => (p.1,p.2.drop 2))))
def stage (todo : List Pair) (hs : List (Nat × Nat)) : List (Nat × List Bool) :=
 hs.map fun p => (p.1,markSig p.2 todo)
theorem stage_words (todo : List Pair) (hs : List (Nat × Nat)) : (stage todo hs).map Prod.fst = hs.map Prod.fst := by
 simp [stage]
theorem stage_left (a b : Nat) (more : List Pair) (hs : List (Nat × Nat)) :
  pickAt 0 (stage ((a,b)::more) hs) = admitted a hs := by
 unfold pickAt stage admitted
 rw [List.filter_map,List.map_map]
 rfl
theorem stage_right (a b : Nat) (more : List Pair) (hs : List (Nat × Nat)) :
  pickAt 1 (stage ((a,b)::more) hs) = admitted b hs := by
 unfold pickAt stage admitted
 rw [List.filter_map,List.map_map]
 rfl
theorem stage_next (a b : Nat) (more : List Pair) (hs : List (Nat × Nat)) :
  ((stage ((a,b)::more) hs).map fun p => (p.1,p.2.drop 2)) = stage more hs := by
 simp [stage,markSig]
theorem marked_excludes {todo hs out} (h : Marked todo hs out) (tags : List Nat)
  (yes : markedReplay tags todo (stage todo hs) = true) : ¬ Closure (out.map Prod.fst) 19101242972 := by
 induction h with
 | done =>
  rw [markedReplay,stage_words] at yes
  exact suggestion_excludes Follows.done yes
 | @next more hs out a b u v m hm hu hv follow ih =>
  rw [markedReplay,stage_words,stage_left,stage_right,stage_next,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at yes
  rcases yes with easy | branch
  ·exact suggestion_excludes (Marked.next hm hu hv follow).follows easy
  ·have vu := closureInPool branch.1.1 hu
   have vv := closureInPool branch.1.2 hv
   apply ih
   have each := List.all_eq_true.mp branch.2 _ (List.mem_eraseDups.mpr
    (List.mem_flatMap.mpr ⟨u,vu,List.mem_map.mpr ⟨v,vv,rfl⟩⟩))
   exact List.all_eq_true.mp each (markSig m more) (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩))
def carrierTags : List Nat := [1113,357]
def carrierReject (fam : List Pair) : Bool :=
 fam.permutations'.all fun ord => markedReplay carrierTags ord []
theorem carrier_impossible {fam : List Pair} (perm : (chronological K).Perm fam)
  (test : carrierReject fam = true) (unique : ∀ w : Fin N,raw K w = 0 → D.outdeg w ≤ 1) : False := by
 obtain ⟨mk,g⟩ := marked_generated K unique
 have ok := List.all_eq_true.mp test _ (List.mem_permutations'.mpr perm)
 apply marked_excludes g carrierTags ok
 simpa [List.map_map,Function.comp_def] using final_in_closure K
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem carrierFamilies_ok : carrierFamilyList.all carrierReject = true := by decide +kernel
theorem mass_account_with_fork (x : Fin N) (zero : footprint K x = 0) (fork : 2 ≤ D.outdeg x) :
  (strictGates K).card + (producers K).card + (emptyJoins K).card + 1 ≤ S.excess + (classes K.matching).length := by
 classical
 let A := univ.filter fun w => footprint K w = 0
 let I := D.input
 let F (w : Fin N) := (D.parents w ∩ A).card
 have zeroUse (w : Fin N) :
   (if w ∈ strictGates K then 1 else 0) + (if w ∈ producers K then 1 else 0) +
   (if w ∈ emptyJoins K then 1 else 0) + F w ≤
   (if w ∈ (univ \ I) then 1 else 0) + (if w ∈ (A \ I) then 1 else 0) := by
  by_cases iw : w ∈ I
  ·have off : w ∉ producers K := by intro p; exact (mem_filter.mp p).2.1 iw
   simp [F,emptyJoins,strictGates,I,show w ∈ D.input from iw,off,D.inputParents _ iw]
  have ni : w ∉ D.input := iw
  obtain ⟨_,_,diff,pars⟩ := chosen_spec K ni false
  let a := (signals K (w,false)).1
  let b := (signals K (w,false)).2
  have read : F w = (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) := by
   have neq : chosen K w false ≠ chosen K w true := diff.symm
   change ((D.parents w) ∩ A).card = _
   rw [pars]
   by_cases h : a = 0 <;> by_cases k : b = 0
   all_goals
    simp only [a,b,signals,Bool.not_false] at h k
    simp [A,h,k,Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,Finset.singleton_inter_of_mem,
     Finset.singleton_inter_of_notMem,neq,a,b,signals]
  have p := gate_membership K ni false
  change w ∈ producers K ↔ D.isOr w = false ∧ (a≠0 ∨ b≠0) at p
  have value := footprint_gate K ni false
  change footprint K w = if D.isOr w then a ||| b else a &&& b at value
  have st : w ∈ strictGates K ↔ D.isOr w = true ∧ a ≠ footprint K w ∧ b ≠ footprint K w := by
   simp [strictGates,ni,a,b]
  have ej : w ∈ emptyJoins K ↔ w ∈ producers K ∧ a ≠ 0 ∧ b ≠ 0 ∧ a &&& b = 0 := by
   simp [emptyJoins,twoLive,a,b,and_assoc]
  simp only [mem_sdiff,mem_univ,true_and,iw,not_false_eq_true,and_true,ite_true,mem_filter,
   A,read,st,ej,p]
  cases op : D.isOr w <;> by_cases az : a = 0 <;> by_cases bz : b = 0
  all_goals simp_all
  all_goals split_ifs <;> omega
 have all := sum_le_sum (s := (univ : Finset (Fin N))) (fun w _ => zeroUse w)
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at all
 have uses : A.card ≤ ∑ w : Fin N,F w := by
  have mem : x ∈ A := mem_filter.mpr ⟨mem_univ _,zero⟩
  let B := (A.erase S.output).erase x
  have small : B ⊆ A.erase x := by
   intro v h
   exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_of_mem_erase (mem_of_mem_erase h)⟩
  have lb := Finset.sum_le_sum (s := B) (f := fun _ => 1) (g := D.outdeg)
   (fun v h => S.everyWireUsed v ((mem_erase.mp (mem_of_mem_erase h)).1))
  have cover := sum_le_sum_of_subset (f := D.outdeg) small
  have total := Finset.sum_erase_add (f:=D.outdeg) A mem
  have e1 := (Finset.pred_card_le_card_erase (s:=A) (a:=S.output))
  have e2 := Finset.pred_card_le_card_erase (a:=x) (s:=A.erase S.output)
  have count : (∑ w ∈ A,D.outdeg w) = ∑ w : Fin N,F w := sum_uses D.parents A
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at lb
  change (A.erase S.output).erase x ⊆ A.erase x at small
  change ((A.erase S.output).erase x).card ≤ _ at lb
  dsimp [B] at cover lb
  omega
 have inputs : (I \ A).card ≤ (classes K.matching).length := by
  have sub : I \ A ⊆ (univ : Finset K.Class).image K.numbered.classWire := by
   intro w hw
   obtain ⟨iw,off⟩ := mem_sdiff.mp hw
   have raw : footprint K w ≠ 0 := fun h => off (mem_filter.mpr ⟨mem_univ _,h⟩)
   obtain ⟨v,e,_⟩ := input_footprint K iw raw
   exact mem_image.mpr ⟨v,mem_univ _,e.symm⟩
  exact (card_le_card sub).trans (by simpa using (card_image_le (s:=(univ : Finset K.Class)) (f:=K.numbered.classWire)))
 have total := S.excess_count (Nat.zero_lt_of_lt S.output.isLt)
 change S.excess + (N-1) = 2*(N - I.card) at total
 have ia := card_sdiff_add_card_inter I A
 have ai := card_sdiff_add_card_inter A I
 rw [inter_comm A I] at ai
 rw [Finset.card_sdiff_of_subset (subset_univ I),card_univ,Fintype.card_fin] at all
 have iBound : I.card ≤ N := by simpa using card_le_card (subset_univ I)
 have nonzero := S.output.isLt
 omega
set_option maxHeartbeats 1500000 in
theorem actual_decomposition_fork (x : Fin N) (zero : footprint K x = 0) (fork : 2 ≤ D.outdeg x) (R : Roster K qs) (cap : S.excess ≤ 5) :
  let n := (classes K.matching).length
  let rows := maskRows (encode K (R.first ++ R.more))
  let seeds := (maskSeeds n rows).toFinset
  ∃ U : Finset Nat,(maskNeeds n rows).toFinset ⊆ U ∧
   rows.length + rows.countP twoLive + U.card ≤ 4+n ∧
   ∀ w ∈ U,∃ a ∈ seeds ∪ U,∃ b ∈ seeds ∪ U,a<w ∧ b<w ∧ a ||| b = w := by
 classical
 let n := (classes K.matching).length
 let rs := R.first ++ R.more
 let rows := maskRows (encode K rs)
 let seeds := (maskSeeds n rows).toFinset
 let V := (univ : Finset (Fin N)).image (footprint K)
 let U := V \ seeds
 have before (w : Fin N) : footprint K w ∈ seeds ∪ U := by
  by_cases hit : footprint K w ∈ seeds
  ·exact mem_union_left _ hit
  ·exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ w),hit⟩)
 have prodSeed {g : Fin N} (p : g ∈ producers K) (dl : footprint K (chosen K g false) ≠ footprint K g)
   (dr : footprint K (chosen K g true) ≠ footprint K g) : footprint K g ∈ seeds := by
  have mem := R.sameGates.mem_iff.mpr (by simpa [reverseWires] using p)
  obtain ⟨slot,hw,hg⟩ := List.mem_map.mp mem
  have gw : signals K slot ∈ rows := by simpa [rows,rs,roster_masks] using List.mem_map_of_mem (f:=signals K) hw
  obtain ⟨ni,op,_⟩ := (mem_filter.mp p).2
  have out := footprint_gate K ni slot.2
  have eqw : (g,slot.2) = slot := Prod.ext hg.symm rfl
  simp only [op,Bool.false_eq_true,ite_false,eqw] at out
  apply List.mem_toFinset.mpr
  simp only [maskSeeds,List.mem_cons,List.mem_append]
  right; right
  have fresh : freshMeet (signals K slot) = true := by
   simp only [freshMeet,Bool.and_eq_true,bne_iff_ne,ne_eq]
   rw [←out,←eqw]
   cases slot.2
   ·exact ⟨Ne.symm dl,Ne.symm dr⟩
   ·exact ⟨Ne.symm dr,Ne.symm dl⟩
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨gw,fresh⟩,out.symm⟩
 have generation (w : Nat) (hw : w ∈ U) :
   ∃ g ∈ strictGates K,footprint K g = w ∧
   ∃ a ∈ seeds ∪ U,∃ b ∈ seeds ∪ U,a<w ∧ b<w ∧ a ||| b=w := by
  obtain ⟨known,off⟩ := mem_sdiff.mp hw
  obtain ⟨v,_,xv⟩ := mem_image.mp known
  let occursAt := (univ : Finset (Fin N)).filter fun g => footprint K g = w
  have yes : occursAt.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,xv⟩⟩
  let g := occursAt.min' yes
  have eq := (mem_filter.mp (occursAt.min'_mem yes)).2
  change footprint K g = w at eq
  have nz : w ≠ 0 := by intro e; exact off (by simp [seeds,maskSeeds,e])
  have ni : g ∉ D.input := by
   intro inp
   obtain ⟨v,_,h⟩ := input_footprint K inp (eq ▸ nz)
   apply off
   apply List.mem_toFinset.mpr
   simp only [maskSeeds,List.mem_cons,List.mem_append]
   right;left
   exact List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,h.symm.trans eq⟩
  have a := (chosen_spec K ni false)
  let l := chosen K g false
  let r := chosen K g true
  have left : l ∈ D.parents g := a.1
  have right : r ∈ D.parents g := by simp [a.2.2.2,r]
  have diff {p : Fin N} (read : p ∈ D.parents g) : footprint K p ≠ w := by
   intro h
   have bound := occursAt.min'_le p (mem_filter.mpr ⟨mem_univ _,h⟩)
   exact (not_lt_of_ge bound) (D.earlier read)
  have nonprod : g ∉ producers K := fun p => off (eq ▸ prodSeed p (by rw [eq]; exact diff left) (by rw [eq]; exact diff right))
  have val := footprint_gate K ni false
  change footprint K g = if D.isOr g then footprint K l ||| footprint K r else footprint K l &&& footprint K r at val
  have op : D.isOr g = true := by
   cases h : D.isOr g
   ·have ns := (gate_membership K ni false).not.mp nonprod
    simp only [h,true_and,not_or,ne_eq,not_not] at ns
    change footprint K l = 0 ∧ footprint K r = 0 at ns
    simp [h,ns.1,ns.2,eq,nz] at val
   ·rfl
  rw [op,if_pos rfl,eq] at val
  have live : g ∈ strictGates K := mem_filter.mpr ⟨mem_univ _,ni,op,
   (by change footprint K l ≠ footprint K g; rw [eq]; exact diff left),
   (by change footprint K r ≠ footprint K g; rw [eq]; exact diff right)⟩
  refine ⟨g,live,eq,_,before l,_,before r,?_,?_,val.symm⟩
  ·rw [val]
   exact lt_of_le_of_ne Nat.left_le_or (fun e => diff left (e.trans val.symm))
  ·rw [val]
   exact lt_of_le_of_ne Nat.right_le_or (fun e => diff right (e.trans val.symm))
 have sub : U ⊆ (strictGates K).image (footprint K) := by
  intro w hw
  obtain ⟨g,mg,eq,_⟩ := generation w hw
  exact mem_image.mpr ⟨g,mg,eq⟩
 have bound := (card_le_card sub).trans card_image_le
 have ac := mass_account_with_fork K x zero fork
 have sz := projected_size K R
 have two := counted_joins K R
 change rows.length = _ at sz
 change rows.countP twoLive = _ at two
 refine ⟨U,?_,by change rows.length + rows.countP twoLive + U.card ≤ 4+n; dsimp [n]; omega,?_⟩
 ·intro w hw
  obtain ⟨mw,hno⟩ := List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hw))
  obtain ⟨p,pr,h⟩ := List.mem_flatMap.mp mw
  obtain ⟨slot,mr,rfl⟩ := List.mem_map.mp (show p ∈ rs.map (signals K) by simpa only [rows,roster_masks] using pr)
  have av : w ∈ V := by
   rcases List.mem_cons.mp h with e|h
   ·exact mem_image.mpr ⟨chosen K slot.1 slot.2,mem_univ _,e.symm⟩
   ·have e := List.mem_singleton.mp h
    exact mem_image.mpr ⟨chosen K slot.1 (!slot.2),mem_univ _,e.symm⟩
  refine mem_sdiff.mpr ⟨av,?_⟩
  intro hit
  have yes := List.contains_iff_mem.mpr (List.mem_toFinset.mp hit)
  change (!(maskSeeds n rows).contains w) = true at hno
  change (maskSeeds n rows).contains w = true at yes
  rw [yes] at hno
  contradiction
 ·intro w hw
  obtain ⟨_,_,_,out⟩ := generation w hw
  exact out
theorem mass_ok_fork (x : Fin N) (zero : footprint K x = 0) (fork : 2 ≤ D.outdeg x) (R : Roster K qs) (cap : S.excess ≤ 5) :
  massReplay 4 (classes K.matching).length (encode K (R.first ++ R.more)) = true := by
 classical
 obtain ⟨U,sub,bound,joins⟩ := actual_decomposition_fork K x zero fork R cap
 let rows := maskRows (encode K (R.first ++ R.more))
 let n := (classes K.matching).length
 let need := maskNeeds n rows
 have nd : need.Nodup := List.nodup_dedup _
 have small := card_le_card sub
 change need.toFinset.card ≤ U.card at small
 rw [List.toFinset_card_of_nodup nd] at small
 change rows.length + rows.countP twoLive + U.card ≤ 4+n at bound
 unfold massReplay
 apply Bool.and_eq_true_iff.mpr
 constructor
 ·apply decide_eq_true
  change rows.length + rows.countP twoLive + need.length ≤ 4+n
  omega
 ·split
  ·apply feasible_sound _ U _ _ joins _ need nd sub
   change U.card ≤ 4+n-(rows.length+rows.countP twoLive)
   omega
  ·rfl
theorem footprint_zero_of_raw_zero {w : Fin N} (off : raw K w = 0) : footprint K w = 0 := by
 by_contra active
 obtain ⟨q,on⟩ := (footprint_ne K w).mp active
 have rawOn : raw K w ≠ 0 := by
  apply (packed_nonzero _).mpr
  let j := K.classRaw q
  have val : D.value {K.wire j} w = true := on
  by_cases lt : j.val < 6
  ·let r := (⟨j.val,lt⟩ : Fin 6)
   have e : Fin.castAdd 6 r = j := Fin.ext rfl
   exact ⟨r,0,Bool.or_eq_true_iff.mpr (Or.inl (by simpa [Realization.row,e] using val))⟩
  ·let c := (⟨j.val-6,by have := j.isLt; omega⟩ : Fin 6)
   have e : Fin.natAdd 6 c = j := by apply Fin.ext; simp [c]; omega
   refine ⟨0,c,Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
   change D.value {K.wire (Fin.natAdd 6 c)} w = true
   rw [e]
   exact val
 exact rawOn off
theorem carrier_keep (R : Roster K qs) (cap : S.excess ≤ 5) :
  let rs := R.first ++ R.more
  let cs := encode K rs
  ((!carrierFamilyList.contains (physical K.matching cs)) || massReplay 4 (classes K.matching).length cs) = true := by
 classical
 dsimp only
 apply Bool.or_eq_true_iff.mpr
 by_cases mem : physical K.matching (encode K (R.first ++ R.more)) ∈ carrierFamilyList
 ·right
  by_contra fail
  have unique (w : Fin N) (off : raw K w = 0) : D.outdeg w ≤ 1 := by
   by_contra! use
   exact fail (mass_ok_fork K w (footprint_zero_of_raw_zero K off) use R cap)
  let rs := R.first ++ R.more
  have pr := encodePhysical K rs R.producers
  have pg := R.sameGates.map (pairWord K)
  simp only [List.map_map] at pg
  have perm : (chronological K).Perm (physical K.matching (encode K rs)) :=
   ((List.reverse_perm _).trans pg.symm).trans pr.symm
  exact carrier_impossible K perm (List.all_eq_true.mp carrierFamilies_ok _ mem) unique
 ·left
  simpa using mem
theorem roster_support (R : Roster K qs) (bound : S.excess ≤ 5) (good : clear K qs) :
  ∃ fam ∈ allSupports K.matching K.numbered.unbranchMask (actualArcs K) qs,
   (chronological K).Perm fam := by
 let rs := R.first ++ R.more
 refine ⟨Board124577Coverage.physical K.matching (encode K rs),?_,?_⟩
 ·unfold clear rowTerms rowCaps at good
  unfold allSupports
  simp only [good,Bool.false_eq_true,ite_false]
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨roster_completed K R bound,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fast_shared (shared_columns_ok K R bound),fast_touch (touch_columns_ok K R bound)⟩,mass_ok K R bound⟩,carrier_keep K R bound⟩⟩,rfl⟩
 ·have pr := encodePhysical K rs R.producers
  have pg := R.sameGates.map (pairWord K)
  simp only [List.map_map] at pg
  exact ((List.reverse_perm _).trans pg.symm).trans pr.symm
theorem roster_exhibits {cap : S.excess ≤ 5} (R : Roster K qs) (identified : Identified (exactModel K cap) qs) :
  ∃ fam ∈ allSupports K.matching K.numbered.unbranchMask (actualArcs K) qs,
   (chronological K).Perm fam := by
 apply roster_support K R cap
 unfold clear rowTerms rowCaps
 rw [conflictsClear K identified,fullBudgetGuard K cap R]
 rfl
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Board124577Screen.Target
def touchedSeeds (m : Finite.Matching) (u : Nat) (a : Arcs) : Bool :=
 (certifiedSeeds m u a).all fun q => q.all fun c =>
  (List.range (classes m).length).any fun v => CutCheck.touches v c
def replay (m : Finite.Matching) (u : Nat) (a : Arcs) : Bool :=
 screen m u a && touchedSeeds m u a
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Board124577Screen.Target Board124577ProducerOrders
def touched (m : Finite.Matching) (q : List CutCheck.Cut) := q.all fun c =>
 (List.range (classes m).length).any fun v => CutCheck.touches v c
def fastReplay (m : Finite.Matching) (u : Nat) (a : Arcs) : Bool :=
 (certifiedSeeds m u a).eraseDups.all fun q =>
  quickSupports m u a q && touched m q
theorem replay_fast {m : Finite.Matching} {u : Nat} {a : Arcs} (ok : fastReplay m u a = true) :
  replay m u a = true := by
 have each (q : List CutCheck.Cut) (hq : q ∈ certifiedSeeds m u a) :=
  List.all_eq_true.mp ok q (List.mem_eraseDups.mpr hq)
 simp only [Bool.and_eq_true] at each
 apply Bool.and_eq_true_iff.mpr
 exact ⟨List.all_eq_true.mpr (fun q hq => quick_ok (each q hq).1),
  List.all_eq_true.mpr (fun q hq => (each q hq).2)⟩
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4 Board124577Screen.Target
def m0 : Finite.Matching := [(3,4),(4,0),(5,5)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast0 : (options m0 202).all (fastReplay m0 202) = true := by decide +kernel
theorem good0 {a : Arcs} (h : a ∈ options m0 202) : replay m0 202 a = true := replay_fast (List.all_eq_true.mp fast0 _ h)
def m1 : Finite.Matching := [(3,4),(4,0),(5,5)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast1 : (options m1 450).all (fastReplay m1 450) = true := by decide +kernel
theorem good1 {a : Arcs} (h : a ∈ options m1 450) : replay m1 450 a = true := replay_fast (List.all_eq_true.mp fast1 _ h)
def m2 : Finite.Matching := [(3,4),(4,0),(5,5)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast2 : (options m2 220).all (fastReplay m2 220) = true := by decide +kernel
theorem good2 {a : Arcs} (h : a ∈ options m2 220) : replay m2 220 a = true := replay_fast (List.all_eq_true.mp fast2 _ h)
def m3 : Finite.Matching := [(3,4),(4,0),(5,5)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast3 : (options m3 204).all (fastReplay m3 204) = true := by decide +kernel
theorem good3 {a : Arcs} (h : a ∈ options m3 204) : replay m3 204 a = true := replay_fast (List.all_eq_true.mp fast3 _ h)
def m4 : Finite.Matching := [(2,5),(4,0),(5,1)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast4 : (options m4 108).all (fastReplay m4 108) = true := by decide +kernel
theorem good4 {a : Arcs} (h : a ∈ options m4 108) : replay m4 108 a = true := replay_fast (List.all_eq_true.mp fast4 _ h)
def m5 : Finite.Matching := [(2,5),(3,2)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast5 : (options m5 182).all (fastReplay m5 182) = true := by decide +kernel
theorem good5 {a : Arcs} (h : a ∈ options m5 182) : replay m5 182 a = true := replay_fast (List.all_eq_true.mp fast5 _ h)
def m6 : Finite.Matching := [(2,5),(3,3)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast6 : (options m6 436).all (fastReplay m6 436) = true := by decide +kernel
theorem good6 {a : Arcs} (h : a ∈ options m6 436) : replay m6 436 a = true := replay_fast (List.all_eq_true.mp fast6 _ h)
def m7 : Finite.Matching := [(2,5),(3,4)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast7 : (options m7 444).all (fastReplay m7 444) = true := by decide +kernel
theorem good7 {a : Arcs} (h : a ∈ options m7 444) : replay m7 444 a = true := replay_fast (List.all_eq_true.mp fast7 _ h)
def m8 : Finite.Matching := [(2,5),(3,4)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast8 : (options m8 436).all (fastReplay m8 436) = true := by decide +kernel
theorem good8 {a : Arcs} (h : a ∈ options m8 436) : replay m8 436 a = true := replay_fast (List.all_eq_true.mp fast8 _ h)
def m9 : Finite.Matching := [(2,5),(3,4),(4,0)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast9 : (options m9 204).all (fastReplay m9 204) = true := by decide +kernel
theorem good9 {a : Arcs} (h : a ∈ options m9 204) : replay m9 204 a = true := replay_fast (List.all_eq_true.mp fast9 _ h)
def m10 : Finite.Matching := [(2,5),(3,4),(4,0)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast10 : (options m10 452).all (fastReplay m10 452) = true := by decide +kernel
theorem good10 {a : Arcs} (h : a ∈ options m10 452) : replay m10 452 a = true := replay_fast (List.all_eq_true.mp fast10 _ h)
def m11 : Finite.Matching := [(2,5),(3,4),(4,0)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast11 : (options m11 248).all (fastReplay m11 248) = true := by decide +kernel
theorem good11 {a : Arcs} (h : a ∈ options m11 248) : replay m11 248 a = true := replay_fast (List.all_eq_true.mp fast11 _ h)
def m12 : Finite.Matching := [(2,5),(3,4),(4,0)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast12 : (options m12 232).all (fastReplay m12 232) = true := by decide +kernel
theorem good12 {a : Arcs} (h : a ∈ options m12 232) : replay m12 232 a = true := replay_fast (List.all_eq_true.mp fast12 _ h)
def m13 : Finite.Matching := [(1,1),(2,5),(4,0)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast13 : (options m13 120).all (fastReplay m13 120) = true := by decide +kernel
theorem good13 {a : Arcs} (h : a ∈ options m13 120) : replay m13 120 a = true := replay_fast (List.all_eq_true.mp fast13 _ h)
def m14 : Finite.Matching := [(1,1),(2,5),(3,2)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast14 : (options m14 60).all (fastReplay m14 60) = true := by decide +kernel
theorem good14 {a : Arcs} (h : a ∈ options m14 60) : replay m14 60 a = true := replay_fast (List.all_eq_true.mp fast14 _ h)
def m15 : Finite.Matching := [(1,5),(4,0),(5,1)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast15 : (options m15 108).all (fastReplay m15 108) = true := by decide +kernel
theorem good15 {a : Arcs} (h : a ∈ options m15 108) : replay m15 108 a = true := replay_fast (List.all_eq_true.mp fast15 _ h)
def m16 : Finite.Matching := [(1,5),(3,3)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast16 : (options m16 436).all (fastReplay m16 436) = true := by decide +kernel
theorem good16 {a : Arcs} (h : a ∈ options m16 436) : replay m16 436 a = true := replay_fast (List.all_eq_true.mp fast16 _ h)
def m17 : Finite.Matching := [(1,5),(3,4)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast17 : (options m17 436).all (fastReplay m17 436) = true := by decide +kernel
theorem good17 {a : Arcs} (h : a ∈ options m17 436) : replay m17 436 a = true := replay_fast (List.all_eq_true.mp fast17 _ h)
def m18 : Finite.Matching := [(1,5),(3,4),(4,0)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast18 : (options m18 233).all (fastReplay m18 233) = true := by decide +kernel
theorem good18 {a : Arcs} (h : a ∈ options m18 233) : replay m18 233 a = true := replay_fast (List.all_eq_true.mp fast18 _ h)
def m19 : Finite.Matching := [(1,5),(3,4),(4,0)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast19 : (options m19 204).all (fastReplay m19 204) = true := by decide +kernel
theorem good19 {a : Arcs} (h : a ∈ options m19 204) : replay m19 204 a = true := replay_fast (List.all_eq_true.mp fast19 _ h)
def m20 : Finite.Matching := [(1,5),(3,4),(4,0)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast20 : (options m20 452).all (fastReplay m20 452) = true := by decide +kernel
theorem good20 {a : Arcs} (h : a ∈ options m20 452) : replay m20 452 a = true := replay_fast (List.all_eq_true.mp fast20 _ h)
def m21 : Finite.Matching := [(1,5),(3,4),(4,0)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast21 : (options m21 232).all (fastReplay m21 232) = true := by decide +kernel
theorem good21 {a : Arcs} (h : a ∈ options m21 232) : replay m21 232 a = true := replay_fast (List.all_eq_true.mp fast21 _ h)
def m22 : Finite.Matching := [(1,5),(2,1),(4,0)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
theorem fast22 : (options m22 120).all (fastReplay m22 120) = true := by decide +kernel
theorem good22 {a : Arcs} (h : a ∈ options m22 120) : replay m22 120 a = true := replay_fast (List.all_eq_true.mp fast22 _ h)
theorem enumerated : residualCases = [(m0,202),(m1,450),(m2,220),(m3,204),(m4,108),(m5,182),(m6,436),(m7,444),(m8,436),(m9,204),(m10,452),(m11,248),(m12,232),(m13,120),(m14,60),(m15,108),(m16,436),(m17,436),(m18,233),(m19,204),(m20,452),(m21,232),(m22,120)] := by decide +kernel
theorem replay_all {m : Finite.Matching} {u : Nat} (hc : (m,u) ∈ residualCases)
  {a : Arcs} (opt : a ∈ options m u) : replay m u a = true := by
 rw [enumerated] at hc
 simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
 rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 ·exact good0 opt
 ·exact good1 opt
 ·exact good2 opt
 ·exact good3 opt
 ·exact good4 opt
 ·exact good5 opt
 ·exact good6 opt
 ·exact good7 opt
 ·exact good8 opt
 ·exact good9 opt
 ·exact good10 opt
 ·exact good11 opt
 ·exact good12 opt
 ·exact good13 opt
 ·exact good14 opt
 ·exact good15 opt
 ·exact good16 opt
 ·exact good17 opt
 ·exact good18 opt
 ·exact good19 opt
 ·exact good20 opt
 ·exact good21 opt
 ·exact good22 opt
theorem screen_all {m : Finite.Matching} {u : Nat} (hc : (m,u) ∈ residualCases)
  {a : Arcs} (opt : a ∈ options m u) : screen m u a = true := by
 have eq := replay_all hc opt
 simp only [replay,Bool.and_eq_true] at eq
 exact eq.1
theorem seed_has_vertex {m : Finite.Matching} {u : Nat} (hc : (m,u) ∈ residualCases)
  {a : Arcs} (opt : a ∈ options m u) {qs : List CutCheck.Cut} (seed : qs ∈ certifiedSeeds m u a)
  {c : CutCheck.Cut} (seen : c ∈ qs) : ∃ v < (classes m).length,CutCheck.touches v c = true := by
 have eq := replay_all hc opt
 simp only [replay,Bool.and_eq_true] at eq
 have ok := List.all_eq_true.mp (List.all_eq_true.mp eq.2 qs seed) c seen
 obtain ⟨v,inRange,on⟩ := List.any_eq_true.mp ok
 exact ⟨v,List.mem_range.mp inRange,on⟩
end Board124577Coverage
namespace Board124577Coverage
open SparseFoundation.Group4
open Fanout CutCheck Board124577Screen.Target Board124577ProducerOrders
theorem demiPlessas_seanLarkin_salem_L3G5_residual_classified : ResidualClassified := by
 intro N D S K cap residual
 let arcs := actualArcs K
 have opt := actual_option K
 obtain ⟨qs,seed,ids⟩ := physicalSeed K cap
 obtain ⟨R⟩ := roster K ids (fun c mc => by
  obtain ⟨v,bound,yes⟩ := seed_has_vertex residual opt seed mc
  exact ⟨⟨v,bound⟩,yes⟩)
 obtain ⟨fam,among,chron⟩ := roster_exhibits K R ids
 have tested := List.all_eq_true.mp (List.all_eq_true.mp (screen_all residual opt) qs seed) fam among
 exact ⟨fam,List.contains_iff_mem.mp tested,chron⟩
end Board124577Coverage
end PEqualNP.Outside.V_meta_124577__k17
namespace PEqualNP.Outside.V_meta_124577__k17
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
 PEqualNP.MetaComplexity.Monotone2 C ∧
 PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
 C.size ≤ 17 ∧
 PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19101242972 (6 * i.val + j.val)) C := by
 refine ⟨⟨[⟨.or,[4,6]⟩,
  ⟨.or,[10,12]⟩,
  ⟨.or,[9,13]⟩,
  ⟨.or,[2,11]⟩,
  ⟨.or,[7,15]⟩,
  ⟨.or,[1,16]⟩,
  ⟨.and,[17,14]⟩,
  ⟨.and,[5,13]⟩,
  ⟨.or,[19,18]⟩,
  ⟨.or,[0,15]⟩,
  ⟨.or,[3,10]⟩,
  ⟨.and,[12,22]⟩,
  ⟨.or,[23,21]⟩,
  ⟨.or,[8,22]⟩,
  ⟨.or,[9,25]⟩,
  ⟨.and,[26,24]⟩,
  ⟨.or,[27,20]⟩],28⟩,?_,by decide,by decide,by decide +kernel⟩
 intro h hh
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
 rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124577__k17
theorem PEqualNP.Outside.V_meta_124577__k17 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19101242972 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19101242972 (6 * i.val + j.val)) C →
  17 ≤ C.size)) := by
 exact ⟨PEqualNP.Outside.V_meta_124577__k17.upper,fun _ mono _ rep => PEqualNP.Outside.V_meta_124577__k17.Board124577Screen.Target.lower PEqualNP.Outside.V_meta_124577__k17.Board124577Coverage.demiPlessas_seanLarkin_salem_L3G5_residual_classified mono rep⟩
