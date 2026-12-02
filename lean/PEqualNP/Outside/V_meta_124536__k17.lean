import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Relation
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124536__k17

namespace PEqualNP.Outside.Group4LMeta124412

open Finset
open Relation
open scoped BigOperators

structure OrderedCircuit (N : Nat) where
  input : Finset (Fin N)
  parents : Fin N → Finset (Fin N)
  isOr : Fin N → Bool
  inputParents : ∀ w ∈ input, parents w = ∅
  parentsCard : ∀ w ∉ input, (parents w).card = 2
  earlier : ∀ {w v}, v ∈ parents w → v < w
  value : Finset (Fin N) → Fin N → Bool
  inputValue : ∀ P w, w ∈ input → value P w = decide (w ∈ P)
  gateValue : ∀ P w, w ∉ input → value P w =
    if isOr w then decide (∃ v ∈ parents w, value P v = true)
    else decide (∀ v ∈ parents w, value P v = true)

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
  D.orPath v w ∧ ¬ ∃ z, D.orStep w z

theorem unique_user {v w z : Fin N} (hx : D.users v = {w}) (hz : v ∈ D.parents z) :
    z = w := by
  have h := (D.mem_users).mpr hz
  rwa [hx, mem_singleton] at h

theorem successor_parent {v w : Fin N} (h : D.orStep v w) : v ∈ D.parents w :=
  (D.mem_users).mp (by rw [h.1]; exact mem_singleton_self _)

theorem successor_lt {v w : Fin N} (h : D.orStep v w) : v < w :=
  D.earlier (D.successor_parent h)

theorem successor_eq {v w z : Fin N} (hw : D.orStep v w) (hz : D.orStep v z) : z = w :=
  D.unique_user hw.1 (D.successor_parent hz)

theorem path_le {v w : Fin N} (h : D.orPath v w) : v ≤ w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact Nat.le_trans ih (Nat.le_of_lt (D.successor_lt hs))

theorem find_end (v : Fin N) : ∃ w, D.OrEnd v w := by
  induction v using (measure (fun w : Fin N => N - w.val)).wf.induction with
  | h v ih =>
    by_cases next : ∃ z, D.orStep v z
    · obtain ⟨z, hz⟩ := next
      have lt := D.successor_lt hz
      have hlt : N - z.val < N - v.val := by
        have hzN := z.isLt
        change v.val < z.val at lt
        omega
      obtain ⟨w, hp, hf⟩ := ih z hlt
      exact ⟨w, hp.head hz, hf⟩
    · exact ⟨v, .refl, next⟩

theorem end_or_follow {v w : Fin N} (h : D.OrEnd v w) :
    ∀ a, D.orPath v a → a = w ∨ ∃ b, D.orStep a b := by
  obtain ⟨p, stop⟩ := h
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    intro a pa
    rcases pa.cases_head with h | ⟨b, wb, _⟩
    · exact Or.inl h.symm
    · exact False.elim (stop ⟨b, wb⟩)
  | head hst _ ih =>
    intro a pa
    rcases pa.cases_head with rfl | ⟨b, hb, ba⟩
    · exact Or.inr ⟨_, hst⟩
    · rw [D.successor_eq hst hb] at ba
      exact ih a ba

theorem suffix_to_end {v w : Fin N} (h : D.OrEnd v w) :
    ∀ a, D.orPath v a → D.orPath a w := by
  obtain ⟨p, stop⟩ := h
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    intro a pa
    rcases pa.cases_head with h | ⟨b, wb, _⟩
    · subst a
      exact .refl
    · exact False.elim (stop ⟨b, wb⟩)
  | head hst htail ih =>
    intro a pa
    rcases pa.cases_head with rfl | ⟨b, hb, ba⟩
    · exact htail.head hst
    · rw [D.successor_eq hst hb] at ba
      exact ih a ba

theorem gate_congr {P Q : Finset (Fin N)} {w : Fin N} (hw : w ∉ D.input)
    (h : ∀ v ∈ D.parents w, D.value P v = D.value Q v) :
    D.value P w = D.value Q w := by
  rw [D.gateValue P w hw, D.gateValue Q w hw]
  split_ifs
  · congr 1
    apply propext
    exact exists_congr (fun x => and_congr_right fun hx => by rw [h x hx])
  · congr 1
    apply propext
    exact forall_congr' (fun x => imp_congr_right fun hx => by rw [h x hx])

theorem gate_true {P : Finset (Fin N)} {w : Fin N} (hw : w ∉ D.input)
    (ha : ∃ v ∈ D.parents w, D.value P v = true)
    (hall : D.isOr w = false → ∀ v ∈ D.parents w, D.value P v = true) :
    D.value P w = true := by
  rw [D.gateValue P w hw]
  cases hwop : D.isOr w
  · simpa [hwop] using hall hwop
  · simpa [hwop] using ha

theorem value_mono {P Q : Finset (Fin N)} (h : P ⊆ Q) (w : Fin N) :
    D.value P w = true → D.value Q w = true := by
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro yes
    by_cases hw : w ∈ D.input
    · simp only [D.inputValue _ _ hw, decide_eq_true_eq] at yes ⊢
      exact h yes
    · rw [D.gateValue P w hw] at yes
      rw [D.gateValue Q w hw]
      cases form : D.isOr w
      · simp [form] at yes ⊢
        exact fun v hv => ih v (D.earlier hv) (yes v hv)
      · simp [form] at yes ⊢
        obtain ⟨v, hv, hv'⟩ := yes
        exact ⟨v, hv, ih v (D.earlier hv) hv'⟩

theorem value_zero (w : Fin N) : D.value ∅ w = false := by
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    by_cases hw : w ∈ D.input
    · simp [D.inputValue _ _ hw]
    · rw [D.gateValue ∅ w hw]
      obtain ⟨a, ah⟩ := card_pos.mp (by rw [D.parentsCard w hw]; decide : 0 < (D.parents w).card)
      cases form : D.isOr w
      · simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
        exact fun h => Bool.false_ne_true ((ih _ (D.earlier ah)).symm.trans (h _ ah))
      · simp only [ite_true, decide_eq_false_iff_not]
        exact fun ⟨v,hv,ht⟩ => Bool.false_ne_true ((ih _ (D.earlier hv)).symm.trans ht)

theorem good_or_path {P : Finset (Fin N)} {v w : Fin N}
    (h : D.orPath v w) (yes : D.value P v = true) : D.value P w = true := by
  induction h with
  | refl => exact yes
  | @tail j k hp hs ih =>
    have hm := D.successor_parent hs
    have nw : k ∉ D.input := fun hmem => by simp [D.inputParents _ hmem] at hm
    rw [D.gateValue P _ nw, if_pos hs.2]
    exact decide_eq_true ⟨_, hm, ih⟩

theorem stable_outside {P Q : Finset (Fin N)} {x e : Fin N} (h : D.OrEnd x e)
    (differ : ∀ z ∈ D.input, z ≠ x → (z ∈ P ↔ z ∈ Q))
    (stop : D.value P e = D.value Q e) :
    ∀ w, ¬ D.orPath x w → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro hw
    by_cases source : w ∈ D.input
    · rw [D.inputValue P _ source, D.inputValue Q _ source,
        decide_eq_decide]
      refine differ w source ?_
      rintro rfl
      exact hw .refl
    · apply D.gate_congr source
      intro a ha
      by_cases reach : D.orPath x a
      · rcases D.end_or_follow h a reach with rfl | ⟨b, hab⟩
        · exact stop
        · have hb := D.unique_user hab.1 ha
          exact False.elim (hw (reach.tail (hb ▸ hab)))
      · exact ih a (D.earlier ha) reach

theorem stable_off_end {P Q : Finset (Fin N)} {x e w : Fin N} (h : D.OrEnd x e)
    (differ : ∀ z ∈ D.input, z ≠ x → (z ∈ P ↔ z ∈ Q))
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
  everyWireUsed : ∀ w, w ≠ output → 0 < D.outdeg w
  singletonFalse : ∀ x ∈ D.input, D.value {x} output = false

namespace Sparse

variable {D} (S : D.Sparse)

def Adj (x y : Fin N) : Prop := D.value {x,y} S.output = true

theorem adj_symm {x y} (h : S.Adj x y) : S.Adj y x := by
  simpa [Adj, Finset.pair_comm] using h

theorem not_loop {x} (hx : x ∈ D.input) : ¬ S.Adj x x := by
  simp [Adj, S.singletonFalse _ hx]

theorem own_end (_S : D.Sparse) {x} (hx : x ∈ D.input) : D.value {x} (D.endWire x) = true :=
  D.good_or_path (D.end_spec x).1 (by rw [D.inputValue _ _ hx]; simp)

theorem no_output_path {x} (hx : x ∈ D.input) : ¬ D.orPath x S.output := by
  intro ht
  have yes := D.good_or_path (P := {x}) ht (by rw [D.inputValue _ _ hx]; simp)
  rw [S.singletonFalse _ hx] at yes
  contradiction

theorem end_not_output {x} (hx : x ∈ D.input) : D.endWire x ≠ S.output :=
  fun he => S.no_output_path hx (he ▸ (D.end_spec x).1)

theorem support_dominates {x y} (hx : x ∈ D.input)
    (signal : D.value {y} (D.endWire x) = true) :
    ∀ z, S.Adj x z → S.Adj y z := by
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

theorem path_support_dominates {x y w} (hx : x ∈ D.input)
    (pending : D.orPath x w) (signal : D.value {y} w = true) :
    ∀ z, S.Adj x z → S.Adj y z :=
  S.support_dominates hx (D.good_or_path (D.suffix_to_end (D.end_spec x) w pending) signal)

theorem support_not_adj {x y} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (signal : D.value {y} (D.endWire x) = true) : ¬ S.Adj x y :=
  fun edge => S.not_loop hy (S.support_dominates hx signal _ edge)

theorem same_end_twins {x y} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (eq : D.endWire x = D.endWire y) : ∀ z, S.Adj x z ↔ S.Adj y z := by
  intro z
  constructor
  · apply S.support_dominates hx
    rw [eq]
    exact S.own_end hy
  · apply S.support_dominates hy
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
    ∃ z ∈ D.parents g, z ≠ D.endWire x := by
  have H := card_erase_of_mem (D.exit_parent h)
  rw [D.parentsCard _ (D.exit_not_input h)] at H
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ((D.parents g).erase (D.endWire x)).card)
  exact ⟨z, mem_of_mem_erase hz, ne_of_mem_erase hz⟩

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
    {P Q : Finset (Fin N)} (diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q))
    (region : Fin N → Prop)
    (earlierRegion : ∀ {w v}, region w → v ∈ D.parents w → region v)
    (gateEqual : region g → D.value P g = D.value Q g) :
    ∀ w, region w → ¬ D.orPath x w → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro hw hpath
    by_cases wi : w ∈ D.input
    · rw [D.inputValue P _ wi, D.inputValue Q _ wi, decide_eq_decide]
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
    {P Q : Finset (Fin N)} (diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q))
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
    have diff : ∀ a ∈ D.input, a ≠ x → (a ∈ ({x} : Finset (Fin N)) ↔
        a ∈ (∅ : Finset (Fin N))) := by
      intro a _ ha
      simp [ha]
    have hzoff : D.value {x} z = false := (D.stable_before_and h diff (D.earlier hz)
      (D.no_path_to_partner h hz hne)).trans (D.value_zero z)
    have hgoff : D.value {x} g = false := by
      rw [D.gateValue {x} g (D.exit_not_input h), if_neg (by simp [h.2])]
      exact decide_eq_false_iff_not.mpr (fun yes => Bool.false_ne_true (hzoff.symm.trans (yes z hz)))
    have hsame : D.value {x} w = D.value ∅ w :=
      D.stable_at_and h diff (fun _ => True) (fun _ _ => trivial)
        (fun _ => hgoff.trans (D.value_zero g).symm) w trivial hn
    rw [D.value_zero, ht] at hsame
    contradiction
  · intro path
    exact D.good_or_path path (by rw [D.inputValue _ _ hx]; simp)

namespace Sparse

variable {D} (S : D.Sparse)

theorem find_and_exit {x} (hx : x ∈ D.input) (hb : ¬ S.Branch x) :
    ∃ g, D.AndExit x g := by
  have pos := S.everyWireUsed _ (S.end_not_output hx)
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
  have diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q) := by
    intro a _ ha
    simp [P,Q,ha]
  have hzP : D.value P z = false := Bool.eq_false_iff.mpr no
  have hzQ : D.value Q z = false :=
    (D.stable_before_and he diff (D.earlier hz) (D.no_path_to_partner he hz hne)).symm.trans hzP
  have off (R : Finset (Fin N)) (bad : D.value R z = false) : D.value R g = false := by
    rw [D.gateValue R g (D.exit_not_input he), if_neg (by simp [he.2])]
    exact decide_eq_false_iff_not.mpr (fun yes => Bool.false_ne_true (bad.symm.trans (yes z hz)))
  have e := D.stable_at_and he diff (fun _ => True) (fun _ _ => trivial)
      (fun _ => (off P hzP).trans (off Q hzQ).symm) S.output trivial (S.no_output_path hx)
  change D.value {y} S.output = D.value {x,y} S.output at e
  rw [S.singletonFalse _ hy, adj] at e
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
    D.parents g = {D.endWire x, D.endWire y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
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
  rw [p, mem_insert, mem_singleton] at em
  exact em.resolve_left (S.pos_distinct_ends hx hy hxy).symm

theorem unbranch_neighbors_cross {x y gx gy : Fin N}
    (hx : x ∈ D.input) (hy : y ∈ D.input)
    (hxy : S.Adj x y) (xx : D.AndExit x gx) (yy : D.AndExit y gy) :
    ∀ {a b}, a ∈ D.input → b ∈ D.input → S.Adj x a → S.Adj y b → S.Adj a b := by
  intro a b ha _ hxa hyb
  have same := S.matching_exits hx hy hxy xx yy
  subst gy
  have hyPartner := D.exit_parent yy
  have yes := S.exit_guard hx ha hxa xx hyPartner (S.pos_distinct_ends hx hy hxy).symm
  exact S.support_dominates hy yes b hyb

theorem single_exit_boundary {x y g} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (adj : S.Adj x y) (ex : D.AndExit x g) :
    D.value {y} g = false ∧ ∃ z ∈ D.parents g, D.value {y} z = true := by
  obtain ⟨z,hz,hd⟩ := D.other_parent ex
  have no : D.value {y} (D.endWire x) = false := by
    cases e : D.value {y} (D.endWire x)
    · rfl
    · exact False.elim (S.support_not_adj hx hy e adj)
  refine ⟨?_, z, hz, S.exit_guard hx hy adj ex hz hd⟩
  rw [D.gateValue _ _ (D.exit_not_input ex), if_neg (by simp [ex.2])]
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
    ∃ g, D.isOr g = false ∧ D.value {x} g = false ∧ D.value {y} g = false ∧
      ∃ a ∈ D.parents g, ∃ b ∈ D.parents g, a ≠ b ∧
        D.value {x} a = true ∧ D.value {y} a = false ∧
        D.value {x} b = false ∧ D.value {y} b = true := by
  classical
  let interesting := univ.filter fun w =>
    D.value {x,y} w = true ∧ D.value {x} w = false ∧ D.value {y} w = false
  have hmem : ∀ (w : Fin N), w ∈ interesting ↔
      D.value {x,y} w = true ∧ D.value {x} w = false ∧ D.value {y} w = false := by
    simp [interesting]
  have nonempty : interesting.Nonempty :=
    ⟨S.output, (hmem _).mpr ⟨h,S.singletonFalse _ hx,S.singletonFalse _ hy⟩⟩
  let g := interesting.min' nonempty
  obtain ⟨gxy,gx,gy⟩ := (hmem g).mp (Finset.min'_mem _ nonempty)
  have input : g ∉ D.input := by
    intro hg
    rw [D.inputValue _ _ hg, decide_eq_true_eq, mem_insert, mem_singleton] at gxy
    rcases gxy with ex | ey
    · rw [ex, D.inputValue _ _ hx] at gx
      simp at gx
    · rw [ey, D.inputValue _ _ hy] at gy
      simp at gy
  have parent_on : ∀ a ∈ D.parents g, D.value {x,y} a = true →
      D.value {x} a = true ∨ D.value {y} a = true := by
    intro a ha hpair
    by_contra! hn
    have amem := (hmem a).mpr ⟨hpair, Bool.eq_false_iff.mpr hn.1, Bool.eq_false_iff.mpr hn.2⟩
    exact (not_lt_of_ge (Finset.min'_le interesting a amem)) (D.earlier ha)
  have andGate : D.isOr g = false := by
    cases f : D.isOr g
    · rfl
    · change D.value {x,y} g = true at gxy
      rw [D.gateValue _ _ input, if_pos f, decide_eq_true_eq] at gxy
      obtain ⟨a,ha,hp⟩ := gxy
      rcases parent_on a ha hp with tx | ty
      · rw [D.gateValue _ _ input, if_pos f, decide_eq_false_iff_not] at gx
        exact False.elim (gx ⟨a,ha,tx⟩)
      · rw [D.gateValue _ _ input, if_pos f, decide_eq_false_iff_not] at gy
        exact False.elim (gy ⟨a,ha,ty⟩)
  have aop : ¬ D.isOr g = true := by simp [andGate]
  rw [D.gateValue _ _ input, if_neg aop, decide_eq_true_eq] at gxy
  have some_fails (P : Finset (Fin N)) (hfalse : D.value P g = false) :
      ∃ a ∈ D.parents g, D.value P a = false := by
    rw [D.gateValue _ _ input, if_neg aop, decide_eq_false_iff_not] at hfalse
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

end PEqualNP.Outside.Group4LMeta124412

namespace PEqualNP.Outside.Group4LMeta124412.OrderedBridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover Finset

def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem run_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.op.eval (g.inputs.map fun i => (run gs x).getD i false)] := by
  simp [run, List.foldl_append]

theorem run_length (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega

theorem getD_lt (l : List Bool) (b : Bool) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t false = l.getD t false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ltz {α : Type} (z : α) (l : List α) (b : α) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t z = l.getD t z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at' {α : Type} (z : α) (l : List α) (b : α) : (l ++ [b]).getD l.length z = b := by
  simp [List.getD_eq_getElem?_getD]

theorem run_init (gs hs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
    (run (gs ++ hs) x).getD i false = (run gs x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc, run_snoc, getD_ltz false _ _ _ (by
      rw [run_length, List.length_append]; omega), ih]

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
    have same : ∀ (k : ℕ), k ≤ gs.length → ∀ l : List ℕ,
        (l.map fun i => if i < x.length + k then (run (gs ++ [g]) x).getD i false else false) =
        l.map fun i => if i < x.length + k then (run gs x).getD i false else false := by
      intro k hk l
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · exact run_init gs [g] x i (by omega)
      · rfl
    rcases Nat.lt_or_ge j gs.length with h | h
    · rw [List.getElem_append_left h, same j (by omega), run_init gs [g] x _ (by omega)]
      exact ih j h
    · have hjj : j = gs.length := by simp at hj; omega
      subst hjj
      have hg : (gs ++ [g])[gs.length] = g := by simp
      rw [hg, same _ le_rfl, run_snoc, ← hlen, getD_at']
      congr 1
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · rfl
      · exact List.getD_eq_default _ _ (by omega)

abbrev Wire (n : Nat) (C : Circuit) := Fin (n + C.size)

abbrev earlierBinary (n : Nat) (C : Circuit) :=
  ∀ j < C.gates.length, ∃ a b, (gateAt C j).inputs = [a,b] ∧
    a < n + j ∧ b < n + j ∧ a ≠ b

private def raw (n : Nat) (C : Circuit) : Finset (Wire n C) :=
  univ.filter fun w => w.val < n

private def actualGate (n : Nat) (C : Circuit) (w : Wire n C) : Gate :=
  gateAt C (w.val - n)

private def parents (n : Nat) (C : Circuit) (w : Wire n C) : Finset (Wire n C) :=
  if w.val < n then ∅ else
    univ.filter fun v => v.val ∈ (actualGate n C w).inputs

private def isOr (n : Nat) (C : Circuit) (w : Wire n C) : Bool :=
  match (actualGate n C w).op with
  | .or => true
  | _ => false

def fromInputs (n : Nat) (C : Circuit) (P : Finset (Wire n C)) : List Bool :=
  List.ofFn fun i : Fin n => decide (Fin.castAdd C.size i ∈ P)

private def circuitValue (n : Nat) (C : Circuit) (P : Finset (Wire n C)) (w : Wire n C) :
    Bool :=
  (C.wires (fromInputs n C P)).getD w.val false

private theorem raw_iff {n C} {w : Wire n C} : w ∈ raw n C ↔ w.val < n := by
  simp [raw]

private theorem gate_index {n C} (w : Wire n C) (hw' : n ≤ w.val) :
    w.val - n < C.gates.length := by
  have hw : w.val < n + C.gates.length := w.isLt
  omega

private theorem two_parents {n C} (sh : earlierBinary n C) {w : Wire n C} (hw : n ≤ w.val) :
    ∃ a b : Wire n C, (actualGate n C w).inputs = [a.val,b.val] ∧
      a < w ∧ b < w ∧ a ≠ b ∧ parents n C w = {a,b} := by
  obtain ⟨x,y,hxy,hx,hy,hne⟩ := sh (w.val-n) (gate_index w hw)
  have hxw : x < w.val := by omega
  have hyw : y < w.val := by omega
  let a : Wire n C := ⟨x, hxw.trans w.isLt⟩
  let b : Wire n C := ⟨y, hyw.trans w.isLt⟩
  refine ⟨a,b,hxy,hxw,hyw,(fun e => hne (congrArg Fin.val e)),?_⟩
  ext v
  simp [parents, actualGate, Nat.not_lt_of_ge hw, hxy, a,b,Fin.ext_iff]

private theorem value_of_input {n C} (P : Finset (Wire n C)) (w : Wire n C)
    (hw : w ∈ raw n C) : circuitValue n C P w = decide (w ∈ P) := by
  have small := raw_iff.mp hw
  have xlen : (fromInputs n C P).length = n := by simp [fromInputs]
  unfold circuitValue
  change (run C.gates (fromInputs n C P)).getD w.val false = _
  rw [run_input _ _ _ (by simpa [xlen] using small)]
  rw [List.getD_eq_getElem _ _ (by simpa [xlen] using small)]
  simp only [fromInputs, List.getElem_ofFn]
  change decide (Fin.castAdd C.size ⟨w.val,small⟩ ∈ P) = _
  have eq : Fin.castAdd C.size ⟨w.val,small⟩ = w := Fin.ext rfl
  rw [eq]

private theorem value_of_gate {n C} (P : Finset (Wire n C)) {w a b : Wire n C}
    (hw : n ≤ w.val) (ha : a < w) (hb : b < w) (inp : (actualGate n C w).inputs = [a.val,b.val]) :
    circuitValue n C P w =
      (actualGate n C w).op.eval [circuitValue n C P a, circuitValue n C P b] := by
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
  rw [ix, run_gate _ _ j hj, hg, inp]
  simp [← ix, show a.val < w.val from ha, show b.val < w.val from hb]

def toOrdered (n : Nat) (C : Circuit) (hmono : Monotone2 C) (sh : earlierBinary n C) :
    OrderedCircuit (n + C.size) where
  input := raw n C
  parents := parents n C
  isOr := isOr n C
  inputParents := by
    intro w hw
    simp [parents, raw_iff.mp hw]
  parentsCard := by
    intro w hw
    have after : n ≤ w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
    obtain ⟨a,b,_,_,_,hne,he⟩ := two_parents sh after
    simp [he, hne]
  earlier := by
    intro w v hv
    by_cases less : w.val < n
    · simp [parents, less] at hv
    · obtain ⟨a,b,_,ha,hb,_,he⟩ := two_parents sh (Nat.le_of_not_lt less)
      rw [he, mem_insert, mem_singleton] at hv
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
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rw [value_of_gate P after ha hb inp, he]
    rcases hop with hop | hop <;> simp [isOr, hop, GateOp.eval]

def inputLift {n : Nat} (C : Circuit) (i : Fin n) : Wire n C := Fin.castAdd C.size i

def rowLift (C : Circuit) (r : Fin 6) : Wire 12 C := inputLift C (Fin.castAdd 6 r)

def colLift (C : Circuit) (r : Fin 6) : Wire 12 C := inputLift C (Fin.natAdd 6 r)

theorem same_pair (C : Circuit) (i j : Fin 6) :
    fromInputs 12 C {rowLift C i, colLift C j} = oneEach i j := by
  unfold fromInputs oneEach
  rw [List.ofFn_add (n := 6) (m := 6)]
  congr 1
  · congr 1
    funext a
    have hn : (a : Nat) ≠ j.val + 6 := by omega
    simp [rowLift,colLift,inputLift,Fin.ext_iff,hn]
  · congr 1
    funext a
    have hn : (a.val + 6) ≠ i.val := by omega
    simp [rowLift,colLift,inputLift,Fin.ext_iff,hn]

theorem output_on_pair {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (ho : C.output < 12+C.size) (r c : Fin 6) :
    (toOrdered 12 C hm hs).value {rowLift C r, colLift C c} ⟨C.output,ho⟩ =
      C.eval (oneEach r c) := by
  change (C.wires (fromInputs 12 C {rowLift C r, colLift C c})).getD C.output false = _
  rw [same_pair, Circuit.eval]

theorem output_singleton_false {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 12 C) (ho : C.output < 12 + C.size)
    (rep : Represents A C) (nfullRow : ∀ r, ∃ c, A r c = false)
    (nfullCol : ∀ c, ∃ r, A r c = false) :
    ∀ v ∈ (toOrdered 12 C hm hs).input,
      (toOrdered 12 C hm hs).value {v} ⟨C.output,ho⟩ = false := by
  let D := toOrdered 12 C hm hs
  intro v hv
  have hv12 := raw_iff.mp hv
  by_contra bad
  have on : D.value {v} ⟨C.output,ho⟩ = true := by
    cases e : D.value {v} ⟨C.output,ho⟩
    · exact False.elim (bad e)
    · rfl
  by_cases h : v.val < 6
  · let r : Fin 6 := ⟨v.val,h⟩
    obtain ⟨c, hc⟩ := nfullRow r
    have eq : v = rowLift C r := Fin.ext rfl
    have onPair := D.value_mono (P := {v}) (Q := {rowLift C r, colLift C c})
      (singleton_subset_iff.mpr (by simp [eq])) _ on
    have e := output_on_pair hm hs ho r c
    rw [rep, hc] at e
    exact Bool.false_ne_true (e.symm.trans onPair)
  · let c : Fin 6 := ⟨v.val-6,by omega⟩
    obtain ⟨r, hr⟩ := nfullCol c
    have eq : v = colLift C c := Fin.ext (by simp [c,colLift,inputLift]; omega)
    have onPair := D.value_mono (P := {v}) (Q := {rowLift C r, colLift C c})
      (singleton_subset_iff.mpr (by simp [eq])) _ on
    have e := output_on_pair hm hs ho r c
    rw [rep, hr] at e
    exact Bool.false_ne_true (e.symm.trans onPair)

def toSparse {A : Fin 6 → Fin 6 → Bool} {C : Circuit} (hm : Monotone2 C)
    (hs : earlierBinary 12 C) (last : C.output + 1 = 12 + C.size)
    (used : ∀ w < 12 + C.size, w ≠ C.output →
      ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (rep : Represents A C) (nfullRow : ∀ r, ∃ c, A r c = false)
    (nfullCol : ∀ c, ∃ r, A r c = false) :
    (toOrdered 12 C hm hs).Sparse where
  output := ⟨C.output, by omega⟩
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
    refine ⟨t, (OrderedCircuit.mem_users _).mpr ?_⟩
    change v ∈ parents 12 C t
    simp [parents, actualGate, t, hread]
  singletonFalse := output_singleton_false hm hs (by omega) rep nfullRow nfullCol

end PEqualNP.Outside.Group4LMeta124412.OrderedBridge

namespace Group4.L124412.Sized

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.Group4LMeta124412.OrderedBridge

variable {width : Nat}

def oneWord : (BitVec width) := BitVec.allOnes width

def gateWord (p : List (BitVec width)) (g : Gate) : (BitVec width) :=
  let values := g.inputs.map (fun w => p.getD w 0)
  match g.op, values with
  | .and, [] => oneWord
  | .and, [a] => a
  | .and, a :: b :: _ => a &&& b
  | .or, [] => 0
  | .or, [a] => a
  | .or, a :: b :: _ => a ||| b
  | .not, _ => 0
  | .mod _, _ => 0
  | .maj, _ => 0

def wordRun (gates : List Gate) (p : List (BitVec width)) : List (BitVec width) :=
  gates.foldl (fun ws g => ws ++ [gateWord ws g]) p

def readBit (k : Nat) (w : (BitVec width)) : Bool := w.getLsbD k

private theorem read_getD (k : Nat) (p : List (BitVec width)) (w : Nat) :
    readBit k (p.getD w 0) = (p.map (readBit k)).getD w false := by
  by_cases inside : w < p.length
  · simp [inside]
  · rw [List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside)]
    simp [readBit]

theorem gateBit {g : Gate} (k : Fin width) (ws : List (BitVec width))
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    readBit k.val (gateWord ws g) =
      g.op.eval (g.inputs.map fun w => (ws.map (readBit k.val)).getD w false) := by
  obtain ⟨op,l⟩ := g
  have h₁ := hg.1
  have h₂ := hg.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁
  obtain rfl | rfl := h₁
  all_goals
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [gateWord, GateOp.eval, readBit, oneWord, k.isLt]
    · simpa [gateWord, GateOp.eval] using (read_getD k.val ws a)
    · simp only [gateWord, GateOp.eval, List.map_cons, List.map_nil]
      simp only [readBit, BitVec.getLsbD_and, BitVec.getLsbD_or]
      rw [← read_getD, ← read_getD]
      simp [readBit]
    · simp at h₂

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

theorem available_getD {p ws : List (BitVec width)} (h : ∀ w ∈ p, Available ws w) (i : Nat) :
    Available ws (p.getD i 0) := by
  by_cases hi : i < p.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact Or.inl rfl

theorem available_and {ws : List (BitVec width)} {a b : (BitVec width)}
    (ha : Available ws a) (hb : Available ws b) :
    Available ws (a &&& b) ∨ BuildStep ws (a &&& b) := by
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

theorem available_or {ws : List (BitVec width)} {a b : (BitVec width)}
    (ha : Available ws a) (hb : Available ws b) :
    Available ws (a ||| b) ∨ BuildStep ws (a ||| b) := by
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

theorem gateWord_available {p ws : List (BitVec width)} (h : ∀ w ∈ p, Available ws w)
    (g : Gate) :
    Available ws (gateWord p g) ∨ BuildStep ws (gateWord p g) := by
  have hi (i : Nat) := available_getD h i
  obtain ⟨o, l⟩ := g
  cases o
  · rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (hi a)
    · exact available_and (hi a) (hi b)
  · rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (hi a)
    · exact available_or (hi a) (hi b)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)

theorem available_append {ws : List (BitVec width)} {x w : (BitVec width)} (h : Available ws x) :
    Available (ws ++ [w]) x := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (List.mem_append_left _ h))

theorem wordRun_available (gs : List Gate) (p ws : List (BitVec width)) (n : Nat)
    (hb : Built roots n ws) (h : ∀ w ∈ p, Available ws w) :
    ∃ (k : Nat) (ys : List (BitVec width)), k ≤ n + gs.length ∧ Built roots k ys ∧
      ∀ w ∈ wordRun gs p, Available ys w := by
  induction gs generalizing p ws n with
  | nil => exact ⟨n, ws, by simp, hb, h⟩
  | cons g gs ih =>
    have finish {k : Nat} {ys : List (BitVec width)} (hn : k ≤ n + 1) (hy : Built roots k ys)
        (hay : ∀ w ∈ p ++ [gateWord p g], Available ys w) :
        ∃ (t : Nat) (zs : List (BitVec width)), t ≤ n + (g :: gs).length ∧ Built roots t zs ∧
          ∀ w ∈ wordRun (g :: gs) p, Available zs w := by
      obtain ⟨t, zs, ht, hz, hzmem⟩ := ih _ _ _ hy hay
      exact ⟨t, zs, by simp [List.length_cons] at *; omega, hz, hzmem⟩
    by_cases ha : Available ws (gateWord p g)
    · apply finish (k := n) (ys := ws) (by omega) hb
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact h w hw
      · simpa only [List.mem_singleton.mp hw] using ha
    · have hs := (gateWord_available h g).resolve_left ha
      apply finish (k := n+1) (ys := ws ++ [gateWord p g]) (by omega) (.add hb hs ha)
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact available_append (h w hw)
      · exact Or.inr (Or.inr (List.mem_append_right _ hw))

private theorem run_snoc (gs : List Gate) (g : Gate) (roots : List (BitVec width)) :
    wordRun (gs ++ [g]) roots = wordRun gs roots ++ [gateWord (wordRun gs roots) g] := by
  simp [wordRun, List.foldl_append]

theorem builtLength {k : Nat} {ws : List (BitVec width)} (b : Built roots k ws) : ws.length = roots.length + k := by
  induction b with
  | base => rfl
  | add _ _ _ ih => simp [ih, Nat.add_assoc]

private theorem stepData {ws : List (BitVec width)} {w : (BitVec width)} (step : BuildStep ws w) :
    ∃ (a b : (BitVec width)) (isOr : Bool), a ∈ ws ∧ b ∈ ws ∧
      w = if isOr then a ||| b else a &&& b := by
  cases step with
  | conj ha hb => exact ⟨_,_,false,ha,hb,rfl⟩
  | disj ha hb => exact ⟨_,_,true,ha,hb,rfl⟩

private theorem appendBinary {n : Nat} {C : Circuit} (old : earlierBinary n C)
    {a b : Nat} {op : GateOp}
    (aOld : a < n + C.gates.length) (bOld : b < n + C.gates.length) (ne : a ≠ b) :
    earlierBinary n ⟨C.gates ++ [⟨op,[a,b]⟩], 0⟩ := by
  intro i hi
  by_cases before : i < C.gates.length
  · have same : gateAt ⟨C.gates ++ [⟨op,[a,b]⟩], 0⟩ i = gateAt C i := by
      unfold gateAt
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left before]
    rw [same]
    exact old i before
  · have eq : i = C.gates.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    exact ⟨a,b,by simp [gateAt, List.getD_eq_getElem?_getD],aOld,bOld,ne⟩

theorem realizeBuilt {k : Nat} {ws : List (BitVec width)} (build : Built roots k ws) :
    ∃ C : Circuit, C.gates.length = k ∧ wordRun C.gates roots = ws ∧
      Monotone2 C ∧ earlierBinary roots.length C := by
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
    · change wordRun (C.gates ++ [g]) roots = ws ++ [w]
      rw [run_snoc,encoded,evaluated]
    · intro q hq
      rcases List.mem_append.mp hq with inner | appended
      · exact mono q inner
      · obtain rfl := List.mem_singleton.mp appended
        cases mode <;> simp [g,op]
    · exact appendBinary binary (by omega) (by omega) different

private theorem lastInMinimum {k : Nat} {ws : List (BitVec width)}
    (program : Built roots k ws) {target : (BitVec width)} (hits : target ∈ ws) (fresh : target ∉ roots)
    (minimal : ∀ j < k, ¬∃ ys, Built roots j ys ∧ target ∈ ys) :
    0 < k ∧ ws.getD (roots.length+k-1) 0 = target := by
  cases program with
  | base => exact False.elim (fresh hits)
  | @add k starting w run _ _ =>
    have hlen := builtLength run
    have onlyLast : target = w := by
      rcases List.mem_append.mp hits with older | new
      · exact False.elim (minimal k (by omega) ⟨starting,run,older⟩)
      · exact List.mem_singleton.mp new
    refine ⟨by omega, ?_⟩
    have ix : roots.length+(k+1)-1 = starting.length := by omega
    rw [ix, getD_at']
    exact onlyLast.symm

def represents {n : Nat} (input : Fin width → Fin n → Bool) (target : (BitVec width)) (C : Circuit) : Prop :=
  ∀ p : Fin width, C.eval (List.ofFn (input p)) = readBit p.val target

theorem normalizeSamples {n : Nat} (input : Fin width → Fin n → Bool)
    (roots : List (BitVec width)) (length : roots.length = n)
    (real : ∀ p : Fin width, roots.map (readBit p.val) = List.ofFn (input p))
    (target : (BitVec width)) (proper : target ≠ 0 ∧ target ≠ oneWord ∧ target ∉ roots)
    {C : Circuit} (mono : Monotone2 C) (correct : represents input target C) :
    ∃ D : Circuit, Monotone2 D ∧ represents input target D ∧ D.size ≤ C.size ∧
      earlierBinary n D ∧ D.output + 1 = n+D.size ∧
      ∀ E : Circuit, Monotone2 E → represents input target E → D.size ≤ E.size := by
  classical
  have reaches (F : Circuit) (ok : Monotone2 F) (samples : represents input target F) :
      ∃ k ≤ F.size, ∃ ys, Built roots k ys ∧ target ∈ ys := by
    have output : (wordRun F.gates roots).getD F.output 0 = target := by
      apply BitVec.eq_of_getLsbD_eq
      intro p hp
      let i : Fin width := ⟨p,hp⟩
      change readBit p ((wordRun F.gates roots).getD F.output 0) = readBit p target
      rw [read_getD, wordRunBit F.gates i roots ok, real i]
      exact samples i
    obtain ⟨k,ys,upper,run,h⟩ := wordRun_available F.gates roots roots 0
      (Built.base : Built roots 0 roots) (fun _ mem => Or.inr (Or.inr mem))
    have avail := available_getD h F.output
    rw [output] at avail
    exact ⟨k,by simpa [Circuit.size] using upper,ys,run,
      (avail.resolve_left proper.1).resolve_left proper.2.1⟩
  obtain ⟨k,cap,ys,run,hit⟩ := reaches C mono correct
  let good (k : Nat) := ∃ ys, Built roots k ys ∧ target ∈ ys
  have goodSome : ∃ k, good k := ⟨k,ys,run,hit⟩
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
  · rw [dlen]; exact kCap
  · intro j hj
    obtain ⟨a,b,inputs,ha,hb,distinct⟩ := binary j hj
    exact ⟨a,b,inputs,by simpa only [length] using ha,by simpa only [length] using hb,distinct⟩
  · intro E allows answer
    obtain ⟨q,upper,words,trace,found⟩ := reaches E allows answer
    have smaller : k₀ ≤ q := Nat.find_min' goodSome (show good q from ⟨words,trace,found⟩)
    rw [dlen]
    exact smaller.trans upper

end Group4.L124412.Sized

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

namespace PEqualNP.Outside.Group4LMeta124412.NoDeadWire

open PEqualNP.CircuitLowerBounds PEqualNP.CircuitMoves
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OrderedBridge Finset

private def renamed (n m : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (eraseRedirect n m 0)⟩

private theorem drop_gates (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
    (eraseGate n C m 0).gates =
      C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m) := by
  unfold eraseGate
  rw [ite_eq_left hm]
  rfl

private theorem drop_size (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
    (eraseGate n C m 0).size + 1 = C.size := by
  simp only [Circuit.size, drop_gates n m C hm, List.length_append, List.length_take,
    List.length_map, List.length_drop]
  omega

private theorem drop_mono (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (hc : Monotone2 C) : Monotone2 (eraseGate n C m 0) := by
  intro g hg
  rw [drop_gates n m C hm, List.mem_append, List.mem_map] at hg
  rcases hg with l | ⟨u, hu, rfl⟩
  · exact hc g (List.mem_of_mem_take l)
  · have h := hc u (List.mem_of_mem_drop hu)
    exact ⟨h.1, by simpa [renamed] using h.2⟩

private theorem read_append (w : List Bool) (b : Bool) (i : ℕ) :
    (w ++ [b]).getD i false =
      if i < w.length then w.getD i false else if i = w.length then b else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2
    simp
  · have : 1 ≤ i - w.length := by omega
    rw [List.getElem?_eq_none (by simpa using this)]
    rfl

private theorem unread_suffix (n m : ℕ) (gs : List Gate)
    (no : ∀ g ∈ gs, n + m ∉ g.inputs) (before after : List Bool)
    (lengths : before.length = after.length + 1) (loc : n + m ≤ after.length)
    (agree : ∀ i, i ≠ n + m → before.getD i false =
      after.getD (eraseRedirect n m 0 i) false) :
    ∀ i, i ≠ n + m → (run gs before).getD i false =
      (run (gs.map (renamed n m)) after).getD (eraseRedirect n m 0 i) false := by
  induction gs generalizing before after with
  | nil => exact agree
  | cons g gs ih =>
    let b := g.op.eval (g.inputs.map fun j => before.getD j false)
    let c := (renamed n m g).op.eval ((renamed n m g).inputs.map fun j => after.getD j false)
    change ∀ i, i ≠ n + m → (run gs (before ++ [b])).getD i false =
      (run (gs.map (renamed n m)) (after ++ [c])).getD (eraseRedirect n m 0 i) false
    apply ih (fun g hg => no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
      (by simp; omega)
    have bc : b = c := by
      simp only [b, c, renamed, List.map_map]
      congr 1
      exact List.map_congr_left fun j hj =>
        agree j (fun h => no g List.mem_cons_self (h ▸ hj))
    intro i hi
    have he := agree i hi
    have er : eraseRedirect n m 0 i = (if n + m < i then i - 1 else i) := by
      simp [eraseRedirect, hi]
    rw [read_append, read_append]
    by_cases early : i < before.length
    · have ee : eraseRedirect n m 0 i < after.length := by
        rw [er]
        split_ifs <;> omega
      simpa only [ite_eq_left early, ite_eq_left ee] using he
    · by_cases here : i = before.length
      · have ee : eraseRedirect n m 0 i = after.length := by
          rw [er]
          split_ifs <;> omega
        rw [ite_eq_right early, ite_eq_left here, ite_eq_right (by omega), ite_eq_left ee]
        exact bc
      · have ee : after.length < eraseRedirect n m 0 i := by
          rw [er]
          split_ifs <;> omega
        rw [ite_eq_right early, ite_eq_right here, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] :=
  List.getD_eq_getElem _ _ hj

private theorem drop_eval (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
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

private theorem drop_binary (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (shape : earlierBinary n C)
    (no : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs) :
    earlierBinary n (eraseGate n C m 0) := by
  let D := eraseGate n C m 0
  have len : D.gates.length + 1 = C.gates.length := drop_size n m C hm
  have gs : D.gates = C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m) :=
    drop_gates n m C hm
  intro j hj
  change j < D.gates.length at hj
  by_cases pre : j < m
  · have old : j < C.gates.length := by omega
    have eq : gateAt D j = gateAt C j := by
      have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m)).length := by
        rwa [← gs]
      change D.gates.getD j ⟨.or, []⟩ = gateAt C j
      rw [gs, List.getD_eq_getElem _ _ all,
        List.getElem_append_left (by simpa [List.length_take, Nat.min_eq_left hm.le] using pre),
        List.getElem_take, gateAt_eq old]
    rw [eq]
    exact shape j old
  · have old : j + 1 < C.gates.length := by omega
    have eq : gateAt D j = renamed n m (gateAt C (j+1)) := by
      have after : (C.gates.take m).length ≤ j := by simp [List.length_take]; omega
      have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m)).length := by
        rwa [← gs]
      change D.gates.getD j ⟨.or, []⟩ = renamed n m (gateAt C (j+1))
      rw [gs, List.getD_eq_getElem _ _ all, List.getElem_append_right after,
        List.getElem_map, List.getElem_drop, gateAt_eq old]
      congr 2
      simp only [List.length_take, Nat.min_eq_left hm.le]
      omega
    obtain ⟨a,b,hp,ha,hb,hab⟩ := shape (j+1) old
    have an : a ≠ n+m := fun e => no _ old (by simp [hp, ← e])
    have bn : b ≠ n+m := fun e => no _ old (by simp [hp, ← e])
    refine ⟨eraseRedirect n m 0 a,eraseRedirect n m 0 b,?_ ,?_ ,?_ ,?_⟩
    · change (gateAt D j).inputs = _
      rw [eq]
      change ((gateAt C (j+1)).inputs.map _) = _
      rw [hp]
      rfl
    · unfold eraseRedirect
      split_ifs <;> omega
    · unfold eraseRedirect
      split_ifs <;> omega
    · unfold eraseRedirect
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

theorem erase_unused {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size) (m : ℕ) (bound : m < C.gates.length)
    (notOutput : C.output ≠ 12 + m)
    (unused : ∀ j < C.gates.length, 12 + m ∉ (gateAt C j).inputs) :
    ∃ D : Circuit, D.size + 1 = C.size ∧ Monotone2 D ∧ earlierBinary 12 D ∧
      D.output + 1 = 12 + D.size ∧ ∀ xs : List Bool, xs.length = 12 → C.eval xs = D.eval xs :=
  erase_unused_at hm hs last m bound notOutput unused

private theorem run_ignores (gs : List Gate) (w : ℕ)
    (no : ∀ g ∈ gs, w ∉ g.inputs) (x y : List Bool)
    (lengths : x.length = y.length)
    (agree : ∀ j, j ≠ w → x.getD j false = y.getD j false) :
    ∀ j, j ≠ w → (run gs x).getD j false = (run gs y).getD j false := by
  induction gs generalizing x y with
  | nil => exact agree
  | cons g gs ih =>
    let a := g.op.eval (g.inputs.map fun j => x.getD j false)
    let b := g.op.eval (g.inputs.map fun j => y.getD j false)
    have same : a = b := congrArg g.op.eval (List.map_congr_left fun j hj =>
      agree j (fun eq => no g List.mem_cons_self (eq ▸ hj)))
    change ∀ j, j ≠ w → (run gs (x ++ [a])).getD j false =
      (run gs (y ++ [b])).getD j false
    apply ih (fun g hg => no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
    intro j ne
    rw [read_append, read_append, lengths, same]
    split_ifs <;> first | exact agree j ne | rfl

theorem unread_input_eval {n : ℕ} {C : Circuit} {i : Fin n}
    (out : C.output ≠ i.val)
    (no : ∀ j < C.gates.length, i.val ∉ (gateAt C j).inputs)
    {x y : Fin n → Bool} (agree : ∀ j, j ≠ i → x j = y j) :
    C.eval (List.ofFn x) = C.eval (List.ofFn y) := by
  have noGate : ∀ g ∈ C.gates, i.val ∉ g.inputs := by
    intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg
    simpa only [gateAt_eq hj] using no j hj
  have same : ∀ j, j ≠ i.val →
      (List.ofFn x).getD j false = (List.ofFn y).getD j false := by
    intro j ne
    by_cases small : j < n
    · have hx : j < (List.ofFn x).length := by simpa using small
      have hy : j < (List.ofFn y).length := by simpa using small
      rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy,
        List.getElem_ofFn, List.getElem_ofFn]
      exact agree ⟨j,small⟩ (fun eq => ne (congrArg Fin.val eq))
    · rw [List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (by simp; omega)]
  exact run_ignores C.gates i.val noGate _ _ (by simp) same _ out

theorem all_used_of_minimal {n : ℕ} {C : Circuit} {P : Circuit → Prop}
    (hm : Monotone2 C) (hs : earlierBinary n C)
    (last : C.output + 1 = n + C.size)
    (inUse : ∀ w < n, w ≠ C.output → ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (preserve : ∀ D : Circuit, (∀ xs : List Bool, xs.length = n → C.eval xs = D.eval xs) → P D)
    (minimal : ∀ D : Circuit, Monotone2 D → earlierBinary n D →
      D.output + 1 = n + D.size → P D → C.size ≤ D.size) :
    ∀ w < n + C.size, w ≠ C.output → ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  intro w hw hne
  by_cases h : w < n
  · exact inUse w h hne
  · by_contra! no
    let m := w-n
    have eq : n+m=w := by dsimp [m]; omega
    have small : m < C.gates.length := by change m < C.size; omega
    obtain ⟨D, ds, dm, db, dl, same⟩ :=
      erase_unused_at hm hs last m small (by omega) (by simpa [eq] using no)
    have mc := minimal D dm db dl (preserve D same)
    omega

def MatchesSamples {n : ℕ} {Sample : Type*} (inputs : Sample → Fin n → Bool)
    (target : Sample → Bool) (C : Circuit) : Prop :=
  ∀ s, C.eval (List.ofFn (inputs s)) = target s

def EssentialSamples {n : ℕ} {Sample : Type*} (inputs : Sample → Fin n → Bool)
    (target : Sample → Bool) : Prop :=
  ∀ i : Fin n, ∃ x y, target x ≠ target y ∧ ∀ j : Fin n, j ≠ i → inputs x j = inputs y j

theorem all_used_of_samples {n : ℕ} {Sample : Type*} {inputs : Sample → Fin n → Bool}
    {target : Sample → Bool} {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary n C)
    (last : C.output + 1 = n + C.size) (correct : MatchesSamples inputs target C)
    (essential : EssentialSamples inputs target)
    (minimal : ∀ D : Circuit, Monotone2 D → earlierBinary n D →
      D.output + 1 = n + D.size → MatchesSamples inputs target D → C.size ≤ D.size) :
    ∀ w < n + C.size, w ≠ C.output → ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  refine all_used_of_minimal hm hs last ?_ ?_ minimal
  · intro w small notOut
    by_contra! no
    obtain ⟨x,y,neq,eq⟩ := essential ⟨w,small⟩
    have same := unread_input_eval notOut.symm no eq
    exact neq ((correct x).symm.trans (same.trans (correct y)))
  · intro D same s
    exact (same (List.ofFn (inputs s)) (by simp)).symm.trans (correct s)

abbrev PairSample (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

def pairInput {n : ℕ} : PairSample n → Fin n → Bool
  | .inl a, i => decide (i = a)
  | .inr (a,b), i => decide (i = a ∨ i = b)

def pairTarget {n : ℕ} (graph : Fin n → Fin n → Bool) : PairSample n → Bool
  | .inl _ => false
  | .inr (a,b) => graph a b

theorem pair_samples_essential {n : ℕ} {graph : Fin n → Fin n → Bool}
    (neighbor : ∀ a, ∃ b, a ≠ b ∧ graph a b = true) :
    EssentialSamples pairInput (pairTarget graph) := by
  intro a
  obtain ⟨b,_,edge⟩ := neighbor a
  refine ⟨.inl b,.inr (a,b),by simp [pairTarget,edge],?_⟩
  intro i ne
  simp [pairInput, ne]

private theorem value_ignore {N : ℕ} (D : OrderedCircuit N) {v : Fin N}
    (no : ∀ t, v ∉ D.parents t) {P Q : Finset (Fin N)}
    (same : ∀ w, w ≠ v → (w ∈ P ↔ w ∈ Q)) :
    ∀ w, w ≠ v → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro ne
    by_cases h : w ∈ D.input
    · rw [D.inputValue _ _ h, D.inputValue _ _ h, decide_eq_decide]
      exact same w ne
    · apply D.gate_congr h
      intro u hu
      exact ih u (D.earlier hu) (fun e => no w (e ▸ hu))

private theorem raw_mem {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    (w : Wire 12 C) (small : w.val < 12) : w ∈ (toOrdered 12 C hm hs).input := by
  change w ∈ Finset.univ.filter (fun t : Wire 12 C => t.val < 12)
  simp [small]

private theorem physical_parent {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    {w t : Wire 12 C} (h : w ∈ (toOrdered 12 C hm hs).parents t) :
    w.val ∈ (gateAt C (t.val - 12)).inputs := by
  change w ∈ (if t.val < 12 then ∅
    else Finset.univ.filter (fun v : Wire 12 C => v.val ∈ (gateAt C (t.val - 12)).inputs)) at h
  split at h
  · simp at h
  · simpa using h

private theorem every_input {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (ho : C.output < 12 + C.size)
    (rep : Represents A C)
    (rowOff : ∀ r, ∃ c, A r c = false) (colOff : ∀ c, ∃ r, A r c = false)
    (rowOn : ∀ r, ∃ c, A r c = true) (colOn : ∀ c, ∃ r, A r c = true)
    (w : ℕ) (small : w < 12) (wo : w ≠ C.output) :
    ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  let D := toOrdered 12 C hm hs
  let v : Wire 12 C := ⟨w,by omega⟩
  let o : Wire 12 C := ⟨C.output,ho⟩
  have ne : o ≠ v := fun e => wo (congrArg Fin.val e).symm
  have one := output_singleton_false hm hs ho rep rowOff colOff
  by_contra! hn
  have no : ∀ t, v ∉ D.parents t := by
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
  · let i : Fin 6 := ⟨w,r⟩
    obtain ⟨j,yes⟩ := rowOn i
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (colLift C j) (raw_mem _ (by simp [colLift,inputLift]; omega))
    have same := compare (rowLift C i) (colLift C j) (Fin.ext rfl)
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
  · let j : Fin 6 := ⟨w-6,by omega⟩
    obtain ⟨i,yes⟩ := colOn j
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (rowLift C i) (raw_mem _ (by simp [rowLift,inputLift]; omega))
    have e : v = colLift C j := Fin.ext (by simp [v,colLift,inputLift,j]; omega)
    have same := compare (colLift C j) (rowLift C i) e
    have perm : ({colLift C j, rowLift C i} : Finset (Wire 12 C)) =
        {rowLift C i, colLift C j} := by rw [Finset.pair_comm]
    rw [perm] at same
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)

abbrev Table (i j : Fin 6) : Bool := Nat.testBit 12658111608 (6 * i.val + j.val)

theorem all_used {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size) (rep : Represents Table C)
    (minimal : ∀ D : Circuit, Monotone2 D → earlierBinary 12 D →
      D.output + 1 = 12 + D.size → Represents Table D → C.size ≤ D.size) :
    ∀ w < 12 + C.size, w ≠ C.output → ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  refine all_used_of_minimal hm hs last ?_ ?_ minimal
  · exact every_input hm hs (by omega) rep
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D same i j
    exact (same _ (by simp [oneEach])).symm.trans (rep i j)

end PEqualNP.Outside.Group4LMeta124412.NoDeadWire

namespace PEqualNP.Outside.Group4LMeta124412

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

def uses (pred : V → Finset V) (v : V) : Finset V :=
  univ.filter fun w => v ∈ pred w

def leaving (pred : V → Finset V) (wires : Finset V) : Finset V :=
  univ.filter fun w => w ∉ wires ∧ ∃ v ∈ wires, v ∈ pred w

theorem sum_uses (pred : V → Finset V) (wires : Finset V) :
    (∑ v ∈ wires, (uses pred v).card) =
      ∑ w : V, (pred w ∩ wires).card := by
  classical
  calc
    _ = ∑ v ∈ wires, ∑ w : V, if v ∈ pred w then 1 else 0 := by
      simp [uses, sum_boole]
    _ = ∑ w : V, ∑ v ∈ wires, if v ∈ pred w then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro w _
      rw [sum_boole]
      apply congrArg Finset.card
      ext v
      simp [and_comm]

theorem leaving_le (pred : V → Finset V) (wires : Finset V) {source : V}
    (hs : source ∈ wires)
    (reachable : ∀ v ∈ wires, v ≠ source → (pred v ∩ wires).Nonempty)
    (above : ∀ v ∈ wires, 1 ≤ (uses pred v).card) :
    (leaving pred wires).card ≤ 1 + ∑ v ∈ wires, ((uses pred v).card - 1) := by
  classical
  let boundary := leaving pred wires
  have dis : Disjoint wires boundary := by
    rw [Finset.disjoint_left]
    intro w hw hb
    exact (Finset.mem_filter.mp hb).2.1 hw
  have boundaryCard : boundary.card ≤ ∑ v ∈ boundary, (pred v ∩ wires).card := by
    have h := sum_le_sum (s := boundary) (f := fun _ => 1) (g := fun v => (pred v ∩ wires).card)
      (fun a ha => by
        obtain ⟨a',ha',hpred⟩ := (Finset.mem_filter.mp ha).2.2
        exact card_pos.mpr ⟨a', mem_inter.mpr ⟨hpred, ha'⟩⟩)
    simpa using h
  have wiresCard : wires.card - 1 ≤ ∑ v ∈ wires, (pred v ∩ wires).card := by
    have h := sum_le_sum (s := wires.erase source) (f := fun _ => 1)
      (g := fun v => (pred v ∩ wires).card)
      (fun v hv => card_pos.mpr (reachable v (mem_of_mem_erase hv) (ne_of_mem_erase hv)))
    have k := sum_le_sum_of_subset (f := fun v => (pred v ∩ wires).card) (erase_subset source wires)
    simpa [card_erase_of_mem hs] using h.trans k
  have both := sum_le_sum_of_subset (f := fun v => (pred v ∩ wires).card)
    (subset_univ (wires ∪ boundary))
  rw [sum_union dis, ← sum_uses pred wires] at both
  have outSum : (∑ v ∈ wires, ((uses pred v).card - 1)) + wires.card =
      ∑ v ∈ wires, (uses pred v).card := by
    rw [card_eq_sum_ones wires, ← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    simp [Nat.sub_add_cancel (above w hw)]
  have : (leaving pred wires).card = boundary.card := rfl
  have positive : 0 < wires.card := card_pos.mpr ⟨source, hs⟩
  omega

end PEqualNP.Outside.Group4LMeta124412

namespace PEqualNP.Outside.Group4LMeta124412

open Finset
open scoped BigOperators

private theorem mem_leaving_iff {V : Type} [Fintype V] [DecidableEq V]
    {pred : V → Finset V} {A : Finset V} {w : V} :
    w ∈ leaving pred A ↔ w ∉ A ∧ ∃ v ∈ A, v ∈ pred w := by
  simp [leaving]

namespace OrderedCircuit

variable {N : Nat} {D : OrderedCircuit N}

theorem parent_pair_of_card {g a b : Fin N} (ha : a ∈ D.parents g)
    (hb : b ∈ D.parents g) (hne : a ≠ b) :
    D.parents g = {a,b} := by
  have hgi : g ∉ D.input := fun h => by simp [D.inputParents _ h] at ha
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb
  · rw [D.parentsCard _ hgi]
    simp [hne]

namespace Sparse

variable (S : D.Sparse)

noncomputable def excess (_S : D.Sparse) : Nat :=
  ∑ w : Fin N, (D.outdeg w - 1)

theorem excess_count (hn : 0 < N) :
    S.excess + (N - 1) = 2 * (N - D.input.card) := by
  classical
  have hsum := sum_uses D.parents (univ : Finset (Fin N))
  change (∑ w : Fin N, D.outdeg w) = _ at hsum
  simp only [inter_univ] at hsum
  have gateDec : ∀ w, (D.parents w).card = if w ∈ D.input then 0 else 2 := by
    intro w
    by_cases hw : w ∈ D.input
    · simp [hw, D.inputParents _ hw]
    · simp [hw, D.parentsCard _ hw]
  have totalOut : (∑ w : Fin N, D.outdeg w) = 2 * (N - D.input.card) := by
    rw [hsum]
    simp_rw [gateDec]
    rw [sum_ite]
    simp [filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ _), Nat.mul_comm]
  let nonoutput : Finset (Fin N) := univ.erase S.output
  have output0 : D.outdeg S.output = 0 := by simp [outdeg, S.outputNoUsers]
  have hrem1 := sum_erase_add univ (fun w : Fin N => D.outdeg w - 1)
    (mem_univ S.output)
  have hrem2 := sum_erase_add univ D.outdeg (mem_univ S.output)
  simp only [output0, Nat.zero_sub, Nat.add_zero] at hrem1 hrem2
  have hs : (∑ x ∈ nonoutput, (D.outdeg x - 1)) + nonoutput.card =
      ∑ x ∈ nonoutput, D.outdeg x := by
    rw [card_eq_sum_ones nonoutput, ← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    have pos := S.everyWireUsed w (ne_of_mem_erase hw)
    simpa using Nat.sub_add_cancel (show 1 ≤ D.outdeg w by omega)
  have hnon : nonoutput.card = N - 1 := by simp [nonoutput]
  unfold excess
  rw [←hrem1, ←hnon, hs, hrem2, totalOut]

def active (_S : D.Sparse) (x : Fin N) : Finset (Fin N) :=
  univ.filter fun w => D.value {x} w = true

theorem active_eq {x w} : w ∈ S.active x ↔ D.value {x} w = true := by
  simp [active]

theorem active_parent {x} (hx : x ∈ D.input) :
    ∀ w ∈ S.active x, w ≠ x → (D.parents w ∩ S.active x).Nonempty := by
  intro w hw hne
  have val := S.active_eq.mp hw
  have hin : w ∉ D.input := by
    intro q
    simpa [D.inputValue _ _ q, hne] using val
  rw [D.gateValue _ _ hin] at val
  cases p : D.isOr w
  · simp [p] at val
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [D.parentsCard _ hin]; decide : 0 < (D.parents w).card)
    exact ⟨v, mem_inter.mpr ⟨hv, S.active_eq.mpr (val _ hv)⟩⟩
  · simp [p] at val
    obtain ⟨v, hv, yes⟩ := val
    exact ⟨v, mem_inter.mpr ⟨hv, S.active_eq.mpr yes⟩⟩

theorem boundary_le_branch_excess {x} (hx : x ∈ D.input) (T : Finset (Fin N))
    (ht : ∀ w ∈ T, 2 ≤ D.outdeg w) :
    (leaving D.parents (S.active x)).card ≤
      1 + (S.active x ∩ T).card + (S.excess - T.card) := by
  classical
  have used : ∀ w ∈ S.active x, 1 ≤ D.outdeg w := by
    intro w hw
    apply S.everyWireUsed
    rintro rfl
    have := S.active_eq.mp hw
    rw [S.singletonFalse _ hx] at this
    contradiction
  have hxact : x ∈ S.active x := by
    simp [active, D.inputValue _ _ hx]
  have general := leaving_le D.parents (S.active x)
    (source := x) hxact (S.active_parent hx) used
  change (leaving D.parents (S.active x)).card ≤
    1 + ∑ w ∈ S.active x, (D.outdeg w - 1) at general
  let fee (w : Fin N) : Nat := if w ∈ T then 1 else 0
  let remainder (w : Fin N) : Nat := D.outdeg w - 1 - fee w
  have split (A : Finset (Fin N)) :
      (∑ w ∈ A, (D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A, remainder w := by
    have pieces (w : Fin N) : D.outdeg w - 1 = fee w + remainder w := by
      by_cases hT : w ∈ T
      · have pos := ht w hT
        simp only [fee, hT, ite_true, remainder]
        omega
      · simp [fee, hT, remainder]
    simp_rw [pieces]
    rw [sum_add_distrib]
    have check : A.filter (fun w => w ∈ T) = A ∩ T := by
      ext w
      simp
    congr 1
    simp only [fee, sum_boole, check, Nat.cast_id]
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
  ∀ z ∈ R, S.Adj w z → S.Adj v z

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
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w) :
    (S.branchReps R).card ≤ S.excess := by
  classical
  let T := S.branchWires R
  have same : T.card = (S.branchReps R).card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
  have paid : T.card ≤ ∑ w ∈ T, (D.outdeg w - 1) := by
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
    refine ⟨v, ?_,rfl⟩
    by_cases e : v = x
    · simp [e]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,hv⟩, dom⟩)
  exact (card_le_card inc).trans (card_image_le.trans ((card_insert_le _ _).trans (by omega)))

theorem branch_compact_capacity {R : Finset (Fin N)} (sub : R ⊆ D.input)
    {v : Fin N} (hv : v ∈ R) :
    (leaving D.parents (S.active v)).card ≤
      2 + (S.dominated R v).card + (S.excess - (S.branchWires R).card) := by
  have hT : ∀ w ∈ S.branchWires R, 2 ≤ D.outdeg w := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hx).2
  have hi := S.boundary_le_branch_excess (sub hv) _ hT
  have hc := S.active_branch_card sub (x := v)
  omega

def needsNewExit (R : Finset (Fin N)) (v : Fin N) : Prop :=
  ∃ p ∈ S.branchReps R, S.Adj v p ∧ ∀ u ∈ S.unbranchNbrs R v, ¬ S.dominates R p u

noncomputable instance decidableNeedsNewExit (R) (v) :
    Decidable (S.needsNewExit R v) := by
  unfold needsNewExit
  infer_instance

theorem branch_exit_requirement {R : Finset (Fin N)} (sub : R ⊆ D.input)
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w)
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
  have found (u : Fin N) (hu : u ∈ U) : ∃ g, D.AndExit u g :=
    S.find_and_exit (sub (parts u hu).1) (parts u hu).2.1
  let ex (u : Fin N) : Fin N := if h : u ∈ U then Classical.choose (found u h) else v
  have hx (u : Fin N) (hu : u ∈ U) : D.AndExit u (ex u) := by
    simp only [ex, dif_pos hu]
    exact Classical.choose_spec (found u hu)
  have hsub : U.image ex ⊆ L := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    have hi := parts u hu
    obtain ⟨off,z,hz,on⟩ := S.single_exit_boundary (sub hi.1) hvI (S.adj_symm hi.2.2) (hx u hu)
    apply mem_leaving_iff.mpr
    refine ⟨?_, z, S.active_eq.mpr on, hz⟩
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
  · rw [if_pos need]
    obtain ⟨p,hp,hvp,hn⟩ := need
    have hpI : p ∈ D.input := sub ((mem_filter.mp hp).1)
    obtain ⟨g,_,off,_,a,ha,b,hb,diff,ona,_,_,onb⟩ := S.first_meet hvI hpI hvp
    have hg : g ∈ L := by
      apply mem_leaving_iff.mpr
      refine ⟨?_, a, S.active_eq.mpr ona, ha⟩
      intro yes
      exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
    have fresh : g ∉ U.image ex := by
      intro same
      obtain ⟨u,hu,eq⟩ := mem_image.mp same
      have exit : D.AndExit u g := eq ▸ hx u hu
      have m := D.exit_parent exit
      rw [parent_pair_of_card ha hb diff, mem_insert, mem_singleton] at m
      have uh := parts u hu
      rcases m with ea | eb
      · have vu : D.value {v} (D.endWire u) = true := ea.symm ▸ ona
        exact S.support_not_adj (sub uh.1) hvI vu (S.adj_symm uh.2.2)
      · have pu : D.value {p} (D.endWire u) = true := eb.symm ▸ onb
        apply (hn _ hu)
        exact fun z _ huz => S.support_dominates (sub uh.1) pu z huz
    have ct := card_le_card (insert_subset hg hsub)
    rw [card_insert_of_notMem fresh, hsame] at ct
    exact ct
  · have facts := card_le_card hsub
    rw [hsame] at facts
    simpa [need] using facts

theorem branch_graph_necessary {R : Finset (Fin N)} (sub : R ⊆ D.input)
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w)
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

end PEqualNP.Outside.Group4LMeta124412

namespace Group4.L124412.Finite

abbrev Matching := List (Nat × Nat)
abbrev Graph := List Nat

def table : Nat := 12658111608

def bitEdge (r c : Nat) : Bool := table.testBit (6*r+c)

def range6 : List Nat := List.range 6

def range12 : List Nat := List.range 12

def matchingExtension (m : Matching) (r c : Nat) : Bool :=
  !bitEdge r c && m.all (fun (p,q) => c != q && (bitEdge p c == bitEdge r q))

def matchingsFrom : Nat → Nat → Matching → List Matching
  | 0, _, m => [m]
  | k+1, r, m =>
    matchingsFrom k (r+1) m ++ range6.flatMap (fun c =>
      if matchingExtension m r c then matchingsFrom k (r+1) (m ++ [(r,c)]) else [])

def matchings : List Matching := matchingsFrom 6 0 []

def maskOf (xs : List Nat) : Nat := xs.foldl (fun acc i => acc ||| (1 <<< i)) 0

def countBits (n w : Nat) : Nat := (List.range n).countP w.testBit

def members (n w : Nat) : List Nat := (List.range n).filter w.testBit

def classes (m : Matching) : List Nat :=
  let paired := m.map (fun (i,j) => (1 <<< i) ||| (1 <<< (6+j)))
  let used := paired.foldl (· ||| ·) 0
  paired ++ ((range12.filter (fun r => !used.testBit r)).map (fun r => 1 <<< r))

def locate (classes : List Nat) (v : Nat) : Nat := (classes.findIdx? (fun s => s.testBit v)).getD 0

def forcedArcs (m : Matching) (label : Bool) : List (Nat × Nat) :=
  let reps := classes m
  range6.flatMap (fun r => range6.filterMap (fun c =>
    if bitEdge r c == label then some (locate reps r,locate reps (6+c)) else none))

def arcMasks (n : Nat) (arcs : List (Nat × Nat)) : Graph :=
  (List.range n).map (fun i => arcs.foldl
    (fun acc (a,b) => if a == i then acc ||| (1 <<< b)
      else if b == i then acc ||| (1 <<< a) else acc) 0)

def forcedGraph (m : Matching) (label : Bool) : Graph :=
  arcMasks (classes m).length (forcedArcs m label)

def full (n : Nat) : Nat := (1 <<< n)-1

def neighborhoods (graph : Graph) (v : Nat) : Nat := graph.getD v 0

def others (n v : Nat) : Nat := full n ^^^ (1 <<< v)

def possibleDominates (g z : Graph) (b r : Nat) : Bool :=
  (neighborhoods g r &&& (neighborhoods z b ||| (1 <<< b))) == 0

def compatibleSpill (g z : Graph) (u : Nat) : Bool :=
  let n := g.length
  (members n u).all fun v =>
    let adjacent := neighborhoods g v
    let h := adjacent &&& u
    countBits n h ≤ 1 && (members n h).all fun w =>
      (members n adjacent).all fun a =>
        (neighborhoods g w &&& (neighborhoods z a ||| (1 <<< a))) == 0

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

def passingU (g z : Graph) (limit : Nat) : List Nat :=
  (List.range (1 <<< g.length)).filter (fun u =>
    (countBits g.length (full g.length ^^^ u) ≤ limit) &&
      compatibleSpill g z u && pays g z u limit)

def possibleMatchings (limit : Nat) : List Matching :=
  matchings.filter fun m => !(passingU (forcedGraph m true) (forcedGraph m false) limit).isEmpty

def extraArcs (g z : Graph) : List (Nat × Nat) :=
  (List.range g.length).flatMap fun i =>
    ((List.range g.length).drop (i+1)).filterMap fun j =>
      if (neighborhoods g i ||| neighborhoods z i).testBit j then none else some (i,j)

def extraMask (n : Nat) (arcs : List (Nat × Nat)) (c : Nat) : Graph :=
  arcMasks n (arcs.zipIdx.filterMap fun (edge,i) => if c.testBit i then some edge else none)

def completions (g z : Graph) : List Graph :=
  let a := extraArcs g z
  (List.range (1 <<< a.length)).map (fun c => g.zipWith (· ||| ·) (extraMask g.length a c))

def complement (g : Graph) : Graph :=
  g.map (fun mask => full g.length ^^^ mask)

def refined (limit : Nat) : List (Matching × Graph × Nat) :=
  (possibleMatchings limit).flatMap fun m =>
    let g := forcedGraph m true
    let z := forcedGraph m false
    (completions g z).flatMap fun graph =>
      (passingU graph (complement graph) limit).map (fun u => (m,graph,u))

end Group4.L124412.Finite

namespace Group4.L124412.Finite

theorem one_shift_test (p q : Nat) : (1 <<< p).testBit q = decide (q = p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

theorem members_mem {n m q : Nat} : q ∈ members n m ↔ q < n ∧ m.testBit q = true := by
  simp [members]

theorem members_count (n m : Nat) : (members n m).length = countBits n m := by
  simp [members, countBits, List.countP_eq_length_filter]

private theorem maskFold_bit (l : List Nat) (i acc : Nat) :
    (l.foldl (fun acc a => acc ||| (1 <<< a)) acc).testBit i =
      (acc.testBit i || decide (i ∈ l)) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, one_shift_test]
    simp [Bool.or_assoc]

theorem maskOf_bit (l : List Nat) (i : Nat) : (maskOf l).testBit i = decide (i ∈ l) := by
  simp [maskOf, maskFold_bit]

private def touch (i acc : Nat) (e : Nat × Nat) : Nat :=
  if e.1 = i then acc ||| (1 <<< e.2) else if e.2 = i then acc ||| (1 <<< e.1) else acc

private def endpoints (i j : Nat) (e : Nat × Nat) : Prop :=
  (e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j)

private instance endpointDecidable (i j : Nat) (e : Nat × Nat) :
    Decidable (endpoints i j e) := by
  unfold endpoints
  infer_instance

private theorem touch_bit (i j acc : Nat) (e : Nat × Nat) :
    (touch i acc e).testBit j = (acc.testBit j || decide (endpoints i j e)) := by
  rcases e with ⟨a,b⟩
  change ((if a=i then acc ||| (1 <<< b) else if b=i then acc ||| (1 <<< a) else acc).testBit j) =
    (acc.testBit j || decide (endpoints i j (a,b)))
  by_cases h₁ : a = i
  · have eq : (j=b) ↔ endpoints i j (a,b) := by
      unfold endpoints
      dsimp
      omega
    rw [if_pos h₁, Nat.testBit_or, one_shift_test, decide_eq_decide.mpr eq]
  · by_cases h₂ : b = i
    · have eq : (j=a) ↔ endpoints i j (a,b) := by
        unfold endpoints
        dsimp
        omega
      rw [if_neg h₁, if_pos h₂, Nat.testBit_or, one_shift_test, decide_eq_decide.mpr eq]
    · have neq : ¬ endpoints i j (a,b) := by
        unfold endpoints
        dsimp
        omega
      simp [h₁,h₂,neq]

private theorem arcs_fold_bit (l : List (Nat × Nat)) (i j acc : Nat) :
    (l.foldl (touch i) acc).testBit j =
      (acc.testBit j || l.any (fun e => decide (endpoints i j e))) := by
  induction l generalizing acc with
  | nil => simp
  | cons e t ih =>
    rw [List.foldl_cons, ih, touch_bit, Bool.or_assoc, List.any_cons]

theorem arcs_testBit {n i j : Nat} (l : List (Nat × Nat)) (h : i < n) :
    (neighborhoods (arcMasks n l) i).testBit j = true ↔
      ∃ e ∈ l, (e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j) := by
  have g : neighborhoods (arcMasks n l) i = l.foldl (touch i) 0 := by
    unfold neighborhoods
    rw [List.getD_eq_getElem _ _ (by simp [arcMasks,h])]
    simp [arcMasks] <;> (congr 1 <;> rfl)
  simp [g, arcs_fold_bit, endpoints]

theorem forcedArcs_mem {m : Matching} {label : Bool} {a b : Nat} :
    (a,b) ∈ forcedArcs m label ↔ ∃ r < 6, ∃ c < 6, bitEdge r c = label ∧
      locate (classes m) r = a ∧ locate (classes m) (6+c) = b := by
  unfold forcedArcs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,hm⟩
    obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hm
    have rr := List.mem_range.mp hr
    have cc := List.mem_range.mp hc
    by_cases h : bitEdge r c = label
    · have ec : locate (classes m) r = a ∧ locate (classes m) (6+c) = b := by
        simpa [h] using he
      exact ⟨r,rr,c,cc,h,ec.1,ec.2⟩
    · simp [h] at he
  · rintro ⟨r,hr,c,hc,h,hea,heb⟩
    refine ⟨r,List.mem_range.mpr hr,?_⟩
    exact List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc,by simp [h,hea,heb]⟩

end Group4.L124412.Finite

namespace Group4.L124412.Finite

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
  | 0, _, _, chosen => [chosen]
  | rem+1, p, skip, chosen =>
    (if canAdd g forbidden p chosen then
      grow g forbidden rem (p+1) skip (chosen ||| (1 <<< p))
    else []) ++
    (if skip = 0 then [] else grow g forbidden rem (p+1) (skip-1) chosen)

def passingFast (g z : Graph) (cap : Nat) : List Nat :=
  (grow g (conflictMasks g z) g.length 0 cap 0).filter (fun u => pays g z u cap)

def possibleFast (cap : Nat) : List Matching :=
  matchings.filter fun m => !(passingFast (forcedGraph m true) (forcedGraph m false) cap).isEmpty

def refinedFast (cap : Nat) : List (Matching × Graph × Nat) :=
  (possibleFast cap).flatMap fun m =>
    (completions (forcedGraph m true) (forcedGraph m false)).flatMap fun graph =>
      (passingFast graph (complement graph) cap).map (fun u => (m,graph,u))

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
  | nil => simp [consume, grow]
  | cons x xs ih =>
    cases x
    · have positive : skip ≠ 0 := by simp at budget; omega
      simp only [List.count_cons_self, List.length_cons] at budget ⊢
      simp only [consume, grow, Bool.false_eq_true, ↓reduceIte, if_neg positive]
      apply List.mem_append_right
      apply ih
      · omega
      · simpa [validSteps] using follows
    · have h : canAdd g bad p chosen = true ∧
          validSteps g bad xs (p+1) (chosen ||| (1 <<< p)) := by
        simpa [validSteps] using follows
      simp only [List.count_cons, Bool.false_eq_true, beq_false, List.length_cons] at budget ⊢
      simp only [consume, grow, ↓reduceIte, if_pos h.1]
      apply List.mem_append_left
      apply ih
      · simpa using budget
      · exact h.2

end Group4.L124412.Finite

namespace Group4.L124412.Finite

theorem and_mask_zero {m : Nat} {l : List Nat}
    (h : ∀ i ∈ l, m.testBit i = false) : m &&& maskOf l = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,maskOf_bit]
  by_cases p : i ∈ l
  · simp [p,h i p]
  · simp [p]

theorem and_mask_single {m : Nat} {l : List Nat} {q : Nat}
    (hq : q ∈ l) (on : m.testBit q = true)
    (unique : ∀ i ∈ l, m.testBit i = true → i=q) :
    m &&& maskOf l = 1 <<< q := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,maskOf_bit,one_shift_test]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨h₁,h₂⟩ => unique i h₂ h₁,fun e => e.symm ▸ ⟨on,hq⟩⟩

theorem canAdd_of_relation (g forbidden : Graph) (p : Nat) (selected : List Nat)
    (compatible : ∀ q ∈ selected, (neighborhoods forbidden p).testBit q = false)
    (oneNbr : ∀ q ∈ selected, ∀ r ∈ selected, arc g p q = true → arc g p r = true → q=r)
    (disconnected : ∀ q ∈ selected, arc g p q = true → ∀ r ∈ selected, arc g q r = false) :
    canAdd g forbidden p (maskOf selected) = true := by
  have noBad := and_mask_zero compatible
  unfold canAdd
  dsimp
  rw [noBad]
  by_cases h : ∃ q ∈ selected, arc g p q = true
  · obtain ⟨q,hq,hx⟩ := h
    have sq := and_mask_single hq hx (fun r hr hy => oneNbr _ hr _ hq hy hx)
    have sg : (1 <<< q : Nat) &&& ((1 <<< q) - 1) = 0 := by
      simp [Nat.shiftLeft_eq]
    have ln : (1 <<< q : Nat).log2 = q := by simp [Nat.shiftLeft_eq, Nat.log2_two_pow]
    have qnone := and_mask_zero (disconnected q hq hx)
    simp [sq,sg,ln,qnone]
  · have zero : neighborhoods g p &&& maskOf selected = 0 := by
      apply and_mask_zero
      intro q hq
      apply Bool.eq_false_iff.mpr
      intro yes
      exact h ⟨q,hq,yes⟩
    simp [zero]

def selectedIndices : Nat → List Bool → List Nat
  | _, [] => []
  | p, b::bs => if b then p :: selectedIndices (p+1) bs else selectedIndices (p+1) bs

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
    · simp [consume,selectedIndices,ih]
    · simp only [consume,selectedIndices,ite_true,← mask_append_single,ih]
      rw [List.append_assoc]
      rfl

theorem valid_selected_steps (g bad : Graph) (bits : List Bool) (p : Nat) (prior : List Nat)
    (R : Nat → Prop) (prev : ∀ q ∈ prior, q < p ∧ R q)
    (future : ∀ q ∈ selectedIndices p bits, R q)
    (can : ∀ r, R r → ∀ known : List Nat, (∀ q ∈ known, q < r ∧ R q) →
      canAdd g bad r (maskOf known) = true) :
    validSteps g bad bits p (maskOf prior) := by
  induction bits generalizing p prior with
  | nil => trivial
  | cons b tail ih =>
    cases b
    · change validSteps g bad tail (p+1) (maskOf prior)
      apply ih
      · intro q hq
        obtain ⟨hq',hRq⟩ := prev q hq
        exact ⟨by omega,hRq⟩
      · exact future
    · change canAdd g bad p (maskOf prior) = true ∧
        validSteps g bad tail (p+1) (maskOf prior ||| (1 <<< p))
      have hp : R p := future p (by simp [selectedIndices])
      refine ⟨can p hp prior prev,?_⟩
      rw [← mask_append_single]
      apply ih
      · intro q hq
        rcases List.mem_append.mp hq with h | h
        · obtain ⟨h0,hR⟩ := prev q h
          exact ⟨by omega,hR⟩
        · obtain rfl := List.mem_singleton.mp h
          exact ⟨Nat.lt_succ_self _,hp⟩
      · exact fun q hq => future q (by simp [selectedIndices,hq])

theorem grow_of_selected (g bad : Graph) (bits : List Bool) (cap : Nat)
    (R : Nat → Prop) (budget : bits.count false ≤ cap)
    (future : ∀ q ∈ selectedIndices 0 bits, R q)
    (can : ∀ p, R p → ∀ prior : List Nat, (∀ q ∈ prior, q < p ∧ R q) →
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
    rw [List.range', List.map_cons, List.filter_cons]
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

theorem maskOf_members {n u : Nat} (outside : ∀ i, n ≤ i → u.testBit i = false) :
    maskOf (members n u) = u := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [maskOf_bit,decide_eq_true_eq,members_mem]
  constructor
  · exact And.right
  · intro h
    by_cases ih : i<n
    · exact ⟨ih,h⟩
    · rw [outside i (Nat.le_of_not_lt ih)] at h
      contradiction

theorem passingFast_of_cap {g z : Graph} {u cap : Nat}
    (outside : ∀ i, g.length ≤ i → u.testBit i = false)
    (budget : countBits g.length (full g.length ^^^ u) ≤ cap)
    (can : ∀ p, p < g.length → u.testBit p = true →
      ∀ known : List Nat, (∀ q ∈ known, q < p ∧ q < g.length ∧ u.testBit q = true) →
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
  have selection : ∀ q ∈ selectedIndices 0 bs, q<n ∧ u.testBit q = true := by
    intro q hq
    rw [hselected] at hq
    exact members_mem.mp hq
  have h := grow_of_selected g (conflictMasks g z) bs cap
    (fun q => q<n ∧ u.testBit q = true) hfuel selection
    (fun p hp known prev => can p hp.1 hp.2 known prev)
  have length : bs.length = g.length := by simp [bs,n]
  rw [hselected,maskOf_members outside,length] at h
  exact List.mem_filter.mpr ⟨h,payment⟩

end Group4.L124412.Finite

namespace Group4.L124412.Finite

theorem pairConflict_false {g z : Graph} {p q : Nat}
    (rowBound : ∀ j, g.length ≤ j → arc g q j = false)
    (compatible : arc g p q = true →
      ∀ a b, a < g.length → b < g.length →
        arc g p a = true → arc g q b = true → arc z a b = false ∧ a ≠ b) :
    pairConflict g z p q = false := by
  by_cases hit : arc g p q = true
  · have all :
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
      · by_cases onB : arc g q b = true
        · obtain ⟨off,ne⟩ := compatible hit a b hr hb onA onB
          have bne : b ≠ a := fun e => ne e.symm
          simp [show (neighborhoods z a).testBit b = false from off, bne]
        · have no : (neighborhoods g q).testBit b = false := Bool.eq_false_iff.mpr onB
          simp [no]
      · have no : (neighborhoods g q).testBit b = false := rowBound b (Nat.le_of_not_lt hb)
        simp [no]
    unfold pairConflict
    rw [hit,all]
    rfl
  · have no := Bool.eq_false_iff.mpr hit
    simp [pairConflict,no]

theorem conflict_mask_bit_false {g z : Graph} {p q : Nat} (hp : p < g.length)
    (h1 : pairConflict g z p q = false) (h2 : pairConflict g z q p = false) :
    (neighborhoods (conflictMasks g z) p).testBit q = false := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by simp [conflictMasks,hp])]
  simp [conflictMasks,maskOf_bit,h1,h2]

end Group4.L124412.Finite

namespace Group4.L124412.Finite

theorem possibleDominates_relax {g z G Z : Graph}
    (keptTrue : ∀ a b, arc g a b = true → arc G a b = true)
    (keptFalse : ∀ a b, arc z a b = true → arc Z a b = true)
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
  rw [← Nat.testBit_or, ← Nat.testBit_and, final, Nat.zero_testBit] at truth
  contradiction

theorem members_nodup (n mask : Nat) : (members n mask).Nodup :=
  (List.nodup_range (n := n)).filter _

theorem pays_relax {g z G Z : Graph} (same : g.length = G.length)
    (keptTrue : ∀ a b, arc g a b = true → arc G a b = true)
    (keptFalse : ∀ a b, arc z a b = true → arc Z a b = true)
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
    · have memEq : ∀ a ∈ D, a ∈ d := by
        have inc : d.toFinset ⊆ D.toFinset := fun a h =>
          List.mem_toFinset.mpr (ds (List.mem_toFinset.mp h))
        have card : D.toFinset.card ≤ d.toFinset.card := by
          rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup bigNodup,eq]
        have eqF := Finset.eq_of_subset_of_card_le inc card
        intro a ha
        rw [← List.mem_toFinset, eqF]
        exact List.mem_toFinset.mpr ha
      by_cases fresh : extra g z d = true
      · obtain ⟨w,hw,yes⟩ := List.any_eq_true.mp fresh
        have new : extra G Z D = true := List.any_eq_true.mpr ⟨w,adjSubset b hw,by
          apply List.all_eq_true.mpr
          intro j hj
          have no := List.all_eq_true.mp yes j (memEq j hj)
          cases e : possibleDominates G Z w j
          · rfl
          · have := possibleDominates_relax keptTrue keptFalse e
            simp [this] at no⟩
        simp [eq,fresh,new]
      · simp [eq,fresh]
    · have lt : d.length < D.length := by omega
      split_ifs <;> omega
  change (D.length + (if extra G Z D then 1 else 0) ≤ 2+(cap-bCount)+P.length) at bv
  apply decide_eq_true
  change (d.length + (if extra g z d then 1 else 0) ≤ 2+(cap-bCount)+p.length)
  omega

end Group4.L124412.Finite

namespace PEqualNP.Outside.Group4LMeta124412

open Finset OrderedCircuit
open Group4.L124412.Finite

structure Numbered {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (n : Nat) where
  classWire : Fin n → Fin N
  classWire_raw : ∀ q, classWire q ∈ D.input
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
  List.ofFn fun v : K.Class => maskOf (K.neighbors v)

set_option maxHeartbeats 1500000 in
theorem graph_length : K.actualGraph.length = n := by
  simp [actualGraph]

set_option maxHeartbeats 1500000 in
theorem graph_bit (v w : K.Class) :
    (neighborhoods K.actualGraph v.val).testBit w.val = true ↔ K.classAdj v w := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by rw [K.graph_length]; exact v.isLt)]
  simp only [actualGraph, List.getElem_ofFn, maskOf_bit, decide_eq_true_eq]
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
  simp only [unbranchMask, maskOf_bit, decide_eq_true_eq]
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
theorem count_class_predicate (mask : Nat) (pred : Fin N → Prop) [DecidablePred pred]
    (spec : ∀ v : K.Class, mask.testBit v.val = true ↔ pred (K.classWire v)) :
    countBits n mask = (K.classBank.filter pred).card := by
  let chosen : Finset (Fin n) := univ.filter fun v => pred (K.classWire v)
  let integers := members n mask
  have equalFirst : integers.toFinset = chosen.image Fin.val := by
    ext w
    rw [List.mem_toFinset, mem_image]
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
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,rfl⟩,(mem_filter.mp hv).2⟩
    · rintro ⟨⟨v,rfl⟩,h⟩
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
    simp [full, Nat.shiftLeft_eq, v.isLt]
  rw [Nat.testBit_xor, hi, Bool.true_xor]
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
private theorem full_bit {n j : Nat} (h : j<n) : (full n).testBit j = true := by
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
  · exact hx
  · simp [hx]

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
private theorem actual_possible_iff (v r : K.Class) :
    possibleDominates K.actualGraph (complement K.actualGraph) v.val r.val = true ↔
      S.dominates K.classBank (K.classWire v) (K.classWire r) := by
  unfold possibleDominates
  rw [beq_iff_eq]
  constructor
  · intro e q hq hrq
    obtain ⟨w,_,rfl⟩ := mem_image.mp hq
    have yes := (K.graph_bit r w).mpr hrq
    have bad := congrArg (fun x : Nat => x.testBit w.val) e
    rw [Nat.testBit_and, Nat.testBit_or, yes, Bool.true_and, Nat.zero_testBit] at bad
    have off := (Bool.or_eq_false_iff.mp bad).1
    by_contra ne
    exact Bool.false_ne_true (off.symm.trans ((K.complement_graph_bit v w).mpr ne))
  · intro condition
    apply Nat.eq_of_testBit_eq
    intro w
    simp only [Nat.testBit_and,Nat.testBit_or,one_shift_test,Nat.zero_testBit]
    by_cases inScope : w < n
    · let q : K.Class := ⟨w,inScope⟩
      by_cases hit : K.classAdj r q
      · have h := condition _ (mem_image_of_mem _ (mem_univ q)) hit
        have no : (neighborhoods (complement K.actualGraph) v.val).testBit w = false :=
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
private theorem count_of_nodup (l : List Nat) (nodup : l.Nodup)
    {n : Nat} (scope : ∀ w ∈ l, w<n) : countBits n (maskOf l) = l.length := by
  let p := members n (maskOf l)
  have eq : ∀ w, w ∈ p ↔ w ∈ l := by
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
private theorem demand_count (v : K.Class) :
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
private theorem other_bit (v w : K.Class) :
    (others n v.val).testBit w.val = true ↔ w ≠ v := by
  have hi := full_bit w.isLt
  unfold others
  rw [Nat.testBit_xor,hi,Bool.true_xor,one_shift_test]
  by_cases h : w = v
  · simp [h]
  · have h' : w.val ≠ v.val := fun e => h (Fin.ext e)
    simp [h,h']

set_option maxHeartbeats 1500000 in
private theorem peer_count (v : K.Class) (b : Nat)
    (branch : ∀ w : K.Class, b.testBit w.val = true ↔ S.Branch (K.classWire w)) :
    ((members n (b &&& others n v.val)).filter
      (possibleDominates K.actualGraph (complement K.actualGraph) v.val)).length =
      (S.dominated K.classBank (K.classWire v)).card := by
  let list := (members n (b &&& others n v.val)).filter
    (possibleDominates K.actualGraph (complement K.actualGraph) v.val)
  have nd : list.Nodup := ((List.nodup_range (n := n)).filter _).filter _
  have scope : ∀ w ∈ list, w<n := fun w h => (members_mem.mp (List.mem_filter.mp h).1).1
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
    · simp [h,extra_necessary h]
    · simp [h]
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
private theorem class_unbranch_unique {v w r : K.Class}
    (hv : ¬ S.Branch (K.classWire v))
    (hw : ¬ S.Branch (K.classWire w))
    (hr : ¬ S.Branch (K.classWire r))
    (hvw : K.classAdj v w) (hvr : K.classAdj v r) : w = r := by
  obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv
  obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw
  obtain ⟨_,rg⟩ := S.find_and_exit (K.classWire_raw r) hr
  apply K.classWire_end_injective
  exact S.unbranch_neighbors_same_end
    (K.classWire_raw v) (K.classWire_raw w) (K.classWire_raw r) hvw hvr vg wg rg

set_option maxHeartbeats 1500000 in
private theorem class_unbranch_cross {v w : K.Class}
    (hv : ¬ S.Branch (K.classWire v))
    (hw : ¬ S.Branch (K.classWire w))
    (hvw : K.classAdj v w) {a b : K.Class}
    (hva : K.classAdj v a) (hwb : K.classAdj w b) : K.classAdj a b := by
  obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv
  obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw
  exact S.unbranch_neighbors_cross (K.classWire_raw v) (K.classWire_raw w)
    hvw vg wg (K.classWire_raw a) (K.classWire_raw b) hva hwb

set_option maxHeartbeats 1500000 in
theorem passing_of_arcs {g z : Graph} (width : g.length = n)
    (outside : ∀ (v : K.Class) j, g.length ≤ j → arc g v.val j = false)
    (on : ∀ v w : K.Class, arc g v.val w.val = true → K.classAdj v w)
    (off : ∀ v w : K.Class, arc z v.val w.val = true → ¬ K.classAdj v w)
    {cap : Nat} (bound : S.excess ≤ cap) (payment : pays g z K.unbranchMask cap = true) :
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
    · intro q hq
      exact conflict_mask_bit_false hp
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

set_option maxHeartbeats 1500000 in
theorem actual_passing {cap : Nat} (bound : S.excess ≤ cap) :
    K.unbranchMask ∈ passingFast K.actualGraph (complement K.actualGraph) cap := by
  apply K.passing_of_arcs K.graph_length _ _ _ bound (K.actual_pays bound)
  · intro v j hj
    rw [K.graph_length] at hj
    exact K.graph_off_scope v j hj
  · intro v w h
    exact (K.graph_bit v w).mp h
  · intro v w h
    exact (K.complement_graph_bit v w).mp h

end Numbered

end PEqualNP.Outside.Group4LMeta124412

namespace Group4.L124536

open PEqualNP.Outside.Group4LMeta124412
open Group4.L124412.Finite (Matching Graph locate arcMasks neighborhoods arcs_testBit
  arc passingFast conflictMasks pays_relax complement)
open Finset

def table : Nat := 17686753863

def bitEdge (r c : Nat) : Bool := table.testBit (6*r+c)

def range6 : List Nat := List.range 6

def range12 : List Nat := List.range 12

def matchingExtension (m : Matching) (r c : Nat) : Bool :=
  !bitEdge r c && m.all (fun (p,q) => c != q && (bitEdge p c == bitEdge r q))

def matchingsFrom : Nat → Nat → Matching → List Matching
  | 0, _, m => [m]
  | k+1, r, m =>
    matchingsFrom k (r+1) m ++ range6.flatMap (fun c =>
      if matchingExtension m r c then matchingsFrom k (r+1) (m ++ [(r,c)]) else [])

def matchings : List Matching := matchingsFrom 6 0 []

def classes (m : Matching) : List Nat :=
  let paired := m.map (fun (i,j) => (1 <<< i) ||| (1 <<< (6+j)))
  let used := paired.foldl (· ||| ·) 0
  paired ++ ((range12.filter (fun r => !used.testBit r)).map (fun r => 1 <<< r))

def forcedArcs (m : Matching) (label : Bool) : List (Nat × Nat) :=
  let reps := classes m
  range6.flatMap (fun r => range6.filterMap (fun c =>
    if bitEdge r c == label then some (locate reps r,locate reps (6+c)) else none))

def forcedGraph (m : Matching) (label : Bool) : Graph :=
  arcMasks (classes m).length (forcedArcs m label)

def possible (cap : Nat) : List Matching :=
  matchings.filter fun m => !(passingFast (forcedGraph m true) (forcedGraph m false) cap).isEmpty

def compatiblePair (left right : Nat × Nat) : Prop :=
  right.2 ≠ left.2 ∧ bitEdge left.1 right.2 = bitEdge right.1 left.2

def ready (lo span : Nat) (past future : Matching) : Prop :=
  (∀ a ∈ future, lo ≤ a.1 ∧ a.1 < lo + span ∧ a.2 < 6 ∧ bitEdge a.1 a.2 = false) ∧
  future.Pairwise (fun a b => a.1 < b.1 ∧ compatiblePair a b) ∧
  ∀ a ∈ past, ∀ b ∈ future, compatiblePair a b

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
    rcases future with _ | ⟨head, tail⟩
    · rw [matchingsFrom]
      apply List.mem_append_left
      exact ih (lo+1) past [] (by simp [ready])
    · have headSpec := valid.1 head (by simp)
      have split := List.pairwise_cons.mp valid.2.1
      by_cases atHead : head.1 = lo
      · rw [matchingsFrom]
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨head.2, List.mem_range.mpr headSpec.2.2.1,?_⟩
        have oldCompatible := fun a m => valid.2.2 a m head (by simp)
        have good : matchingExtension past lo head.2 = true := by
          simp only [matchingExtension, Bool.and_eq_true]
          refine ⟨by simpa [← atHead] using headSpec.2.2.2,?_⟩
          apply List.all_eq_true.mpr
          intro a m
          obtain ⟨ne,eq⟩ := oldCompatible a m
          simpa [Bool.and_eq_true, ← atHead] using And.intro ne eq
        rw [if_pos good]
        have entry : (lo,head.2) = head := by exact Prod.ext atHead.symm rfl
        rw [entry]
        change (past ++ ([head] ++ tail)) ∈ matchingsFrom span (lo+1) (past ++ [head])
        rw [← List.append_assoc]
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
      · rw [matchingsFrom]
        apply List.mem_append_left
        apply ih (lo+1) past (head :: tail)
        refine ⟨?_,valid.2⟩
        intro b mb
        have h := valid.1 b mb
        have bottom : lo+1 ≤ b.1 := by
          rcases List.mem_cons.mp mb with rfl | ht
          · omega
          · have strict := (split.1 b ht).1
            omega
        exact ⟨bottom,by omega,h.2.2⟩

theorem allMatchings {pairs : Matching} (valid : ready 0 6 [] pairs) : pairs ∈ matchings := by
  simpa [matchings] using matchingsFrom_complete 6 0 [] pairs valid

def representativeIndex (m : Matching) (q : Nat) : Nat :=
  (range12.find? (fun x => locate (classes m) x == q)).getD 0

def listedTogether (m : Matching) (v w : Nat) : Bool :=
  v == w || m.any fun p => (v == p.1 && w == 6+p.2) || (w == p.1 && v == 6+p.2)

private def classCheck (m : Matching) : Bool :=
  (range12.all fun v => decide (locate (classes m) v < (classes m).length)) &&
  (range12.all fun v => range12.all fun w =>
    (locate (classes m) v == locate (classes m) w) == listedTogether m v w) &&
  ((List.range (classes m).length).all fun q =>
    decide (representativeIndex m q < 12) &&
      (locate (classes m) (representativeIndex m q) == q))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem classes_certified : matchings.all classCheck = true := by
  decide +kernel

private theorem checked {m : Matching} (hm : m ∈ matchings) : classCheck m = true :=
  List.all_eq_true.mp classes_certified m hm

theorem class_index_lt {m : Matching} (hm : m ∈ matchings) {v : Nat} (hv : v < 12) :
    locate (classes m) v < (classes m).length := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).1
  exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_range.mpr hv))

theorem class_index_eq {m : Matching} (hm : m ∈ matchings) {v w : Nat}
    (hv : v < 12) (hw : w < 12) :
    locate (classes m) v = locate (classes m) w ↔
      v = w ∨ ∃ p ∈ m, (v = p.1 ∧ w = 6+p.2) ∨ (w = p.1 ∧ v = 6+p.2) := by
  have h₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).2
  have h₂ := List.all_eq_true.mp (List.all_eq_true.mp h₁ v (List.mem_range.mpr hv)) w
    (List.mem_range.mpr hw)
  have h := beq_iff_eq.mp h₂
  calc
    _ ↔ ((locate (classes m) v == locate (classes m) w) = true) := beq_iff_eq.symm
    _ ↔ _ := by rw [h]; simp [listedTogether, Bool.and_eq_true]

theorem representative_index_spec {m : Matching} (hm : m ∈ matchings) {q : Nat}
    (hq : q < (classes m).length) :
    representativeIndex m q < 12 ∧ locate (classes m) (representativeIndex m q) = q := by
  have h₁ := (Bool.and_eq_true_iff.mp (checked hm)).2
  have h₂ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁ q (List.mem_range.mpr hq))
  exact ⟨of_decide_eq_true h₂.1, beq_iff_eq.mp h₂.2⟩

theorem forcedArcs_mem {m : Matching} {label : Bool} {a b : Nat} :
    (a,b) ∈ forcedArcs m label ↔ ∃ r < 6, ∃ c < 6, bitEdge r c = label ∧
      locate (classes m) r = a ∧ locate (classes m) (6+c) = b := by
  unfold forcedArcs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,hm⟩
    obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hm
    have rr := List.mem_range.mp hr
    have cc := List.mem_range.mp hc
    by_cases h : bitEdge r c = label
    · have ec : locate (classes m) r = a ∧ locate (classes m) (6+c) = b := by
        simpa [h] using he
      exact ⟨r,rr,c,cc,h,ec.1,ec.2⟩
    · simp [h] at he
  · rintro ⟨r,hr,c,hc,h,hea,heb⟩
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
  obtain ⟨⟨a,b⟩, he, side⟩ := (arcs_testBit (forcedArcs m label) hi).mp on
  obtain ⟨r,hr,c,hc,_,ea,eb⟩ := forcedArcs_mem.mp he
  rcases side with ⟨_,x⟩ | ⟨_,x⟩
  · change b = j at x
    have idx : locate (classes m) (6+c) < (classes m).length :=
      class_index_lt hm (by omega)
    rw [eb,x] at idx
    omega
  · change a = j at x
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
  exact if h : ∃ c, left r = right c then some (Classical.choose h) else none

private noncomputable def entryFromEnds (left : Fin 6 → α) (right : Fin 6 → α) (r : Fin 6) : Option (Nat × Nat) :=
  (mateInEnds left right r).map fun c => (r.val,c.val)

noncomputable def matchingFromEnds (left : Fin 6 → α) (right : Fin 6 → α) : Matching :=
  (List.finRange 6).filterMap (entryFromEnds left right)

private theorem mate_sound {left : Fin 6 → α} {right : Fin 6 → α} {r c}
    (h : mateInEnds left right r = some c) : left r = right c := by
  unfold mateInEnds at h
  split_ifs at h with has
  · have eq := Option.some.inj h
    rw [←eq]
    exact Classical.choose_spec has

private theorem mate_complete {left : Fin 6 → α} {right : Fin 6 → α} {r c}
    (inj : Function.Injective right) (eq : left r = right c) :
    mateInEnds left right r = some c := by
  have has : ∃ c', left r = right c' := ⟨c,eq⟩
  unfold mateInEnds
  rw [dif_pos has]
  exact congrArg some (inj ((Classical.choose_spec has).symm.trans eq))

private theorem entry_sound {left : Fin 6 → α} {right : Fin 6 → α} {r p}
    (h : entryFromEnds left right r = some p) :
    ∃ c : Fin 6, p = (r.val,c.val) ∧ left r = right c := by
  cases eq : mateInEnds left right r with
  | none => simp [entryFromEnds, eq] at h
  | some c =>
    have pe : (r.val,c.val) = p := by simpa [entryFromEnds, eq] using h
    exact ⟨c,pe.symm,mate_sound eq⟩

theorem matching_mem_iff {left : Fin 6 → α} {right : Fin 6 → α} (inj : Function.Injective right)
    (r : Fin 6) (c : Fin 6) : (r.val,c.val) ∈ matchingFromEnds left right ↔ left r = right c := by
  constructor
  · intro h
    obtain ⟨r',_,hr⟩ := List.mem_filterMap.mp h
    obtain ⟨c',indices,eq⟩ := entry_sound hr
    have rr : r = r' := Fin.ext (congrArg Prod.fst indices)
    have cc : c = c' := Fin.ext (congrArg Prod.snd indices)
    simpa [rr,cc] using eq
  · intro h
    apply List.mem_filterMap.mpr
    refine ⟨r, by simp, ?_⟩
    simp [entryFromEnds, mate_complete inj h]

theorem matching_ready {left : Fin 6 → α} {right : Fin 6 → α}
    (rowInj : Function.Injective left)
    (zero : ∀ r c, left r = right c → bitEdge r.val c.val = false)
    (cross : ∀ r r' c c', left r = right c → left r' = right c' →
      bitEdge r.val c'.val = bitEdge r'.val c.val) :
    ready 0 6 [] (matchingFromEnds left right) := by
  refine ⟨?_,?_,by simp⟩
  · intro p hp
    obtain ⟨r,_,ok⟩ := List.mem_filterMap.mp hp
    obtain ⟨c,rfl,eq⟩ := entry_sound ok
    exact ⟨Nat.zero_le _, by simpa using r.isLt, c.isLt, zero _ _ eq⟩
  · unfold matchingFromEnds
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
variable (leftInput : ∀ r, left r ∈ D.input) (rightInput : ∀ c, right c ∈ D.input)
variable (agreesPairs : ∀ r c, S.Adj (left r) (right c) ↔ bitEdge r.val c.val = true)

private theorem rows_distinct :
    ∀ r r' : Fin 6, r ≠ r' → ∃ c : Fin 6, bitEdge r.val c.val ≠ bitEdge r'.val c.val := by
  decide +kernel

private theorem cols_distinct :
    ∀ c c' : Fin 6, c ≠ c' → ∃ r : Fin 6, bitEdge r.val c.val ≠ bitEdge r.val c'.val := by
  decide +kernel

include leftInput agreesPairs in
theorem end_rows_injective : Function.Injective (D.endWire ∘ left) := by
  intro r r' same
  by_contra ne
  obtain ⟨c, bad⟩ := rows_distinct r r' ne
  apply bad
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c, ← agreesPairs r' c]
  exact S.same_end_twins (leftInput r) (leftInput r') same (right c)

include rightInput agreesPairs in
theorem end_cols_injective : Function.Injective (D.endWire ∘ right) := by
  intro c c' same
  by_contra ne
  obtain ⟨r, bad⟩ := cols_distinct c c' ne
  apply bad
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c, ← agreesPairs r c']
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
  rw [← agreesPairs r c', ← agreesPairs r' c]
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
  wire_input : ∀ v, wire v ∈ D.input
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

private theorem row_of_raw (v : Fin 12) (hv : v.val < 6) :
    v = Fin.castAdd 6 (⟨v.val,hv⟩ : Fin 6) := Fin.ext rfl

private theorem col_of_raw (v : Fin 12) (hv : ¬ v.val < 6) :
    v = Fin.natAdd 6 (⟨v.val-6,by have := v.isLt; omega⟩ : Fin 6) := by
  apply Fin.ext
  simp
  omega

theorem endpoints_same_raw_iff (v w : Fin 12) :
    D.endWire (K.wire v) = D.endWire (K.wire w) ↔
      v = w ∨ ∃ p ∈ K.matching,
        (v.val = p.1 ∧ w.val = 6+p.2) ∨ (w.val = p.1 ∧ v.val = 6+p.2) := by
  constructor
  · intro eq
    by_cases vR : v.val < 6 <;> by_cases wR : w.val < 6
    · left
      rw [row_of_raw v vR, row_of_raw w wR] at eq
      apply Fin.ext
      exact congrArg (fun q : Fin 6 => q.val) (K.endpoints_rows_injective eq)
    · right
      rw [row_of_raw v vR, col_of_raw w wR] at eq
      have hw := w.isLt
      have yes := (K.matching_mem ⟨v.val,vR⟩ ⟨w.val-6,by omega⟩).mpr eq
      exact ⟨(v.val,w.val-6),yes,Or.inl ⟨rfl,by omega⟩⟩
    · right
      rw [col_of_raw v vR, row_of_raw w wR] at eq
      have hv := v.isLt
      have yes := (K.matching_mem ⟨w.val,wR⟩ ⟨v.val-6,by omega⟩).mpr eq.symm
      exact ⟨(w.val,v.val-6),yes,Or.inr ⟨rfl,by omega⟩⟩
    · left
      rw [col_of_raw v vR, col_of_raw w wR] at eq
      have h : v.val - 6 = w.val - 6 := congrArg Fin.val (K.endpoints_cols_injective eq)
      exact Fin.ext (by omega)
  · rintro (rfl | ⟨p,hp,hpair⟩)
    · rfl
    · obtain ⟨_,pr,pc,_⟩ := K.matching_ready.1 p hp
      let r : Fin 6 := ⟨p.1, by simpa using pr⟩
      let c : Fin 6 := ⟨p.2, pc⟩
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
  rw [K.endpoints_same_raw_iff, class_index_eq K.matching_listed v.isLt w.isLt]
  simp only [Fin.ext_iff]

abbrev Class := Fin (classes K.matching).length

noncomputable def classIndex (v : Fin 12) : K.Class :=
  ⟨locate (classes K.matching) v.val, class_index_lt K.matching_listed v.isLt⟩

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
    rwa [K.classIndex_raw, K.classIndex_raw] at idx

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
  · change a = v.val at x
    change b = w.val at y
    rwa [x,y] at ev
  · change b = v.val at x
    change a = w.val at y
    rw [x,y] at ev
    apply Bool.eq_iff_iff.mpr
    rw [← ev, K.numbered.graph_bit, K.numbered.graph_bit]
    exact K.numbered.class_adj_symm _ _

theorem forced_passing {cap : Nat} (bound : S.excess ≤ cap) :
    K.numbered.unbranchMask ∈ passingFast (forcedGraph K.matching true) (forcedGraph K.matching false) cap := by
  have width := forcedGraph_length K.matching true
  have htrue : ∀ a b, arc (forcedGraph K.matching true) a b = true →
      arc K.numbered.actualGraph a b = true := by
    intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    exact K.forced_arc_correct (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) h
  have hfalse : ∀ a b, arc (forcedGraph K.matching false) a b = true →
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
  · intro v j hj
    rw [width] at hj
    exact forcedGraph_outside K.matching_listed v.isLt hj
  · intro v w h
    exact (K.numbered.graph_bit v w).mp (htrue _ _ h)
  · intro v w h
    exact (K.numbered.complement_graph_bit v w).mp (hfalse _ _ h)

end Realization

end Group4.L124536

namespace Group4.L124536

open PEqualNP.Outside.Group4LMeta124412 OrderedCircuit
open Group4.L124412.Finite

def Extends {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Numbered S n)
    (g z : Graph) : Prop :=
  g.length = n ∧ z.length = n ∧
  (∀ i j, arc g i j = true → arc K.actualGraph i j = true) ∧
  (∀ i j, arc z i j = true → arc (complement K.actualGraph) i j = true)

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

private theorem classExit_unique (K : Numbered S n) {v w r : Fin n}
    (hv : ¬ S.Branch (K.classWire v)) (hw : ¬ S.Branch (K.classWire w))
    (hr : ¬ S.Branch (K.classWire r)) (hvw : K.classAdj v w) (hvr : K.classAdj v r) :
    w = r := by
  obtain ⟨_, vg⟩ := S.find_and_exit (K.classWire_raw v) hv
  obtain ⟨_, wg⟩ := S.find_and_exit (K.classWire_raw w) hw
  obtain ⟨_, rg⟩ := S.find_and_exit (K.classWire_raw r) hr
  apply K.classWire_end_injective
  exact S.unbranch_neighbors_same_end (K.classWire_raw v) (K.classWire_raw w)
    (K.classWire_raw r) hvw hvr vg wg rg

private theorem classExit_cross (K : Numbered S n) {v w a b : Fin n}
    (hv : ¬ S.Branch (K.classWire v)) (hw : ¬ S.Branch (K.classWire w))
    (hvw : K.classAdj v w) (hva : K.classAdj v a) (hwb : K.classAdj w b) :
    K.classAdj a b := by
  obtain ⟨_, vg⟩ := S.find_and_exit (K.classWire_raw v) hv
  obtain ⟨_, wg⟩ := S.find_and_exit (K.classWire_raw w) hw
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
  obtain ⟨ha, ua⟩ := members_mem.mp ha
  let A : Fin n := ⟨a,fit.1 ▸ ha⟩
  have AUn := (K.unbranch_mask_bit A).mp ua
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨hb, ub⟩ := members_mem.mp hb
  let B : Fin n := ⟨b,fit.1 ▸ hb⟩
  have BUn := (K.unbranch_mask_bit B).mp ub
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rw [Bool.not_eq_true']
    apply pairConflict_false (fit.outside B)
    intro hit i j hi hj hai hbj
    let I : Fin n := ⟨i,fit.1 ▸ hi⟩
    let J : Fin n := ⟨j,fit.1 ▸ hj⟩
    have cross := classExit_cross K AUn BUn (fit.on A B hit) (fit.on A I hai) (fit.on B J hbj)
    constructor
    · exact Bool.eq_false_iff.mpr fun off => fit.off I J off cross
    · intro same
      have eq : I = J := Fin.ext same
      exact K.not_class_loop J (eq ▸ cross)
  · by_cases hit : arc g a b = true
    · simp only [hit,Bool.not_true,Bool.false_or]
      apply List.all_eq_true.mpr
      intro c hc
      obtain ⟨hc, uc⟩ := members_mem.mp hc
      let C : Fin n := ⟨c,fit.1 ▸ hc⟩
      have CUn := (K.unbranch_mask_bit C).mp uc
      by_cases other : arc g a c = true
      · have same := classExit_unique K AUn BUn CUn (fit.on A B hit) (fit.on A C other)
        have eq : c = b := congrArg Fin.val same.symm
        simp [other, eq]
      · simp [Bool.eq_false_iff.mpr other]
    · simp [Bool.eq_false_iff.mpr hit]

def addEdge (g : Graph) (a b : Nat) : Graph :=
  g.zipWith (· ||| ·) (arcMasks g.length [(a,b)])

@[simp] theorem addEdge_length (g : Graph) (a b : Nat) :
    (addEdge g a b).length = g.length := by
  simp [addEdge,arcMasks]

private theorem arc_add_cases {a b i j : Nat} (hit : arc (addEdge g a b) i j = true) :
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
    rw [List.getD_eq_getElem _ _ (by simp [len, domain]), List.getElem_zipWith,
      Nat.testBit_or, Bool.or_eq_true] at hit
    rwa [List.getD_eq_getElem _ _ domain, List.getD_eq_getElem _ _ (by simpa [len] using domain)]
  rcases bit with yes | added
  · exact Or.inl yes
  · have ⟨e, mem, same⟩ := (arcs_testBit [(a,b)] domain).mp added
    obtain rfl := List.mem_singleton.mp mem
    exact Or.inr (same.imp (fun p => ⟨p.1.symm,p.2.symm⟩)
      (fun p => ⟨p.1.symm,p.2.symm⟩))

theorem Extends.split (fit : Extends K g z) {a b : Nat} (ha : a < g.length) (hb : b < g.length) :
    Extends K g (addEdge z a b) ∨ Extends K (addEdge g a b) z := by
  let A : Fin n := ⟨a,fit.1 ▸ ha⟩
  let B : Fin n := ⟨b,fit.1 ▸ hb⟩
  by_cases e : K.classAdj A B
  · apply Or.inr
    refine ⟨by simp [fit.1],fit.2.1,?_,fit.2.2.2⟩
    intro i j h
    rcases arc_add_cases h with yes | ⟨hia,hjb⟩ | ⟨hib,hja⟩
    · exact fit.2.2.1 _ _ yes
    · rw [hia,hjb]
      exact (K.graph_bit A B).mpr e
    · rw [hib,hja]
      exact (K.graph_bit B A).mpr ((K.class_adj_symm _ _).mp e)
  · apply Or.inl
    refine ⟨fit.1,by simp [fit.2.1],fit.2.2.1,?_⟩
    intro i j h
    rcases arc_add_cases h with no | ⟨hia,hjb⟩ | ⟨hib,hja⟩
    · exact fit.2.2.2 _ _ no
    · rw [hia,hjb]
      exact (K.complement_graph_bit A B).mpr e
    · rw [hib,hja]
      exact (K.complement_graph_bit B A).mpr (fun h' => e ((K.class_adj_symm _ _).mp h'))

end PartialGraph

inductive Refutation where
  | blocked
  | split (a b : Nat) (negative positive : Refutation)

def Refutation.check (g z : Graph) (u : Nat) : Refutation → Bool
  | .blocked => !(singleSpill g z u && pays g z u 4)
  | .split a b no yes =>
    decide (a < g.length ∧ b < g.length) &&
      (no.check g (addEdge z a b) u && yes.check (addEdge g a b) z u)

theorem Refutation.sound {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} (bound : S.excess ≤ 4) (tree : Refutation) {g z : Graph}
    (fit : Extends K g z) (h : Refutation.check g z K.unbranchMask tree = true) : False := by
  induction tree generalizing g z with
  | blocked =>
    simp [Refutation.check,fit.spill,fit.payment bound] at h
  | split a b no yes noSound yesSound =>
    simp only [Refutation.check,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases fit.split h.1.1 h.1.2 with left | right
    · exact noSound left h.2.1
    · exact yesSound right h.2.2

theorem Realization.extends_forced {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) : Extends K.numbered (forcedGraph K.matching true)
      (forcedGraph K.matching false) := by
  refine ⟨forcedGraph_length _ _,forcedGraph_length _ _,?_,?_⟩
  · intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    exact K.forced_arc_correct (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) h
  · intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    let v : K.Class := ⟨a,ha⟩
    let w : K.Class := ⟨b,hb⟩
    apply (K.numbered.complement_graph_bit v w).mpr
    intro adj
    have no := K.forced_arc_correct (v := v) (w := w) h
    have yes := (K.numbered.graph_bit v w).mpr adj
    rw [no] at yes
    contradiction

end Group4.L124536

namespace Group4.L124536

open PEqualNP.Outside.Group4LMeta124412
open Group4.L124412.Finite

def fullyLabeled (g z : Graph) : Bool :=
  (List.range g.length).all fun a =>
    (List.range g.length).all fun b => a == b || arc g a b || arc z a b

theorem Extends.exact_graph {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (complete : fullyLabeled g z = true) : K.actualGraph = g := by
  have width := fit.1.trans K.graph_length.symm
  symm
  apply List.ext_getElem width
  intro i hi hi'
  rw [← List.getD_eq_getElem _ _ hi, ← List.getD_eq_getElem _ _ hi']
  change neighborhoods g i = neighborhoods K.actualGraph i
  apply Nat.eq_of_testBit_eq
  intro j
  change arc g i j = arc K.actualGraph i j
  let a : Fin n := ⟨i, fit.1 ▸ hi⟩
  by_cases hj : j < g.length
  · let b : Fin n := ⟨j, fit.1 ▸ hj⟩
    cases pos : arc g i j with
    | true => exact (fit.2.2.1 _ _ pos).symm
    | false =>
      symm
      apply Bool.eq_false_iff.mpr
      intro actual
      have edge := (K.graph_bit a b).mp actual
      by_cases same : i = j
      · exact K.not_class_loop b ((Fin.ext same : a = b) ▸ edge)
      · have label := List.all_eq_true.mp
          (List.all_eq_true.mp complete i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
        have neg : arc z i j = true := by simpa [same,pos] using label
        exact fit.off a b neg edge
  · have out := Nat.le_of_not_lt hj
    exact (fit.outside a j out).trans (K.graph_off_scope a j (fit.1 ▸ out)).symm

inductive Coverage where
  | blocked
  | closed
  | split (a b : Nat) (negative positive : Coverage)

def Coverage.check (cases : List (Matching × Graph × Nat)) (m : Matching)
    (g z : Graph) (u : Nat) : Coverage → Bool
  | .blocked => !(singleSpill g z u && pays g z u 5)
  | .closed => fullyLabeled g z && decide ((m,g,u) ∈ cases)
  | .split a b no yes =>
    decide (a < g.length ∧ b < g.length) &&
      (no.check cases m g (addEdge z a b) u && yes.check cases m (addEdge g a b) z u)

theorem Coverage.sound {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} (bound : S.excess ≤ 5) {cases : List (Matching × Graph × Nat)}
    {m : Matching} (tree : Coverage) {g z : Graph} (fit : Extends K g z)
    (h : tree.check cases m g z K.unbranchMask = true) :
    (m,K.actualGraph,K.unbranchMask) ∈ cases := by
  induction tree generalizing g z with
  | blocked => simp [Coverage.check,fit.spill,fit.payment bound] at h
  | closed =>
    simp only [Coverage.check,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [fit.exact_graph h.1]
    exact h.2
  | split a b no yes noSound yesSound =>
    simp only [Coverage.check,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases fit.split h.1.1 h.1.2 with left | right
    · exact noSound left h.2.1
    · exact yesSound right h.2.2

end Group4.L124536

namespace Group4.L124536

open Group4.L124412.Finite
open PEqualNP.Outside.Group4LMeta124412

private structure ScreeningRow where
  matching : Matching
  positive : Graph
  negative : Graph
  incompatible : Graph
  remaining : List Nat

private def ScreeningRow.check (row : ScreeningRow) : Bool :=
  decide (forcedGraph row.matching true = row.positive ∧
    forcedGraph row.matching false = row.negative ∧
    conflictMasks row.positive row.negative = row.incompatible ∧
    (grow row.positive row.incompatible row.positive.length 0 5 0).filter
      (fun u => pays row.positive row.negative u 5) = row.remaining)

private theorem ScreeningRow.sound (row : ScreeningRow) (h : row.check = true) :
    passingFast (forcedGraph row.matching true) (forcedGraph row.matching false) 5 = row.remaining := by
  have h' := of_decide_eq_true (show decide _ = true from h)
  obtain ⟨positive, negative, incompatible, remaining⟩ := h'
  unfold passingFast
  rw [positive, negative, incompatible]
  exact remaining

private def candidatesFor (m : Matching) : List (Matching × Nat) :=
  (passingFast (forcedGraph m true) (forcedGraph m false) 5).map (Prod.mk m)

private def ScreeningRow.output (row : ScreeningRow) : List (Matching × Nat) :=
  row.remaining.map (Prod.mk row.matching)

private theorem screeningRows_sound (rows : List ScreeningRow)
    (h : rows.all ScreeningRow.check = true) :
    (rows.map ScreeningRow.matching).flatMap candidatesFor = rows.flatMap ScreeningRow.output := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hr := Bool.and_eq_true_iff.mp (show r.check && rs.all ScreeningRow.check = true from h)
    simp only [List.map_cons, List.flatMap_cons, ih hr.2, candidatesFor, r.sound hr.1, ScreeningRow.output]

private def screeningRows_0 : List ScreeningRow := [
    ⟨[], [448, 576, 2496, 832, 1920, 1024, 15, 21, 29, 26, 48, 4], [3584, 3456, 1536, 3200, 2112, 3008, 48, 42, 34, 37, 15, 59], [448, 576, 448, 832, 1920, 0, 15, 21, 29, 26, 16, 0], []⟩,
    ⟨[(5,0)], [542, 193, 257, 1217, 385, 960, 42, 58, 52, 33, 8], [1505, 1792, 1728, 768, 1600, 1025, 21, 5, 11, 30, 55], [30, 193, 257, 193, 385, 960, 42, 58, 52, 32, 0], []⟩,
    ⟨[(5,1)], [554, 193, 320, 1217, 448, 897, 30, 58, 52, 33, 8], [1493, 1792, 1665, 768, 1537, 1088, 33, 5, 11, 30, 55], [554, 193, 320, 193, 448, 897, 30, 58, 52, 33, 0], []⟩,
    ⟨[(5,2)], [570, 193, 320, 1217, 321, 897, 30, 42, 52, 33, 8], [1477, 1792, 1665, 768, 1664, 1088, 33, 21, 11, 30, 55], [570, 193, 320, 193, 321, 897, 30, 42, 52, 33, 0], []⟩,
    ⟨[(5,3)], [564, 448, 65, 1472, 321, 897, 30, 42, 58, 33, 8], [1483, 1537, 1920, 513, 1664, 1088, 33, 21, 5, 30, 55], [564, 448, 65, 448, 321, 897, 30, 42, 58, 33, 0], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_0_checked : screeningRows_0.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_1 : List ScreeningRow := [
    ⟨[(5,5)], [1032, 448, 576, 449, 832, 1920, 30, 42, 58, 52, 33], [1015, 1537, 1409, 1536, 1153, 65, 33, 21, 5, 11, 30], [0, 448, 576, 448, 832, 1920, 30, 42, 58, 52, 32], []⟩,
    ⟨[(4,0)], [990, 193, 257, 1217, 385, 512, 11, 27, 21, 33, 8], [1057, 1792, 1728, 768, 1600, 1473, 52, 36, 42, 30, 55], [990, 193, 257, 193, 385, 0, 11, 27, 21, 1, 0], []⟩,
    ⟨[(4,0), (5,5)], [1020, 528, 193, 257, 195, 385, 21, 53, 41, 3], [3, 495, 770, 706, 768, 578, 42, 10, 22, 60], [1020, 0, 193, 257, 193, 385, 21, 53, 41, 1], []⟩,
    ⟨[(4,5)], [1928, 448, 576, 449, 832, 1024, 30, 11, 27, 21, 33], [119, 1537, 1409, 1536, 1153, 961, 33, 52, 36, 42, 30], [1928, 448, 576, 449, 832, 0, 30, 11, 27, 21, 1], []⟩,
    ⟨[(4,5), (5,0)], [976, 572, 194, 258, 195, 386, 21, 53, 41, 3], [47, 451, 769, 705, 768, 577, 42, 10, 22, 60], [976, 572, 194, 258, 195, 386, 21, 53, 41, 3], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_1_checked : screeningRows_1.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_2 : List ScreeningRow := [
    ⟨[(3,1)], [474, 193, 320, 1217, 897, 512, 15, 27, 21, 48, 8], [1573, 1792, 1665, 768, 1088, 1473, 48, 36, 42, 15, 55], [474, 193, 320, 193, 897, 0, 15, 27, 21, 16, 0], []⟩,
    ⟨[(3,1), (5,5)], [500, 528, 193, 320, 195, 897, 29, 53, 41, 34], [523, 495, 770, 643, 768, 66, 34, 10, 22, 29], [500, 16, 193, 320, 195, 897, 29, 53, 41, 32], []⟩,
    ⟨[(3,1), (4,0)], [214, 477, 67, 130, 579, 256, 23, 11, 34, 16], [809, 546, 896, 833, 384, 707, 40, 52, 29, 47], [214, 477, 67, 130, 67, 0, 23, 11, 2, 0], []⟩,
    ⟨[(3,1), (4,0), (5,5)], [234, 505, 288, 67, 130, 71, 43, 19, 6], [277, 6, 223, 388, 325, 384, 20, 44, 57], [234, 505, 32, 67, 130, 71, 43, 19, 2], []⟩,
    ⟨[(3,4)], [880, 448, 576, 1472, 897, 1, 15, 26, 27, 21, 8], [1167, 1537, 1409, 513, 1088, 1984, 48, 37, 36, 42, 55], [848, 448, 576, 448, 897, 0, 15, 26, 27, 21, 0], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_2_checked : screeningRows_2.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_3 : List ScreeningRow := [
    ⟨[(3,4), (5,0)], [418, 29, 194, 258, 706, 449, 52, 53, 41, 16], [605, 994, 769, 705, 257, 514, 11, 10, 22, 47], [418, 29, 194, 258, 194, 449, 52, 53, 41, 0], []⟩,
    ⟨[(3,4), (5,2)], [354, 53, 194, 320, 706, 387, 29, 52, 41, 16], [669, 970, 769, 643, 257, 576, 34, 11, 22, 47], [354, 53, 194, 320, 194, 387, 29, 52, 41, 0], []⟩,
    ⟨[(3,4), (5,3)], [354, 41, 448, 66, 960, 387, 29, 52, 53, 16], [669, 982, 515, 897, 3, 576, 34, 11, 10, 47], [354, 41, 448, 66, 448, 387, 29, 52, 53, 0], []⟩,
    ⟨[(3,4), (4,0)], [418, 477, 194, 258, 706, 1, 22, 23, 11, 16], [605, 546, 769, 705, 257, 962, 41, 40, 52, 47], [386, 477, 194, 258, 194, 0, 22, 23, 11, 0], []⟩,
    ⟨[(3,5)], [840, 448, 576, 449, 1920, 1024, 15, 26, 27, 21, 48], [1207, 1537, 1409, 1536, 65, 961, 48, 37, 36, 42, 15], [840, 448, 576, 449, 1920, 0, 15, 26, 27, 21, 16], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_3_checked : screeningRows_3.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_4 : List ScreeningRow := [
    ⟨[(3,5), (5,1)], [464, 564, 194, 320, 195, 898, 29, 53, 41, 34], [559, 459, 769, 643, 768, 65, 34, 10, 22, 29], [464, 564, 194, 320, 195, 898, 29, 53, 41, 34], []⟩,
    ⟨[(2,3)], [1500, 448, 65, 321, 897, 512, 15, 19, 27, 48, 1], [547, 1537, 1920, 1664, 1088, 1473, 48, 44, 36, 15, 62], [476, 448, 65, 321, 897, 0, 15, 19, 27, 16, 0], []⟩,
    ⟨[(2,3), (4,0)], [730, 477, 194, 3, 131, 256, 7, 23, 34, 1], [293, 546, 769, 960, 832, 707, 56, 40, 29, 62], [218, 477, 194, 3, 131, 0, 7, 23, 2, 0], []⟩,
    ⟨[(2,3), (4,5)], [474, 897, 448, 65, 321, 512, 29, 7, 23, 34], [549, 126, 515, 898, 642, 451, 34, 56, 40, 29], [474, 897, 448, 65, 321, 0, 29, 7, 23, 2], []⟩,
    ⟨[(2,3), (3,1)], [730, 213, 194, 65, 387, 256, 15, 23, 48, 1], [293, 810, 769, 898, 576, 707, 48, 40, 15, 62], [218, 213, 194, 65, 387, 0, 15, 23, 16, 0], [805, 810, 812, 936]⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_4_checked : screeningRows_4.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_5 : List ScreeningRow := [
    ⟨[(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 15, 36, 1], [169, 434, 292, 385, 450, 327, 48, 27, 62], [86, 77, 219, 70, 5, 0, 15, 4, 0], [440, 184, 408]⟩,
    ⟨[(2,3), (3,5)], [474, 321, 448, 65, 897, 512, 15, 21, 23, 48], [549, 702, 515, 898, 66, 451, 48, 42, 40, 15], [474, 321, 448, 65, 897, 0, 15, 21, 23, 16], []⟩,
    ⟨[(2,4)], [1520, 448, 576, 832, 897, 1, 15, 19, 27, 28, 1], [527, 1537, 1409, 1153, 1088, 1984, 48, 44, 36, 35, 62], [464, 448, 576, 832, 897, 0, 15, 19, 27, 28, 0], []⟩,
    ⟨[(2,4), (5,0)], [738, 29, 194, 258, 386, 449, 37, 53, 56, 1], [285, 994, 769, 705, 577, 514, 26, 10, 7, 62], [226, 29, 194, 258, 386, 449, 37, 53, 56, 0], []⟩,
    ⟨[(2,4), (5,1)], [738, 37, 194, 320, 448, 387, 29, 53, 56, 1], [285, 986, 769, 643, 515, 576, 34, 10, 7, 62], [226, 37, 194, 320, 448, 387, 29, 53, 56, 0], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_5_checked : screeningRows_5.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_6 : List ScreeningRow := [
    ⟨[(2,4), (5,2)], [738, 53, 194, 320, 322, 387, 29, 37, 56, 1], [285, 970, 769, 643, 641, 576, 34, 26, 7, 62], [226, 53, 194, 320, 322, 387, 29, 37, 56, 0], []⟩,
    ⟨[(2,4), (5,5)], [482, 1, 448, 576, 832, 897, 29, 37, 53, 56], [541, 1022, 515, 387, 131, 66, 34, 26, 10, 7], [480, 0, 448, 576, 832, 897, 29, 37, 53, 56], []⟩,
    ⟨[(2,4), (4,0)], [738, 477, 194, 258, 386, 1, 7, 23, 26, 1], [285, 546, 769, 705, 577, 962, 56, 40, 37, 62], [194, 477, 194, 258, 386, 0, 7, 23, 26, 0], []⟩,
    ⟨[(2,4), (4,0), (5,5)], [198, 505, 1, 194, 258, 386, 11, 43, 50], [313, 6, 510, 261, 197, 69, 52, 20, 13], [194, 505, 0, 194, 258, 386, 11, 43, 50], []⟩,
    ⟨[(2,4), (4,5)], [482, 897, 448, 576, 832, 1, 29, 7, 23, 26], [541, 126, 515, 387, 131, 962, 34, 56, 40, 37], [450, 897, 448, 576, 832, 0, 29, 7, 23, 26], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_6_checked : screeningRows_6.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_7 : List ScreeningRow := [
    ⟨[(2,4), (4,5), (5,0)], [198, 449, 57, 196, 260, 388, 11, 43, 50], [313, 62, 454, 259, 195, 67, 52, 20, 13], [198, 449, 57, 196, 260, 388, 11, 43, 50], []⟩,
    ⟨[(1,1)], [342, 193, 1217, 448, 897, 512, 15, 30, 25, 48, 4], [1705, 1792, 768, 1537, 1088, 1473, 48, 33, 38, 15, 59], [342, 193, 193, 448, 897, 0, 15, 30, 25, 16, 0], []⟩,
    ⟨[(1,1), (5,2)], [236, 316, 67, 579, 194, 387, 29, 49, 34, 8], [787, 707, 896, 384, 769, 576, 34, 14, 29, 55], [236, 316, 67, 67, 194, 387, 29, 49, 34, 0], []⟩,
    ⟨[(1,1), (5,5)], [364, 520, 193, 195, 448, 897, 29, 60, 49, 34], [659, 503, 770, 768, 515, 66, 34, 3, 14, 29], [364, 8, 193, 195, 448, 897, 29, 60, 49, 32], []⟩,
    ⟨[(1,1), (4,0)], [142, 477, 67, 579, 194, 256, 30, 19, 34, 8], [881, 546, 896, 384, 769, 707, 33, 44, 29, 55], [142, 477, 67, 67, 194, 0, 30, 19, 2, 0], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_7_checked : screeningRows_7.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_8 : List ScreeningRow := [
    ⟨[(1,1), (4,0), (5,5)], [154, 505, 272, 67, 71, 194, 58, 35, 6], [357, 6, 239, 388, 384, 261, 5, 28, 57], [154, 505, 16, 67, 71, 194, 58, 35, 2], []⟩,
    ⟨[(1,1), (3,4)], [348, 496, 193, 705, 387, 2, 15, 30, 19, 8], [675, 527, 770, 258, 576, 961, 48, 33, 44, 55], [348, 464, 193, 193, 387, 0, 15, 30, 19, 0], []⟩,
    ⟨[(1,1), (3,4), (5,2)], [248, 228, 58, 69, 325, 135, 27, 35, 16], [263, 283, 453, 386, 130, 320, 36, 28, 47], [248, 228, 58, 69, 69, 135, 27, 35, 0], []⟩,
    ⟨[(1,1), (3,4), (4,0)], [156, 228, 219, 69, 325, 2, 30, 7, 16], [355, 283, 292, 386, 130, 453, 33, 56, 47], [156, 196, 219, 69, 69, 0, 30, 7, 0], []⟩,
    ⟨[(1,1), (3,5)], [348, 456, 193, 195, 897, 512, 15, 30, 19, 48], [675, 567, 770, 768, 66, 451, 48, 33, 44, 15], [348, 456, 193, 195, 897, 0, 15, 30, 19, 16], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_8_checked : screeningRows_8.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_9 : List ScreeningRow := [
    ⟨[(1,1), (2,3)], [86, 729, 193, 194, 387, 256, 15, 30, 48, 2], [937, 294, 770, 769, 576, 707, 48, 33, 15, 61], [86, 217, 193, 194, 387, 0, 15, 30, 16, 0], [809, 812]⟩,
    ⟨[(1,1), (2,3), (4,0)], [14, 341, 219, 69, 70, 128, 30, 36, 2], [497, 170, 292, 386, 385, 327, 33, 27, 61], [14, 85, 219, 69, 70, 0, 30, 4, 0], []⟩,
    ⟨[(1,1), (2,3), (3,5)], [90, 213, 194, 193, 387, 256, 15, 30, 48], [421, 298, 317, 262, 68, 199, 48, 33, 15], [90, 213, 194, 193, 387, 0, 15, 30, 16], [300]⟩,
    ⟨[(1,2)], [350, 193, 1217, 321, 897, 512, 15, 22, 25, 48, 4], [1697, 1792, 768, 1664, 1088, 1473, 48, 41, 38, 15, 59], [350, 193, 193, 321, 897, 0, 15, 22, 25, 16, 0], []⟩,
    ⟨[(1,2), (5,1)], [252, 300, 67, 579, 193, 387, 29, 49, 34, 8], [771, 723, 896, 384, 770, 576, 34, 14, 29, 55], [252, 300, 67, 67, 193, 387, 29, 49, 34, 0], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_9_checked : screeningRows_9.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_10 : List ScreeningRow := [
    ⟨[(1,2), (5,5)], [380, 520, 193, 195, 321, 897, 29, 44, 49, 34], [643, 503, 770, 768, 642, 66, 34, 19, 14, 29], [380, 8, 193, 195, 321, 897, 29, 44, 49, 32], []⟩,
    ⟨[(1,2), (4,0)], [158, 477, 67, 579, 131, 256, 14, 19, 34, 8], [865, 546, 896, 384, 832, 707, 49, 44, 29, 55], [158, 477, 67, 67, 131, 0, 14, 19, 2, 0], []⟩,
    ⟨[(1,2), (4,0), (5,5)], [186, 505, 272, 67, 71, 131, 26, 35, 6], [325, 6, 239, 388, 384, 324, 37, 28, 57], [186, 505, 16, 67, 71, 131, 26, 35, 2], []⟩,
    ⟨[(1,2), (2,3)], [94, 729, 193, 67, 387, 256, 15, 22, 48, 2], [929, 294, 770, 896, 576, 707, 48, 41, 15, 61], [94, 217, 193, 67, 387, 0, 15, 22, 16, 0], [812, 936]⟩,
    ⟨[(1,2), (2,3), (4,0)], [30, 341, 219, 69, 7, 128, 14, 36, 2], [481, 170, 292, 386, 448, 327, 49, 27, 61], [30, 85, 219, 69, 7, 0, 14, 4, 0], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_10_checked : screeningRows_10.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_11 : List ScreeningRow := [
    ⟨[(1,4)], [624, 448, 1472, 832, 897, 1, 15, 22, 30, 25, 4], [1423, 1537, 513, 1153, 1088, 1984, 48, 41, 33, 38, 59], [592, 448, 448, 832, 897, 0, 15, 22, 30, 25, 0], []⟩,
    ⟨[(1,4), (5,0)], [290, 29, 194, 706, 386, 449, 44, 60, 49, 8], [733, 994, 769, 257, 577, 514, 19, 3, 14, 55], [290, 29, 194, 194, 386, 449, 44, 60, 49, 0], []⟩,
    ⟨[(1,4), (5,3)], [98, 49, 448, 960, 322, 387, 29, 44, 60, 8], [925, 974, 515, 3, 641, 576, 34, 19, 3, 55], [98, 49, 448, 448, 322, 387, 29, 44, 60, 0], []⟩,
    ⟨[(1,4), (4,0)], [290, 477, 194, 706, 386, 1, 14, 30, 19, 8], [733, 546, 769, 257, 577, 962, 49, 33, 44, 55], [258, 477, 194, 194, 386, 0, 14, 30, 19, 0], []⟩,
    ⟨[(1,4), (3,1)], [368, 476, 194, 706, 387, 1, 15, 30, 19, 8], [655, 547, 769, 257, 576, 962, 48, 33, 44, 55], [336, 476, 194, 194, 387, 0, 15, 30, 19, 0], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_11_checked : screeningRows_11.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_12 : List ScreeningRow := [
    ⟨[(1,4), (3,1), (4,0)], [164, 220, 219, 70, 326, 1, 30, 7, 16], [347, 291, 292, 385, 129, 454, 33, 56, 47], [132, 220, 219, 70, 70, 0, 30, 7, 0], []⟩,
    ⟨[(1,4), (3,5)], [624, 840, 448, 450, 897, 1, 15, 28, 30, 19], [399, 183, 515, 513, 66, 962, 48, 35, 33, 44], [592, 840, 448, 450, 897, 0, 15, 28, 30, 19], []⟩,
    ⟨[(1,5)], [580, 448, 449, 832, 1920, 1024, 15, 22, 30, 25, 48], [1467, 1537, 1536, 1153, 65, 961, 48, 41, 33, 38, 15], [580, 448, 449, 832, 1920, 0, 15, 22, 30, 25, 16], []⟩,
    ⟨[(1,5), (5,1)], [328, 556, 194, 195, 448, 898, 29, 60, 49, 34], [695, 467, 769, 768, 515, 65, 34, 3, 14, 29], [328, 556, 194, 195, 448, 898, 29, 60, 49, 34], []⟩,
    ⟨[(1,5), (5,2)], [328, 572, 194, 195, 322, 898, 29, 44, 49, 34], [695, 451, 769, 768, 641, 65, 34, 19, 14, 29], [328, 572, 194, 195, 322, 898, 29, 44, 49, 34], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_12_checked : screeningRows_12.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_13 : List ScreeningRow := [
    ⟨[(1,5), (3,1)], [328, 476, 194, 195, 898, 512, 15, 30, 19, 48], [695, 547, 769, 768, 65, 451, 48, 33, 44, 15], [328, 476, 194, 195, 898, 0, 15, 30, 19, 16], []⟩,
    ⟨[(1,5), (3,4)], [584, 880, 448, 449, 898, 2, 15, 28, 30, 19], [439, 143, 515, 514, 65, 961, 48, 35, 33, 44], [584, 848, 448, 449, 898, 0, 15, 28, 30, 19], []⟩,
    ⟨[(1,5), (3,4), (5,2)], [336, 356, 58, 196, 197, 390, 27, 56, 35], [175, 155, 453, 259, 258, 65, 36, 7, 28], [336, 356, 58, 196, 197, 390, 27, 56, 35], []⟩,
    ⟨[(1,5), (2,3)], [66, 473, 448, 322, 898, 512, 15, 22, 30, 48], [957, 550, 515, 641, 65, 451, 48, 41, 33, 15], [66, 473, 448, 322, 898, 0, 15, 22, 30, 16], []⟩,
    ⟨[(1,5), (2,3), (3,1)], [66, 213, 218, 196, 390, 256, 15, 30, 48], [445, 298, 293, 259, 65, 199, 48, 33, 15], [66, 213, 218, 196, 390, 0, 15, 30, 16], [297]⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_13_checked : screeningRows_13.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_14 : List ScreeningRow := [
    ⟨[(0,3)], [474, 65, 1472, 321, 897, 512, 15, 21, 29, 48, 4], [1573, 1920, 513, 1664, 1088, 1473, 48, 42, 34, 15, 59], [474, 65, 448, 321, 897, 0, 15, 21, 29, 16, 0], []⟩,
    ⟨[(0,3), (5,5)], [500, 520, 65, 450, 321, 897, 29, 41, 57, 34], [523, 503, 898, 513, 642, 66, 34, 22, 6, 29], [500, 0, 65, 448, 321, 897, 29, 41, 57, 32], []⟩,
    ⟨[(0,3), (4,0)], [214, 477, 3, 706, 131, 256, 11, 27, 34, 8], [809, 546, 960, 257, 832, 707, 52, 36, 29, 55], [214, 477, 3, 194, 131, 0, 11, 27, 2, 0], []⟩,
    ⟨[(0,3), (4,0), (5,5)], [234, 505, 272, 3, 198, 131, 19, 51, 6], [277, 6, 239, 452, 257, 324, 44, 12, 57], [234, 505, 0, 3, 194, 131, 19, 51, 2], []⟩,
    ⟨[(0,3), (3,1)], [214, 217, 65, 706, 387, 256, 15, 27, 48, 8], [809, 806, 898, 257, 576, 707, 48, 36, 15, 55], [214, 217, 65, 194, 387, 0, 15, 27, 16, 0], [809, 812]⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_14_checked : screeningRows_14.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_15 : List ScreeningRow := [
    ⟨[(0,3), (3,1), (5,5)], [234, 241, 272, 65, 198, 387, 27, 51, 36], [277, 270, 239, 390, 257, 68, 36, 12, 27], [234, 241, 16, 65, 198, 387, 27, 51, 32], []⟩,
    ⟨[(0,3), (3,1), (4,0)], [78, 85, 219, 5, 326, 128, 23, 36, 16], [433, 426, 292, 450, 129, 327, 40, 27, 47], [78, 85, 219, 5, 70, 0, 23, 4, 0], []⟩,
    ⟨[(0,3), (3,1), (4,0), (5,5)], [86, 101, 243, 160, 5, 78, 39, 12], [169, 154, 12, 95, 202, 129, 24, 51], [86, 101, 243, 32, 5, 78, 39, 4], []⟩,
    ⟨[(0,3), (2,4)], [476, 1008, 65, 321, 387, 2, 15, 19, 27, 2], [547, 15, 898, 642, 576, 961, 48, 44, 36, 61], [476, 464, 65, 321, 387, 0, 15, 19, 27, 0], []⟩,
    ⟨[(0,3), (2,4), (5,5)], [504, 484, 2, 65, 321, 387, 27, 35, 51], [7, 27, 509, 390, 134, 68, 36, 28, 12], [504, 480, 0, 65, 321, 387, 27, 35, 51], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_15_checked : screeningRows_15.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_16 : List ScreeningRow := [
    ⟨[(0,3), (2,4), (4,0)], [220, 484, 219, 5, 133, 2, 7, 23, 2], [291, 27, 292, 450, 322, 453, 56, 40, 61], [220, 196, 219, 5, 133, 0, 7, 23, 0], []⟩,
    ⟨[(0,3), (2,4), (4,0), (5,5)], [244, 204, 243, 2, 5, 133, 7, 39], [11, 51, 12, 253, 202, 74, 56, 24], [244, 196, 243, 0, 5, 133, 7, 39], []⟩,
    ⟨[(0,3), (1,1)], [218, 85, 706, 193, 387, 256, 15, 29, 48, 4], [805, 938, 257, 770, 576, 707, 48, 34, 15, 59], [218, 85, 194, 193, 387, 0, 15, 29, 16, 0], [812]⟩,
    ⟨[(0,3), (1,1), (5,5)], [242, 105, 264, 198, 193, 387, 27, 57, 36], [269, 406, 247, 257, 262, 68, 36, 6, 27], [242, 105, 8, 198, 193, 387, 27, 57, 32], []⟩,
    ⟨[(0,3), (1,1), (4,0)], [86, 13, 219, 326, 69, 128, 29, 36, 8], [425, 498, 292, 129, 386, 327, 34, 27, 55], [86, 13, 219, 70, 69, 0, 29, 4, 0], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_16_checked : screeningRows_16.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_17 : List ScreeningRow := [
    ⟨[(0,3), (1,1), (4,0), (5,5)], [102, 21, 243, 144, 78, 69, 53, 12], [153, 234, 12, 111, 129, 138, 10, 51], [102, 21, 243, 16, 78, 69, 53, 4], []⟩,
    ⟨[(0,3), (1,2)], [218, 93, 706, 67, 387, 256, 15, 21, 48, 4], [805, 930, 257, 896, 576, 707, 48, 42, 15, 59], [218, 93, 194, 67, 387, 0, 15, 21, 16, 0], [812]⟩,
    ⟨[(0,3), (1,2), (5,5)], [242, 121, 264, 198, 67, 387, 27, 41, 36], [269, 390, 247, 257, 388, 68, 36, 22, 27], [242, 121, 8, 198, 67, 387, 27, 41, 32], []⟩,
    ⟨[(0,3), (1,2), (4,0)], [86, 29, 219, 326, 7, 128, 13, 36, 8], [425, 482, 292, 129, 448, 327, 50, 27, 55], [86, 29, 219, 70, 7, 0, 13, 4, 0], []⟩,
    ⟨[(0,3), (1,2), (4,0), (5,5)], [102, 53, 243, 144, 78, 7, 21, 12], [153, 202, 12, 111, 129, 200, 42, 51], [102, 53, 243, 16, 78, 7, 21, 4], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_17_checked : screeningRows_17.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_18 : List ScreeningRow := [
    ⟨[(0,4)], [496, 576, 1472, 832, 897, 1, 15, 21, 29, 26, 4], [1551, 1409, 513, 1153, 1088, 1984, 48, 42, 34, 37, 59], [464, 576, 448, 832, 897, 0, 15, 21, 29, 26, 0], []⟩,
    ⟨[(0,4), (5,0)], [226, 29, 258, 706, 386, 449, 41, 57, 52, 8], [797, 994, 705, 257, 577, 514, 22, 6, 11, 55], [226, 29, 258, 194, 386, 449, 41, 57, 52, 0], []⟩,
    ⟨[(0,4), (5,1)], [226, 41, 320, 706, 448, 387, 29, 57, 52, 8], [797, 982, 643, 257, 515, 576, 34, 6, 11, 55], [226, 41, 320, 194, 448, 387, 29, 57, 52, 0], []⟩,
    ⟨[(0,4), (5,2)], [226, 57, 320, 706, 322, 387, 29, 41, 52, 8], [797, 966, 643, 257, 641, 576, 34, 22, 11, 55], [226, 57, 320, 194, 322, 387, 29, 41, 52, 0], []⟩,
    ⟨[(0,4), (4,0)], [226, 477, 258, 706, 386, 1, 11, 27, 22, 8], [797, 546, 705, 257, 577, 962, 52, 36, 41, 55], [194, 477, 258, 194, 386, 0, 11, 27, 22, 0], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_18_checked : screeningRows_18.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_19 : List ScreeningRow := [
    ⟨[(0,4), (3,5)], [496, 840, 576, 450, 897, 1, 15, 25, 27, 22], [527, 183, 387, 513, 66, 962, 48, 38, 36, 41], [464, 840, 576, 450, 897, 0, 15, 25, 27, 22], []⟩,
    ⟨[(0,4), (3,5), (5,1)], [228, 464, 49, 320, 198, 389, 27, 51, 42], [283, 47, 462, 135, 257, 66, 36, 12, 21], [228, 464, 49, 320, 198, 389, 27, 51, 42], []⟩,
    ⟨[(0,4), (2,3)], [496, 988, 66, 322, 387, 1, 15, 19, 27, 2], [527, 35, 897, 641, 576, 962, 48, 44, 36, 61], [464, 476, 66, 322, 387, 0, 15, 19, 27, 0], []⟩,
    ⟨[(0,4), (2,3), (4,0)], [228, 476, 219, 6, 134, 1, 7, 23, 2], [283, 35, 292, 449, 321, 454, 56, 40, 61], [196, 220, 219, 6, 134, 0, 7, 23, 0], []⟩,
    ⟨[(0,4), (2,3), (3,5)], [496, 476, 322, 66, 387, 1, 15, 19, 23], [15, 35, 189, 389, 68, 454, 48, 44, 40], [464, 476, 322, 66, 387, 0, 15, 19, 23], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_19_checked : screeningRows_19.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_20 : List ScreeningRow := [
    ⟨[(0,4), (1,5)], [496, 580, 450, 832, 897, 1, 15, 21, 29, 26], [527, 443, 513, 131, 66, 962, 48, 42, 34, 37], [464, 580, 450, 832, 897, 0, 15, 21, 29, 26], []⟩,
    ⟨[(0,4), (1,5), (5,1)], [228, 328, 41, 198, 448, 389, 27, 57, 50], [283, 183, 470, 257, 7, 66, 36, 6, 13], [228, 328, 41, 198, 448, 389, 27, 57, 50], []⟩,
    ⟨[(0,4), (1,5), (5,2)], [228, 328, 57, 198, 324, 389, 27, 41, 50], [283, 183, 454, 257, 131, 66, 36, 22, 13], [228, 328, 57, 198, 324, 389, 27, 41, 50], []⟩,
    ⟨[(0,4), (1,5), (2,3)], [496, 68, 474, 324, 389, 1, 15, 21, 29], [15, 443, 37, 131, 66, 454, 48, 42, 34], [464, 68, 474, 324, 389, 0, 15, 21, 29], []⟩,
    ⟨[(0,5)], [452, 576, 449, 832, 1920, 1024, 15, 21, 29, 26, 48], [1595, 1409, 1536, 1153, 65, 961, 48, 42, 34, 37, 15], [452, 576, 449, 832, 1920, 0, 15, 21, 29, 26, 16], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_20_checked : screeningRows_20.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows_21 : List ScreeningRow := [
    ⟨[(0,5), (5,3)], [456, 564, 66, 449, 322, 898, 29, 41, 57, 34], [567, 459, 897, 514, 641, 65, 34, 22, 6, 29], [456, 564, 66, 449, 322, 898, 29, 41, 57, 34], []⟩,
    ⟨[(0,5), (3,4)], [456, 880, 576, 449, 898, 2, 15, 25, 27, 22], [567, 143, 387, 514, 65, 961, 48, 38, 36, 41], [456, 848, 576, 449, 898, 0, 15, 25, 27, 22], []⟩,
    ⟨[(0,5), (3,4), (5,3)], [464, 356, 42, 68, 449, 390, 27, 49, 51], [47, 155, 469, 387, 6, 65, 36, 14, 12], [464, 356, 42, 68, 449, 390, 27, 49, 51], []⟩,
    ⟨[(0,5), (1,4)], [452, 624, 449, 832, 898, 2, 15, 21, 29, 26], [571, 399, 514, 131, 65, 961, 48, 42, 34, 37], [452, 592, 449, 832, 898, 0, 15, 21, 29, 26], []⟩,
    ⟨[(0,5), (1,4), (5,3)], [456, 100, 50, 449, 324, 390, 27, 41, 57], [55, 411, 461, 6, 131, 65, 36, 22, 6], [456, 100, 50, 449, 324, 390, 27, 41, 57], []⟩
  ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem screeningRows_21_checked : screeningRows_21.all ScreeningRow.check = true := by
  decide +kernel

private def screeningRows : List ScreeningRow :=
    screeningRows_0 ++
    screeningRows_1 ++
    screeningRows_2 ++
    screeningRows_3 ++
    screeningRows_4 ++
    screeningRows_5 ++
    screeningRows_6 ++
    screeningRows_7 ++
    screeningRows_8 ++
    screeningRows_9 ++
    screeningRows_10 ++
    screeningRows_11 ++
    screeningRows_12 ++
    screeningRows_13 ++
    screeningRows_14 ++
    screeningRows_15 ++
    screeningRows_16 ++
    screeningRows_17 ++
    screeningRows_18 ++
    screeningRows_19 ++
    screeningRows_20 ++
    screeningRows_21

private theorem allRowsChecked : screeningRows.all ScreeningRow.check = true := by
  simp only [screeningRows, List.all_append, Bool.and_self,
    screeningRows_0_checked, screeningRows_1_checked, screeningRows_2_checked, screeningRows_3_checked,
    screeningRows_4_checked, screeningRows_5_checked, screeningRows_6_checked, screeningRows_7_checked,
    screeningRows_8_checked, screeningRows_9_checked, screeningRows_10_checked, screeningRows_11_checked,
    screeningRows_12_checked, screeningRows_13_checked, screeningRows_14_checked, screeningRows_15_checked,
    screeningRows_16_checked, screeningRows_17_checked, screeningRows_18_checked, screeningRows_19_checked,
    screeningRows_20_checked, screeningRows_21_checked]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem matching_certificate : matchings = screeningRows.map ScreeningRow.matching := by
  decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem candidate_certificate : matchings.flatMap candidatesFor = [
    ([(2,3), (3,1)], 805),
    ([(2,3), (3,1)], 810),
    ([(2,3), (3,1)], 812),
    ([(2,3), (3,1)], 936),
    ([(2,3), (3,1), (4,0)], 440),
    ([(2,3), (3,1), (4,0)], 184),
    ([(2,3), (3,1), (4,0)], 408),
    ([(1,1), (2,3)], 809),
    ([(1,1), (2,3)], 812),
    ([(1,1), (2,3), (3,5)], 300),
    ([(1,2), (2,3)], 812),
    ([(1,2), (2,3)], 936),
    ([(1,5), (2,3), (3,1)], 297),
    ([(0,3), (3,1)], 809),
    ([(0,3), (3,1)], 812),
    ([(0,3), (1,1)], 812),
    ([(0,3), (1,2)], 812)
  ] := by
  rw [matching_certificate, screeningRows_sound _ allRowsChecked]
  decide +kernel

def capFiveCases : List (Matching × Graph × Nat) := [
    ([(2,3), (3,1)], [730, 213, 194, 65, 387, 256, 15, 23, 48, 1], 812),
    ([(2,3), (3,1)], [730, 213, 194, 65, 387, 256, 143, 87, 48, 1], 812),
    ([(2,3), (3,1)], [730, 213, 194, 65, 387, 256, 143, 599, 48, 129], 812),
    ([(2,3), (3,1)], [730, 213, 194, 65, 387, 256, 399, 87, 112, 1], 812),
    ([(2,3), (3,1)], [730, 213, 194, 65, 387, 256, 399, 599, 112, 129], 812),
    ([(2,3), (3,1)], [730, 213, 210, 81, 399, 256, 143, 87, 48, 1], 812),
    ([(2,3), (3,1)], [730, 213, 210, 81, 399, 256, 143, 599, 48, 129], 812),
    ([(2,3), (3,1)], [730, 213, 210, 81, 399, 256, 399, 87, 112, 1], 812),
    ([(2,3), (3,1)], [730, 213, 210, 81, 399, 256, 399, 599, 112, 129], 812),
    ([(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 15, 36, 1], 440),
    ([(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 271, 36, 65], 440),
    ([(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 143, 100, 1], 440),
    ([(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 399, 100, 65], 440),
    ([(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 15, 36, 1], 408),
    ([(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 271, 36, 65], 408),
    ([(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 143, 100, 1], 408),
    ([(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 399, 100, 65], 408),
    ([(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 15, 36, 1], 184),
    ([(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 271, 36, 65], 184),
    ([(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 15, 292, 129], 184),
    ([(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 271, 292, 193], 184),
    ([(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 143, 100, 1], 184),
    ([(2,3), (3,1), (4,0)], [342, 77, 219, 70, 5, 128, 143, 356, 129], 184),
    ([(1,5), (2,3), (3,1)], [66, 213, 218, 196, 390, 256, 15, 30, 48], 297),
    ([(1,5), (2,3), (3,1)], [66, 213, 218, 196, 390, 256, 143, 94, 48], 297),
    ([(1,5), (2,3), (3,1)], [66, 213, 218, 196, 390, 256, 399, 94, 112], 297)
  ]

private def tree_0 : Coverage :=
  (.split 2 5 (.split 8 9 (.split 2 3 (.split 2 4 .blocked .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_0_checked :
    tree_0.check capFiveCases [(2,3), (3,1)] (forcedGraph [(2,3), (3,1)] true) (forcedGraph [(2,3), (3,1)] false) 805 = true := by
  decide +kernel

private def tree_1 : Coverage :=
  (.split 3 5 (.split 8 9 (.split 2 3 (.split 2 5 (.split 3 4 .blocked .blocked) .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_1_checked :
    tree_1.check capFiveCases [(2,3), (3,1)] (forcedGraph [(2,3), (3,1)] true) (forcedGraph [(2,3), (3,1)] false) 810 = true := by
  decide +kernel

private def tree_2 : Coverage :=
  (.split 2 3 (.split 2 5 (.split 3 5 (.split 8 9 (.split 2 4 (.split 3 4 (.split 4 5 (.split 6 8 (.split 6 9 (.split 7 8 (.split 7 9 (.split 6 7 .closed .closed) (.split 6 7 .blocked .closed)) .blocked) .blocked) (.split 6 9 (.split 7 8 (.split 7 9 (.split 6 7 .blocked .closed) (.split 6 7 .blocked .closed)) .blocked) .blocked)) .blocked) .blocked) (.split 3 4 .blocked (.split 4 5 (.split 6 8 (.split 6 9 (.split 7 8 (.split 7 9 (.split 6 7 .blocked .closed) (.split 6 7 .blocked .closed)) .blocked) .blocked) (.split 6 9 (.split 7 8 (.split 7 9 (.split 6 7 .blocked .closed) (.split 6 7 .blocked .closed)) .blocked) .blocked)) .blocked))) .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_2_checked :
    tree_2.check capFiveCases [(2,3), (3,1)] (forcedGraph [(2,3), (3,1)] true) (forcedGraph [(2,3), (3,1)] false) 812 = true := by
  decide +kernel

private def tree_3 : Coverage :=
  (.split 3 5 (.split 7 8 (.split 7 9 (.split 8 9 (.split 2 3 (.split 2 5 (.split 3 4 .blocked .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_3_checked :
    tree_3.check capFiveCases [(2,3), (3,1)] (forcedGraph [(2,3), (3,1)] true) (forcedGraph [(2,3), (3,1)] false) 936 = true := by
  decide +kernel

private def tree_4 : Coverage :=
  (.split 3 4 (.split 3 5 (.split 4 5 (.split 7 8 (.split 6 7 (.split 6 8 .closed .closed) (.split 6 8 .closed .closed)) .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_4_checked :
    tree_4.check capFiveCases [(2,3), (3,1), (4,0)] (forcedGraph [(2,3), (3,1), (4,0)] true) (forcedGraph [(2,3), (3,1), (4,0)] false) 440 = true := by
  decide +kernel

private def tree_5 : Coverage :=
  (.split 3 4 (.split 3 5 (.split 4 5 (.split 6 7 (.split 7 8 (.split 6 8 .closed .closed) (.split 6 8 .closed .closed)) (.split 7 8 (.split 6 8 .closed .blocked) (.split 6 8 .closed .blocked))) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_5_checked :
    tree_5.check capFiveCases [(2,3), (3,1), (4,0)] (forcedGraph [(2,3), (3,1), (4,0)] true) (forcedGraph [(2,3), (3,1), (4,0)] false) 184 = true := by
  decide +kernel

private def tree_6 : Coverage :=
  (.split 3 4 (.split 7 8 (.split 3 5 (.split 4 5 (.split 6 7 (.split 6 8 .closed .closed) (.split 6 8 .closed .closed)) .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_6_checked :
    tree_6.check capFiveCases [(2,3), (3,1), (4,0)] (forcedGraph [(2,3), (3,1), (4,0)] true) (forcedGraph [(2,3), (3,1), (4,0)] false) 408 = true := by
  decide +kernel

private def tree_7 : Coverage :=
  (.split 3 5 (.split 8 9 (.split 2 3 (.split 2 5 (.split 3 4 .blocked .blocked) .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_7_checked :
    tree_7.check capFiveCases [(1,1), (2,3)] (forcedGraph [(1,1), (2,3)] true) (forcedGraph [(1,1), (2,3)] false) 809 = true := by
  decide +kernel

private def tree_8 : Coverage :=
  (.split 2 3 (.split 2 5 (.split 3 5 (.split 8 9 (.split 2 4 (.split 3 4 (.split 4 5 (.split 6 8 .blocked .blocked) .blocked) .blocked) (.split 3 4 .blocked .blocked)) .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_8_checked :
    tree_8.check capFiveCases [(1,1), (2,3)] (forcedGraph [(1,1), (2,3)] true) (forcedGraph [(1,1), (2,3)] false) 812 = true := by
  decide +kernel

private def tree_9 : Coverage :=
  (.split 3 5 (.split 3 4 (.split 4 5 (.split 6 8 .blocked .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_9_checked :
    tree_9.check capFiveCases [(1,1), (2,3), (3,5)] (forcedGraph [(1,1), (2,3), (3,5)] true) (forcedGraph [(1,1), (2,3), (3,5)] false) 300 = true := by
  decide +kernel

private def tree_10 : Coverage :=
  (.split 2 3 (.split 2 5 (.split 3 5 (.split 8 9 (.split 2 4 (.split 3 4 (.split 4 5 (.split 6 8 .blocked .blocked) .blocked) .blocked) (.split 3 4 .blocked .blocked)) .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_10_checked :
    tree_10.check capFiveCases [(1,2), (2,3)] (forcedGraph [(1,2), (2,3)] true) (forcedGraph [(1,2), (2,3)] false) 812 = true := by
  decide +kernel

private def tree_11 : Coverage :=
  (.split 3 5 (.split 7 8 (.split 7 9 (.split 8 9 (.split 2 3 (.split 2 5 (.split 3 4 .blocked .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_11_checked :
    tree_11.check capFiveCases [(1,2), (2,3)] (forcedGraph [(1,2), (2,3)] true) (forcedGraph [(1,2), (2,3)] false) 936 = true := by
  decide +kernel

private def tree_12 : Coverage :=
  (.split 3 5 (.split 3 4 (.split 4 5 (.split 6 8 (.split 7 8 (.split 6 7 .closed .closed) .blocked) (.split 7 8 (.split 6 7 .blocked .closed) .blocked)) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_12_checked :
    tree_12.check capFiveCases [(1,5), (2,3), (3,1)] (forcedGraph [(1,5), (2,3), (3,1)] true) (forcedGraph [(1,5), (2,3), (3,1)] false) 297 = true := by
  decide +kernel

private def tree_13 : Coverage :=
  (.split 3 5 (.split 8 9 (.split 2 3 (.split 2 5 (.split 3 4 .blocked .blocked) .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_13_checked :
    tree_13.check capFiveCases [(0,3), (3,1)] (forcedGraph [(0,3), (3,1)] true) (forcedGraph [(0,3), (3,1)] false) 809 = true := by
  decide +kernel

private def tree_14 : Coverage :=
  (.split 2 3 (.split 2 5 (.split 3 5 (.split 8 9 (.split 2 4 (.split 3 4 (.split 4 5 (.split 6 8 .blocked .blocked) .blocked) .blocked) (.split 3 4 .blocked .blocked)) .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_14_checked :
    tree_14.check capFiveCases [(0,3), (3,1)] (forcedGraph [(0,3), (3,1)] true) (forcedGraph [(0,3), (3,1)] false) 812 = true := by
  decide +kernel

private def tree_15 : Coverage :=
  (.split 2 3 (.split 2 5 (.split 3 5 (.split 8 9 (.split 2 4 (.split 3 4 (.split 4 5 (.split 6 8 .blocked .blocked) .blocked) .blocked) (.split 3 4 .blocked .blocked)) .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_15_checked :
    tree_15.check capFiveCases [(0,3), (1,1)] (forcedGraph [(0,3), (1,1)] true) (forcedGraph [(0,3), (1,1)] false) 812 = true := by
  decide +kernel

private def tree_16 : Coverage :=
  (.split 2 3 (.split 2 5 (.split 3 5 (.split 8 9 (.split 2 4 (.split 3 4 (.split 4 5 (.split 6 8 .blocked .blocked) .blocked) .blocked) (.split 3 4 .blocked .blocked)) .blocked) .blocked) .blocked) .blocked)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem tree_16_checked :
    tree_16.check capFiveCases [(0,3), (1,2)] (forcedGraph [(0,3), (1,2)] true) (forcedGraph [(0,3), (1,2)] false) 812 = true := by
  decide +kernel

private theorem coverage_given_candidate {m : Matching} {u : Nat}
    (hm : m ∈ matchings) (hu : u ∈ passingFast (forcedGraph m true) (forcedGraph m false) 5) :
    ∃ cert : Coverage, cert.check capFiveCases m (forcedGraph m true) (forcedGraph m false) u = true := by
  have hit : (m, u) ∈ matchings.flatMap candidatesFor :=
    List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr ⟨u, hu, rfl⟩⟩
  rw [candidate_certificate] at hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h
    exact ⟨tree_0, tree_0_checked⟩
  · cases h
    exact ⟨tree_1, tree_1_checked⟩
  · cases h
    exact ⟨tree_2, tree_2_checked⟩
  · cases h
    exact ⟨tree_3, tree_3_checked⟩
  · cases h
    exact ⟨tree_4, tree_4_checked⟩
  · cases h
    exact ⟨tree_5, tree_5_checked⟩
  · cases h
    exact ⟨tree_6, tree_6_checked⟩
  · cases h
    exact ⟨tree_7, tree_7_checked⟩
  · cases h
    exact ⟨tree_8, tree_8_checked⟩
  · cases h
    exact ⟨tree_9, tree_9_checked⟩
  · cases h
    exact ⟨tree_10, tree_10_checked⟩
  · cases h
    exact ⟨tree_11, tree_11_checked⟩
  · cases h
    exact ⟨tree_12, tree_12_checked⟩
  · cases h
    exact ⟨tree_13, tree_13_checked⟩
  · cases h
    exact ⟨tree_14, tree_14_checked⟩
  · cases h
    exact ⟨tree_15, tree_15_checked⟩
  · cases h
    exact ⟨tree_16, tree_16_checked⟩

theorem Realization.bounded_cases {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (bound : S.excess ≤ 5) :
    (K.matching,K.numbered.actualGraph,K.numbered.unbranchMask) ∈ capFiveCases := by
  obtain ⟨tree,checked⟩ := coverage_given_candidate K.matching_listed (K.forced_passing bound)
  exact tree.sound bound K.extends_forced checked

end Group4.L124536

namespace Group4.L124536

open PEqualNP.Outside.Group4LMeta124412
open Group4.L124412.Finite
open Finset OrderedCircuit

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}

abbrev boundaryOf {n : Nat} (K : Numbered S n) (a : Fin n) : Finset (Fin N) :=
  leaving D.parents (S.active (K.classWire a))

private def FirstMeeting (D : OrderedCircuit N) (x y g : Fin N) : Prop :=
  D.value {x} g = false ∧ D.value {y} g = false ∧
  ∃ a ∈ D.parents g, ∃ b ∈ D.parents g, a ≠ b ∧
    D.value {x} a = true ∧ D.value {y} a = false ∧
    D.value {x} b = false ∧ D.value {y} b = true

private theorem meeting_exists {x y : Fin N} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (edge : S.Adj x y) : ∃ g, FirstMeeting D x y g := by
  obtain ⟨g, _, offLeft, offRight, a, ha, b, hb, ne, lx, ly, rx, ry⟩ := S.first_meet hx hy edge
  exact ⟨g, offLeft, offRight, a, ha, b, hb, ne, lx, ly, rx, ry⟩

private theorem boundary_iff {x g : Fin N} :
    g ∈ leaving D.parents (S.active x) ↔
      g ∉ S.active x ∧ ∃ a ∈ S.active x, a ∈ D.parents g := by
  simp [leaving]

private theorem FirstMeeting.boundary_left {x y g : Fin N} (meet : FirstMeeting D x y g) :
    g ∈ leaving D.parents (S.active x) := by
  obtain ⟨off, _, a, ha, _, _, _, on, _⟩ := meet
  refine boundary_iff.mpr ⟨?_, a, S.active_eq.mpr on, ha⟩
  intro active
  exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp active))

private theorem FirstMeeting.boundary_right {x y g : Fin N} (meet : FirstMeeting D x y g) :
    g ∈ leaving D.parents (S.active y) := by
  obtain ⟨_, off, _, _, b, hb, _, _, _, _, on⟩ := meet
  refine boundary_iff.mpr ⟨?_, b, S.active_eq.mpr on, hb⟩
  intro active
  exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp active))

private theorem FirstMeeting.no_common_side {x y g a : Fin N} (meet : FirstMeeting D x y g)
    (ha : a ∈ D.parents g) (onLeft : D.value {x} a = true) (onRight : D.value {y} a = true) :
    False := by
  obtain ⟨_, _, l, hl, r, hr, ne, _, offR, offL, _⟩ := meet
  rw [OrderedCircuit.parent_pair_of_card hl hr ne, mem_insert, mem_singleton] at ha
  rcases ha with l | r
  · rw [l] at onRight
    exact Bool.false_ne_true (offR.symm.trans onRight)
  · rw [r] at onLeft
    exact Bool.false_ne_true (offL.symm.trans onLeft)

private theorem FirstMeeting.exit_right {x y u g : Fin N} (meet : FirstMeeting D x y g)
    (hx : x ∈ D.input) (hu : u ∈ D.input) (edge : S.Adj x u) (exit : D.AndExit u g) :
    D.value {y} (D.endWire u) = true := by
  obtain ⟨_, _, l, hl, r, hr, ne, leftOn, _, _, rightOn⟩ := meet
  have h := D.exit_parent exit
  rw [OrderedCircuit.parent_pair_of_card hl hr ne, mem_insert, mem_singleton] at h
  rcases h with left | right
  · have on : D.value {x} (D.endWire u) = true := left.symm ▸ leftOn
    exact False.elim (S.support_not_adj hu hx on (S.adj_symm edge))
  · exact right.symm ▸ rightOn

private theorem exit_in_boundary {x u g : Fin N} (hx : x ∈ D.input) (hu : u ∈ D.input)
    (edge : S.Adj x u) (exit : D.AndExit u g) : g ∈ leaving D.parents (S.active x) := by
  obtain ⟨off, a, ha, on⟩ := S.single_exit_boundary hu hx (S.adj_symm edge) exit
  refine boundary_iff.mpr ⟨?_, a, S.active_eq.mpr on, ha⟩
  intro active
  exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp active))

private theorem separate_exits {n : Nat} (K : Numbered S n) {v a b : Fin n} {g h : Fin N}
    (ne : a ≠ b) (va : K.classAdj v a) (vb : K.classAdj v b)
    (ga : D.AndExit (K.classWire a) g) (gb : D.AndExit (K.classWire b) h) : g ≠ h := by
  intro same
  subst h
  apply ne
  apply K.classWire_end_injective
  exact S.single_exit_injective (K.classWire_raw v) (K.classWire_raw a) (K.classWire_raw b)
    va vb ga gb

private theorem triple_subset {A : Finset (Fin N)} {a b c : Fin N}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) : ({a,b,c} : Finset (Fin N)) ⊆ A :=
  insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))

private theorem triple_card {a b c : Fin N} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ({a,b,c} : Finset (Fin N)).card = 3 := by
  rw [card_insert_of_notMem (by simp [ab,ac]), card_insert_of_notMem (by simp [bc]), card_singleton]

structure HardPattern (K : Numbered S 9) : Prop where
  unbranch3 : ¬ S.Branch (K.classWire 3)
  unbranch4 : ¬ S.Branch (K.classWire 4)
  unbranch5 : ¬ S.Branch (K.classWire 5)
  unbranch7 : ¬ S.Branch (K.classWire 7)
  edge13 : K.classAdj 1 3
  edge63 : K.classAdj 6 3
  edge23 : K.classAdj 2 3
  edge24 : K.classAdj 2 4
  edge27 : K.classAdj 2 7
  edge75 : K.classAdj 7 5
  edge21 : K.classAdj 2 1
  edge26 : K.classAdj 2 6
  edge16 : K.classAdj 1 6
  off15 : ¬ K.classAdj 1 5
  off65 : ¬ K.classAdj 6 5
  off17 : ¬ K.classAdj 1 7

def hardGraph (shift : Bool) : Graph :=
  if shift then [342,77,219,70,5,128,271,36,65] else [342,77,219,70,5,128,15,36,1]

def hardMask (replace : Bool) : Nat := if replace then 184 else 440

theorem hardPattern_of_labels (K : Numbered S 9) {shift replace : Bool}
    (hg : K.actualGraph = hardGraph shift) (hu : K.unbranchMask = hardMask replace) : HardPattern K := by
  have un (a : Fin 9) (h : (hardMask replace).testBit a.val = true) : ¬ S.Branch (K.classWire a) :=
    (K.unbranch_mask_bit a).mp (hu.symm ▸ h)
  have on (a b : Fin 9) (h : arc (hardGraph shift) a.val b.val = true) : K.classAdj a b :=
    (K.graph_bit a b).mp (hg.symm ▸ h)
  have off (a b : Fin 9) (h : arc (hardGraph shift) a.val b.val = false) : ¬ K.classAdj a b := by
    intro edge
    exact Bool.false_ne_true ((hg.symm ▸ h).symm.trans ((K.graph_bit a b).mpr edge))
  refine ⟨un 3 ?_, un 4 ?_, un 5 ?_, un 7 ?_, on 1 3 ?_, on 6 3 ?_, on 2 3 ?_,
    on 2 4 ?_, on 2 7 ?_, on 7 5 ?_, on 2 1 ?_, on 2 6 ?_, on 1 6 ?_,
    off 1 5 ?_, off 6 5 ?_, off 1 7 ?_⟩
  all_goals first | (cases replace <;> decide +kernel) | (cases shift <;> decide +kernel)

set_option maxHeartbeats 800000 in
theorem HardPattern.boundaries {K : Numbered S 9} (P : HardPattern K)
    (cap : (boundaryOf K 2).card ≤ 3) :
    (3 ≤ (boundaryOf K 1).card ∧ 3 ≤ (boundaryOf K 2).card ∧ 3 ≤ (boundaryOf K 6).card) ∧
    ∃ fixed : Fin N, ∀ g a, g ∈ boundaryOf K 2 → a ∈ D.parents g →
      D.value {K.classWire 1} a = true → D.value {K.classWire 2} a = true → g = fixed := by
  obtain ⟨g3,ex3⟩ := S.find_and_exit (K.classWire_raw 3) P.unbranch3
  obtain ⟨g4,ex4⟩ := S.find_and_exit (K.classWire_raw 4) P.unbranch4
  obtain ⟨g5,ex5⟩ := S.find_and_exit (K.classWire_raw 5) P.unbranch5
  obtain ⟨g7,ex7⟩ := S.find_and_exit (K.classWire_raw 7) P.unbranch7
  have part {v u : Fin 9} {g : Fin N} (edge : K.classAdj v u)
      (exit : D.AndExit (K.classWire u) g) : g ∈ boundaryOf K v :=
    exit_in_boundary (K.classWire_raw v) (K.classWire_raw u) edge exit
  have g34 := separate_exits K (by decide : (3 : Fin 9) ≠ 4) P.edge23 P.edge24 ex3 ex4
  have g37 := separate_exits K (by decide : (3 : Fin 9) ≠ 7) P.edge23 P.edge27 ex3 ex7
  have g47 := separate_exits K (by decide : (4 : Fin 9) ≠ 7) P.edge24 P.edge27 ex4 ex7
  have three := triple_subset (part P.edge23 ex3) (part P.edge24 ex4) (part P.edge27 ex7)
  have threeCard := triple_card g34 g37 g47
  have only : ({g3,g4,g7} : Finset (Fin N)) = boundaryOf K 2 :=
    eq_of_subset_of_card_le three (threeCard.symm ▸ cap)
  have meet4 (v : Fin 9) (edge2v : K.classAdj 2 v) (edge3v : K.classAdj 3 v) (offv5 : ¬ K.classAdj v 5) :
      FirstMeeting D (K.classWire 2) (K.classWire v) g4 := by
    obtain ⟨g, meet⟩ := meeting_exists (K.classWire_raw 2) (K.classWire_raw v) edge2v
    have member : g ∈ boundaryOf K 2 := meet.boundary_left
    rw [← only, mem_insert, mem_insert, mem_singleton] at member
    rcases member with same | same | same
    · subst g
      have on := meet.exit_right (K.classWire_raw 2) (K.classWire_raw 3) P.edge23 ex3
      exact False.elim (S.support_not_adj (K.classWire_raw 3) (K.classWire_raw v) on edge3v)
    · exact same ▸ meet
    · subst g
      have on := meet.exit_right (K.classWire_raw 2) (K.classWire_raw 7) P.edge27 ex7
      exact False.elim (offv5 (S.support_dominates (K.classWire_raw 7) on _ P.edge75))
  have m21 := meet4 1 P.edge21 (S.adj_symm P.edge13) P.off15
  have m26 := meet4 6 P.edge26 (S.adj_symm P.edge63) P.off65
  obtain ⟨g16, m16⟩ := meeting_exists (K.classWire_raw 1) (K.classWire_raw 6) P.edge16
  have g316 : g3 ≠ g16 := by
    intro same
    subst g16
    have on := m16.exit_right (K.classWire_raw 1) (K.classWire_raw 3) P.edge13 ex3
    exact S.support_not_adj (K.classWire_raw 3) (K.classWire_raw 6) on (S.adj_symm P.edge63)
  have g416 : g4 ≠ g16 := by
    intro same
    subst g16
    have one := m21.exit_right (K.classWire_raw 2) (K.classWire_raw 4) P.edge24 ex4
    have six := m26.exit_right (K.classWire_raw 2) (K.classWire_raw 4) P.edge24 ex4
    exact m16.no_common_side (D.exit_parent ex4) one six
  have first : (3 : Nat) ≤ (boundaryOf K 1).card := by
    rw [← triple_card g34 g316 g416]
    exact card_le_card (triple_subset (part P.edge13 ex3) m21.boundary_right m16.boundary_left)
  have second : (3 : Nat) ≤ (boundaryOf K 2).card := by
    rw [← only, threeCard]
  have sixth : (3 : Nat) ≤ (boundaryOf K 6).card := by
    rw [← triple_card g34 g316 g416]
    exact card_le_card (triple_subset (part P.edge63 ex3) m26.boundary_right m16.boundary_right)
  refine ⟨⟨first, second, sixth⟩, g3, ?_⟩
  intro g a member ha one two
  rw [← only, mem_insert, mem_insert, mem_singleton] at member
  rcases member with same | same | same
  · exact same
  · subst g
    exact False.elim (m21.no_common_side ha two one)
  · subst g
    have common := S.matching_exits (K.classWire_raw 7) (K.classWire_raw 5) P.edge75 ex7 ex5
    have ex5' : D.AndExit (K.classWire 5) g7 := common.symm ▸ ex5
    have parents := Sparse.parents_pair ex7 ex5'
      (S.pos_distinct_ends (K.classWire_raw 7) (K.classWire_raw 5) P.edge75)
    rw [parents, mem_insert, mem_singleton] at ha
    rcases ha with l | r
    · rw [l] at two
      exact False.elim (S.support_not_adj (K.classWire_raw 7) (K.classWire_raw 2) two (S.adj_symm P.edge27))
    · rw [r] at one
      exact False.elim (P.off17 (S.support_dominates (K.classWire_raw 5) one _ (S.adj_symm P.edge75)))

end Group4.L124536

namespace PEqualNP.Outside.Group4LMeta124412.OrderedCircuit.Sparse

open Finset

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

def OnSide (_ : D.Sparse) (gate vertex parent : Fin N) : Prop :=
  D.isOr gate = false ∧ parent ∈ D.parents gate ∧ D.value {vertex} parent = true ∧
    ∀ other ∈ D.parents gate, other ≠ parent → D.value {vertex} other = false

theorem side_unique {g v a b : Fin N} (ha : S.OnSide g v a) (hb : S.OnSide g v b) : a = b := by
  by_contra ne
  have notB := ha.2.2.2 b hb.2.1 (Ne.symm ne)
  exact Bool.false_ne_true (notB.symm.trans hb.2.2.1)

private theorem side_of_parents {g v a b : Fin N} (hg : D.isOr g = false)
    (ha : a ∈ D.parents g) (hb : b ∈ D.parents g) (neq : a ≠ b)
    (yes : D.value {v} a = true) (no : D.value {v} b = false) :
    S.OnSide g v a := by
  refine ⟨hg,ha,yes,?_⟩
  intro w hw hn
  rw [parent_pair_of_card ha hb neq, mem_insert, mem_singleton] at hw
  exact (hw.resolve_left hn) ▸ no

theorem pair_crosses {v w : Fin N} (hv : v ∈ D.input) (hw : w ∈ D.input) (h : S.Adj v w) :
    ∃ g a b, a ≠ b ∧ S.OnSide g v a ∧ S.OnSide g w b := by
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
    ∃ parent, parent ≠ D.endWire u ∧ S.OnSide g v parent := by
  obtain ⟨z,hz,ne⟩ := D.other_parent exit
  have zero : D.value {v} (D.endWire u) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (S.support_not_adj hu hv yes) edge
  exact ⟨z,ne,S.side_of_parents exit.2 hz (D.exit_parent exit) ne
    (S.exit_guard hu hv edge exit hz ne) zero⟩

theorem pin_own_side_dominates {u v g : Fin N} (hu : u ∈ D.input)
    (h : S.OnSide g v (D.endWire u)) :
    ∀ w, S.Adj u w → S.Adj v w := S.support_dominates hu h.2.2.1

theorem onSide_boundary {g v a : Fin N} (side : S.OnSide g v a) :
    g ∈ leaving D.parents (S.active v) := by
  rcases side with ⟨op,ha,active,other⟩
  have gi : g ∉ D.input := by
    intro gi
    simp [D.inputParents _ gi] at ha
  have ne : ∃ b ∈ D.parents g, b ≠ a := by
    have card := D.parentsCard _ gi
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((D.parents g).erase a).card by
      rw [card_erase_of_mem ha,card]
      decide)
    exact ⟨b,mem_of_mem_erase hb,ne_of_mem_erase hb⟩
  obtain ⟨b,hb,bne⟩ := ne
  have off : g ∉ S.active v := by
    intro live
    have yes := S.active_eq.mp live
    rw [D.gateValue _ _ gi, if_neg (by simp [op]), decide_eq_true_eq] at yes
    exact Bool.false_ne_true ((other b hb bne).symm.trans (yes b hb))
  simp only [leaving, mem_filter, mem_univ, true_and]
  exact ⟨off,a,S.active_eq.mpr active,ha⟩

theorem cut_budget {v : Fin N} (hv : v ∈ D.input) (branch : Finset (Fin N))
    (eachBranch : ∀ w ∈ branch, 2 ≤ D.outdeg w) (gates : Finset (Fin N))
    (counted : ∀ g ∈ gates, ∃ parent, S.OnSide g v parent) :
    gates.card ≤ 1 + (S.active v ∩ branch).card + (S.excess - branch.card) := by
  apply Nat.le_trans _ (S.boundary_le_branch_excess hv branch eachBranch)
  apply card_le_card
  intro g hg
  obtain ⟨p,hp⟩ := counted g hg
  exact S.onSide_boundary hp

end PEqualNP.Outside.Group4LMeta124412.OrderedCircuit.Sparse

namespace Group4.L124412.CutCheck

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
  let r : Cut := ⟨a.posA ||| b.posA, a.posB ||| b.posB, a.negA ||| b.negA,
    a.negB ||| b.negB, a.pinA ||| b.pinA, a.pinB ||| b.pinB⟩
  if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
      (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
  then none else some r

def selectEach {α : Type} : List α → List (α × List α)
  | [] => []
  | h :: t => (h,t) :: (selectEach t).map fun (x, rest) => (x,h :: rest)

def selectPairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest =>
    (selectEach rest).map (fun (b, others) => (a,b,others)) ++
    (selectPairs rest).map (fun (b,c,others) => (b,c,a :: others))

def next (v : Nat) (cuts : List Cut) : List (List Cut) :=
  let used := cuts.filter (touches v)
  let other := cuts.filter (fun c => !touches v c)
  (selectPairs used).filterMap fun (a,b,rest) =>
    (merge (aligned v a) (aligned v b)).map fun output => output :: (rest ++ other)

def excessAt (cap : List Nat) (cuts : List Cut) (v : Nat) : Nat :=
  ((cuts.filter (touches v)).length - cap.getD v 0)

def maxVertex (cap : List Nat) (cuts : List Cut) : Nat :=
  (List.range cap.length).foldl (fun best u =>
    if excessAt cap cuts best < excessAt cap cuts u then u else best) 0

def rejects (cap : List Nat) : Nat → List Cut → Bool
  | 0, _ => false
  | steps + 1, cuts =>
    let v := maxVertex cap cuts
    if excessAt cap cuts v == 0 then false
    else (next v cuts).all (rejects cap steps)

theorem selectEach_complete {α : Type} (prior after : List α) (chosen : α) :
    (chosen,prior ++ after) ∈ selectEach (prior ++ chosen :: after) := by
  induction prior with
  | nil => simp [selectEach]
  | cons a rest ih =>
    rw [List.cons_append, List.cons_append, selectEach]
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
    rw [List.cons_append, List.cons_append, List.cons_append, selectPairs]
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨(a,b,rest ++ between ++ after),ih,rfl⟩

theorem rejects_sound {P : List Cut → Prop} {cap : List Nat}
    (cover : ∀ {cuts v}, P cuts → 0 < excessAt cap cuts v → ∃ child ∈ next v cuts, P child)
    {fuel : Nat} {cuts : List Cut} (rejection : rejects cap fuel cuts = true) : ¬ P cuts := by
  induction fuel generalizing cuts with
  | zero => simp [rejects] at rejection
  | succ fuel ih =>
    intro possible
    let vertex := maxVertex cap cuts
    by_cases exhausted : excessAt cap cuts vertex = 0
    · simp [rejects,vertex,exhausted] at rejection
    · have ready : 0 < excessAt cap cuts vertex := Nat.pos_of_ne_zero exhausted
      obtain ⟨child,inChild,good⟩ := cover possible ready
      have children : (next vertex cuts).all (rejects cap fuel) = true := by
        simpa [rejects,vertex,exhausted] using rejection
      exact ih (List.all_eq_true.mp children child inChild) good

end Group4.L124412.CutCheck

namespace Group4.L124412.CutCheck

def key (c : Cut) : Nat × Nat × Nat × Nat := (c.posA,c.posB,c.negA,c.negB)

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
  | [], history => some history
  | current :: rest, history => (step current history).bind (walkChildren step rest)

def check (cap : List Nat) : Nat → List Cut → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _+1, _, [] => none
  | fuel+1, board, v :: history =>
    if excessAt cap board v == 0 then none
    else walkChildren (check cap fuel) ((next v board).map canonical) history

private theorem anyChecked {step : List Cut → List Nat → Option (List Nat)}
    {all : List (List Cut)} {input output : List Nat}
    (checked : walkChildren step all input = some output) {want : List Cut} (hw : want ∈ all) :
    ∃ before after, step want before = some after := by
  induction all generalizing input with
  | nil => cases hw
  | cons top rest ih =>
    simp only [walkChildren] at checked
    cases hs : step top input with
    | none => simp [hs] at checked
    | some mid =>
      rw [hs] at checked
      rcases List.mem_cons.mp hw with same | tail
      · subst want
        exact ⟨input,mid,hs⟩
      · exact ih checked tail

theorem check_sound {P : List Cut → Prop} {cap : List Nat}
    (cover : ∀ {board v}, P board → 0 < excessAt cap board v →
      ∃ child ∈ next v board, P (canonical child))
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
      · simp [check,empty] at checked
      · have over : 0 < excessAt cap board vertex := Nat.pos_of_ne_zero empty
        obtain ⟨child,mem,yes⟩ := cover possible over
        have ok : walkChildren (check cap fuel) ((next vertex board).map canonical) past = some remainder := by
          simpa [check,empty] using checked
        obtain ⟨front,back,run⟩ := anyChecked ok (List.mem_map_of_mem mem)
        exact ih run yes

end Group4.L124412.CutCheck

namespace Group4.L124412.CutCheck

structure Model (cap : List Nat) where
  side : Nat → Nat → Bool → Bool
  opposite : ∀ gate v, side gate v false = true → side gate v true = false
  capacity : ∀ (v : Nat) (gates : List Nat), gates.Nodup →
    (∀ g ∈ gates, ∃ b, side g v b = true) → gates.length ≤ cap.getD v 0

structure Paints {cap : List Nat} (M : Model cap) (c : Cut) (g : Nat) (o : Bool) : Prop where
  left : ∀ v, c.posA.testBit v = true → M.side g v o = true
  right : ∀ v, c.posB.testBit v = true → M.side g v (!o) = true
  forbidsLeft : ∀ v, c.negA.testBit v = true → M.side g v o = false
  forbidsRight : ∀ v, c.negB.testBit v = true → M.side g v (!o) = false

def Bare (c : Cut) : Prop := c.pinA = 0 ∧ c.pinB = 0

def Feasible {cap : List Nat} (M : Model cap) (board : List Cut) : Prop :=
  ∀ c ∈ board, Bare c ∧ ∃ code : Nat × Bool, Paints M c code.1 code.2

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

private theorem paintedAlign {cap : List Nat} {M : Model cap} {g v : Nat} {o : Bool}
    {c : Cut} (h : Paints M c g o) (touch : touches v c = true) :
    ∃ color : Bool, Paints M (aligned v c) g color ∧ M.side g v color = true := by
  rw [touches, Nat.testBit_or, Bool.or_eq_true] at touch
  by_cases yes : c.posA.testBit v = true
  · exact ⟨o,by simpa [aligned,yes] using h,h.left _ yes⟩
  · have other := touch.resolve_left yes
    exact ⟨!o,by simpa [aligned,yes] using paintedFlip h,h.right _ other⟩

private theorem bareAlign {c : Cut} (base : Bare c) (v : Nat) : Bare (aligned v c) := by
  rcases base with ⟨a,b⟩
  by_cases has : c.posA.testBit v = true <;> simp [aligned,has,Bare,flip,a,b]

private theorem noOverlap {p q : Nat}
    (separate : ∀ v, p.testBit v = true → q.testBit v = true → False) :
    p &&& q = 0 := by
  apply Nat.eq_of_testBit_eq
  intro v
  simp only [Nat.testBit_and, Nat.zero_testBit]
  cases hp : p.testBit v <;> cases hq : q.testBit v <;> first
  | rfl
  | exact False.elim (separate v hp hq)

private theorem paintedMerge {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
    {a b : Cut} (ha : Paints M a g o) (hb : Paints M b g o)
    (pa : Bare a) (pb : Bare b) : ∃ r, merge a b = some r ∧ Bare r ∧ Paints M r g o := by
  let r : Cut := ⟨a.posA ||| b.posA, a.posB ||| b.posB, a.negA ||| b.negA,
    a.negB ||| b.negB, a.pinA ||| b.pinA, a.pinB ||| b.pinB⟩
  have all : Paints M r g o := by
    constructor
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.left v) (hb.left v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.right v) (hb.right v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.forbidsLeft v) (hb.forbidsLeft v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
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
  · simp [r,Bare,pa.1,pa.2,pb.1,pb.2]

private theorem insert_mem {x a : Cut} {board : List Cut}
    (h : x ∈ insert a board) : x = a ∨ x ∈ board := by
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

theorem feasible_canonical {cap : List Nat} {M : Model cap} {board : List Cut}
    (h : Feasible M board) : Feasible M (canonical board) := by
  induction board with
  | nil => intro x hx; cases hx
  | cons a list ih =>
    have tail : Feasible M list := fun c hc => h c (List.mem_cons_of_mem _ hc)
    intro c hc
    change c ∈ insert (if noLater a (flip a) then a else flip a) (canonical list) at hc
    rcases insert_mem hc with new | old
    · obtain ⟨pins,s,actual⟩ := h a List.mem_cons_self
      rw [new]
      by_cases earlier : noLater a (flip a) = true
      · simpa [earlier] using h a List.mem_cons_self
      · simp only [earlier, ite_false]
        exact ⟨⟨pins.2,pins.1⟩,⟨s.1,!s.2⟩,paintedFlip actual⟩
    · exact ih tail c old

private theorem collision {α β : Type} [DecidableEq β] (f : α → β) (l : List α)
    (duplicated : ¬(l.map f).Nodup) :
    ∃ pre mid post a b, l = pre ++ a :: (mid ++ b :: post) ∧ f a = f b := by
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
    (possible : Feasible M board) (over : 0 < excessAt cap board v) :
    ∃ child ∈ next v board, Feasible M child := by
  classical
  let used := board.filter (touches v)
  let code (c : Cut) : Nat × Bool :=
    if h : c ∈ board then Classical.choose (possible c h).2 else (0,false)
  have paint (c : Cut) (hc : c ∈ board) : Paints M c (code c).1 (code c).2 := by
    have chosen := Classical.choose_spec (possible c hc).2
    simpa [code,hc] using chosen
  have isOn (c : Cut) (hc : c ∈ used) : ∃ o, M.side (code c).1 v o = true := by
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
    · rfl
    · exact False.elim (noDouble M (o := false) ta tb)
    · exact False.elim (noDouble M (o := true) ta tb)
    · rfl
  rw [← color] at pb
  obtain ⟨out,existsMerge,outZero,outPainted⟩ := paintedMerge pa pb
    (bareAlign (possible a aTest.1).1 v) (bareAlign (possible b bTest.1).1 v)
  let other := board.filter (fun c => !touches v c)
  let tail := pre ++ mid ++ post
  refine ⟨out :: (tail ++ other),?_,?_⟩
  · apply List.mem_filterMap.mpr
    refine ⟨(a,b,tail),?_,?_⟩
    · change (a,b,tail) ∈ selectPairs used
      rw [shape]
      exact selectPairs_complete pre mid post a b
    · change ((merge (aligned v a) (aligned v b)).map (fun c => c :: (tail ++ other))) =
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

theorem model_excluded {cap : List Nat} {fuel : Nat} {board : List Cut} {recipe : List Nat}
    (checked : check cap fuel board recipe = some []) (M : Model cap) : ¬Feasible M board := by
  apply check_sound (P := Feasible M) ?_ checked
  intro board v possible over
  obtain ⟨child,listed,good⟩ := stepCovers M possible over
  exact ⟨child,listed,feasible_canonical good⟩

end Group4.L124412.CutCheck

namespace Group4.L124412.CutCheck

open Finset
open Group4.L124412.Finite
open PEqualNP.Outside.Group4LMeta124412
open OrderedCircuit

def rootMask (n : Nat) (p : Nat → Bool) : Nat :=
  maskOf ((List.range n).filter p)

theorem rootMask_bit {n v : Nat} {p : Nat → Bool} :
    (rootMask n p).testBit v = true ↔ v < n ∧ p v = true := by
  simp [rootMask, maskOf_bit]

def rootEdge (graph : Graph) (a b : Nat) : Bool :=
  (neighborhoods graph a).testBit b

def branchPair (graph : Graph) (u : Nat) (a b : Nat) : Bool :=
  decide (a < b) && (!u.testBit a && (!u.testBit b && rootEdge graph a b))

def pairCut (a b : Nat) : Cut := ⟨1 <<< a, 1 <<< b, 0, 0, 0, 0⟩

def pinBlocked (n : Nat) (graph : Graph) (u a b : Nat) : Bool :=
  (u.testBit b && decide (b ≠ a)) ||
    (List.range n).any (fun z => rootEdge graph a z && !rootEdge graph b z)

def pinCut (n : Nat) (graph : Graph) (u a : Nat) : Cut :=
  ⟨1 <<< a, rootMask n (rootEdge graph a), rootMask n (pinBlocked n graph u a), 0, 0, 0⟩

def rootCuts (n : Nat) (graph : Graph) (u : Nat) : List Cut :=
  ((List.range n).flatMap fun a =>
    (List.range n).filterMap fun b =>
      if branchPair graph u a b then some (pairCut a b) else none) ++
    ((List.range n).filterMap fun a =>
      if u.testBit a then some (pinCut n graph u a) else none)

theorem rootCuts_cases {n u : Nat} {graph : Graph} {c : Cut}
    (member : c ∈ rootCuts n graph u) :
    (∃ a b : Fin n, branchPair graph u a.val b.val = true ∧ c = pairCut a.val b.val) ∨
      (∃ a : Fin n, u.testBit a.val = true ∧ c = pinCut n graph u a.val) := by
  rcases List.mem_append.mp member with edge | pin
  · obtain ⟨a,ha,hit⟩ := List.mem_flatMap.mp edge
    obtain ⟨b,hb,found⟩ := List.mem_filterMap.mp hit
    have aLt : a < n := List.mem_range.mp ha
    have bLt : b < n := List.mem_range.mp hb
    by_cases h : branchPair graph u a b = true
    · exact Or.inl ⟨⟨a,aLt⟩,⟨b,bLt⟩,h,by simpa [h,eq_comm] using found⟩
    · simp [h] at found
  · obtain ⟨a,ha,found⟩ := List.mem_filterMap.mp pin
    have aLt : a < n := List.mem_range.mp ha
    by_cases h : u.testBit a = true
    · exact Or.inr ⟨⟨a,aLt⟩,h,by simpa [h,eq_comm] using found⟩
    · simp [h] at found

def rootBranchCount (n u : Nat) : Nat :=
  (List.range n).countP (fun w => !u.testBit w)

def rootEligible (n : Nat) (graph : Graph) (u v w : Nat) : Bool :=
  !u.testBit w && (List.range n).all (fun z => !rootEdge graph w z || rootEdge graph v z)

def rootCap (n maxExcess : Nat) (graph : Graph) (u v : Nat) : Nat :=
  if u.testBit v then 1 else
    1 + (maxExcess - rootBranchCount n u) + (List.range n).countP (rootEligible n graph u v)

def rootCaps (n maxExcess : Nat) (graph : Graph) (u : Nat) : List Nat :=
  (List.range n).map (rootCap n maxExcess graph u)

theorem rootCaps_get {n v : Nat} (maxExcess : Nat) (graph : Graph) (u : Nat) (h : v < n) :
    (rootCaps n maxExcess graph u).getD v 0 = rootCap n maxExcess graph u v := by
  rw [List.getD_eq_getElem _ _ (by simpa [rootCaps] using h)]
  simp [rootCaps]

private theorem count_range_mask (n : Nat) (p : Nat → Bool) :
    (List.range n).countP p = ((univ : Finset (Fin n)).filter (fun v => p v.val = true)).card := by
  let marks := (List.range n).filter p
  let indices := (univ : Finset (Fin n)).filter (fun v => p v.val = true)
  have eq : marks.toFinset = indices.image Fin.val := by
    ext j
    rw [List.mem_toFinset, mem_image]
    constructor
    · intro h
      obtain ⟨h1,h2⟩ : j < n ∧ p j = true := by simpa [marks] using h
      exact ⟨⟨j,h1⟩, by simp [indices,h2], rfl⟩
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

noncomputable def wireColor (D : OrderedCircuit N) (g p : Fin N) : Bool := by
  classical
  exact decide (∃ a ∈ D.parents g, a < p)

theorem wireColor_other {g p q : Fin N} (hp : p ∈ D.parents g)
    (hq : q ∈ D.parents g) (ne : p ≠ q) : wireColor D g q = !wireColor D g p := by
  classical
  unfold wireColor
  rw [parent_pair_of_card hp hq ne]
  by_cases less : p < q
  · have notLess : ¬ q < p := not_lt_of_ge (le_of_lt less)
    simp [less,notLess]
  · have reverse : q < p := lt_of_le_of_ne (le_of_not_gt less) ne.symm
    simp [less,reverse]

noncomputable def actualSide (rep : Fin n → Fin N) (g v : Nat) (b : Bool) : Bool := by
  classical
  exact if hg : g < N then
    if hv : v < n then
      decide (∃ p, S.OnSide ⟨g,hg⟩ (rep ⟨v,hv⟩) p ∧ wireColor D ⟨g,hg⟩ p = b)
    else false
  else false

theorem actualSide_iff (rep : Fin n → Fin N) (g : Fin N) (v : Fin n) (b : Bool) :
    actualSide S rep g.val v.val b = true ↔
      ∃ p, S.OnSide g (rep v) p ∧ wireColor D g p = b := by
  simp [actualSide,g.isLt,v.isLt]

theorem actualSide_bounds (rep : Fin n → Fin N) {g v : Nat} {b : Bool}
    (h : actualSide S rep g v b = true) : g < N ∧ v < n := by
  by_cases gOk : g < N
  · by_cases vOk : v < n
    · exact ⟨gOk,vOk⟩
    · simp [actualSide,gOk,vOk] at h
  · simp [actualSide,gOk] at h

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
  · rw [last] at on
    exact D.unique_user exit.1 on.2.1
  · have eq := D.unique_user hnext.1 on.2.1
    have op := on.1
    rw [eq,hnext.2] at op
    contradiction

theorem root_capacity (rep : Fin n → Fin N) (input : ∀ v, rep v ∈ D.input)
    (separate : Function.Injective (fun v => D.endWire (rep v)))
    (graph : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true ↔ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) (v : Fin n) (gates : Finset (Fin N))
    (counted : ∀ g ∈ gates, ∃ p, S.OnSide g (rep v) p) :
    gates.card ≤ (rootCaps n maxExcess graph u).getD v.val 0 := by
  classical
  rw [rootCaps_get _ _ _ v.isLt]
  by_cases noFork : u.testBit v.val = true
  · obtain ⟨ex,hex⟩ := S.find_and_exit (input v) ((unbranchSpec v).mp noFork)
    have sub : gates ⊆ {ex} := by
      intro g hg
      obtain ⟨p,hp⟩ := counted g hg
      exact Finset.mem_singleton.mpr (unbranch_onSide_gate S (input v) hex hp)
    have count := card_le_card sub
    simpa [rootCap,noFork] using count
  · let forked := (univ : Finset (Fin n)).filter (fun w => !u.testBit w.val = true)
    let terminal (w : Fin n) := D.endWire (rep w)
    let branch := forked.image terminal
    have cardBranch : branch.card = rootBranchCount n u := by
      rw [card_image_of_injective forked separate]
      exact (count_range_mask n (fun w => !u.testBit w)).symm
    have each : ∀ w ∈ branch, 2 ≤ D.outdeg w := by
      intro w hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      have off : !u.testBit j.val = true := (mem_filter.mp hj).2
      have warm : S.Branch (rep j) := by
        by_contra no
        rw [(unbranchSpec j).mpr no] at off
        contradiction
      exact warm
    let sources := (univ : Finset (Fin n)).filter (fun w => rootEligible n graph u v.val w.val = true)
    have inclusion : S.active (rep v) ∩ branch ⊆ sources.image terminal := by
      intro w hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_inter.mp hw).2
      have sig := S.active_eq.mp (mem_inter.mp hw).1
      have dominates (z : Fin n) (edge : rootEdge graph j.val z.val = true) :
          rootEdge graph v.val z.val = true :=
        (edgeSpec v z).mpr (S.support_dominates (input j) sig (rep z) ((edgeSpec j z).mp edge))
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by
        unfold rootEligible
        rw [Bool.and_eq_true]
        refine ⟨(mem_filter.mp hj).2, List.all_eq_true.mpr ?_⟩
        intro z hz
        let z' : Fin n := ⟨z,List.mem_range.mp hz⟩
        by_cases alt : rootEdge graph j.val z = true
        · exact Bool.or_eq_true_iff.mpr (Or.inr (dominates z' alt))
        · simp [Bool.eq_false_iff.mpr alt]⟩, rfl⟩
    have sigCount : (S.active (rep v) ∩ branch).card ≤ (List.range n).countP (rootEligible n graph u v.val) := by
      exact (card_le_card inclusion).trans ((card_image_le).trans
        ((count_range_mask n (rootEligible n graph u v.val)).symm.le))
    have spend := S.cut_budget (input v) branch each gates counted
    have extra : S.excess - branch.card ≤ maxExcess - rootBranchCount n u := by
      rw [cardBranch]
      exact Nat.sub_le_sub_right excessBound _
    simp only [rootCap,noFork,Bool.false_eq_true,ite_false]
    omega

end Actual

end Group4.L124412.CutCheck

namespace Group4.L124412.CutCheck

open Finset
open Group4.L124412.Finite
open PEqualNP.Outside.Group4LMeta124412
open OrderedCircuit

section Actual

variable {N n : Nat} {D : OrderedCircuit N} (S : D.Sparse)

theorem actualSide_capacity (rep : Fin n → Fin N) (cap : List Nat)
    (bound : ∀ v : Fin n, ∀ gates : Finset (Fin N),
      (∀ g ∈ gates, ∃ p, S.OnSide g (rep v) p) → gates.card ≤ cap.getD v.val 0)
    (v : Nat) (gates : List Nat) (unique : gates.Nodup)
    (hit : ∀ g ∈ gates, ∃ b, actualSide S rep g v b = true) :
    gates.length ≤ cap.getD v 0 := by
  classical
  by_cases vOk : v < n
  · let j : Fin n := ⟨v,vOk⟩
    have bounded (g : Nat) (hg : g ∈ gates) : g < N := by
      obtain ⟨b,hb⟩ := hit g hg
      exact (actualSide_bounds S rep hb).1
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
      rw [← List.toFinset_card_of_nodup unique, ← mapEq,
        card_image_of_injective actual Fin.val_injective]
    have used := bound j actual (by
      intro g hg
      obtain ⟨b,ok⟩ := hit g.val (mem_filter.mp hg).2
      obtain ⟨p,on,_⟩ := (actualSide_iff S rep g j b).mp ok
      exact ⟨p,on⟩)
    simpa [count,j] using used
  · cases gates with
    | nil => exact Nat.zero_le _
    | cons g gates =>
      obtain ⟨b,ok⟩ := hit g List.mem_cons_self
      exact (vOk (actualSide_bounds S rep ok).2).elim

noncomputable def numberedRootModel (rep : Fin n → Fin N) (input : ∀ v, rep v ∈ D.input)
    (separate : Function.Injective (fun v => D.endWire (rep v)))
    (graph : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true ↔ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) : Model (rootCaps n maxExcess graph u) where
  side := actualSide S rep
  opposite := actualSide_opposite S rep
  capacity := actualSide_capacity S rep _
    (root_capacity S rep input separate graph u maxExcess edgeSpec unbranchSpec excessBound)

private theorem oneBit_hit {a v : Nat} (h : (1 <<< a).testBit v = true) : v = a := by
  rw [one_shift_test] at h
  exact of_decide_eq_true h

theorem rootCuts_feasible (rep : Fin n → Fin N) (input : ∀ v, rep v ∈ D.input)
    (separate : Function.Injective (fun v => D.endWire (rep v)))
    (graph : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true ↔ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) :
    Feasible (numberedRootModel S rep input separate graph u maxExcess edgeSpec unbranchSpec
      excessBound) (rootCuts n graph u) := by
  intro cut member
  rcases rootCuts_cases member with ⟨a,b,yes,rfl⟩ | ⟨a,unbranched,rfl⟩
  · have on : rootEdge graph a.val b.val = true := by
      simp only [branchPair,Bool.and_eq_true] at yes
      exact yes.2.2.2
    obtain ⟨g,x,y,ne,hx,hy⟩ := S.pair_crosses (input a) (input b) ((edgeSpec a b).mp on)
    refine ⟨⟨rfl,rfl⟩,⟨g.val,wireColor D g x⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v vbit
      have same : v = a.val := oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g a _).mpr ⟨x,hx,rfl⟩
    · intro v vbit
      have same : v = b.val := oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g b _).mpr ⟨y,hy,wireColor_other hx.2.1 hy.2.1 ne⟩
    · intro v absent
      simp [pairCut] at absent
    · intro v absent
      simp [pairCut] at absent
  · obtain ⟨g,exit⟩ := S.find_and_exit (input a) ((unbranchSpec a).mp unbranched)
    let endParent := D.endWire (rep a)
    have own : S.OnSide g (rep a) endParent := S.pin_occupies_side (input a) exit
    refine ⟨⟨rfl,rfl⟩,⟨g.val,wireColor D g endParent⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v vbit
      have same : v = a.val := oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g a _).mpr ⟨endParent,own,rfl⟩
    · intro v vbit
      obtain ⟨vlt,neighbor⟩ := rootMask_bit.mp vbit
      let b : Fin n := ⟨v,vlt⟩
      obtain ⟨p,other,on⟩ := S.pin_neighbors_cross (input a) (input b)
        ((edgeSpec a b).mp neighbor) exit
      exact (actualSide_iff S rep g b _).mpr ⟨p,on,wireColor_other own.2.1 on.2.1 other.symm⟩
    · intro v vbit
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
      · rw [Bool.and_eq_true] at alt
        have noBranch : u.testBit b.val = true := alt.1
        have neVal : b.val ≠ a.val := of_decide_eq_true alt.2
        obtain ⟨gb,exitb⟩ := S.find_and_exit (input b) ((unbranchSpec b).mp noBranch)
        have path := (D.unbranch_singleton (input b) exitb (D.endWire (rep a))).mp onEnd.2.2.1
        have ends := D.paths_join_at_end (D.end_spec (rep a)).1 path
        exact neVal (congrArg Fin.val (separate ends).symm)
      · obtain ⟨w,wmem,collision⟩ := List.any_eq_true.mp alt
        let c : Fin n := ⟨w,List.mem_range.mp wmem⟩
        rw [Bool.and_eq_true] at collision
        obtain ⟨aEdge,bAbsent⟩ := collision
        have reached := S.pin_own_side_dominates (input a) onEnd (rep c) ((edgeSpec a c).mp aEdge)
        have hit := (edgeSpec b c).mpr reached
        have missing : rootEdge graph b.val c.val = false := by simpa using bAbsent
        exact Bool.false_ne_true (missing.symm.trans hit)
    · intro v vbit
      simp [pinCut] at vbit

end Actual

def widenActualModel {cap wider : List Nat} (M : Model cap)
    (more : ∀ v, cap.getD v 0 ≤ wider.getD v 0) : Model wider where
  side := M.side
  opposite := M.opposite
  capacity := fun v gates hd hp => (M.capacity v gates hd hp).trans (more v)

theorem feasible_subboard {cap wider : List Nat} {M : Model cap} {full board : List Cut}
    (possible : Feasible M full) (subset : ∀ c ∈ board, c ∈ full)
    (more : ∀ v, cap.getD v 0 ≤ wider.getD v 0) :
    Feasible (widenActualModel M more) board := by
  intro c hc
  obtain ⟨hBare,k,painted⟩ := possible c (subset c hc)
  exact ⟨hBare,k,⟨painted.left,painted.right,painted.forbidsLeft,painted.forbidsRight⟩⟩

end Group4.L124412.CutCheck

namespace Group4.L124536.CertifiedCuts

open Group4.L124412.CutCheck

structure Core where
  graph : List Nat
  unbranched : Nat
  cuts : List Cut
  capacities : List Nat
  trace : List Nat

def Core.supported (e : Core) : Bool :=
  e.capacities.length == e.graph.length &&
    ((List.range e.graph.length).all fun v =>
      decide ((rootCaps e.graph.length 5 e.graph e.unbranched).getD v 0 ≤
        e.capacities.getD v 0)) &&
    e.cuts.all (fun c => (canonical (rootCuts e.graph.length e.graph e.unbranched)).contains c)

def Core.refuted (e : Core) : Bool :=
  check e.capacities (e.cuts.length+1) e.cuts e.trace == some []

private theorem Core.excluded (e : Core) (support : e.supported = true) (replay : e.refuted = true)
    (M : Model (rootCaps e.graph.length 5 e.graph e.unbranched)) :
    ¬ Feasible M (rootCuts e.graph.length e.graph e.unbranched) := by
  intro positive
  simp only [Core.supported,Bool.and_eq_true,beq_iff_eq] at support
  have bound (v : Nat) : (rootCaps e.graph.length 5 e.graph e.unbranched).getD v 0 ≤
      e.capacities.getD v 0 := by
    by_cases inside : v < e.graph.length
    · exact of_decide_eq_true (List.all_eq_true.mp support.1.2 v (List.mem_range.mpr inside))
    · have len : (rootCaps e.graph.length 5 e.graph e.unbranched).length = e.graph.length := by
        simp [rootCaps]
      rw [List.getD_eq_default _ _ (by omega : (rootCaps e.graph.length 5 e.graph e.unbranched).length ≤ v)]
      exact Nat.zero_le _
  have subset (c : Cut) (hc : c ∈ e.cuts) :
      c ∈ canonical (rootCuts e.graph.length e.graph e.unbranched) :=
    List.contains_iff_mem.mp (List.all_eq_true.mp support.2 c hc)
  have smaller := feasible_subboard (feasible_canonical positive) subset bound
  have replayed := beq_iff_eq.mp replay
  exact (model_excluded replayed (widenActualModel M bound)) smaller

def core0 : Core :=
  ⟨[730, 213, 194, 65, 387, 256, 15, 23, 48, 1], 812,
    [⟨1,16,0,0,0,0⟩, ⟨1,64,0,0,0,0⟩, ⟨1,128,0,0,0,0⟩, ⟨1,512,0,301,0,0⟩, ⟨2,16,0,0,0,0⟩, ⟨2,128,0,0,0,0⟩, ⟨4,194,1018,0,0,0⟩, ⟨8,65,1013,0,0,0⟩, ⟨16,128,0,0,0,0⟩, ⟨32,256,975,0,0,0⟩, ⟨48,256,0,767,0,0⟩],
    [12, 2, 1, 1, 2, 1, 2, 2, 1, 1], [1, 5, 6, 4, 4, 4]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support0 : core0.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay0 : core0.refuted = true := by decide +kernel

def core1 : Core :=
  ⟨[730, 213, 194, 65, 387, 256, 143, 87, 48, 1], 812,
    [⟨1,16,0,0,0,0⟩, ⟨1,64,0,0,0,0⟩, ⟨1,128,0,0,0,0⟩, ⟨1,512,0,301,0,0⟩, ⟨2,16,0,0,0,0⟩, ⟨2,128,0,0,0,0⟩, ⟨4,194,1018,0,0,0⟩, ⟨8,65,885,0,0,0⟩, ⟨16,128,0,0,0,0⟩, ⟨32,256,975,0,0,0⟩, ⟨48,256,0,767,0,0⟩, ⟨64,128,0,0,0,0⟩],
    [14, 2, 1, 1, 2, 1, 2, 2, 1, 1], [1, 5, 4, 4, 4]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support1 : core1.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay1 : core1.refuted = true := by decide +kernel

def core2 : Core :=
  ⟨[730, 213, 194, 65, 387, 256, 143, 599, 48, 129], 812,
    [⟨1,16,0,0,0,0⟩, ⟨1,64,0,0,0,0⟩, ⟨1,128,0,0,0,0⟩, ⟨2,16,0,0,0,0⟩, ⟨2,128,0,0,0,0⟩, ⟨4,194,1018,0,0,0⟩, ⟨8,65,885,0,0,0⟩, ⟨16,128,0,0,0,0⟩, ⟨32,256,975,0,0,0⟩, ⟨48,256,0,767,0,0⟩, ⟨64,128,0,0,0,0⟩, ⟨129,512,0,429,0,0⟩],
    [13, 2, 1, 1, 2, 1, 2, 2, 1, 1], [1, 5, 4, 4, 4]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support2 : core2.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay2 : core2.refuted = true := by decide +kernel

def core3 : Core :=
  ⟨[730, 213, 194, 65, 387, 256, 399, 87, 112, 1], 812,
    [⟨1,16,0,0,0,0⟩, ⟨1,64,0,0,0,0⟩, ⟨1,128,0,0,0,0⟩, ⟨1,512,0,301,0,0⟩, ⟨2,16,0,0,0,0⟩, ⟨2,128,0,0,0,0⟩, ⟨4,194,1018,0,0,0⟩, ⟨8,65,885,0,0,0⟩, ⟨16,128,0,0,0,0⟩, ⟨32,256,911,0,0,0⟩, ⟨64,128,0,0,0,0⟩, ⟨112,256,0,767,0,0⟩],
    [14, 2, 1, 1, 2, 1, 3, 2, 1, 1], [1, 5, 4, 4, 4]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support3 : core3.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay3 : core3.refuted = true := by decide +kernel

def core4 : Core :=
  ⟨[730, 213, 194, 65, 387, 256, 399, 599, 112, 129], 812,
    [⟨1,16,0,0,0,0⟩, ⟨1,64,0,0,0,0⟩, ⟨1,128,0,0,0,0⟩, ⟨2,16,0,0,0,0⟩, ⟨2,128,0,0,0,0⟩, ⟨4,194,1018,0,0,0⟩, ⟨8,65,885,0,0,0⟩, ⟨16,128,0,0,0,0⟩, ⟨32,256,911,0,0,0⟩, ⟨64,128,0,0,0,0⟩, ⟨112,256,0,767,0,0⟩, ⟨129,512,0,429,0,0⟩],
    [13, 2, 1, 1, 2, 1, 3, 2, 1, 1], [1, 5, 4, 4, 4]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support4 : core4.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay4 : core4.refuted = true := by decide +kernel

def core5 : Core :=
  ⟨[730, 213, 210, 81, 399, 256, 143, 87, 48, 1], 812,
    [⟨2,16,0,0,0,0⟩, ⟨2,128,0,0,0,0⟩, ⟨4,210,1018,0,0,0⟩, ⟨16,128,0,0,0,0⟩, ⟨32,256,975,0,0,0⟩, ⟨64,128,0,0,0,0⟩],
    [14, 2, 1, 1, 3, 1, 2, 2, 1, 1], [1, 7, 7, 7]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support5 : core5.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay5 : core5.refuted = true := by decide +kernel

def core6 : Core :=
  ⟨[730, 213, 210, 81, 399, 256, 143, 599, 48, 129], 812,
    [⟨2,16,0,0,0,0⟩, ⟨2,128,0,0,0,0⟩, ⟨4,210,1018,0,0,0⟩, ⟨16,128,0,0,0,0⟩, ⟨32,256,975,0,0,0⟩, ⟨64,128,0,0,0,0⟩, ⟨129,512,0,429,0,0⟩],
    [13, 2, 1, 1, 3, 1, 2, 2, 1, 1], [1, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support6 : core6.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay6 : core6.refuted = true := by decide +kernel

def core7 : Core :=
  ⟨[730, 213, 210, 81, 399, 256, 399, 87, 112, 1], 812,
    [⟨2,16,0,0,0,0⟩, ⟨2,128,0,0,0,0⟩, ⟨4,210,1018,0,0,0⟩, ⟨16,128,0,0,0,0⟩, ⟨32,256,911,0,0,0⟩, ⟨64,128,0,0,0,0⟩],
    [14, 2, 1, 1, 3, 1, 3, 2, 1, 1], [1, 7, 7, 7]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support7 : core7.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay7 : core7.refuted = true := by decide +kernel

def core8 : Core :=
  ⟨[730, 213, 210, 81, 399, 256, 399, 599, 112, 129], 812,
    [⟨2,16,0,0,0,0⟩, ⟨2,128,0,0,0,0⟩, ⟨4,210,1018,0,0,0⟩, ⟨16,128,0,0,0,0⟩, ⟨32,256,911,0,0,0⟩, ⟨64,128,0,0,0,0⟩, ⟨129,512,0,429,0,0⟩],
    [13, 2, 1, 1, 3, 1, 3, 2, 1, 1], [1, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support8 : core8.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay8 : core8.refuted = true := by decide +kernel

def core11 : Core :=
  ⟨[342, 77, 219, 70, 5, 128, 143, 100, 1], 440,
    [⟨1,64,0,0,0,0⟩, ⟨1,256,0,185,0,0⟩, ⟨2,4,0,0,0,0⟩, ⟨2,64,0,0,0,0⟩, ⟨4,64,0,0,0,0⟩, ⟨8,70,502,0,0,0⟩, ⟨100,128,0,383,0,0⟩],
    [11, 3, 3, 1, 1, 1, 3, 1, 1], [2, 6, 6, 6, 6]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support11 : core11.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay11 : core11.refuted = true := by decide +kernel

def core12 : Core :=
  ⟨[342, 77, 219, 70, 5, 128, 399, 100, 65], 440,
    [⟨1,64,0,0,0,0⟩, ⟨2,64,0,0,0,0⟩, ⟨4,64,0,0,0,0⟩, ⟨5,16,0,429,0,0⟩, ⟨8,70,502,0,0,0⟩, ⟨65,256,0,249,0,0⟩, ⟨100,128,0,383,0,0⟩],
    [3, 3, 3, 1, 1, 1, 3, 1, 1], [2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support12 : core12.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay12 : core12.refuted = true := by decide +kernel

def core13 : Core :=
  ⟨[342, 77, 219, 70, 5, 128, 15, 36, 1], 408,
    [⟨1,4,0,0,0,0⟩, ⟨1,64,0,0,0,0⟩, ⟨1,256,0,185,0,0⟩, ⟨2,4,0,0,0,0⟩, ⟨2,64,0,0,0,0⟩, ⟨4,64,0,0,0,0⟩, ⟨5,16,0,429,0,0⟩, ⟨8,70,502,0,0,0⟩, ⟨36,128,0,383,0,0⟩],
    [10, 2, 9, 1, 1, 2, 2, 1, 1], [1, 6, 6, 6, 6]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support13 : core13.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay13 : core13.refuted = true := by decide +kernel

def core14 : Core :=
  ⟨[342, 77, 219, 70, 5, 128, 271, 36, 65], 408,
    [⟨1,4,0,0,0,0⟩, ⟨2,64,0,0,0,0⟩, ⟨4,64,0,0,0,0⟩, ⟨5,16,0,429,0,0⟩, ⟨8,70,502,0,0,0⟩, ⟨36,128,0,383,0,0⟩, ⟨65,256,0,249,0,0⟩],
    [2, 2, 3, 1, 1, 2, 2, 1, 1], [0, 2, 2, 2]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support14 : core14.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay14 : core14.refuted = true := by decide +kernel

def core15 : Core :=
  ⟨[342, 77, 219, 70, 5, 128, 143, 100, 1], 408,
    [⟨1,64,0,0,0,0⟩, ⟨1,256,0,185,0,0⟩, ⟨2,4,0,0,0,0⟩, ⟨2,64,0,0,0,0⟩, ⟨4,64,0,0,0,0⟩, ⟨5,16,0,429,0,0⟩, ⟨8,70,502,0,0,0⟩, ⟨100,128,0,383,0,0⟩],
    [10, 2, 3, 1, 1, 2, 3, 1, 1], [1, 2, 2, 2]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support15 : core15.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay15 : core15.refuted = true := by decide +kernel

def core16 : Core :=
  ⟨[342, 77, 219, 70, 5, 128, 399, 100, 65], 408,
    [⟨1,4,0,0,0,0⟩, ⟨2,64,0,0,0,0⟩, ⟨4,64,0,0,0,0⟩, ⟨5,16,0,429,0,0⟩, ⟨8,70,502,0,0,0⟩, ⟨65,256,0,249,0,0⟩, ⟨100,128,0,383,0,0⟩],
    [2, 2, 3, 1, 1, 2, 3, 1, 1], [0, 2, 2, 2]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support16 : core16.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay16 : core16.refuted = true := by decide +kernel

def core18 : Core :=
  ⟨[342, 77, 219, 70, 5, 128, 271, 36, 65], 184,
    [⟨1,64,0,0,0,0⟩, ⟨1,256,0,0,0,0⟩, ⟨2,4,0,0,0,0⟩, ⟨2,64,0,0,0,0⟩, ⟨4,64,0,0,0,0⟩, ⟨8,70,502,0,0,0⟩, ⟨36,128,0,383,0,0⟩, ⟨64,256,0,0,0,0⟩],
    [11, 3, 3, 1, 1, 1, 2, 1, 2], [2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support18 : core18.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay18 : core18.refuted = true := by decide +kernel

def core19 : Core :=
  ⟨[342, 77, 219, 70, 5, 128, 15, 292, 129], 184,
    [⟨2,4,0,0,0,0⟩, ⟨2,64,0,0,0,0⟩, ⟨4,64,0,0,0,0⟩, ⟨8,70,502,0,0,0⟩, ⟨32,128,219,0,0,0⟩],
    [11, 2, 3, 1, 1, 1, 2, 1, 2], [1, 6]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support19 : core19.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay19 : core19.refuted = true := by decide +kernel

def core20 : Core :=
  ⟨[342, 77, 219, 70, 5, 128, 271, 292, 193], 184,
    [⟨2,4,0,0,0,0⟩, ⟨2,64,0,0,0,0⟩, ⟨4,64,0,0,0,0⟩, ⟨8,70,502,0,0,0⟩, ⟨32,128,219,0,0,0⟩, ⟨64,256,0,0,0,0⟩],
    [12, 2, 3, 1, 1, 1, 2, 1, 2], [1, 6, 6, 6]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support20 : core20.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay20 : core20.refuted = true := by decide +kernel

def core21 : Core :=
  ⟨[342, 77, 219, 70, 5, 128, 143, 100, 1], 184,
    [⟨1,64,0,0,0,0⟩, ⟨1,256,0,0,0,0⟩, ⟨2,4,0,0,0,0⟩, ⟨2,64,0,0,0,0⟩, ⟨4,64,0,0,0,0⟩, ⟨8,70,502,0,0,0⟩, ⟨100,128,0,383,0,0⟩],
    [10, 3, 3, 1, 1, 1, 3, 1, 2], [2, 6, 6, 6, 6]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support21 : core21.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay21 : core21.refuted = true := by decide +kernel

def core22 : Core :=
  ⟨[342, 77, 219, 70, 5, 128, 143, 356, 129], 184,
    [⟨1,64,0,0,0,0⟩, ⟨1,256,0,0,0,0⟩, ⟨2,4,0,0,0,0⟩, ⟨2,64,0,0,0,0⟩, ⟨4,64,0,0,0,0⟩, ⟨5,16,0,429,0,0⟩, ⟨8,70,502,0,0,0⟩, ⟨32,128,155,0,0,0⟩, ⟨128,356,383,0,0,0⟩],
    [11, 2, 3, 1, 1, 1, 3, 1, 2], [1, 5, 2, 2, 2]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support22 : core22.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay22 : core22.refuted = true := by decide +kernel

def core23 : Core :=
  ⟨[66, 213, 218, 196, 390, 256, 15, 30, 48], 297,
    [⟨1,66,506,0,0,0⟩, ⟨2,16,0,0,0,0⟩, ⟨2,64,0,0,0,0⟩, ⟨2,128,0,0,0,0⟩, ⟨4,16,0,0,0,0⟩, ⟨4,128,0,0,0,0⟩, ⟨8,196,501,0,0,0⟩, ⟨16,128,0,0,0,0⟩, ⟨32,256,463,0,0,0⟩, ⟨48,256,0,255,0,0⟩],
    [1, 11, 2, 1, 2, 1, 2, 2, 1], [2, 5, 6, 4, 4, 4]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support23 : core23.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay23 : core23.refuted = true := by decide +kernel

def core24 : Core :=
  ⟨[66, 213, 218, 196, 390, 256, 143, 94, 48], 297,
    [⟨1,66,378,0,0,0⟩, ⟨2,16,0,0,0,0⟩, ⟨2,64,0,0,0,0⟩, ⟨2,128,0,0,0,0⟩, ⟨4,16,0,0,0,0⟩, ⟨4,128,0,0,0,0⟩, ⟨8,196,501,0,0,0⟩, ⟨16,128,0,0,0,0⟩, ⟨32,256,463,0,0,0⟩, ⟨48,256,0,255,0,0⟩, ⟨64,128,0,0,0,0⟩],
    [1, 13, 2, 1, 2, 1, 2, 2, 1], [2, 5, 4, 4, 4]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support24 : core24.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay24 : core24.refuted = true := by decide +kernel

def core25 : Core :=
  ⟨[66, 213, 218, 196, 390, 256, 399, 94, 112], 297,
    [⟨1,66,378,0,0,0⟩, ⟨2,16,0,0,0,0⟩, ⟨2,64,0,0,0,0⟩, ⟨2,128,0,0,0,0⟩, ⟨4,16,0,0,0,0⟩, ⟨4,128,0,0,0,0⟩, ⟨8,196,501,0,0,0⟩, ⟨16,128,0,0,0,0⟩, ⟨32,256,399,0,0,0⟩, ⟨64,128,0,0,0,0⟩, ⟨112,256,0,255,0,0⟩],
    [1, 13, 2, 1, 2, 1, 3, 2, 1], [2, 5, 4, 4, 4]⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem support25 : core25.supported = true := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16000 in
private theorem replay25 : core25.refuted = true := by decide +kernel

def cores : List Core := [
    core0, core1, core2, core3, core4, core5,
    core6, core7, core8, core11, core12, core13,
    core14, core15, core16, core18, core19, core20,
    core21, core22, core23, core24, core25
  ]

def cutCases : List (List Nat × Nat) := cores.map fun c => (c.graph, c.unbranched)

theorem cores_supported : cores.all Core.supported = true := by
  simp only [cores, List.all_cons, List.all_nil, Bool.and_self,
    support0, support1, support2, support3, support4, support5, support6,
    support7, support8, support11, support12, support13, support14, support15,
    support16, support18, support19, support20, support21, support22, support23,
    support24, support25]

theorem cores_refuted : cores.all Core.refuted = true := by
  simp only [cores, List.all_cons, List.all_nil, Bool.and_self,
    replay0, replay1, replay2, replay3, replay4, replay5, replay6,
    replay7, replay8, replay11, replay12, replay13, replay14, replay15,
    replay16, replay18, replay19, replay20, replay21, replay22, replay23,
    replay24, replay25]

theorem original_excluded {e : Core} (he : e ∈ cores)
    (M : Model (rootCaps e.graph.length 5 e.graph e.unbranched)) :
    ¬ Feasible M (rootCuts e.graph.length e.graph e.unbranched) :=
  e.excluded (List.all_eq_true.mp cores_supported e he) (List.all_eq_true.mp cores_refuted e he) M

theorem excluded_of_hit {g : List Nat} {u : Nat} (hit : (g,u) ∈ cutCases)
    (M : Model (rootCaps g.length 5 g u)) : ¬ Feasible M (rootCuts g.length g u) := by
  obtain ⟨e, he, eq⟩ := List.mem_map.mp hit
  have graphEq : e.graph = g := congrArg Prod.fst eq
  have unbranchEq : e.unbranched = u := congrArg Prod.snd eq
  subst g
  subst u
  exact original_excluded he M

end Group4.L124536.CertifiedCuts

namespace Group4.L124536

open PEqualNP.Outside.Group4LMeta124412
open Group4.L124412.CutCheck

theorem numbered_has_cut_model {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (Q : Numbered S n) (within : S.excess ≤ 5) :
    ∃ model : Model (rootCaps Q.actualGraph.length 5 Q.actualGraph Q.unbranchMask),
      Feasible model (rootCuts Q.actualGraph.length Q.actualGraph Q.unbranchMask) := by
  have separate : Function.Injective (fun v => D.endWire (Q.classWire v)) := by
    intro a b eq
    exact Q.classWire_end_injective eq
  have edge (a b : Fin n) :
      rootEdge Q.actualGraph a.val b.val = true ↔ S.Adj (Q.classWire a) (Q.classWire b) :=
    Q.graph_bit a b
  have label (a : Fin n) :
      Q.unbranchMask.testBit a.val = true ↔ ¬ S.Branch (Q.classWire a) :=
    Q.unbranch_mask_bit a
  have model : ∃ model : Model (rootCaps n 5 Q.actualGraph Q.unbranchMask),
      Feasible model (rootCuts n Q.actualGraph Q.unbranchMask) :=
    ⟨_, rootCuts_feasible S Q.classWire Q.classWire_raw separate Q.actualGraph
      Q.unbranchMask 5 edge label within⟩
  exact Eq.mp (congrArg (fun k =>
    ∃ model : Model (rootCaps k 5 Q.actualGraph Q.unbranchMask),
      Feasible model (rootCuts k Q.actualGraph Q.unbranchMask)) Q.graph_length.symm) model

end Group4.L124536

namespace PEqualNP.Outside.Group4LMeta124412.OrderedCircuit.Sparse

open Finset
open scoped BigOperators

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

def activeExcess (x : Fin N) : Nat :=
  ∑ w ∈ S.active x, (D.outdeg w - 1)

def TightBoundary (x : Fin N) : Prop :=
  (leaving D.parents (S.active x)).card = 1 + S.activeExcess x

private theorem edge_count (A : Finset (Fin N)) (used : ∀ w ∈ A, 1 ≤ D.outdeg w) :
    (∑ g : Fin N, (D.parents g ∩ A).card) =
      (∑ w ∈ A, (D.outdeg w - 1)) + A.card := by
  rw [← sum_uses D.parents A]
  change (∑ w ∈ A, D.outdeg w) = _
  rw [card_eq_sum_ones A, ← sum_add_distrib]
  exact sum_congr rfl fun w hw => (Nat.sub_add_cancel (used w hw)).symm

theorem active_used {x : Fin N} (hx : x ∈ D.input) {w : Fin N}
    (hw : w ∈ S.active x) : 1 ≤ D.outdeg w := by
  have hn : w ≠ S.output := by
    intro eq
    have on := S.active_eq.mp hw
    rw [eq, S.singletonFalse x hx] at on
    contradiction
  exact S.everyWireUsed w hn

private theorem leaving_parent {A : Finset (Fin N)} {g : Fin N}
    (h : g ∈ leaving D.parents A) : g ∉ A ∧ ∃ p ∈ A, p ∈ D.parents g := by
  simpa only [leaving,mem_filter,mem_univ,true_and] using h

theorem tight_parent_count {x g : Fin N} (hx : x ∈ D.input)
    (t : S.TightBoundary x) (hg : g ∈ S.active x) :
    (D.parents g ∩ S.active x).card ≤ 1 := by
  classical
  by_cases eq : g = x
  · subst g
    simp [D.inputParents _ hx]
  let A := S.active x
  let B := leaving D.parents A
  let f (w : Fin N) := (D.parents w ∩ A).card
  have xIn : x ∈ A := S.active_eq.mpr (by simp [D.inputValue _ _ hx])
  have takeA (w : Fin N) (hw : w ∈ A.erase x) : 1 ≤ f w :=
    card_pos.mpr (S.active_parent hx w (mem_of_mem_erase hw) (ne_of_mem_erase hw))
  have takeB (w : Fin N) (hw : w ∈ B) : 1 ≤ f w := by
    obtain ⟨_,p,hp,hread⟩ := leaving_parent (D := D) hw
    exact card_pos.mpr ⟨p,mem_inter.mpr ⟨hread,hp⟩⟩
  have dis : Disjoint (A.erase x) B := by
    rw [Finset.disjoint_left]
    intro w ha hb
    exact (leaving_parent (D := D) hb).1 (mem_of_mem_erase ha)
  by_contra! failure
  have strict : A.card - 1 < ∑ w ∈ A.erase x, f w := by
    have grow := Finset.sum_lt_sum (s := A.erase x) (f := fun _ => 1) (g := f)
      takeA ⟨g,mem_erase.mpr ⟨eq,hg⟩,failure⟩
    simpa [card_erase_of_mem xIn] using grow
  have bCount : B.card ≤ ∑ w ∈ B, f w := by
    simpa using Finset.sum_le_sum (s := B) (f := fun _ => 1) (g := f) takeB
  have fit := Finset.sum_le_sum_of_subset (f := f) (subset_univ (A.erase x ∪ B))
  rw [sum_union dis] at fit
  have total : ∑ w : Fin N, f w = S.activeExcess x + A.card :=
    edge_count A (fun w hw => S.active_used hx hw)
  have budget : B.card = 1 + S.activeExcess x := t
  have Apos : 0 < A.card := card_pos.mpr ⟨x,xIn⟩
  omega

private theorem gate_not_input {g p : Fin N} (read : p ∈ D.parents g) : g ∉ D.input := by
  intro h
  simpa [D.inputParents _ h] using read

theorem active_or_of_tight {x g : Fin N} (hx : x ∈ D.input) (t : S.TightBoundary x)
    (gInput : g ∉ D.input) (on : g ∈ S.active x) : D.isOr g = true := by
  by_contra! hop
  have no : D.isOr g = false := Bool.eq_false_iff.mpr hop
  have all : D.parents g ⊆ S.active x := by
    have value := S.active_eq.mp on
    rw [D.gateValue _ _ gInput] at value
    intro p hp
    exact S.active_eq.mpr ((by simpa [no] using value :
      ∀ q ∈ D.parents g, D.value {x} q = true) p hp)
  have one := S.tight_parent_count hx t on
  rw [inter_eq_left.mpr all, D.parentsCard _ gInput] at one
  omega

theorem tight_onSide {x g p : Fin N} (hx : x ∈ D.input) (t : S.TightBoundary x)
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
    · exact S.active_eq.mp active
    · have eq : w = q := mem_singleton.mp hw
      subst w
      exact qon)
  exact Bool.false_ne_true (op.symm.trans (S.active_or_of_tight hx t gInput (S.active_eq.mpr on)))

theorem tight_common_boundary_two {x y z p : Fin N}
    (hx : x ∈ D.input) (hy : y ∈ D.input) (hz : z ∈ D.input)
    (tx : S.TightBoundary x) (ty : S.TightBoundary y) (tz : S.TightBoundary z)
    (px : p ∈ S.active x) (py : p ∈ S.active y) (pz : p ∈ S.active z)
    (branch : 2 ≤ D.outdeg p) :
    ∃ g h, g ≠ h ∧
      (∃ a, S.OnSide g x a ∧ S.OnSide g y a ∧ S.OnSide g z a) ∧
      (∃ a, S.OnSide h x a ∧ S.OnSide h y a ∧ S.OnSide h z a) := by
  classical
  let A := S.active x ∩ (S.active y ∩ S.active z)
  let B := leaving D.parents A
  let f (w : Fin N) := (D.parents w ∩ A).card
  have pIn : p ∈ A := mem_inter.mpr ⟨px,mem_inter.mpr ⟨py,pz⟩⟩
  have parts {w : Fin N} (hw : w ∈ A) :
      w ∈ S.active x ∧ w ∈ S.active y ∧ w ∈ S.active z := by
    simpa only [A,mem_inter] using hw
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
    have gOn : g ∈ S.active x := S.active_eq.mpr (D.gate_true gInput
      ⟨a,hA.1,S.active_eq.mp (parts hA.2).1⟩ (by
        intro _
        rw [pair]
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact S.active_eq.mp (parts hA.2).1
        · have eq : w = b := mem_singleton.mp hw
          subst w
          exact S.active_eq.mp (parts hB.2).1))
    have small := S.tight_parent_count hx tx gOn
    have subsets : D.parents g ∩ A ⊆ D.parents g ∩ S.active x := by
      intro v hv
      exact mem_inter.mpr ⟨(mem_inter.mp hv).1,(parts (mem_inter.mp hv).2).1⟩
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
  have sumSub : (∑ w ∈ A.erase least ∪ B, f w) = ∑ w : Fin N, f w := by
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
        simpa only [B,leaving,mem_filter,mem_univ,true_and] using
          (show w ∉ A ∧ ∃ y ∈ A, y ∈ D.parents w from ⟨wIn,v,edge.2,edge.1⟩))
  have upper := Finset.sum_le_sum (s := A.erase least ∪ B) (f := f) (g := fun _ => 1)
    (fun w _ => f_le_one w)
  rw [sumSub, ← card_eq_sum_ones, card_union_of_disjoint dis, card_erase_of_mem leastIn] at upper
  have expense : 1 ≤ ∑ w ∈ A, (D.outdeg w - 1) := by
    have paid := single_le_sum (s := A) (f := fun v => D.outdeg v - 1) (fun _ _ => Nat.zero_le _) pIn
    omega
  have total := edge_count A (fun w hw => S.active_used hx (parts hw).1)
  change (∑ g : Fin N, f g) = _ at total
  have positive : 0 < A.card := card_pos.mpr ⟨p,pIn⟩
  have many : 2 ≤ B.card := by omega
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (B.erase g).card by rw [card_erase_of_mem hg]; omega)
  have onSide (v : Fin N) (hv : v ∈ B) :
      ∃ a, S.OnSide v x a ∧ S.OnSide v y a ∧ S.OnSide v z a := by
    obtain ⟨out,a,inside,read⟩ := leaving_parent (D := D) hv
    obtain ⟨ax,ay,az⟩ := parts inside
    have vInput := gate_not_input read
    have isAnd : D.isOr v = false := by
      apply Bool.eq_false_iff.mpr
      intro isOr
      have orPass {k : Fin N} (kOn : a ∈ S.active k) : v ∈ S.active k := by
        apply S.active_eq.mpr
        apply D.gate_true vInput ⟨a,read,S.active_eq.mp kOn⟩
        intro conflict
        rw [isOr] at conflict
        contradiction
      exact out (mem_inter.mpr ⟨orPass ax,mem_inter.mpr ⟨orPass ay,orPass az⟩⟩)
    exact ⟨a,S.tight_onSide hx tx isAnd read ax,S.tight_onSide hy ty isAnd read ay,
      S.tight_onSide hz tz isAnd read az⟩
  exact ⟨g,h,(ne_of_mem_erase hh).symm,onSide g hg,onSide h (mem_of_mem_erase hh)⟩

end PEqualNP.Outside.Group4LMeta124412.OrderedCircuit.Sparse

namespace PEqualNP.Outside.Group4LMeta124412.OrderedCircuit.Sparse

open Finset
open scoped BigOperators

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

private def otherExcess (D : OrderedCircuit N) (T : Finset (Fin N)) (w : Fin N) : Nat :=
  D.outdeg w - 1 - (if w ∈ T then 1 else 0)

private theorem split_excess (A T : Finset (Fin N)) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w) :
    (∑ w ∈ A, (D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A, otherExcess D T w := by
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
    (leaving D.parents (S.active x)).card ≤ 1 + S.activeExcess x := by
  have xIn : x ∈ S.active x := S.active_eq.mpr (by simp [D.inputValue _ _ hx])
  apply leaving_le D.parents (S.active x) xIn (S.active_parent hx)
  intro w hw
  exact S.active_used hx hw

theorem common_branch_of_four (T X : Finset (Fin N)) (count : T.card = 4)
    (within : S.excess ≤ 5) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w)
    (nonempty : X.Nonempty) (input : X ⊆ D.input)
    (limited : ∀ v ∈ X, (S.active v ∩ T).card ≤ 1)
    (enough : ∀ v ∈ X, 3 ≤ (leaving D.parents (S.active v)).card) :
    ∃ p, 2 ≤ D.outdeg p ∧ ∀ v ∈ X, p ∈ S.active v ∧ S.TightBoundary v := by
  classical
  let fee := otherExcess D T
  have globalSplit := split_excess univ T hT
  rw [univ_inter,count] at globalSplit
  have budget : ∑ w : Fin N, fee w ≤ 1 := by
    change (∑ w : Fin N, (D.outdeg w - 1)) ≤ 5 at within
    exact (by dsimp only [fee]; omega)
  have data (v : Fin N) (hv : v ∈ X) :
      S.TightBoundary v ∧ ∃ w ∈ S.active v, 0 < fee w := by
    have activeFee : ∑ w ∈ S.active v, fee w ≤ 1 :=
      (Finset.sum_le_sum_of_subset (f := fee) (subset_univ _)).trans budget
    have activeSplit : S.activeExcess v = (S.active v ∩ T).card + ∑ w ∈ S.active v, fee w :=
      split_excess (S.active v) T hT
    have under := S.boundary_le_active_excess (input hv)
    have lower := enough v hv
    have cap := limited v hv
    constructor
    · unfold TightBoundary
      omega
    · by_contra! uncharged
      have none : ∑ w ∈ S.active v, fee w = 0 := Finset.sum_eq_zero fun w hw =>
        Nat.eq_zero_of_le_zero (uncharged w hw)
      omega
  obtain ⟨a,aIn⟩ := nonempty
  obtain ⟨_,p,_,paid⟩ := data a aIn
  have big : 2 ≤ D.outdeg p := by
    dsimp [fee,otherExcess] at paid
    omega
  refine ⟨p,big,?_⟩
  intro v hv
  obtain ⟨tight,q,qIn,other⟩ := data v hv
  have same : p = q := by
    by_contra neq
    have few : fee p + fee q ≤ ∑ w : Fin N, fee w := by
      simpa [Finset.sum_insert,neq] using
        Finset.sum_le_sum_of_subset (f := fee) (subset_univ ({p,q} : Finset (Fin N)))
    omega
  exact ⟨same.symm ▸ qIn,tight⟩

theorem common_branch_of_five (T X : Finset (Fin N)) (p : Fin N) (count : T.card = 5)
    (within : S.excess ≤ 5) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w)
    (input : X ⊆ D.input) (pIn : p ∈ T)
    (limited : ∀ v ∈ X, ∃ a, S.active v ∩ T ⊆ {a,p})
    (enough : ∀ v ∈ X, 3 ≤ (leaving D.parents (S.active v)).card) :
    2 ≤ D.outdeg p ∧ ∀ v ∈ X, p ∈ S.active v ∧ S.TightBoundary v := by
  classical
  let fee := otherExcess D T
  have globalSplit := split_excess univ T hT
  rw [univ_inter,count] at globalSplit
  have budget : ∑ w : Fin N, fee w = 0 := by
    change (∑ w : Fin N, (D.outdeg w - 1)) ≤ 5 at within
    exact (by dsimp only [fee]; omega)
  refine ⟨hT _ pIn,?_⟩
  intro v hv
  have activeFee : ∑ w ∈ S.active v, fee w = 0 := by
    apply Nat.eq_zero_of_le_zero
    simpa only [budget] using
      Finset.sum_le_sum_of_subset (f := fee) (subset_univ (S.active v))
  have activeSplit : S.activeExcess v = (S.active v ∩ T).card + ∑ w ∈ S.active v, fee w :=
    split_excess (S.active v) T hT
  obtain ⟨a, subset⟩ := limited v hv
  have cap : (S.active v ∩ T).card ≤ 2 := (card_le_card subset).trans (card_insert_le _ _ |>.trans (by simp))
  have under := S.boundary_le_active_excess (input hv)
  have lower := enough v hv
  constructor
  · by_contra off
    have inside : S.active v ∩ T ⊆ {a} := by
      intro w hw
      rcases mem_insert.mp (subset hw) with eq | h
      · simp [eq]
      · have eq : w = p := mem_singleton.mp h
        exact (off (eq ▸ (mem_inter.mp hw).1)).elim
    have small : (S.active v ∩ T).card ≤ 1 := by simpa using card_le_card inside
    omega
  · unfold TightBoundary
    omega

end PEqualNP.Outside.Group4LMeta124412.OrderedCircuit.Sparse

namespace Group4.L124536

open PEqualNP.Outside.Group4LMeta124412
open Group4.L124412.Finite
open Finset OrderedCircuit

def critical (v : Fin 9) : Prop := v = 1 ∨ v = 2 ∨ v = 6

instance (v : Fin 9) : Decidable (critical v) := by
  unfold critical
  infer_instance

def branchClasses (replace : Bool) : Finset (Fin 9) :=
  univ.filter fun v => (hardMask replace).testBit v.val = false

set_option maxHeartbeats 1500000 in
private theorem branch_card : ∀ replace, (branchClasses replace).card = if replace then 5 else 4 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem known_end (shift replace : Bool) (v w : Fin 9) (hv : critical v)
    (hw : w ∈ branchClasses replace) (nofit : arc (hardGraph shift) v.val w.val = false) :
    w = v ∨ (replace = true ∧ w = 8) := by
  have all : ∀ (shift replace : Bool) (v w : Fin 9),
      critical v → w ∈ branchClasses replace → arc (hardGraph shift) v.val w.val = false →
      w = v ∨ (replace = true ∧ w = 8) := by
    decide +kernel
  exact all shift replace v w hv hw nofit

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
variable (K : Numbered S 9) {shift replace : Bool}

noncomputable def charged (replace : Bool) : Finset (Fin N) :=
  (branchClasses replace).image (D.endWire ∘ K.classWire)

set_option maxHeartbeats 1500000 in
theorem charged_card : (charged K replace).card = if replace then 5 else 4 := by
  unfold charged
  rw [Finset.card_image_of_injective _ K.classWire_end_injective]
  exact branch_card replace

set_option maxHeartbeats 1500000 in
theorem charged_branch (hun : K.unbranchMask = hardMask replace) :
    ∀ w ∈ charged K replace, 2 ≤ D.outdeg w := by
  intro w h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  have off := (mem_filter.mp hv).2
  by_contra! small
  have notBranch : ¬ S.Branch (K.classWire v) := by
    simpa [Sparse.Branch] using Nat.not_le.mpr small
  have on : (hardMask replace).testBit v.val = true :=
    hun ▸ (K.unbranch_mask_bit v).mpr notBranch
  exact Bool.false_ne_true (off.symm.trans on)

set_option maxHeartbeats 1500000 in
theorem active_charged (hgraph : K.actualGraph = hardGraph shift) {v : Fin 9} (vcrit : critical v) :
    S.active (K.classWire v) ∩ charged K replace ⊆
      if replace then {D.endWire (K.classWire v), D.endWire (K.classWire 8)}
      else {D.endWire (K.classWire v)} := by
  intro w hw
  obtain ⟨live,wire⟩ := mem_inter.mp hw
  obtain ⟨q,hq,rfl⟩ := mem_image.mp wire
  have notEdge := S.support_not_adj (K.classWire_raw q) (K.classWire_raw v) (S.active_eq.mp live)
  have off : arc (hardGraph shift) v.val q.val = false := Bool.eq_false_iff.mpr (fun yes =>
    notEdge (S.adj_symm ((K.graph_bit v q).mp (hgraph.symm ▸ yes))))
  rcases known_end shift replace v q vcrit hq off with same | ⟨which,last⟩
  · subst q
    split_ifs <;> simp
  · subst q
    simp [which]

set_option maxHeartbeats 1500000 in
theorem exit_bound (hgraph : K.actualGraph = hardGraph shift) (hun : K.unbranchMask = hardMask replace)
    (within : S.excess ≤ 5) {v : Fin 9} (vcrit : critical v) :
    (boundaryOf K v).card ≤ 3 := by
  have ub := S.boundary_le_branch_excess (K.classWire_raw v) _ (charged_branch K hun)
  have card := Finset.card_le_card (active_charged (replace := replace) K hgraph vcrit)
  change (leaving D.parents (S.active (K.classWire v))).card ≤ 3
  have count := charged_card (K := K) (replace := replace)
  by_cases h : replace = true
  · rw [ite_eq_left h] at card count
    have leTwo := card.trans (Finset.card_insert_le _ _)
    simp only [Finset.card_singleton] at leTwo
    rw [count] at ub
    omega
  · rw [ite_eq_right h,Finset.card_singleton] at card
    rw [ite_eq_right h] at count
    rw [count] at ub
    omega

set_option maxHeartbeats 1500000 in
theorem charged_eighth : D.endWire (K.classWire 8) ∈ charged K true :=
  mem_image_of_mem (D.endWire ∘ K.classWire) (by decide +kernel)

noncomputable def testVertices : Finset (Fin N) :=
  ({1,2,6} : Finset (Fin 9)).image K.classWire

set_option maxHeartbeats 1500000 in
theorem testVertices_mk (v : Fin 9) (hv : critical v) :
    K.classWire v ∈ testVertices K := by
  apply mem_image_of_mem
  simpa only [critical,mem_insert,mem_singleton] using hv

set_option maxHeartbeats 1500000 in
theorem testVertices_nonempty : (testVertices K).Nonempty :=
  ⟨K.classWire 1,testVertices_mk K 1 (Or.inl rfl)⟩

set_option maxHeartbeats 1500000 in
theorem testVertices_input : testVertices K ⊆ D.input := by
  intro w hw
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
  exact K.classWire_raw v

set_option maxHeartbeats 1500000 in
theorem testVertices_active_false (hg : K.actualGraph = hardGraph shift) :
    ∀ v ∈ testVertices K, (S.active v ∩ charged K false).card ≤ 1 := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  have crit : critical v := by simpa only [critical,mem_insert,mem_singleton] using hv
  simpa only [Bool.false_eq_true,ite_false,card_singleton] using
    card_le_card (active_charged (replace := false) K hg crit)

set_option maxHeartbeats 1500000 in
theorem testVertices_active_true (hg : K.actualGraph = hardGraph shift) :
    ∀ v ∈ testVertices K, ∃ a : Fin N, S.active v ∩ charged K true ⊆
       {a,D.endWire (K.classWire 8)} := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  have crit : critical v := by simpa only [critical,mem_insert,mem_singleton] using hv
  exact ⟨D.endWire (K.classWire v),by
    simpa only [ite_true] using active_charged (replace := true) K hg crit⟩

set_option maxHeartbeats 1500000 in
theorem testVertices_enough (hg : K.actualGraph = hardGraph shift)
    (hu : K.unbranchMask = hardMask replace) (within : S.excess ≤ 5) :
    (∀ v ∈ testVertices K, 3 ≤ (leaving D.parents (S.active v)).card) ∧
    ∃ fixed : Fin N, ∀ g a, g ∈ boundaryOf K 2 → a ∈ D.parents g →
      D.value {K.classWire 1} a = true → D.value {K.classWire 2} a = true → g = fixed := by
  have pat := hardPattern_of_labels K hg hu
  obtain ⟨⟨one,two,six⟩,only⟩ :=
    pat.boundaries (exit_bound K hg hu within (Or.inr (Or.inl rfl)))
  refine ⟨?_,only⟩
  intro v hv
  obtain ⟨u,hm,rfl⟩ := Finset.mem_image.mp hv
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact one
  · exact two
  · exact six

end Group4.L124536

namespace Group4.L124536

open PEqualNP.Outside.Group4LMeta124412
open Group4.L124412.Finite
open Finset OrderedCircuit

theorem hard_excluded {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (Q : Numbered S 9) (shift replace : Bool) (hg : Q.actualGraph = hardGraph shift)
    (hu : Q.unbranchMask = hardMask replace) (within : S.excess ≤ 5) : False := by
  obtain ⟨enough, fixed, only⟩ := testVertices_enough Q hg hu within
  have shared : ∃ p, 2 ≤ D.outdeg p ∧
      ∀ v ∈ testVertices Q, p ∈ S.active v ∧ S.TightBoundary v := by
    cases replace
    · exact S.common_branch_of_four (charged Q false) (testVertices Q) (charged_card Q)
        within (charged_branch Q hu) (testVertices_nonempty Q) (testVertices_input Q)
        (testVertices_active_false Q hg) enough
    · let p := D.endWire (Q.classWire 8)
      exact ⟨p, S.common_branch_of_five (charged Q true) (testVertices Q) p (charged_card Q)
        within (charged_branch Q hu) (testVertices_input Q) (charged_eighth Q)
        (testVertices_active_true Q hg) enough⟩
  obtain ⟨p,branches,each⟩ := shared
  obtain ⟨at1,tight1⟩ := each _ (testVertices_mk Q 1 (Or.inl rfl))
  obtain ⟨at2,tight2⟩ := each _ (testVertices_mk Q 2 (Or.inr (Or.inl rfl)))
  obtain ⟨at6,tight6⟩ := each _ (testVertices_mk Q 6 (Or.inr (Or.inr rfl)))
  obtain ⟨g,h,distinct,og,oh⟩ := S.tight_common_boundary_two
    (Q.classWire_raw 1) (Q.classWire_raw 2) (Q.classWire_raw 6)
    tight1 tight2 tight6 at1 at2 at6 branches
  have forced {v : Fin N} :
      (∃ a, S.OnSide v (Q.classWire 1) a ∧ S.OnSide v (Q.classWire 2) a ∧
        S.OnSide v (Q.classWire 6) a) → v = fixed := by
    rintro ⟨a,one,two,_⟩
    exact only v a (S.onSide_boundary two) two.2.1 one.2.2.1 two.2.2.1
  exact distinct ((forced og).trans (forced oh).symm)

end Group4.L124536

namespace Group4.L124536

open PEqualNP.Outside.Group4LMeta124412
open Group4.L124412.Finite

def hardPairs : List (Graph × Nat) :=
  [(hardGraph false,hardMask false),(hardGraph true,hardMask false),(hardGraph false,hardMask true)]

private theorem hard_pair {g : Graph} {u : Nat} (hit : (g,u) ∈ hardPairs) :
    ∃ shift replace : Bool, g = hardGraph shift ∧ u = hardMask replace := by
  simp only [hardPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with first | second | third
  · exact ⟨false,false,first⟩
  · exact ⟨true,false,second⟩
  · exact ⟨false,true,third⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem keys_checked :
    capFiveCases.all (fun item =>
      decide (item.2 ∈ CertifiedCuts.cutCases ∨ item.2 ∈ hardPairs)) = true := by
  decide +kernel

theorem Realization.excess_gt_five {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) : 5 < S.excess := by
  by_contra! within
  have data := K.bounded_cases within
  have condition := of_decide_eq_true (List.all_eq_true.mp keys_checked _ data)
  rcases condition with safe | hit
  · obtain ⟨model, feasible⟩ := numbered_has_cut_model K.numbered within
    exact CertifiedCuts.excluded_of_hit safe model feasible
  · obtain ⟨shift,replace,hg,hu⟩ := hard_pair hit
    let onlyNine {k : Nat} (Q : Numbered S k) (val : Q.actualGraph = hardGraph shift)
        (tag : Q.unbranchMask = hardMask replace) : False := by
      have nine : k = 9 := by
        rw [← Q.graph_length, val]
        cases shift <;> rfl
      subst k
      exact hard_excluded Q shift replace val tag within
    exact onlyNine K.numbered hg hu

end Group4.L124536

namespace Group4.L124536

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.Group4LMeta124412
open OrderedBridge Finset

private theorem raw_iff66 {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C}
    {w : Wire 12 C} : w ∈ (toOrdered 12 C mono binary).input ↔ w.val < 12 := by
  change w ∈ univ.filter (fun x : Wire 12 C => x.val < 12) ↔ _
  simp

theorem lifted_input {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C}
    (v : Fin 12) : inputLift C v ∈ (toOrdered 12 C mono binary).input :=
  raw_iff66.mpr v.isLt

theorem raw_inputs_count {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C} :
    (toOrdered 12 C mono binary).input.card = 12 := by
  have e : (toOrdered 12 C mono binary).input = (univ : Finset (Fin 12)).image (inputLift C) := by
    ext w
    rw [raw_iff66, mem_image]
    simp only [mem_univ, true_and]
    exact ⟨fun h => ⟨⟨w.val,h⟩,Fin.ext rfl⟩, fun ⟨v,eq⟩ => eq ▸ v.isLt⟩
  rw [e,card_image_of_injective]
  · simp
  · exact fun _ _ eq => Fin.ext (congrArg (fun w : Wire 12 C => w.val) eq)

def rowLift66 (C : Circuit) (r : Fin 6) : Wire 12 C := inputLift C (Fin.castAdd 6 r)

def colLift66 (C : Circuit) (r : Fin 6) : Wire 12 C := inputLift C (Fin.natAdd 6 r)

theorem same_pair66 (C : Circuit) (i : Fin 6) (j : Fin 6) :
    fromInputs 12 C {rowLift66 C i, colLift66 C j} = oneEach i j := by
  unfold fromInputs oneEach
  rw [List.ofFn_add (n := 6) (m := 6)]
  congr 1
  · congr 1
    funext a
    have hn : (a : Nat) ≠ j.val + 6 := by omega
    simp [rowLift66,colLift66,inputLift,Fin.ext_iff,hn]
  · congr 1
    funext a
    have hn : (a.val + 6) ≠ i.val := by omega
    simp [rowLift66,colLift66,inputLift,Fin.ext_iff,hn]

theorem output_on_pair66 {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (ho : C.output < 12+C.size) (r : Fin 6) (c : Fin 6) :
    (toOrdered 12 C hm hs).value {rowLift66 C r, colLift66 C c} ⟨C.output,ho⟩ =
      C.eval (oneEach r c) := by
  change (C.wires (fromInputs 12 C {rowLift66 C r, colLift66 C c})).getD C.output false = _
  rw [same_pair66, Circuit.eval]

theorem output_singleton_false66 {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 12 C) (ho : C.output < 12 + C.size)
    (rep : Represents A C) (nfullRow : ∀ r, ∃ c, A r c = false)
    (nfullCol : ∀ c, ∃ r, A r c = false) :
    ∀ v ∈ (toOrdered 12 C hm hs).input,
      (toOrdered 12 C hm hs).value {v} ⟨C.output,ho⟩ = false := by
  let D := toOrdered 12 C hm hs
  intro v hv
  have hv12 := raw_iff66.mp hv
  by_contra bad
  have on : D.value {v} ⟨C.output,ho⟩ = true := by
    cases e : D.value {v} ⟨C.output,ho⟩
    · exact False.elim (bad e)
    · rfl
  by_cases h : v.val < 6
  · let r : Fin 6 := ⟨v.val,h⟩
    obtain ⟨c, hc⟩ := nfullRow r
    have eq : v = rowLift66 C r := Fin.ext rfl
    have onPair := D.value_mono (P := {v}) (Q := {rowLift66 C r, colLift66 C c})
      (singleton_subset_iff.mpr (by simp [eq])) _ on
    have e := output_on_pair66 hm hs ho r c
    rw [rep, hc] at e
    exact Bool.false_ne_true (e.symm.trans onPair)
  · let c : Fin 6 := ⟨v.val-6,by omega⟩
    obtain ⟨r, hr⟩ := nfullCol c
    have eq : v = colLift66 C c := Fin.ext (by simp [c,colLift66,inputLift]; omega)
    have onPair := D.value_mono (P := {v}) (Q := {rowLift66 C r, colLift66 C c})
      (singleton_subset_iff.mpr (by simp [eq])) _ on
    have e := output_on_pair66 hm hs ho r c
    rw [rep, hr] at e
    exact Bool.false_ne_true (e.symm.trans onPair)

def toSparse66 {A : Fin 6 → Fin 6 → Bool} {C : Circuit} (hm : Monotone2 C)
    (hs : earlierBinary 12 C) (last : C.output + 1 = 12 + C.size)
    (used : ∀ w < 12 + C.size, w ≠ C.output →
      ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (rep : Represents A C) (nfullRow : ∀ r, ∃ c, A r c = false)
    (nfullCol : ∀ c, ∃ r, A r c = false) :
    (toOrdered 12 C hm hs).Sparse where
  output := ⟨C.output, by omega⟩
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
    refine ⟨t, (OrderedCircuit.mem_users _).mpr ?_⟩
    change v ∈ (if t.val < 12 then ∅ else
      univ.filter (fun w : Wire 12 C => w.val ∈ (gateAt C (t.val - 12)).inputs))
    simp [t, hread]
  singletonFalse := output_singleton_false66 hm hs (by omega) rep nfullRow nfullCol

private theorem value_ignore {N : ℕ} (D : OrderedCircuit N) {v : Fin N}
    (no : ∀ t, v ∉ D.parents t) {P Q : Finset (Fin N)}
    (same : ∀ w, w ≠ v → (w ∈ P ↔ w ∈ Q)) :
    ∀ w, w ≠ v → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro ne
    by_cases h : w ∈ D.input
    · rw [D.inputValue _ _ h, D.inputValue _ _ h, decide_eq_decide]
      exact same w ne
    · apply D.gate_congr h
      intro u hu
      exact ih u (D.earlier hu) (fun e => no w (e ▸ hu))

private theorem raw_mem {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    (w : Wire 12 C) (small : w.val < 12) : w ∈ (toOrdered 12 C hm hs).input := by
  change w ∈ Finset.univ.filter (fun t : Wire 12 C => t.val < 12)
  simp [small]

private theorem physical_parent {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    {w t : Wire 12 C} (h : w ∈ (toOrdered 12 C hm hs).parents t) :
    w.val ∈ (gateAt C (t.val - 12)).inputs := by
  change w ∈ (if t.val < 12 then ∅
    else Finset.univ.filter (fun v : Wire 12 C => v.val ∈ (gateAt C (t.val - 12)).inputs)) at h
  split at h
  · simp at h
  · simpa using h

private theorem every_input {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (ho : C.output < 12 + C.size)
    (rep : Represents A C)
    (rowOff : ∀ r, ∃ c, A r c = false) (colOff : ∀ c, ∃ r, A r c = false)
    (rowOn : ∀ r, ∃ c, A r c = true) (colOn : ∀ c, ∃ r, A r c = true)
    (w : ℕ) (small : w < 12) (wo : w ≠ C.output) :
    ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  let D := toOrdered 12 C hm hs
  let v : Wire 12 C := ⟨w,by omega⟩
  let o : Wire 12 C := ⟨C.output,ho⟩
  have ne : o ≠ v := fun e => wo (congrArg Fin.val e).symm
  have one := output_singleton_false66 hm hs ho rep rowOff colOff
  by_contra! hn
  have no : ∀ t, v ∉ D.parents t := by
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
  · let i : Fin 6 := ⟨w,r⟩
    obtain ⟨j,yes⟩ := rowOn i
    have val := output_on_pair66 hm hs ho i j
    rw [rep,yes] at val
    have sing := one (colLift66 C j) (raw_mem _ (by simp [colLift66,inputLift]; omega))
    have same := compare (rowLift66 C i) (colLift66 C j) (Fin.ext rfl)
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
  · let j : Fin 6 := ⟨w-6,by omega⟩
    obtain ⟨i,yes⟩ := colOn j
    have val := output_on_pair66 hm hs ho i j
    rw [rep,yes] at val
    have sing := one (rowLift66 C i) (raw_mem _ (by simp [rowLift66,inputLift]; omega))
    have e : v = colLift66 C j := Fin.ext (by simp [v,colLift66,inputLift,j]; omega)
    have same := compare (colLift66 C j) (rowLift66 C i) e
    have perm : ({colLift66 C j, rowLift66 C i} : Finset (Wire 12 C)) =
        {rowLift66 C i, colLift66 C j} := by rw [Finset.pair_comm]
    rw [perm] at same
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)

abbrev Table (i : Fin 6) (j : Fin 6) : Bool := Nat.testBit 17686753863 (6 * i.val + j.val)

theorem all_used {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size) (rep : Represents Table C)
    (minimal : ∀ D : Circuit, Monotone2 D → earlierBinary 12 D →
      D.output + 1 = 12 + D.size → Represents Table D → C.size ≤ D.size) :
    ∀ w < 12 + C.size, w ≠ C.output → ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  refine NoDeadWire.all_used_of_minimal hm hs last ?_ ?_ minimal
  · exact every_input hm hs (by omega) rep
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D same i j
    exact (same _ (by simp [oneEach])).symm.trans (rep i j)

end Group4.L124536

namespace Group4.L124536.Full.Samples

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.Group4LMeta124412.OrderedBridge
open Group4.L124412

def target : BitVec 36 := 17686753863

def table (r : Fin 6) (c : Fin 6) : Bool := Nat.testBit 17686753863 (6*r.val+c.val)

def roots : List (BitVec 36) :=
  [63, 4032, 258048, 16515072, 1056964608, 67645734912,
    1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def atSample (p : Fin 36) (i : Fin 12) : Bool :=
  decide (i.val = p.val / 6 ∨ i.val = 6 + p.val % 6)

def sample (r : Fin 6) (c : Fin 6) : Fin 36 :=
  ⟨6*r.val+c.val,by omega⟩

private theorem reprBit : ∀ (r : Fin 6) (c : Fin 6), Sized.readBit (sample r c).val target = table r c := by
  decide +kernel

theorem filters_at : ∀ (r : Fin 6) (c : Fin 6), List.ofFn (atSample (sample r c)) = oneEach r c := by
  decide +kernel

private theorem rootsRead : ∀ p : Fin 36, roots.map (Sized.readBit p.val) = List.ofFn (atSample p) := by
  decide +kernel

private theorem sampleHits (p : Fin 36) : ∃ (r : Fin 6) (c : Fin 6), sample r c = p := by
  let r : Fin 6 := ⟨p.val/6,by omega⟩
  let c : Fin 6 := ⟨p.val % 6,by omega⟩
  refine ⟨r,c,Fin.ext ?_⟩
  change 6*(p.val/6)+p.val % 6 = p.val
  omega

theorem exactSamples {C : Circuit} :
    Sized.represents atSample target C ↔ Represents table C := by
  constructor
  · intro good r c
    have value := good (sample r c)
    rwa [filters_at,reprBit] at value
  · intro good p
    obtain ⟨r,c,rfl⟩ := sampleHits p
    rw [filters_at,reprBit]
    exact good r c

theorem normal {C : Circuit} (h : Monotone2 C) (correct : Represents table C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents table D ∧ D.size ≤ C.size ∧
      earlierBinary 12 D ∧ D.output + 1 = 12+D.size ∧
      ∀ E : Circuit, Monotone2 E → Represents table E → D.size ≤ E.size := by
  obtain ⟨D,legal,answer,budget,binary,last,best⟩ :=
    Sized.normalizeSamples atSample roots (by decide +kernel) rootsRead target
      (by decide +kernel) h (exactSamples.mpr correct)
  exact ⟨D,legal,exactSamples.mp answer,budget,binary,last,
    fun E hm hr => best E hm (exactSamples.mpr hr)⟩

end Group4.L124536.Full.Samples

namespace Group4.L124536

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.Group4LMeta124412
open OrderedBridge

set_option maxHeartbeats 800000 in
theorem lower17_of_used {C : Circuit} (mono : Monotone2 C) (binary : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size)
    (used : ∀ w < 12 + C.size, w ≠ C.output →
      ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (rep : Represents Table C) : 17 ≤ C.size := by
  let S := toSparse66 mono binary last used rep (by decide +kernel) (by decide +kernel)
  let K : Realization S := {
    wire := inputLift C
    wire_input := lifted_input
    table_agreement := by
      intro r c
      change (toOrdered 12 C mono binary).value {rowLift66 C r,colLift66 C c}
        ⟨C.output,by omega⟩ = true ↔ bitEdge r.val c.val = true
      rw [output_on_pair66 mono binary, rep r c]
      rfl
  }
  have bound := K.excess_gt_five
  have count := S.excess_count (by omega : 0 < 12 + C.size)
  rw [raw_inputs_count] at count
  omega

theorem lower17_of_minimal {C : Circuit} (mono : Monotone2 C) (binary : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size) (rep : Represents Table C)
    (minimal : ∀ D : Circuit, Monotone2 D → earlierBinary 12 D →
      D.output + 1 = 12 + D.size → Represents Table D → C.size ≤ D.size) :
    17 ≤ C.size :=
  lower17_of_used mono binary last (all_used mono binary last rep minimal) rep

theorem mono_lower17 {C : Circuit} (mono : Monotone2 C) (rep : Represents Table C) :
    17 ≤ C.size := by
  obtain ⟨D, legal, hD, size, binary, last, minimal⟩ := Full.Samples.normal mono rep
  exact (lower17_of_minimal legal binary last hD (fun E hm _ _ hE => minimal E hm hE)).trans size

end Group4.L124536

namespace PEqualNP.Outside.Group4LMeta124536

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover

abbrev table : Fin 6 → Fin 6 → Bool :=
  fun i j => Nat.testBit 17686753863 (6 * i.val + j.val)

def witness : Circuit :=
  ⟨[⟨.or, [8,5]⟩, ⟨.and, [2,11]⟩, ⟨.or, [4,6]⟩, ⟨.or, [2,9]⟩,
    ⟨.or, [10,3]⟩, ⟨.or, [15,0]⟩, ⟨.or, [1,3]⟩, ⟨.or, [18,13]⟩,
    ⟨.or, [19,7]⟩, ⟨.or, [4,12]⟩, ⟨.and, [16,21]⟩, ⟨.or, [20,8]⟩,
    ⟨.and, [14,23]⟩, ⟨.or, [14,23]⟩, ⟨.or, [24,17]⟩,
    ⟨.and, [26,25]⟩, ⟨.or, [27,22]⟩], 28⟩

private def monotone2B (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | .and | .or => true | _ => false) && Nat.ble g.inputs.length 2

private theorem monotone2B_sound (C : Circuit) (h : monotone2B C = true) : Monotone2 C := by
  intro g hg
  have hgate := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at hgate
  refine ⟨?_, hgate.2⟩
  cases hop : g.op <;> simp [hop] at hgate ⊢

set_option maxRecDepth 100000 in
theorem upper17 : ∃ C : Circuit,
    Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 17 ∧ Represents table C :=
  ⟨witness, monotone2B_sound witness (by decide +kernel), by decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.Group4LMeta124536

end PEqualNP.Outside.V_meta_124536__k17

theorem PEqualNP.Outside.V_meta_124536__k17 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17686753863 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17686753863 (6 * i.val + j.val)) C →
  17 ≤ C.size)) := by
  constructor
  · exact PEqualNP.Outside.V_meta_124536__k17.PEqualNP.Outside.Group4LMeta124536.upper17
  · exact fun _ h _ rep => PEqualNP.Outside.V_meta_124536__k17.Group4.L124536.mono_lower17 h rep
