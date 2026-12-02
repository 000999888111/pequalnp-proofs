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

namespace PEqualNP.Outside.V_meta_124261__k16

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

namespace Group4.L124261

open PEqualNP.Outside.Group4LMeta124412
open Group4.L124412.Finite (Matching Graph locate arcMasks neighborhoods arcs_testBit
  arc passingFast conflictMasks pays_relax complement)
open Finset

def table : Nat := 7009514506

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

end Group4.L124261

namespace Group4.L124261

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

end Group4.L124261

namespace Group4.L124261

open Group4.L124412.Finite

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_0 :
    passingFast (forcedGraph [] true) (forcedGraph [] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [] true = [640, 1024, 704, 3264, 2112, 384, 28, 45, 32, 5, 10, 24] := by decide +kernel
  have no : forcedGraph [] false = [3392, 3008, 3328, 768, 1920, 3648, 35, 18, 31, 58, 53, 39] := by decide +kernel
  have bad : conflictMasks [640, 1024, 704, 3264, 2112, 384, 28, 45, 32, 5, 10, 24] [3392, 3008, 3328, 768, 1920, 3648, 35, 18, 31, 58, 53, 39] = [128, 0, 704, 3264, 64, 128, 28, 45, 0, 4, 8, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_1 :
    passingFast (forcedGraph [(5, 0)] true) (forcedGraph [(5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(5, 0)] true = [248, 320, 512, 321, 1601, 1025, 27, 1, 10, 20, 48] := by decide +kernel
  have no : forcedGraph [(5, 0)] false = [1799, 1665, 1473, 1664, 384, 960, 36, 62, 53, 43, 15] := by decide +kernel
  have bad : conflictMasks [248, 320, 512, 321, 1601, 1025, 27, 1, 10, 20, 48] [1799, 1665, 1473, 1664, 384, 960, 36, 62, 53, 43, 15] = [120, 64, 0, 321, 1601, 1, 27, 0, 8, 16, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_2 :
    passingFast (forcedGraph [(5, 3)] true) (forcedGraph [(5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(5, 3)] true = [394, 129, 512, 193, 1728, 1088, 56, 27, 1, 20, 48] := by decide +kernel
  have no : forcedGraph [(5, 3)] false = [1653, 1856, 1473, 1792, 257, 897, 7, 36, 62, 43, 15] := by decide +kernel
  have bad : conflictMasks [394, 129, 512, 193, 1728, 1088, 56, 27, 1, 20, 48] [1653, 1856, 1473, 1792, 257, 897, 7, 36, 62, 43, 15] = [138, 129, 0, 193, 1728, 64, 56, 27, 0, 16, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_3 :
    passingFast (forcedGraph [(5, 4)] true) (forcedGraph [(5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(5, 4)] true = [404, 640, 1, 704, 1217, 1088, 56, 27, 1, 10, 48] := by decide +kernel
  have no : forcedGraph [(5, 4)] false = [1643, 1345, 1984, 1281, 768, 897, 7, 36, 62, 53, 15] := by decide +kernel
  have bad : conflictMasks [404, 640, 1, 704, 1217, 1088, 56, 27, 1, 10, 48] [1643, 1345, 1984, 1281, 768, 897, 7, 36, 62, 53, 15] = [144, 128, 0, 704, 1217, 64, 56, 27, 0, 8, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_4 :
    passingFast (forcedGraph [(5, 5)] true) (forcedGraph [(5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(5, 5)] true = [432, 640, 1024, 704, 1217, 65, 56, 27, 1, 10, 20] := by decide +kernel
  have no : forcedGraph [(5, 5)] false = [1615, 1345, 961, 1281, 768, 1920, 7, 36, 62, 53, 43] := by decide +kernel
  have bad : conflictMasks [432, 640, 1024, 704, 1217, 65, 56, 27, 1, 10, 20] [1615, 1345, 961, 1281, 768, 1920, 7, 36, 62, 53, 43] = [144, 128, 0, 704, 1217, 64, 56, 27, 0, 8, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_5 :
    passingFast (forcedGraph [(4, 1)] true) (forcedGraph [(4, 1)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(4, 1)] true = [1146, 257, 512, 321, 1601, 129, 25, 32, 10, 20, 17] := by decide +kernel
  have no : forcedGraph [(4, 1)] false = [901, 1728, 1473, 1664, 384, 1856, 38, 31, 53, 43, 46] := by decide +kernel
  have bad : conflictMasks [1146, 257, 512, 321, 1601, 129, 25, 32, 10, 20, 17] [901, 1728, 1473, 1664, 384, 1856, 38, 31, 53, 43, 46] = [1146, 1, 0, 321, 1601, 1, 25, 0, 8, 16, 17] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_6 :
    passingFast (forcedGraph [(4, 1), (5, 0)] true) (forcedGraph [(4, 1), (5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(4, 1), (5, 0)] true = [566, 113, 129, 256, 131, 771, 2, 20, 40, 33] := by decide +kernel
  have no : forcedGraph [(4, 1), (5, 0)] false = [457, 910, 834, 707, 832, 192, 61, 43, 23, 30] := by decide +kernel
  have bad : conflictMasks [566, 113, 129, 256, 131, 771, 2, 20, 40, 33] [457, 910, 834, 707, 832, 192, 61, 43, 23, 30] = [566, 49, 1, 0, 131, 771, 0, 16, 32, 33] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_7 :
    passingFast (forcedGraph [(4, 1), (5, 5)] true) (forcedGraph [(4, 1), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(4, 1), (5, 5)] true = [118, 161, 257, 512, 321, 579, 49, 2, 20, 40] := by decide +kernel
  have no : forcedGraph [(4, 1), (5, 5)] false = [905, 862, 706, 451, 642, 384, 14, 61, 43, 23] := by decide +kernel
  have bad : conflictMasks [118, 161, 257, 512, 321, 579, 49, 2, 20, 40] [905, 862, 706, 451, 642, 384, 14, 61, 43, 23] = [118, 33, 1, 0, 321, 579, 49, 0, 16, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_8 :
    passingFast (forcedGraph [(4, 2)] true) (forcedGraph [(4, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(4, 2)] true = [1120, 384, 512, 448, 1728, 129, 25, 58, 10, 20, 17] := by decide +kernel
  have no : forcedGraph [(4, 2)] false = [927, 1601, 1473, 1537, 257, 1856, 38, 5, 53, 43, 46] := by decide +kernel
  have bad : conflictMasks [1120, 384, 512, 448, 1728, 129, 25, 58, 10, 20, 17] [927, 1601, 1473, 1537, 257, 1856, 38, 5, 53, 43, 46] = [64, 128, 0, 448, 1728, 128, 25, 58, 8, 16, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_9 :
    passingFast (forcedGraph [(4, 2), (5, 0)] true) (forcedGraph [(4, 2), (5, 0)] false) 4 = [797] := by
  unfold passingFast
  have yes : forcedGraph [(4, 2), (5, 0)] true = [514, 113, 192, 256, 194, 834, 54, 20, 40, 33] := by decide +kernel
  have no : forcedGraph [(4, 2), (5, 0)] false = [509, 910, 771, 707, 769, 129, 9, 43, 23, 30] := by decide +kernel
  have bad : conflictMasks [514, 113, 192, 256, 194, 834, 54, 20, 40, 33] [509, 910, 771, 707, 769, 129, 9, 43, 23, 30] = [2, 113, 64, 0, 194, 834, 54, 16, 32, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_10 :
    passingFast (forcedGraph [(4, 2), (5, 5)] true) (forcedGraph [(4, 2), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(4, 2), (5, 5)] true = [66, 161, 384, 512, 448, 706, 49, 54, 20, 40] := by decide +kernel
  have no : forcedGraph [(4, 2), (5, 5)] false = [957, 862, 579, 451, 515, 257, 14, 9, 43, 23] := by decide +kernel
  have bad : conflictMasks [66, 161, 384, 512, 448, 706, 49, 54, 20, 40] [957, 862, 579, 451, 515, 257, 14, 9, 43, 23] = [64, 160, 128, 0, 448, 706, 49, 54, 16, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_11 :
    passingFast (forcedGraph [(4, 3)] true) (forcedGraph [(4, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(4, 3)] true = [1098, 129, 512, 193, 1728, 384, 25, 58, 32, 20, 17] := by decide +kernel
  have no : forcedGraph [(4, 3)] false = [949, 1856, 1473, 1792, 257, 1601, 38, 5, 31, 43, 46] := by decide +kernel
  have bad : conflictMasks [1098, 129, 512, 193, 1728, 384, 25, 58, 32, 20, 17] [949, 1856, 1473, 1792, 257, 1601, 38, 5, 31, 43, 46] = [72, 128, 0, 193, 1728, 128, 25, 58, 0, 16, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_12 :
    passingFast (forcedGraph [(4, 3), (5, 4)] true) (forcedGraph [(4, 3), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(4, 3), (5, 4)] true = [596, 424, 129, 2, 193, 706, 49, 54, 2, 33] := by decide +kernel
  have no : forcedGraph [(4, 3), (5, 4)] false = [427, 599, 834, 961, 770, 257, 14, 9, 61, 30] := by decide +kernel
  have bad : conflictMasks [596, 424, 129, 2, 193, 706, 49, 54, 2, 33] [427, 599, 834, 961, 770, 257, 14, 9, 61, 30] = [80, 160, 128, 0, 193, 706, 49, 54, 0, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_13 :
    passingFast (forcedGraph [(4, 4)] true) (forcedGraph [(4, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(4, 4)] true = [1108, 640, 1, 704, 1217, 384, 25, 58, 32, 10, 17] := by decide +kernel
  have no : forcedGraph [(4, 4)] false = [939, 1345, 1984, 1281, 768, 1601, 38, 5, 31, 53, 46] := by decide +kernel
  have bad : conflictMasks [1108, 640, 1, 704, 1217, 384, 25, 58, 32, 10, 17] [939, 1345, 1984, 1281, 768, 1601, 38, 5, 31, 53, 46] = [1104, 128, 0, 704, 1217, 128, 25, 58, 0, 8, 17] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_14 :
    passingFast (forcedGraph [(4, 4), (5, 3)] true) (forcedGraph [(4, 4), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(4, 4), (5, 3)] true = [616, 404, 130, 1, 194, 705, 49, 54, 2, 33] := by decide +kernel
  have no : forcedGraph [(4, 4), (5, 3)] false = [407, 619, 833, 962, 769, 258, 14, 9, 61, 30] := by decide +kernel
  have bad : conflictMasks [616, 404, 130, 1, 194, 705, 49, 54, 2, 33] [407, 619, 833, 962, 769, 258, 14, 9, 61, 30] = [608, 148, 130, 0, 194, 705, 49, 54, 0, 33] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_15 :
    passingFast (forcedGraph [(3, 2)] true) (forcedGraph [(3, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(3, 2)] true = [1760, 384, 512, 448, 1088, 129, 25, 43, 10, 5, 17] := by decide +kernel
  have no : forcedGraph [(3, 2)] false = [287, 1601, 1473, 1537, 897, 1856, 38, 20, 53, 58, 46] := by decide +kernel
  have bad : conflictMasks [1760, 384, 512, 448, 1088, 129, 25, 43, 10, 5, 17] [287, 1601, 1473, 1537, 897, 1856, 38, 20, 53, 58, 46] = [1760, 128, 0, 448, 64, 129, 25, 43, 8, 1, 1] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_16 :
    passingFast (forcedGraph [(3, 2), (5, 0)] true) (forcedGraph [(3, 2), (5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(3, 2), (5, 0)] true = [834, 113, 192, 256, 194, 514, 23, 20, 9, 33] := by decide +kernel
  have no : forcedGraph [(3, 2), (5, 0)] false = [189, 910, 771, 707, 769, 449, 40, 43, 54, 30] := by decide +kernel
  have bad : conflictMasks [834, 113, 192, 256, 194, 514, 23, 20, 9, 33] [189, 910, 771, 707, 769, 449, 40, 43, 54, 30] = [834, 113, 64, 0, 194, 2, 23, 16, 1, 1] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_17 :
    passingFast (forcedGraph [(3, 2), (5, 4)] true) (forcedGraph [(3, 2), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(3, 2), (5, 4)] true = [706, 137, 384, 2, 448, 576, 49, 23, 20, 33] := by decide +kernel
  have no : forcedGraph [(3, 2), (5, 4)] false = [317, 886, 579, 961, 515, 387, 14, 40, 43, 30] := by decide +kernel
  have bad : conflictMasks [706, 137, 384, 2, 448, 576, 49, 23, 20, 33] [317, 886, 579, 961, 515, 387, 14, 40, 43, 30] = [706, 129, 128, 0, 448, 64, 49, 23, 16, 1] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_18 :
    passingFast (forcedGraph [(3, 2), (5, 5)] true) (forcedGraph [(3, 2), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(3, 2), (5, 5)] true = [706, 161, 384, 512, 448, 66, 49, 23, 20, 9] := by decide +kernel
  have no : forcedGraph [(3, 2), (5, 5)] false = [317, 862, 579, 451, 515, 897, 14, 40, 43, 54] := by decide +kernel
  have bad : conflictMasks [706, 161, 384, 512, 448, 66, 49, 23, 20, 9] [317, 862, 579, 451, 515, 897, 14, 40, 43, 54] = [706, 129, 128, 0, 448, 64, 49, 23, 16, 1] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_19 :
    passingFast (forcedGraph [(3, 2), (4, 3)] true) (forcedGraph [(3, 2), (4, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(3, 2), (4, 3)] true = [992, 596, 130, 256, 194, 129, 19, 53, 9, 3] := by decide +kernel
  have no : forcedGraph [(3, 2), (4, 3)] false = [31, 427, 833, 707, 769, 834, 44, 10, 54, 60] := by decide +kernel
  have bad : conflictMasks [992, 596, 130, 256, 194, 129, 19, 53, 9, 3] [31, 427, 833, 707, 769, 834, 44, 10, 54, 60] = [992, 592, 128, 0, 194, 129, 19, 53, 1, 3] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_20 :
    passingFast (forcedGraph [(3, 2), (4, 3), (5, 4)] true) (forcedGraph [(3, 2), (4, 3), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(3, 2), (4, 3), (5, 4)] true = [452, 360, 145, 130, 4, 194, 35, 45, 3] := by decide +kernel
  have no : forcedGraph [(3, 2), (4, 3), (5, 4)] false = [59, 151, 366, 325, 451, 261, 28, 18, 60] := by decide +kernel
  have bad : conflictMasks [452, 360, 145, 130, 4, 194, 35, 45, 3] [59, 151, 366, 325, 451, 261, 28, 18, 60] = [452, 352, 129, 128, 0, 194, 35, 45, 3] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_21 :
    passingFast (forcedGraph [(3, 3)] true) (forcedGraph [(3, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(3, 3)] true = [1738, 129, 512, 193, 1088, 384, 25, 43, 32, 5, 17] := by decide +kernel
  have no : forcedGraph [(3, 3)] false = [309, 1856, 1473, 1792, 897, 1601, 38, 20, 31, 58, 46] := by decide +kernel
  have bad : conflictMasks [1738, 129, 512, 193, 1088, 384, 25, 43, 32, 5, 17] [309, 1856, 1473, 1792, 897, 1601, 38, 20, 31, 58, 46] = [1738, 129, 0, 193, 64, 128, 25, 43, 0, 1, 1] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_22 :
    passingFast (forcedGraph [(3, 3), (4, 2)] true) (forcedGraph [(3, 3), (4, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(3, 3), (4, 2)] true = [980, 608, 129, 256, 193, 130, 19, 53, 9, 3] := by decide +kernel
  have no : forcedGraph [(3, 3), (4, 2)] false = [43, 415, 834, 707, 770, 833, 44, 10, 54, 60] := by decide +kernel
  have bad : conflictMasks [980, 608, 129, 256, 193, 130, 19, 53, 9, 3] [43, 415, 834, 707, 770, 833, 44, 10, 54, 60] = [980, 576, 129, 0, 193, 128, 19, 53, 1, 3] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_23 :
    passingFast (forcedGraph [(2, 2)] true) (forcedGraph [(2, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 2)] true = [480, 384, 512, 1728, 1088, 129, 25, 43, 3, 12, 24] := by decide +kernel
  have no : forcedGraph [(2, 2)] false = [1567, 1601, 1473, 257, 897, 1856, 38, 20, 60, 51, 39] := by decide +kernel
  have bad : conflictMasks [480, 384, 512, 1728, 1088, 129, 25, 43, 3, 12, 24] [1567, 1601, 1473, 257, 897, 1856, 38, 20, 60, 51, 39] = [480, 128, 0, 1728, 64, 129, 25, 43, 1, 8, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_24 :
    passingFast (forcedGraph [(2, 2), (5, 0)] true) (forcedGraph [(2, 2), (5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 2), (5, 0)] true = [194, 113, 192, 256, 834, 514, 23, 5, 24, 48] := by decide +kernel
  have no : forcedGraph [(2, 2), (5, 0)] false = [829, 910, 771, 707, 129, 449, 40, 58, 39, 15] := by decide +kernel
  have bad : conflictMasks [194, 113, 192, 256, 834, 514, 23, 5, 24, 48] [829, 910, 771, 707, 129, 449, 40, 58, 39, 15] = [194, 113, 64, 0, 834, 2, 23, 1, 16, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_25 :
    passingFast (forcedGraph [(2, 2), (5, 3)] true) (forcedGraph [(2, 2), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 2), (5, 3)] true = [194, 133, 130, 256, 960, 576, 49, 23, 24, 48] := by decide +kernel
  have no : forcedGraph [(2, 2), (5, 3)] false = [829, 890, 833, 707, 3, 387, 14, 40, 39, 15] := by decide +kernel
  have bad : conflictMasks [194, 133, 130, 256, 960, 576, 49, 23, 24, 48] [829, 890, 833, 707, 3, 387, 14, 40, 39, 15] = [194, 133, 130, 0, 960, 64, 49, 23, 16, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_26 :
    passingFast (forcedGraph [(2, 2), (4, 4)] true) (forcedGraph [(2, 2), (4, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 2), (4, 4)] true = [480, 600, 384, 2, 706, 129, 19, 53, 5, 18] := by decide +kernel
  have no : forcedGraph [(2, 2), (4, 4)] false = [543, 423, 579, 961, 257, 834, 44, 10, 58, 45] := by decide +kernel
  have bad : conflictMasks [480, 600, 384, 2, 706, 129, 19, 53, 5, 18] [543, 423, 579, 961, 257, 834, 44, 10, 58, 45] = [480, 592, 128, 0, 706, 129, 19, 53, 1, 18] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_27 :
    passingFast (forcedGraph [(2, 2), (4, 4), (5, 3)] true) (forcedGraph [(2, 2), (4, 4), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 2), (4, 4), (5, 3)] true = [196, 368, 137, 132, 2, 450, 35, 45, 34] := by decide +kernel
  have no : forcedGraph [(2, 2), (4, 4), (5, 3)] false = [315, 143, 374, 323, 453, 5, 28, 18, 29] := by decide +kernel
  have bad : conflictMasks [196, 368, 137, 132, 2, 450, 35, 45, 34] [315, 143, 374, 323, 453, 5, 28, 18, 29] = [196, 352, 137, 132, 0, 450, 35, 45, 34] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_28 :
    passingFast (forcedGraph [(2, 4)] true) (forcedGraph [(2, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 4)] true = [716, 640, 1, 1217, 1088, 384, 25, 43, 32, 3, 24] := by decide +kernel
  have no : forcedGraph [(2, 4)] false = [1331, 1345, 1984, 768, 897, 1601, 38, 20, 31, 60, 39] := by decide +kernel
  have bad : conflictMasks [716, 640, 1, 1217, 1088, 384, 25, 43, 32, 3, 24] [1331, 1345, 1984, 768, 897, 1601, 38, 20, 31, 60, 39] = [712, 128, 0, 1217, 64, 128, 25, 43, 0, 1, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_29 :
    passingFast (forcedGraph [(2, 4), (5, 5)] true) (forcedGraph [(2, 4), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 4), (5, 5)] true = [728, 432, 640, 1, 195, 66, 49, 23, 2, 5] := by decide +kernel
  have no : forcedGraph [(2, 4), (5, 5)] false = [295, 591, 323, 962, 768, 897, 14, 40, 61, 58] := by decide +kernel
  have bad : conflictMasks [728, 432, 640, 1, 195, 66, 49, 23, 2, 5] [295, 591, 323, 962, 768, 897, 14, 40, 61, 58] = [720, 144, 128, 0, 195, 64, 49, 23, 0, 1] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_30 :
    passingFast (forcedGraph [(2, 4), (4, 2)] true) (forcedGraph [(2, 4), (4, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 4), (4, 2)] true = [472, 608, 384, 1, 705, 130, 19, 53, 5, 18] := by decide +kernel
  have no : forcedGraph [(2, 4), (4, 2)] false = [551, 415, 579, 962, 258, 833, 44, 10, 58, 45] := by decide +kernel
  have bad : conflictMasks [472, 608, 384, 1, 705, 130, 19, 53, 5, 18] [551, 415, 579, 962, 258, 833, 44, 10, 58, 45] = [464, 64, 128, 0, 705, 128, 19, 53, 1, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_31 :
    passingFast (forcedGraph [(2, 4), (4, 2), (5, 5)] true) (forcedGraph [(2, 4), (4, 2), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 4), (4, 2), (5, 5)] true = [496, 68, 162, 384, 1, 197, 35, 45, 9] := by decide +kernel
  have no : forcedGraph [(2, 4), (4, 2), (5, 5)] false = [15, 443, 349, 71, 454, 258, 28, 18, 54] := by decide +kernel
  have bad : conflictMasks [496, 68, 162, 384, 1, 197, 35, 45, 9] [15, 443, 349, 71, 454, 258, 28, 18, 54] = [480, 64, 160, 128, 0, 197, 35, 45, 1] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_32 :
    passingFast (forcedGraph [(2, 4), (3, 3)] true) (forcedGraph [(2, 4), (3, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 4), (3, 3)] true = [202, 709, 130, 1, 576, 384, 19, 39, 32, 18] := by decide +kernel
  have no : forcedGraph [(2, 4), (3, 3)] false = [821, 314, 833, 962, 387, 579, 44, 24, 31, 45] := by decide +kernel
  have bad : conflictMasks [202, 709, 130, 1, 576, 384, 19, 39, 32, 18] [821, 314, 833, 962, 387, 579, 44, 24, 31, 45] = [194, 709, 130, 0, 64, 128, 19, 39, 0, 2] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_33 :
    passingFast (forcedGraph [(2, 4), (3, 3), (4, 2)] true) (forcedGraph [(2, 4), (3, 3), (4, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 4), (3, 3), (4, 2)] true = [210, 457, 352, 130, 1, 132, 7, 43, 6] := by decide +kernel
  have no : forcedGraph [(2, 4), (3, 3), (4, 2)] false = [301, 54, 159, 325, 454, 323, 56, 20, 57] := by decide +kernel
  have bad : conflictMasks [210, 457, 352, 130, 1, 132, 7, 43, 6] [301, 54, 159, 325, 454, 323, 56, 20, 57] = [194, 457, 320, 130, 0, 128, 7, 43, 6] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_34 :
    passingFast (forcedGraph [(2, 5)] true) (forcedGraph [(2, 5)] false) 4 = [1894] := by
  unfold passingFast
  have yes : forcedGraph [(2, 5)] true = [728, 640, 1024, 1217, 65, 384, 25, 43, 32, 3, 12] := by decide +kernel
  have no : forcedGraph [(2, 5)] false = [1319, 1345, 961, 768, 1920, 1601, 38, 20, 31, 60, 51] := by decide +kernel
  have bad : conflictMasks [728, 640, 1024, 1217, 65, 384, 25, 43, 32, 3, 12] [1319, 1345, 961, 768, 1920, 1601, 38, 20, 31, 60, 51] = [728, 128, 0, 1217, 65, 128, 25, 43, 0, 1, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_35 :
    passingFast (forcedGraph [(2, 5), (5, 4)] true) (forcedGraph [(2, 5), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 5), (5, 4)] true = [752, 408, 640, 2, 195, 65, 49, 23, 2, 5] := by decide +kernel
  have no : forcedGraph [(2, 5), (5, 4)] false = [271, 615, 323, 961, 768, 898, 14, 40, 61, 58] := by decide +kernel
  have bad : conflictMasks [752, 408, 640, 2, 195, 65, 49, 23, 2, 5] [271, 615, 323, 961, 768, 898, 14, 40, 61, 58] = [752, 144, 128, 0, 195, 65, 49, 23, 0, 1] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_36 :
    passingFast (forcedGraph [(2, 5), (4, 1)] true) (forcedGraph [(2, 5), (4, 1)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 5), (4, 1)] true = [338, 117, 258, 512, 579, 130, 19, 32, 5, 24] := by decide +kernel
  have no : forcedGraph [(2, 5), (4, 1)] false = [685, 906, 705, 451, 384, 833, 44, 31, 58, 39] := by decide +kernel
  have bad : conflictMasks [338, 117, 258, 512, 579, 130, 19, 32, 5, 24] [685, 906, 705, 451, 384, 833, 44, 31, 58, 39] = [338, 117, 2, 0, 579, 2, 19, 0, 1, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_37 :
    passingFast (forcedGraph [(2, 5), (4, 3)] true) (forcedGraph [(2, 5), (4, 3)] false) 4 = [876] := by
  unfold passingFast
  have yes : forcedGraph [(2, 5), (4, 3)] true = [210, 69, 130, 512, 705, 384, 19, 53, 32, 24] := by decide +kernel
  have no : forcedGraph [(2, 5), (4, 3)] false = [813, 954, 833, 451, 258, 579, 44, 10, 31, 39] := by decide +kernel
  have bad : conflictMasks [210, 69, 130, 512, 705, 384, 19, 53, 32, 24] [813, 954, 833, 451, 258, 579, 44, 10, 31, 39] = [210, 65, 128, 0, 705, 128, 19, 53, 0, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_38 :
    passingFast (forcedGraph [(2, 5), (4, 3), (5, 4)] true) (forcedGraph [(2, 5), (4, 3), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 5), (4, 3), (5, 4)] true = [226, 73, 432, 130, 4, 197, 35, 45, 4] := by decide +kernel
  have no : forcedGraph [(2, 5), (4, 3), (5, 4)] false = [285, 438, 79, 325, 451, 258, 28, 18, 59] := by decide +kernel
  have bad : conflictMasks [226, 73, 432, 130, 4, 197, 35, 45, 4] [285, 438, 79, 325, 451, 258, 28, 18, 59] = [226, 65, 160, 128, 0, 197, 35, 45, 0] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_39 :
    passingFast (forcedGraph [(2, 5), (3, 3)] true) (forcedGraph [(2, 5), (3, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(2, 5), (3, 3)] true = [210, 709, 130, 512, 65, 384, 19, 39, 32, 10] := by decide +kernel
  have no : forcedGraph [(2, 5), (3, 3)] false = [813, 314, 833, 451, 898, 579, 44, 24, 31, 53] := by decide +kernel
  have bad : conflictMasks [210, 709, 130, 512, 65, 384, 19, 39, 32, 10] [813, 314, 833, 451, 898, 579, 44, 24, 31, 53] = [210, 709, 130, 0, 65, 128, 19, 39, 0, 2] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_40 :
    passingFast (forcedGraph [(1, 0)] true) (forcedGraph [(1, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 0)] true = [540, 320, 321, 1601, 1025, 192, 46, 32, 6, 9, 24] := by decide +kernel
  have no : forcedGraph [(1, 0)] false = [1507, 1665, 1664, 384, 960, 1793, 17, 31, 57, 54, 39] := by decide +kernel
  have bad : conflictMasks [540, 320, 321, 1601, 1025, 192, 46, 32, 6, 9, 24] [1507, 1665, 1664, 384, 960, 1793, 17, 31, 57, 54, 39] = [540, 64, 321, 1601, 1, 64, 46, 0, 4, 9, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_41 :
    passingFast (forcedGraph [(1, 0), (5, 3)] true) (forcedGraph [(1, 0), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 0), (5, 3)] true = [312, 204, 66, 67, 833, 513, 30, 2, 17, 48] := by decide +kernel
  have no : forcedGraph [(1, 0), (5, 3)] false = [711, 819, 897, 896, 130, 450, 33, 61, 46, 15] := by decide +kernel
  have bad : conflictMasks [312, 204, 66, 67, 833, 513, 30, 2, 17, 48] [711, 819, 897, 896, 130, 450, 33, 61, 46, 15] = [312, 76, 66, 67, 833, 1, 30, 0, 17, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_42 :
    passingFast (forcedGraph [(1, 0), (5, 5)] true) (forcedGraph [(1, 0), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 0), (5, 5)] true = [568, 240, 320, 321, 579, 3, 30, 2, 12, 17] := by decide +kernel
  have no : forcedGraph [(1, 0), (5, 5)] false = [455, 783, 643, 642, 384, 960, 33, 61, 51, 46] := by decide +kernel
  have bad : conflictMasks [568, 240, 320, 321, 579, 3, 30, 2, 12, 17] [455, 783, 643, 642, 384, 960, 33, 61, 51, 46] = [568, 112, 64, 321, 579, 3, 30, 0, 8, 17] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_43 :
    passingFast (forcedGraph [(1, 0), (4, 4)] true) (forcedGraph [(1, 0), (4, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 0), (4, 4)] true = [26, 529, 320, 321, 579, 192, 60, 32, 12, 18] := by decide +kernel
  have no : forcedGraph [(1, 0), (4, 4)] false = [997, 494, 643, 642, 384, 771, 3, 31, 51, 45] := by decide +kernel
  have bad : conflictMasks [26, 529, 320, 321, 579, 192, 60, 32, 12, 18] [997, 494, 643, 642, 384, 771, 3, 31, 51, 45] = [26, 529, 64, 321, 579, 64, 60, 0, 8, 18] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_44 :
    passingFast (forcedGraph [(1, 0), (4, 4), (5, 3)] true) (forcedGraph [(1, 0), (4, 4), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 0), (4, 4), (5, 3)] true = [50, 289, 216, 68, 69, 323, 60, 4, 34] := by decide +kernel
  have no : forcedGraph [(1, 0), (4, 4), (5, 3)] false = [461, 222, 295, 387, 386, 132, 3, 59, 29] := by decide +kernel
  have bad : conflictMasks [50, 289, 216, 68, 69, 323, 60, 4, 34] [461, 222, 295, 387, 386, 132, 3, 59, 29] = [50, 289, 88, 68, 69, 323, 60, 0, 34] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_45 :
    passingFast (forcedGraph [(1, 0), (2, 4)] true) (forcedGraph [(1, 0), (2, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 0), (2, 4)] true = [26, 329, 320, 579, 513, 192, 46, 32, 6, 24] := by decide +kernel
  have no : forcedGraph [(1, 0), (2, 4)] false = [997, 694, 643, 384, 450, 771, 17, 31, 57, 39] := by decide +kernel
  have bad : conflictMasks [26, 329, 320, 579, 513, 192, 46, 32, 6, 24] [997, 694, 643, 384, 450, 771, 17, 31, 57, 39] = [26, 329, 64, 579, 1, 64, 46, 0, 2, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_46 :
    passingFast (forcedGraph [(1, 0), (2, 4), (5, 5)] true) (forcedGraph [(1, 0), (2, 4), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 0), (2, 4), (5, 5)] true = [50, 337, 240, 320, 71, 5, 30, 4, 10] := by decide +kernel
  have no : forcedGraph [(1, 0), (2, 4), (5, 5)] false = [461, 174, 271, 135, 384, 450, 33, 59, 53] := by decide +kernel
  have bad : conflictMasks [50, 337, 240, 320, 71, 5, 30, 4, 10] [461, 174, 271, 135, 384, 450, 33, 59, 53] = [50, 337, 112, 64, 71, 5, 30, 0, 2] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_47 :
    passingFast (forcedGraph [(1, 1)] true) (forcedGraph [(1, 1)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 1)] true = [558, 257, 321, 1601, 1088, 129, 28, 32, 6, 9, 24] := by decide +kernel
  have no : forcedGraph [(1, 1)] false = [1489, 1728, 1664, 384, 897, 1856, 35, 31, 57, 54, 39] := by decide +kernel
  have bad : conflictMasks [558, 257, 321, 1601, 1088, 129, 28, 32, 6, 9, 24] [1489, 1728, 1664, 384, 897, 1856, 35, 31, 57, 54, 39] = [558, 1, 321, 1601, 64, 1, 28, 0, 4, 9, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_48 :
    passingFast (forcedGraph [(1, 1), (5, 4)] true) (forcedGraph [(1, 1), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 1), (5, 4)] true = [30, 145, 257, 321, 579, 576, 56, 2, 12, 48] := by decide +kernel
  have no : forcedGraph [(1, 1), (5, 4)] false = [993, 878, 706, 642, 384, 387, 7, 61, 51, 15] := by decide +kernel
  have bad : conflictMasks [30, 145, 257, 321, 579, 576, 56, 2, 12, 48] [993, 878, 706, 642, 384, 387, 7, 61, 51, 15] = [30, 17, 1, 321, 579, 64, 56, 0, 8, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_49 :
    passingFast (forcedGraph [(1, 1), (4, 2)] true) (forcedGraph [(1, 1), (4, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 1), (4, 2)] true = [316, 608, 129, 193, 833, 3, 26, 12, 17, 18] := by decide +kernel
  have no : forcedGraph [(1, 1), (4, 2)] false = [707, 415, 834, 770, 130, 960, 37, 51, 46, 45] := by decide +kernel
  have bad : conflictMasks [316, 608, 129, 193, 833, 3, 26, 12, 17, 18] [707, 415, 834, 770, 130, 960, 37, 51, 46, 45] = [316, 96, 1, 193, 833, 3, 26, 8, 17, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_50 :
    passingFast (forcedGraph [(1, 1), (4, 3)] true) (forcedGraph [(1, 1), (4, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 1), (4, 3)] true = [316, 588, 3, 67, 833, 129, 26, 32, 17, 18] := by decide +kernel
  have no : forcedGraph [(1, 1), (4, 3)] false = [707, 435, 960, 896, 130, 834, 37, 31, 46, 45] := by decide +kernel
  have bad : conflictMasks [316, 588, 3, 67, 833, 129, 26, 32, 17, 18] [707, 435, 960, 896, 130, 834, 37, 31, 46, 45] = [316, 76, 3, 67, 833, 1, 26, 0, 17, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_51 :
    passingFast (forcedGraph [(1, 1), (4, 3), (5, 4)] true) (forcedGraph [(1, 1), (4, 3), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 1), (4, 3), (5, 4)] true = [60, 344, 161, 3, 67, 325, 50, 4, 34] := by decide +kernel
  have no : forcedGraph [(1, 1), (4, 3), (5, 4)] false = [451, 167, 350, 452, 388, 130, 13, 59, 29] := by decide +kernel
  have bad : conflictMasks [60, 344, 161, 3, 67, 325, 50, 4, 34] [451, 167, 350, 452, 388, 130, 13, 59, 29] = [60, 88, 33, 3, 67, 325, 50, 0, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_52 :
    passingFast (forcedGraph [(1, 1), (2, 4)] true) (forcedGraph [(1, 1), (2, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 1), (2, 4)] true = [46, 329, 257, 579, 576, 129, 26, 32, 6, 24] := by decide +kernel
  have no : forcedGraph [(1, 1), (2, 4)] false = [977, 694, 706, 384, 387, 834, 37, 31, 57, 39] := by decide +kernel
  have bad : conflictMasks [46, 329, 257, 579, 576, 129, 26, 32, 6, 24] [977, 694, 706, 384, 387, 834, 37, 31, 57, 39] = [46, 329, 1, 579, 64, 1, 26, 0, 2, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_53 :
    passingFast (forcedGraph [(1, 1), (2, 4), (4, 2)] true) (forcedGraph [(1, 1), (2, 4), (4, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 1), (2, 4), (4, 2)] true = [58, 209, 352, 129, 323, 5, 22, 10, 20] := by decide +kernel
  have no : forcedGraph [(1, 1), (2, 4), (4, 2)] false = [453, 302, 159, 326, 132, 450, 41, 53, 43] := by decide +kernel
  have bad : conflictMasks [58, 209, 352, 129, 323, 5, 22, 10, 20] [453, 302, 159, 326, 132, 450, 41, 53, 43] = [58, 209, 96, 1, 323, 5, 22, 2, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_54 :
    passingFast (forcedGraph [(1, 2)] true) (forcedGraph [(1, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 2)] true = [544, 384, 448, 1728, 1088, 129, 28, 46, 6, 9, 24] := by decide +kernel
  have no : forcedGraph [(1, 2)] false = [1503, 1601, 1537, 257, 897, 1856, 35, 17, 57, 54, 39] := by decide +kernel
  have bad : conflictMasks [544, 384, 448, 1728, 1088, 129, 28, 46, 6, 9, 24] [1503, 1601, 1537, 257, 897, 1856, 35, 17, 57, 54, 39] = [0, 128, 448, 1728, 64, 128, 28, 46, 4, 8, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_55 :
    passingFast (forcedGraph [(1, 2), (5, 4)] true) (forcedGraph [(1, 2), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 2), (5, 4)] true = [2, 145, 384, 448, 706, 576, 56, 30, 12, 48] := by decide +kernel
  have no : forcedGraph [(1, 2), (5, 4)] false = [1021, 878, 579, 515, 257, 387, 7, 33, 51, 15] := by decide +kernel
  have bad : conflictMasks [2, 145, 384, 448, 706, 576, 56, 30, 12, 48] [1021, 878, 579, 515, 257, 387, 7, 33, 51, 15] = [0, 144, 128, 448, 706, 64, 56, 30, 8, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_56 :
    passingFast (forcedGraph [(1, 2), (4, 1)] true) (forcedGraph [(1, 2), (4, 1)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 2), (4, 1)] true = [288, 636, 130, 194, 834, 3, 26, 12, 17, 18] := by decide +kernel
  have no : forcedGraph [(1, 2), (4, 1)] false = [735, 387, 833, 769, 129, 960, 37, 51, 46, 45] := by decide +kernel
  have bad : conflictMasks [288, 636, 130, 194, 834, 3, 26, 12, 17, 18] [735, 387, 833, 769, 129, 960, 37, 51, 46, 45] = [32, 636, 2, 194, 834, 3, 26, 8, 16, 18] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_57 :
    passingFast (forcedGraph [(1, 2), (4, 3)] true) (forcedGraph [(1, 2), (4, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 2), (4, 3)] true = [288, 588, 130, 194, 960, 129, 26, 60, 17, 18] := by decide +kernel
  have no : forcedGraph [(1, 2), (4, 3)] false = [735, 435, 833, 769, 3, 834, 37, 3, 46, 45] := by decide +kernel
  have bad : conflictMasks [288, 588, 130, 194, 960, 129, 26, 60, 17, 18] [735, 435, 833, 769, 3, 834, 37, 3, 46, 45] = [0, 72, 128, 194, 960, 128, 26, 60, 16, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_58 :
    passingFast (forcedGraph [(1, 2), (4, 3), (5, 4)] true) (forcedGraph [(1, 2), (4, 3), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 2), (4, 3), (5, 4)] true = [4, 344, 161, 130, 194, 452, 50, 60, 34] := by decide +kernel
  have no : forcedGraph [(1, 2), (4, 3), (5, 4)] false = [507, 167, 350, 325, 261, 3, 13, 3, 29] := by decide +kernel
  have bad : conflictMasks [4, 344, 161, 130, 194, 452, 50, 60, 34] [507, 167, 350, 325, 261, 3, 13, 3, 29] = [0, 80, 160, 128, 194, 452, 50, 60, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_59 :
    passingFast (forcedGraph [(1, 2), (3, 3)] true) (forcedGraph [(1, 2), (3, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 2), (3, 3)] true = [288, 972, 130, 194, 576, 129, 26, 46, 3, 18] := by decide +kernel
  have no : forcedGraph [(1, 2), (3, 3)] false = [735, 51, 833, 769, 387, 834, 37, 17, 60, 45] := by decide +kernel
  have bad : conflictMasks [288, 972, 130, 194, 576, 129, 26, 46, 3, 18] [735, 51, 833, 769, 387, 834, 37, 17, 60, 45] = [256, 972, 130, 194, 64, 128, 26, 46, 3, 2] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_60 :
    passingFast (forcedGraph [(1, 2), (2, 5)] true) (forcedGraph [(1, 2), (2, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 2), (2, 5)] true = [544, 472, 384, 706, 66, 129, 26, 46, 6, 9] := by decide +kernel
  have no : forcedGraph [(1, 2), (2, 5)] false = [479, 551, 579, 257, 897, 834, 37, 17, 57, 54] := by decide +kernel
  have bad : conflictMasks [544, 472, 384, 706, 66, 129, 26, 46, 6, 9] [479, 551, 579, 257, 897, 834, 37, 17, 57, 54] = [0, 472, 128, 706, 66, 128, 26, 46, 2, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_61 :
    passingFast (forcedGraph [(1, 2), (2, 5), (5, 4)] true) (forcedGraph [(1, 2), (2, 5), (5, 4)] false) 4 = [333] := by
  unfold passingFast
  have yes : forcedGraph [(1, 2), (2, 5), (5, 4)] true = [4, 496, 145, 384, 198, 66, 50, 30, 10] := by decide +kernel
  have no : forcedGraph [(1, 2), (2, 5), (5, 4)] false = [507, 15, 366, 71, 257, 389, 13, 33, 53] := by decide +kernel
  have bad : conflictMasks [4, 496, 145, 384, 198, 66, 50, 30, 10] [507, 15, 366, 71, 257, 389, 13, 33, 53] = [0, 496, 144, 128, 198, 66, 50, 30, 2] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_62 :
    passingFast (forcedGraph [(1, 2), (2, 5), (4, 1)] true) (forcedGraph [(1, 2), (2, 5), (4, 1)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 2), (2, 5), (4, 1)] true = [288, 212, 122, 132, 326, 5, 22, 10, 17] := by decide +kernel
  have no : forcedGraph [(1, 2), (2, 5), (4, 1)] false = [223, 299, 389, 323, 129, 450, 41, 53, 46] := by decide +kernel
  have bad : conflictMasks [288, 212, 122, 132, 326, 5, 22, 10, 17] [223, 299, 389, 323, 129, 450, 41, 53, 46] = [32, 212, 122, 4, 326, 5, 22, 2, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_63 :
    passingFast (forcedGraph [(1, 2), (2, 5), (4, 3)] true) (forcedGraph [(1, 2), (2, 5), (4, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 2), (2, 5), (4, 3)] true = [288, 212, 74, 132, 450, 129, 22, 58, 17] := by decide +kernel
  have no : forcedGraph [(1, 2), (2, 5), (4, 3)] false = [223, 299, 437, 323, 5, 326, 41, 5, 46] := by decide +kernel
  have bad : conflictMasks [288, 212, 74, 132, 450, 129, 22, 58, 17] [223, 299, 437, 323, 5, 326, 41, 5, 46] = [0, 212, 66, 128, 450, 128, 22, 58, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_64 :
    passingFast (forcedGraph [(1, 2), (2, 5), (4, 3), (5, 4)] true) (forcedGraph [(1, 2), (2, 5), (4, 3), (5, 4)] false) 4 = [89] := by
  unfold passingFast
  have yes : forcedGraph [(1, 2), (2, 5), (4, 3), (5, 4)] true = [8, 228, 82, 161, 132, 202, 38, 58] := by decide +kernel
  have no : forcedGraph [(1, 2), (2, 5), (4, 3), (5, 4)] false = [247, 27, 173, 94, 75, 5, 25, 5] := by decide +kernel
  have bad : conflictMasks [8, 228, 82, 161, 132, 202, 38, 58] [247, 27, 173, 94, 75, 5, 25, 5] = [0, 228, 66, 160, 128, 202, 38, 58] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_65 :
    passingFast (forcedGraph [(1, 2), (2, 5), (3, 3)] true) (forcedGraph [(1, 2), (2, 5), (3, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 2), (2, 5), (3, 3)] true = [288, 212, 458, 132, 66, 129, 22, 46, 5] := by decide +kernel
  have no : forcedGraph [(1, 2), (2, 5), (3, 3)] false = [223, 299, 53, 323, 389, 326, 41, 17, 58] := by decide +kernel
  have bad : conflictMasks [288, 212, 458, 132, 66, 129, 22, 46, 5] [223, 299, 53, 323, 389, 326, 41, 17, 58] = [256, 212, 458, 132, 66, 128, 22, 46, 5] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_66 :
    passingFast (forcedGraph [(1, 3)] true) (forcedGraph [(1, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3)] true = [518, 129, 193, 1728, 1088, 384, 28, 46, 32, 9, 24] := by decide +kernel
  have no : forcedGraph [(1, 3)] false = [1529, 1856, 1792, 257, 897, 1601, 35, 17, 31, 54, 39] := by decide +kernel
  have bad : conflictMasks [518, 129, 193, 1728, 1088, 384, 28, 46, 32, 9, 24] [1529, 1856, 1792, 257, 897, 1601, 35, 17, 31, 54, 39] = [4, 128, 193, 1728, 64, 128, 28, 46, 0, 8, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_67 :
    passingFast (forcedGraph [(1, 3), (5, 0)] true) (forcedGraph [(1, 3), (5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (5, 0)] true = [268, 248, 65, 67, 834, 514, 30, 2, 17, 48] := by decide +kernel
  have no : forcedGraph [(1, 3), (5, 0)] false = [755, 775, 898, 896, 129, 449, 33, 61, 46, 15] := by decide +kernel
  have bad : conflictMasks [268, 248, 65, 67, 834, 514, 30, 2, 17, 48] [755, 775, 898, 896, 129, 449, 33, 61, 46, 15] = [8, 120, 64, 67, 834, 2, 30, 0, 16, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_68 :
    passingFast (forcedGraph [(1, 3), (5, 5)] true) (forcedGraph [(1, 3), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (5, 5)] true = [524, 432, 129, 193, 706, 66, 56, 30, 2, 17] := by decide +kernel
  have no : forcedGraph [(1, 3), (5, 5)] false = [499, 591, 834, 770, 257, 897, 7, 33, 61, 46] := by decide +kernel
  have bad : conflictMasks [524, 432, 129, 193, 706, 66, 56, 30, 2, 17] [499, 591, 834, 770, 257, 897, 7, 33, 61, 46] = [8, 144, 128, 193, 706, 64, 56, 30, 0, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_69 :
    passingFast (forcedGraph [(1, 3), (4, 1)] true) (forcedGraph [(1, 3), (4, 1)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (4, 1)] true = [268, 636, 3, 67, 834, 130, 26, 32, 17, 18] := by decide +kernel
  have no : forcedGraph [(1, 3), (4, 1)] false = [755, 387, 960, 896, 129, 833, 37, 31, 46, 45] := by decide +kernel
  have bad : conflictMasks [268, 636, 3, 67, 834, 130, 26, 32, 17, 18] [755, 387, 960, 896, 129, 833, 37, 31, 46, 45] = [12, 636, 3, 67, 834, 2, 26, 0, 16, 18] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_70 :
    passingFast (forcedGraph [(1, 3), (4, 1), (5, 0)] true) (forcedGraph [(1, 3), (4, 1), (5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (4, 1), (5, 0)] true = [152, 316, 114, 3, 7, 390, 4, 33, 34] := by decide +kernel
  have no : forcedGraph [(1, 3), (4, 1), (5, 0)] false = [359, 195, 397, 452, 448, 65, 59, 30, 29] := by decide +kernel
  have bad : conflictMasks [152, 316, 114, 3, 7, 390, 4, 33, 34] [359, 195, 397, 452, 448, 65, 59, 30, 29] = [24, 316, 50, 3, 7, 390, 0, 32, 34] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_71 :
    passingFast (forcedGraph [(1, 3), (4, 1), (5, 5)] true) (forcedGraph [(1, 3), (4, 1), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (4, 1), (5, 5)] true = [280, 124, 162, 3, 67, 326, 50, 4, 33] := by decide +kernel
  have no : forcedGraph [(1, 3), (4, 1), (5, 5)] false = [231, 387, 349, 452, 388, 129, 13, 59, 30] := by decide +kernel
  have bad : conflictMasks [280, 124, 162, 3, 67, 326, 50, 4, 33] [231, 387, 349, 452, 388, 129, 13, 59, 30] = [24, 124, 34, 3, 67, 326, 50, 0, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_72 :
    passingFast (forcedGraph [(1, 3), (4, 2)] true) (forcedGraph [(1, 3), (4, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (4, 2)] true = [268, 608, 129, 193, 960, 130, 26, 60, 17, 18] := by decide +kernel
  have no : forcedGraph [(1, 3), (4, 2)] false = [755, 415, 834, 770, 3, 833, 37, 3, 46, 45] := by decide +kernel
  have bad : conflictMasks [268, 608, 129, 193, 960, 130, 26, 60, 17, 18] [755, 415, 834, 770, 3, 833, 37, 3, 46, 45] = [8, 64, 128, 193, 960, 128, 26, 60, 16, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_73 :
    passingFast (forcedGraph [(1, 3), (4, 2), (5, 0)] true) (forcedGraph [(1, 3), (4, 2), (5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (4, 2), (5, 0)] true = [152, 260, 114, 65, 69, 452, 60, 33, 34] := by decide +kernel
  have no : forcedGraph [(1, 3), (4, 2), (5, 0)] false = [359, 251, 397, 390, 386, 3, 3, 30, 29] := by decide +kernel
  have bad : conflictMasks [152, 260, 114, 65, 69, 452, 60, 33, 34] [359, 251, 397, 390, 386, 3, 3, 30, 29] = [16, 4, 114, 64, 69, 452, 60, 32, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_74 :
    passingFast (forcedGraph [(1, 3), (4, 2), (5, 5)] true) (forcedGraph [(1, 3), (4, 2), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (4, 2), (5, 5)] true = [280, 68, 162, 129, 193, 452, 50, 60, 33] := by decide +kernel
  have no : forcedGraph [(1, 3), (4, 2), (5, 5)] false = [231, 443, 349, 326, 262, 3, 13, 3, 30] := by decide +kernel
  have bad : conflictMasks [280, 68, 162, 129, 193, 452, 50, 60, 33] [231, 443, 349, 326, 262, 3, 13, 3, 30] = [16, 64, 160, 128, 193, 452, 50, 60, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_75 :
    passingFast (forcedGraph [(1, 3), (3, 2)] true) (forcedGraph [(1, 3), (3, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (3, 2)] true = [268, 992, 129, 193, 576, 130, 26, 46, 3, 18] := by decide +kernel
  have no : forcedGraph [(1, 3), (3, 2)] false = [755, 31, 834, 770, 387, 833, 37, 17, 60, 45] := by decide +kernel
  have bad : conflictMasks [268, 992, 129, 193, 576, 130, 26, 46, 3, 18] [755, 31, 834, 770, 387, 833, 37, 17, 60, 45] = [264, 992, 128, 193, 64, 130, 26, 46, 3, 2] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_76 :
    passingFast (forcedGraph [(1, 3), (3, 2), (5, 0)] true) (forcedGraph [(1, 3), (3, 2), (5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (3, 2), (5, 0)] true = [152, 452, 114, 65, 69, 260, 30, 3, 34] := by decide +kernel
  have no : forcedGraph [(1, 3), (3, 2), (5, 0)] false = [359, 59, 397, 390, 386, 195, 33, 60, 29] := by decide +kernel
  have bad : conflictMasks [152, 452, 114, 65, 69, 260, 30, 3, 34] [359, 59, 397, 390, 386, 195, 33, 60, 29] = [144, 452, 114, 64, 69, 4, 30, 3, 2] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_77 :
    passingFast (forcedGraph [(1, 3), (3, 2), (5, 5)] true) (forcedGraph [(1, 3), (3, 2), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (3, 2), (5, 5)] true = [280, 452, 162, 129, 193, 68, 50, 30, 3] := by decide +kernel
  have no : forcedGraph [(1, 3), (3, 2), (5, 5)] false = [231, 59, 349, 326, 262, 387, 13, 33, 60] := by decide +kernel
  have bad : conflictMasks [280, 452, 162, 129, 193, 68, 50, 30, 3] [231, 59, 349, 326, 262, 387, 13, 33, 60] = [272, 452, 130, 128, 193, 64, 50, 30, 3] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_78 :
    passingFast (forcedGraph [(1, 3), (2, 4)] true) (forcedGraph [(1, 3), (2, 4)] false) 4 = [869] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (2, 4)] true = [6, 201, 129, 706, 576, 384, 26, 46, 32, 24] := by decide +kernel
  have no : forcedGraph [(1, 3), (2, 4)] false = [1017, 822, 834, 257, 387, 579, 37, 17, 31, 39] := by decide +kernel
  have bad : conflictMasks [6, 201, 129, 706, 576, 384, 26, 46, 32, 24] [1017, 822, 834, 257, 387, 579, 37, 17, 31, 39] = [2, 201, 128, 706, 64, 128, 26, 46, 0, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_79 :
    passingFast (forcedGraph [(1, 3), (2, 4), (5, 5)] true) (forcedGraph [(1, 3), (2, 4), (5, 5)] false) 4 = [333] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (2, 4), (5, 5)] true = [10, 209, 432, 129, 198, 68, 50, 30, 4] := by decide +kernel
  have no : forcedGraph [(1, 3), (2, 4), (5, 5)] false = [501, 302, 79, 326, 257, 387, 13, 33, 59] := by decide +kernel
  have bad : conflictMasks [10, 209, 432, 129, 198, 68, 50, 30, 4] [501, 302, 79, 326, 257, 387, 13, 33, 59] = [2, 209, 144, 128, 198, 64, 50, 30, 0] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_80 :
    passingFast (forcedGraph [(1, 3), (2, 4), (4, 2)] true) (forcedGraph [(1, 3), (2, 4), (4, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (2, 4), (4, 2)] true = [10, 209, 352, 129, 450, 132, 22, 58, 20] := by decide +kernel
  have no : forcedGraph [(1, 3), (2, 4), (4, 2)] false = [501, 302, 159, 326, 5, 323, 41, 5, 43] := by decide +kernel
  have bad : conflictMasks [10, 209, 352, 129, 450, 132, 22, 58, 20] [501, 302, 159, 326, 5, 323, 41, 5, 43] = [2, 209, 64, 128, 450, 128, 22, 58, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_81 :
    passingFast (forcedGraph [(1, 3), (2, 4), (4, 2), (5, 5)] true) (forcedGraph [(1, 3), (2, 4), (4, 2), (5, 5)] false) 4 = [89] := by
  unfold passingFast
  have yes : forcedGraph [(1, 3), (2, 4), (4, 2), (5, 5)] true = [18, 225, 72, 164, 129, 202, 38, 58] := by decide +kernel
  have no : forcedGraph [(1, 3), (2, 4), (4, 2), (5, 5)] false = [237, 30, 183, 91, 78, 5, 25, 5] := by decide +kernel
  have bad : conflictMasks [18, 225, 72, 164, 129, 202, 38, 58] [237, 30, 183, 91, 78, 5, 25, 5] = [2, 225, 64, 160, 128, 202, 38, 58] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_82 :
    passingFast (forcedGraph [(1, 5)] true) (forcedGraph [(1, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 5)] true = [1048, 640, 704, 1217, 65, 384, 28, 46, 32, 6, 9] := by decide +kernel
  have no : forcedGraph [(1, 5)] false = [999, 1345, 1281, 768, 1920, 1601, 35, 17, 31, 57, 54] := by decide +kernel
  have bad : conflictMasks [1048, 640, 704, 1217, 65, 384, 28, 46, 32, 6, 9] [999, 1345, 1281, 768, 1920, 1601, 35, 17, 31, 57, 54] = [1032, 128, 704, 1217, 64, 128, 28, 46, 0, 4, 9] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_83 :
    passingFast (forcedGraph [(1, 5), (5, 0)] true) (forcedGraph [(1, 5), (5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 5), (5, 0)] true = [560, 248, 320, 322, 579, 3, 30, 2, 12, 17] := by decide +kernel
  have no : forcedGraph [(1, 5), (5, 0)] false = [463, 775, 643, 641, 384, 960, 33, 61, 51, 46] := by decide +kernel
  have bad : conflictMasks [560, 248, 320, 322, 579, 3, 30, 2, 12, 17] [463, 775, 643, 641, 384, 960, 33, 61, 51, 46] = [560, 120, 64, 322, 579, 3, 30, 0, 8, 17] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_84 :
    passingFast (forcedGraph [(1, 5), (5, 3)] true) (forcedGraph [(1, 5), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 5), (5, 3)] true = [560, 396, 130, 194, 705, 65, 56, 30, 2, 17] := by decide +kernel
  have no : forcedGraph [(1, 5), (5, 3)] false = [463, 627, 833, 769, 258, 898, 7, 33, 61, 46] := by decide +kernel
  have bad : conflictMasks [560, 396, 130, 194, 705, 65, 56, 30, 2, 17] [463, 627, 833, 769, 258, 898, 7, 33, 61, 46] = [528, 140, 130, 194, 705, 64, 56, 30, 0, 17] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_85 :
    passingFast (forcedGraph [(1, 5), (4, 4)] true) (forcedGraph [(1, 5), (4, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 5), (4, 4)] true = [18, 81, 640, 704, 195, 384, 26, 60, 32, 12] := by decide +kernel
  have no : forcedGraph [(1, 5), (4, 4)] false = [1005, 942, 323, 259, 768, 579, 37, 3, 31, 51] := by decide +kernel
  have bad : conflictMasks [18, 81, 640, 704, 195, 384, 26, 60, 32, 12] [1005, 942, 323, 259, 768, 579, 37, 3, 31, 51] = [18, 81, 128, 704, 195, 128, 26, 60, 0, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_86 :
    passingFast (forcedGraph [(1, 5), (4, 4), (5, 3)] true) (forcedGraph [(1, 5), (4, 4), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 5), (4, 4), (5, 3)] true = [34, 97, 408, 132, 196, 195, 50, 60, 4] := by decide +kernel
  have no : forcedGraph [(1, 5), (4, 4), (5, 3)] false = [477, 414, 103, 323, 259, 260, 13, 3, 59] := by decide +kernel
  have bad : conflictMasks [34, 97, 408, 132, 196, 195, 50, 60, 4] [477, 414, 103, 323, 259, 260, 13, 3, 59] = [34, 97, 152, 132, 196, 195, 50, 60, 0] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_87 :
    passingFast (forcedGraph [(1, 5), (2, 2)] true) (forcedGraph [(1, 5), (2, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 5), (2, 2)] true = [536, 480, 384, 705, 65, 130, 26, 46, 6, 9] := by decide +kernel
  have no : forcedGraph [(1, 5), (2, 2)] false = [487, 543, 579, 258, 898, 833, 37, 17, 57, 54] := by decide +kernel
  have bad : conflictMasks [536, 480, 384, 705, 65, 130, 26, 46, 6, 9] [487, 543, 579, 258, 898, 833, 37, 17, 57, 54] = [520, 480, 128, 705, 64, 130, 26, 46, 2, 9] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_88 :
    passingFast (forcedGraph [(1, 5), (2, 2), (5, 0)] true) (forcedGraph [(1, 5), (2, 2), (5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 5), (2, 2), (5, 0)] true = [304, 196, 114, 192, 325, 5, 30, 10, 17] := by decide +kernel
  have no : forcedGraph [(1, 5), (2, 2), (5, 0)] false = [207, 315, 397, 263, 130, 450, 33, 53, 46] := by decide +kernel
  have bad : conflictMasks [304, 196, 114, 192, 325, 5, 30, 10, 17] [207, 315, 397, 263, 130, 450, 33, 53, 46] = [304, 196, 114, 64, 325, 5, 30, 2, 17] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_89 :
    passingFast (forcedGraph [(1, 5), (2, 2), (5, 3)] true) (forcedGraph [(1, 5), (2, 2), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 5), (2, 2), (5, 3)] true = [304, 196, 138, 132, 449, 65, 50, 30, 17] := by decide +kernel
  have no : forcedGraph [(1, 5), (2, 2), (5, 3)] false = [207, 315, 373, 323, 6, 390, 13, 33, 46] := by decide +kernel
  have bad : conflictMasks [304, 196, 138, 132, 449, 65, 50, 30, 17] [207, 315, 373, 323, 6, 390, 13, 33, 46] = [272, 196, 138, 132, 449, 64, 50, 30, 17] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_90 :
    passingFast (forcedGraph [(1, 5), (2, 2), (4, 4)] true) (forcedGraph [(1, 5), (2, 2), (4, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 5), (2, 2), (4, 4)] true = [20, 480, 81, 384, 197, 130, 22, 58, 10] := by decide +kernel
  have no : forcedGraph [(1, 5), (2, 2), (4, 4)] false = [491, 31, 430, 71, 258, 325, 41, 5, 53] := by decide +kernel
  have bad : conflictMasks [20, 480, 81, 384, 197, 130, 22, 58, 10] [491, 31, 430, 71, 258, 325, 41, 5, 53] = [20, 480, 81, 128, 197, 130, 22, 58, 2] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_91 :
    passingFast (forcedGraph [(1, 5), (2, 2), (4, 4), (5, 3)] true) (forcedGraph [(1, 5), (2, 2), (4, 4), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(1, 5), (2, 2), (4, 4), (5, 3)] true = [36, 200, 97, 146, 136, 197, 38, 58] := by decide +kernel
  have no : forcedGraph [(1, 5), (2, 2), (4, 4), (5, 3)] false = [219, 55, 158, 109, 71, 10, 25, 5] := by decide +kernel
  have bad : conflictMasks [36, 200, 97, 146, 136, 197, 38, 58] [219, 55, 158, 109, 71, 10, 25, 5] = [36, 200, 97, 146, 136, 197, 38, 58] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_92 :
    passingFast (forcedGraph [(0, 0)] true) (forcedGraph [(0, 0)] false) 4 = [1718] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0)] true = [348, 512, 321, 1601, 1025, 192, 45, 32, 5, 10, 24] := by decide +kernel
  have no : forcedGraph [(0, 0)] false = [1699, 1473, 1664, 384, 960, 1793, 18, 31, 58, 53, 39] := by decide +kernel
  have bad : conflictMasks [348, 512, 321, 1601, 1025, 192, 45, 32, 5, 10, 24] [1699, 1473, 1664, 384, 960, 1793, 18, 31, 58, 53, 39] = [348, 0, 321, 1601, 1, 64, 45, 0, 5, 8, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_93 :
    passingFast (forcedGraph [(0, 0), (5, 4)] true) (forcedGraph [(0, 0), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0), (5, 4)] true = [376, 212, 2, 321, 579, 513, 27, 2, 9, 48] := by decide +kernel
  have no : forcedGraph [(0, 0), (5, 4)] false = [647, 811, 961, 642, 384, 450, 36, 61, 54, 15] := by decide +kernel
  have bad : conflictMasks [376, 212, 2, 321, 579, 513, 27, 2, 9, 48] [647, 811, 961, 642, 384, 450, 36, 61, 54, 15] = [376, 80, 0, 321, 579, 1, 27, 0, 9, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_94 :
    passingFast (forcedGraph [(0, 0), (5, 5)] true) (forcedGraph [(0, 0), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0), (5, 5)] true = [376, 240, 512, 321, 579, 3, 27, 2, 9, 20] := by decide +kernel
  have no : forcedGraph [(0, 0), (5, 5)] false = [647, 783, 451, 642, 384, 960, 36, 61, 54, 43] := by decide +kernel
  have bad : conflictMasks [376, 240, 512, 321, 579, 3, 27, 2, 9, 20] [647, 783, 451, 642, 384, 960, 36, 61, 54, 43] = [376, 112, 0, 321, 579, 3, 27, 0, 9, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_95 :
    passingFast (forcedGraph [(0, 0), (4, 1)] true) (forcedGraph [(0, 0), (4, 1)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0), (4, 1)] true = [154, 569, 256, 131, 771, 66, 32, 9, 20, 18] := by decide +kernel
  have no : forcedGraph [(0, 0), (4, 1)] false = [869, 454, 707, 832, 192, 897, 31, 54, 43, 45] := by decide +kernel
  have bad : conflictMasks [154, 569, 256, 131, 771, 66, 32, 9, 20, 18] [869, 454, 707, 832, 192, 897, 31, 54, 43, 45] = [154, 569, 0, 131, 771, 2, 0, 9, 16, 18] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_96 :
    passingFast (forcedGraph [(0, 0), (4, 1), (5, 5)] true) (forcedGraph [(0, 0), (4, 1), (5, 5)] false) 4 = [348] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0), (4, 1), (5, 5)] true = [178, 53, 98, 256, 131, 263, 4, 17, 40] := by decide +kernel
  have no : forcedGraph [(0, 0), (4, 1), (5, 5)] false = [333, 458, 413, 199, 324, 192, 59, 46, 23] := by decide +kernel
  have bad : conflictMasks [178, 53, 98, 256, 131, 263, 4, 17, 40] [333, 458, 413, 199, 324, 192, 59, 46, 23] = [178, 53, 34, 0, 131, 263, 0, 17, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_97 :
    passingFast (forcedGraph [(0, 0), (4, 3)] true) (forcedGraph [(0, 0), (4, 3)] false) 4 = [940] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0), (4, 3)] true = [90, 521, 256, 67, 833, 192, 57, 32, 20, 18] := by decide +kernel
  have no : forcedGraph [(0, 0), (4, 3)] false = [933, 502, 707, 896, 130, 771, 6, 31, 43, 45] := by decide +kernel
  have bad : conflictMasks [90, 521, 256, 67, 833, 192, 57, 32, 20, 18] [933, 502, 707, 896, 130, 771, 6, 31, 43, 45] = [90, 9, 0, 67, 833, 64, 57, 0, 16, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_98 :
    passingFast (forcedGraph [(0, 0), (4, 3), (5, 4)] true) (forcedGraph [(0, 0), (4, 3), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0), (4, 3), (5, 4)] true = [114, 273, 232, 4, 67, 325, 53, 4, 34] := by decide +kernel
  have no : forcedGraph [(0, 0), (4, 3), (5, 4)] false = [397, 238, 279, 451, 388, 130, 10, 59, 29] := by decide +kernel
  have bad : conflictMasks [114, 273, 232, 4, 67, 325, 53, 4, 34] [397, 238, 279, 451, 388, 130, 10, 59, 29] = [114, 17, 96, 0, 67, 325, 53, 0, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_99 :
    passingFast (forcedGraph [(0, 0), (3, 3)] true) (forcedGraph [(0, 0), (3, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0), (3, 3)] true = [90, 841, 256, 67, 513, 192, 43, 32, 6, 18] := by decide +kernel
  have no : forcedGraph [(0, 0), (3, 3)] false = [933, 182, 707, 896, 450, 771, 20, 31, 57, 45] := by decide +kernel
  have bad : conflictMasks [90, 841, 256, 67, 513, 192, 43, 32, 6, 18] [933, 182, 707, 896, 450, 771, 20, 31, 57, 45] = [90, 841, 0, 67, 1, 64, 43, 0, 2, 2] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_100 :
    passingFast (forcedGraph [(0, 0), (1, 2)] true) (forcedGraph [(0, 0), (1, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0), (1, 2)] true = [220, 288, 193, 833, 513, 66, 45, 5, 10, 24] := by decide +kernel
  have no : forcedGraph [(0, 0), (1, 2)] false = [803, 735, 770, 130, 450, 897, 18, 58, 53, 39] := by decide +kernel
  have bad : conflictMasks [220, 288, 193, 833, 513, 66, 45, 5, 10, 24] [803, 735, 770, 130, 450, 897, 18, 58, 53, 39] = [220, 0, 193, 833, 1, 64, 45, 5, 8, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_101 :
    passingFast (forcedGraph [(0, 0), (1, 2), (5, 4)] true) (forcedGraph [(0, 0), (1, 2), (5, 4)] false) 4 = [302] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0), (1, 2), (5, 4)] true = [248, 4, 82, 193, 325, 257, 29, 9, 48] := by decide +kernel
  have no : forcedGraph [(0, 0), (1, 2), (5, 4)] false = [263, 507, 429, 262, 130, 198, 34, 54, 15] := by decide +kernel
  have bad : conflictMasks [248, 4, 82, 193, 325, 257, 29, 9, 48] [263, 507, 429, 262, 130, 198, 34, 54, 15] = [248, 0, 80, 193, 325, 1, 29, 9, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_102 :
    passingFast (forcedGraph [(0, 0), (1, 2), (4, 1)] true) (forcedGraph [(0, 0), (1, 2), (4, 1)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0), (1, 2), (4, 1)] true = [92, 160, 313, 69, 389, 6, 9, 18, 20] := by decide +kernel
  have no : forcedGraph [(0, 0), (1, 2), (4, 1)] false = [419, 351, 198, 386, 66, 449, 54, 45, 43] := by decide +kernel
  have bad : conflictMasks [92, 160, 313, 69, 389, 6, 9, 18, 20] [419, 351, 198, 386, 66, 449, 54, 45, 43] = [92, 32, 313, 69, 389, 6, 9, 16, 20] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_103 :
    passingFast (forcedGraph [(0, 0), (1, 2), (4, 3)] true) (forcedGraph [(0, 0), (1, 2), (4, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0), (1, 2), (4, 3)] true = [92, 160, 265, 69, 449, 66, 57, 18, 20] := by decide +kernel
  have no : forcedGraph [(0, 0), (1, 2), (4, 3)] false = [419, 351, 246, 386, 6, 389, 6, 45, 43] := by decide +kernel
  have bad : conflictMasks [92, 160, 265, 69, 449, 66, 57, 18, 20] [419, 351, 246, 386, 6, 389, 6, 45, 43] = [92, 0, 9, 69, 449, 64, 57, 16, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_104 :
    passingFast (forcedGraph [(0, 0), (1, 2), (4, 3), (5, 4)] true) (forcedGraph [(0, 0), (1, 2), (4, 3), (5, 4)] false) 4 = [154] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0), (1, 2), (4, 3), (5, 4)] true = [116, 8, 145, 98, 69, 201, 57, 36] := by decide +kernel
  have no : forcedGraph [(0, 0), (1, 2), (4, 3), (5, 4)] false = [139, 247, 110, 157, 138, 6, 6, 27] := by decide +kernel
  have bad : conflictMasks [116, 8, 145, 98, 69, 201, 57, 36] [139, 247, 110, 157, 138, 6, 6, 27] = [116, 0, 17, 96, 69, 201, 57, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_105 :
    passingFast (forcedGraph [(0, 0), (1, 2), (3, 3)] true) (forcedGraph [(0, 0), (1, 2), (3, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0), (1, 2), (3, 3)] true = [92, 160, 457, 69, 257, 66, 45, 6, 20] := by decide +kernel
  have no : forcedGraph [(0, 0), (1, 2), (3, 3)] false = [419, 351, 54, 386, 198, 389, 18, 57, 43] := by decide +kernel
  have bad : conflictMasks [92, 160, 457, 69, 257, 66, 45, 6, 20] [419, 351, 54, 386, 198, 389, 18, 57, 43] = [92, 128, 457, 69, 1, 64, 45, 6, 4] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_106 :
    passingFast (forcedGraph [(0, 0), (1, 5)] true) (forcedGraph [(0, 0), (1, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 0), (1, 5)] true = [348, 536, 321, 579, 3, 192, 45, 32, 5, 10] := by decide +kernel
  have no : forcedGraph [(0, 0), (1, 5)] false = [675, 487, 642, 384, 960, 771, 18, 31, 58, 53] := by decide +kernel
  have bad : conflictMasks [348, 536, 321, 579, 3, 192, 45, 32, 5, 10] [675, 487, 642, 384, 960, 771, 18, 31, 58, 53] = [348, 536, 321, 579, 3, 64, 45, 0, 5, 10] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_107 :
    passingFast (forcedGraph [(0, 2)] true) (forcedGraph [(0, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2)] true = [416, 512, 448, 1728, 1088, 129, 28, 45, 5, 10, 24] := by decide +kernel
  have no : forcedGraph [(0, 2)] false = [1631, 1473, 1537, 257, 897, 1856, 35, 18, 58, 53, 39] := by decide +kernel
  have bad : conflictMasks [416, 512, 448, 1728, 1088, 129, 28, 45, 5, 10, 24] [1631, 1473, 1537, 257, 897, 1856, 35, 18, 58, 53, 39] = [160, 0, 448, 1728, 64, 129, 28, 45, 4, 8, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_108 :
    passingFast (forcedGraph [(0, 2), (5, 3)] true) (forcedGraph [(0, 2), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2), (5, 3)] true = [130, 137, 256, 194, 960, 576, 56, 27, 20, 48] := by decide +kernel
  have no : forcedGraph [(0, 2), (5, 3)] false = [893, 886, 707, 769, 3, 387, 7, 36, 43, 15] := by decide +kernel
  have bad : conflictMasks [130, 137, 256, 194, 960, 576, 56, 27, 20, 48] [893, 886, 707, 769, 3, 387, 7, 36, 43, 15] = [130, 137, 0, 194, 960, 64, 56, 27, 16, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_109 :
    passingFast (forcedGraph [(0, 2), (4, 4)] true) (forcedGraph [(0, 2), (4, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2), (4, 4)] true = [416, 596, 2, 448, 706, 129, 26, 57, 9, 18] := by decide +kernel
  have no : forcedGraph [(0, 2), (4, 4)] false = [607, 427, 961, 515, 257, 834, 37, 6, 54, 45] := by decide +kernel
  have bad : conflictMasks [416, 596, 2, 448, 706, 129, 26, 57, 9, 18] [607, 427, 961, 515, 257, 834, 37, 6, 54, 45] = [160, 592, 0, 448, 706, 129, 26, 57, 8, 18] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_110 :
    passingFast (forcedGraph [(0, 2), (4, 4), (5, 3)] true) (forcedGraph [(0, 2), (4, 4), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2), (4, 4), (5, 3)] true = [132, 360, 145, 2, 196, 450, 50, 53, 34] := by decide +kernel
  have no : forcedGraph [(0, 2), (4, 4), (5, 3)] false = [379, 151, 366, 453, 259, 5, 13, 10, 29] := by decide +kernel
  have bad : conflictMasks [132, 360, 145, 2, 196, 450, 50, 53, 34] [379, 151, 366, 453, 259, 5, 13, 10, 29] = [132, 352, 145, 0, 196, 450, 50, 53, 34] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_111 :
    passingFast (forcedGraph [(0, 2), (2, 4)] true) (forcedGraph [(0, 2), (2, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2), (2, 4)] true = [416, 460, 2, 706, 576, 129, 26, 43, 3, 24] := by decide +kernel
  have no : forcedGraph [(0, 2), (2, 4)] false = [607, 563, 961, 257, 387, 834, 37, 20, 60, 39] := by decide +kernel
  have bad : conflictMasks [416, 460, 2, 706, 576, 129, 26, 43, 3, 24] [607, 563, 961, 257, 387, 834, 37, 20, 60, 39] = [416, 456, 0, 706, 64, 129, 26, 43, 3, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_112 :
    passingFast (forcedGraph [(0, 2), (2, 5)] true) (forcedGraph [(0, 2), (2, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2), (2, 5)] true = [416, 472, 512, 706, 66, 129, 26, 43, 3, 12] := by decide +kernel
  have no : forcedGraph [(0, 2), (2, 5)] false = [607, 551, 451, 257, 897, 834, 37, 20, 60, 51] := by decide +kernel
  have bad : conflictMasks [416, 472, 512, 706, 66, 129, 26, 43, 3, 12] [607, 551, 451, 257, 897, 834, 37, 20, 60, 51] = [416, 472, 0, 706, 66, 129, 26, 43, 3, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_113 :
    passingFast (forcedGraph [(0, 2), (1, 0)] true) (forcedGraph [(0, 2), (1, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2), (1, 0)] true = [224, 284, 194, 834, 514, 65, 45, 5, 10, 24] := by decide +kernel
  have no : forcedGraph [(0, 2), (1, 0)] false = [799, 739, 769, 129, 449, 898, 18, 58, 53, 39] := by decide +kernel
  have bad : conflictMasks [224, 284, 194, 834, 514, 65, 45, 5, 10, 24] [799, 739, 769, 129, 449, 898, 18, 58, 53, 39] = [96, 284, 194, 834, 2, 65, 45, 4, 10, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_114 :
    passingFast (forcedGraph [(0, 2), (1, 0), (5, 3)] true) (forcedGraph [(0, 2), (1, 0), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2), (1, 0), (5, 3)] true = [68, 184, 73, 70, 450, 258, 29, 18, 48] := by decide +kernel
  have no : forcedGraph [(0, 2), (1, 0), (5, 3)] false = [443, 327, 438, 385, 5, 197, 34, 45, 15] := by decide +kernel
  have bad : conflictMasks [68, 184, 73, 70, 450, 258, 29, 18, 48] [443, 327, 438, 385, 5, 197, 34, 45, 15] = [68, 184, 73, 70, 450, 2, 29, 18, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_115 :
    passingFast (forcedGraph [(0, 2), (1, 0), (4, 4)] true) (forcedGraph [(0, 2), (1, 0), (4, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2), (1, 0), (4, 4)] true = [224, 28, 274, 194, 326, 65, 57, 9, 20] := by decide +kernel
  have no : forcedGraph [(0, 2), (1, 0), (4, 4)] false = [287, 483, 237, 261, 129, 390, 6, 54, 43] := by decide +kernel
  have bad : conflictMasks [224, 28, 274, 194, 326, 65, 57, 9, 20] [287, 483, 237, 261, 129, 390, 6, 54, 43] = [96, 28, 274, 194, 326, 65, 57, 8, 20] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_116 :
    passingFast (forcedGraph [(0, 2), (1, 0), (4, 4), (5, 3)] true) (forcedGraph [(0, 2), (1, 0), (4, 4), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2), (1, 0), (4, 4), (5, 3)] true = [72, 52, 162, 81, 74, 198, 57, 36] := by decide +kernel
  have no : forcedGraph [(0, 2), (1, 0), (4, 4), (5, 3)] false = [183, 203, 93, 174, 133, 9, 6, 27] := by decide +kernel
  have bad : conflictMasks [72, 52, 162, 81, 74, 198, 57, 36] [183, 203, 93, 174, 133, 9, 6, 27] = [72, 52, 162, 81, 74, 198, 57, 36] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_117 :
    passingFast (forcedGraph [(0, 2), (1, 0), (2, 4)] true) (forcedGraph [(0, 2), (1, 0), (2, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2), (1, 0), (2, 4)] true = [224, 28, 202, 326, 258, 65, 45, 5, 24] := by decide +kernel
  have no : forcedGraph [(0, 2), (1, 0), (2, 4)] false = [287, 483, 309, 129, 197, 390, 18, 58, 39] := by decide +kernel
  have bad : conflictMasks [224, 28, 202, 326, 258, 65, 45, 5, 24] [287, 483, 309, 129, 197, 390, 18, 58, 39] = [224, 28, 202, 326, 2, 65, 45, 5, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_118 :
    passingFast (forcedGraph [(0, 2), (1, 5)] true) (forcedGraph [(0, 2), (1, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2), (1, 5)] true = [416, 536, 448, 706, 66, 129, 28, 45, 5, 10] := by decide +kernel
  have no : forcedGraph [(0, 2), (1, 5)] false = [607, 487, 515, 257, 897, 834, 35, 18, 58, 53] := by decide +kernel
  have bad : conflictMasks [416, 536, 448, 706, 66, 129, 28, 45, 5, 10] [607, 487, 515, 257, 897, 834, 35, 18, 58, 53] = [160, 520, 448, 706, 64, 129, 28, 45, 4, 10] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_119 :
    passingFast (forcedGraph [(0, 2), (1, 5), (5, 3)] true) (forcedGraph [(0, 2), (1, 5), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2), (1, 5), (5, 3)] true = [132, 304, 137, 196, 450, 66, 56, 29, 18] := by decide +kernel
  have no : forcedGraph [(0, 2), (1, 5), (5, 3)] false = [379, 207, 374, 259, 5, 389, 7, 34, 45] := by decide +kernel
  have bad : conflictMasks [132, 304, 137, 196, 450, 66, 56, 29, 18] [379, 207, 374, 259, 5, 389, 7, 34, 45] = [132, 272, 137, 196, 450, 64, 56, 29, 18] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_120 :
    passingFast (forcedGraph [(0, 2), (1, 5), (4, 4)] true) (forcedGraph [(0, 2), (1, 5), (4, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2), (1, 5), (4, 4)] true = [416, 20, 82, 448, 198, 129, 28, 57, 9] := by decide +kernel
  have no : forcedGraph [(0, 2), (1, 5), (4, 4)] false = [95, 491, 429, 7, 257, 326, 35, 6, 54] := by decide +kernel
  have bad : conflictMasks [416, 20, 82, 448, 198, 129, 28, 57, 9] [95, 491, 429, 7, 257, 326, 35, 6, 54] = [160, 20, 82, 448, 198, 129, 28, 57, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_121 :
    passingFast (forcedGraph [(0, 2), (1, 5), (4, 4), (5, 3)] true) (forcedGraph [(0, 2), (1, 5), (4, 4), (5, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 2), (1, 5), (4, 4), (5, 3)] true = [136, 36, 98, 145, 200, 198, 52, 57] := by decide +kernel
  have no : forcedGraph [(0, 2), (1, 5), (4, 4), (5, 3)] false = [119, 219, 157, 110, 7, 9, 11, 6] := by decide +kernel
  have bad : conflictMasks [136, 36, 98, 145, 200, 198, 52, 57] [119, 219, 157, 110, 7, 9, 11, 6] = [136, 36, 98, 145, 200, 198, 52, 57] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_122 :
    passingFast (forcedGraph [(0, 4)] true) (forcedGraph [(0, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4)] true = [650, 1, 704, 1217, 1088, 384, 28, 45, 32, 5, 24] := by decide +kernel
  have no : forcedGraph [(0, 4)] false = [1397, 1984, 1281, 768, 897, 1601, 35, 18, 31, 58, 39] := by decide +kernel
  have bad : conflictMasks [650, 1, 704, 1217, 1088, 384, 28, 45, 32, 5, 24] [1397, 1984, 1281, 768, 897, 1601, 35, 18, 31, 58, 39] = [136, 0, 704, 1217, 64, 128, 28, 45, 0, 4, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_123 :
    passingFast (forcedGraph [(0, 4), (5, 0)] true) (forcedGraph [(0, 4), (5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (5, 0)] true = [340, 248, 1, 322, 579, 514, 27, 2, 9, 48] := by decide +kernel
  have no : forcedGraph [(0, 4), (5, 0)] false = [683, 775, 962, 641, 384, 449, 36, 61, 54, 15] := by decide +kernel
  have bad : conflictMasks [340, 248, 1, 322, 579, 514, 27, 2, 9, 48] [683, 775, 962, 641, 384, 449, 36, 61, 54, 15] = [80, 120, 0, 322, 579, 2, 27, 0, 8, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_124 :
    passingFast (forcedGraph [(0, 4), (5, 5)] true) (forcedGraph [(0, 4), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (5, 5)] true = [660, 432, 1, 704, 195, 66, 56, 27, 2, 9] := by decide +kernel
  have no : forcedGraph [(0, 4), (5, 5)] false = [363, 591, 962, 259, 768, 897, 7, 36, 61, 54] := by decide +kernel
  have bad : conflictMasks [660, 432, 1, 704, 195, 66, 56, 27, 2, 9] [363, 591, 962, 259, 768, 897, 7, 36, 61, 54] = [144, 144, 0, 704, 195, 64, 56, 27, 0, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_125 :
    passingFast (forcedGraph [(0, 4), (4, 2)] true) (forcedGraph [(0, 4), (4, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (4, 2)] true = [404, 608, 1, 448, 705, 130, 26, 57, 9, 18] := by decide +kernel
  have no : forcedGraph [(0, 4), (4, 2)] false = [619, 415, 962, 515, 258, 833, 37, 6, 54, 45] := by decide +kernel
  have bad : conflictMasks [404, 608, 1, 448, 705, 130, 26, 57, 9, 18] [619, 415, 962, 515, 258, 833, 37, 6, 54, 45] = [144, 64, 0, 448, 705, 128, 26, 57, 8, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_126 :
    passingFast (forcedGraph [(0, 4), (4, 2), (5, 0)] true) (forcedGraph [(0, 4), (4, 2), (5, 0)] false) 4 = [283] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (4, 2), (5, 0)] true = [232, 260, 114, 1, 196, 325, 53, 17, 34] := by decide +kernel
  have no : forcedGraph [(0, 4), (4, 2), (5, 0)] false = [279, 251, 397, 454, 259, 130, 10, 46, 29] := by decide +kernel
  have bad : conflictMasks [232, 260, 114, 1, 196, 325, 53, 17, 34] [279, 251, 397, 454, 259, 130, 10, 46, 29] = [96, 4, 114, 0, 196, 325, 53, 16, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_127 :
    passingFast (forcedGraph [(0, 4), (4, 2), (5, 5)] true) (forcedGraph [(0, 4), (4, 2), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (4, 2), (5, 5)] true = [424, 68, 162, 1, 448, 197, 50, 53, 17] := by decide +kernel
  have no : forcedGraph [(0, 4), (4, 2), (5, 5)] false = [87, 443, 349, 454, 7, 258, 13, 10, 46] := by decide +kernel
  have bad : conflictMasks [424, 68, 162, 1, 448, 197, 50, 53, 17] [87, 443, 349, 454, 7, 258, 13, 10, 46] = [160, 64, 160, 0, 448, 197, 50, 53, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_128 :
    passingFast (forcedGraph [(0, 4), (3, 3)] true) (forcedGraph [(0, 4), (3, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (3, 3)] true = [134, 713, 1, 194, 576, 384, 26, 43, 32, 18] := by decide +kernel
  have no : forcedGraph [(0, 4), (3, 3)] false = [889, 310, 962, 769, 387, 579, 37, 20, 31, 45] := by decide +kernel
  have bad : conflictMasks [134, 713, 1, 194, 576, 384, 26, 43, 32, 18] [889, 310, 962, 769, 387, 579, 37, 20, 31, 45] = [130, 713, 0, 194, 64, 128, 26, 43, 0, 2] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_129 :
    passingFast (forcedGraph [(0, 4), (3, 3), (4, 2)] true) (forcedGraph [(0, 4), (3, 3), (4, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (3, 3), (4, 2)] true = [138, 465, 352, 1, 194, 132, 22, 51, 6] := by decide +kernel
  have no : forcedGraph [(0, 4), (3, 3), (4, 2)] false = [373, 46, 159, 454, 261, 323, 41, 12, 57] := by decide +kernel
  have bad : conflictMasks [138, 465, 352, 1, 194, 132, 22, 51, 6] [373, 46, 159, 454, 261, 323, 41, 12, 57] = [130, 465, 320, 0, 194, 128, 22, 51, 6] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_130 :
    passingFast (forcedGraph [(0, 4), (2, 2)] true) (forcedGraph [(0, 4), (2, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (2, 2)] true = [396, 480, 1, 705, 576, 130, 26, 43, 3, 24] := by decide +kernel
  have no : forcedGraph [(0, 4), (2, 2)] false = [627, 543, 962, 258, 387, 833, 37, 20, 60, 39] := by decide +kernel
  have bad : conflictMasks [396, 480, 1, 705, 576, 130, 26, 43, 3, 24] [627, 543, 962, 258, 387, 833, 37, 20, 60, 39] = [392, 480, 0, 705, 64, 130, 26, 43, 3, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_131 :
    passingFast (forcedGraph [(0, 4), (2, 2), (5, 0)] true) (forcedGraph [(0, 4), (2, 2), (5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (2, 2), (5, 0)] true = [216, 196, 114, 1, 325, 260, 23, 3, 48] := by decide +kernel
  have no : forcedGraph [(0, 4), (2, 2), (5, 0)] false = [295, 315, 397, 454, 130, 195, 40, 60, 15] := by decide +kernel
  have bad : conflictMasks [216, 196, 114, 1, 325, 260, 23, 3, 48] [295, 315, 397, 454, 130, 195, 40, 60, 15] = [208, 196, 114, 0, 325, 4, 23, 3, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_132 :
    passingFast (forcedGraph [(0, 4), (2, 5)] true) (forcedGraph [(0, 4), (2, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (2, 5)] true = [652, 728, 1, 195, 66, 384, 26, 43, 32, 3] := by decide +kernel
  have no : forcedGraph [(0, 4), (2, 5)] false = [371, 295, 962, 768, 897, 579, 37, 20, 31, 60] := by decide +kernel
  have bad : conflictMasks [652, 728, 1, 195, 66, 384, 26, 43, 32, 3] [371, 295, 962, 768, 897, 579, 37, 20, 31, 60] = [648, 728, 0, 195, 66, 128, 26, 43, 0, 3] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_133 :
    passingFast (forcedGraph [(0, 4), (2, 5), (3, 3)] true) (forcedGraph [(0, 4), (2, 5), (3, 3)] false) 4 = [361] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (2, 5), (3, 3)] true = [140, 212, 195, 1, 66, 384, 22, 39, 32] := by decide +kernel
  have no : forcedGraph [(0, 4), (2, 5), (3, 3)] false = [371, 299, 316, 454, 389, 71, 41, 24, 31] := by decide +kernel
  have bad : conflictMasks [140, 212, 195, 1, 66, 384, 22, 39, 32] [371, 299, 316, 454, 389, 71, 41, 24, 31] = [132, 212, 195, 0, 66, 128, 22, 39, 0] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_134 :
    passingFast (forcedGraph [(0, 4), (1, 1)] true) (forcedGraph [(0, 4), (1, 1)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (1, 1)] true = [266, 45, 322, 579, 576, 130, 28, 32, 5, 24] := by decide +kernel
  have no : forcedGraph [(0, 4), (1, 1)] false = [757, 978, 641, 384, 387, 833, 35, 31, 58, 39] := by decide +kernel
  have bad : conflictMasks [266, 45, 322, 579, 576, 130, 28, 32, 5, 24] [757, 978, 641, 384, 387, 833, 35, 31, 58, 39] = [10, 45, 322, 579, 64, 2, 28, 0, 4, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_135 :
    passingFast (forcedGraph [(0, 4), (1, 1), (4, 2)] true) (forcedGraph [(0, 4), (1, 1), (4, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (1, 1), (4, 2)] true = [146, 57, 352, 194, 323, 6, 28, 9, 20] := by decide +kernel
  have no : forcedGraph [(0, 4), (1, 1), (4, 2)] false = [365, 454, 159, 261, 132, 449, 35, 54, 43] := by decide +kernel
  have bad : conflictMasks [146, 57, 352, 194, 323, 6, 28, 9, 20] [365, 454, 159, 261, 132, 449, 35, 54, 43] = [18, 57, 96, 194, 323, 6, 28, 8, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_136 :
    passingFast (forcedGraph [(0, 4), (1, 3)] true) (forcedGraph [(0, 4), (1, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (1, 3)] true = [138, 5, 194, 705, 576, 384, 28, 45, 32, 24] := by decide +kernel
  have no : forcedGraph [(0, 4), (1, 3)] false = [885, 1018, 769, 258, 387, 579, 35, 18, 31, 39] := by decide +kernel
  have bad : conflictMasks [138, 5, 194, 705, 576, 384, 28, 45, 32, 24] [885, 1018, 769, 258, 387, 579, 35, 18, 31, 39] = [136, 4, 194, 705, 64, 128, 28, 45, 0, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_137 :
    passingFast (forcedGraph [(0, 4), (1, 3), (5, 0)] true) (forcedGraph [(0, 4), (1, 3), (5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (1, 3), (5, 0)] true = [82, 9, 248, 70, 325, 260, 29, 4, 48] := by decide +kernel
  have no : forcedGraph [(0, 4), (1, 3), (5, 0)] false = [429, 502, 263, 385, 130, 195, 34, 59, 15] := by decide +kernel
  have bad : conflictMasks [82, 9, 248, 70, 325, 260, 29, 4, 48] [429, 502, 263, 385, 130, 195, 34, 59, 15] = [80, 8, 120, 70, 325, 4, 29, 0, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_138 :
    passingFast (forcedGraph [(0, 4), (1, 3), (5, 5)] true) (forcedGraph [(0, 4), (1, 3), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (1, 3), (5, 5)] true = [146, 9, 432, 194, 197, 68, 56, 29, 4] := by decide +kernel
  have no : forcedGraph [(0, 4), (1, 3), (5, 5)] false = [365, 502, 79, 261, 258, 387, 7, 34, 59] := by decide +kernel
  have bad : conflictMasks [146, 9, 432, 194, 197, 68, 56, 29, 4] [365, 502, 79, 261, 258, 387, 7, 34, 59] = [144, 8, 144, 194, 197, 64, 56, 29, 0] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_139 :
    passingFast (forcedGraph [(0, 4), (1, 3), (4, 2)] true) (forcedGraph [(0, 4), (1, 3), (4, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (1, 3), (4, 2)] true = [146, 9, 352, 194, 449, 132, 28, 57, 20] := by decide +kernel
  have no : forcedGraph [(0, 4), (1, 3), (4, 2)] false = [365, 502, 159, 261, 6, 323, 35, 6, 43] := by decide +kernel
  have bad : conflictMasks [146, 9, 352, 194, 449, 132, 28, 57, 20] [365, 502, 159, 261, 6, 323, 35, 6, 43] = [144, 8, 64, 194, 449, 128, 28, 57, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_140 :
    passingFast (forcedGraph [(0, 4), (1, 3), (4, 2), (5, 0)] true) (forcedGraph [(0, 4), (1, 3), (4, 2), (5, 0)] false) 4 = [149] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (1, 3), (4, 2), (5, 0)] true = [98, 17, 136, 116, 74, 201, 57, 36] := by decide +kernel
  have no : forcedGraph [(0, 4), (1, 3), (4, 2), (5, 0)] false = [157, 238, 119, 139, 133, 6, 6, 27] := by decide +kernel
  have bad : conflictMasks [98, 17, 136, 116, 74, 201, 57, 36] [157, 238, 119, 139, 133, 6, 6, 27] = [96, 16, 8, 116, 74, 201, 57, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_141 :
    passingFast (forcedGraph [(0, 4), (1, 3), (4, 2), (5, 5)] true) (forcedGraph [(0, 4), (1, 3), (4, 2), (5, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 4), (1, 3), (4, 2), (5, 5)] true = [162, 17, 72, 164, 194, 201, 52, 57] := by decide +kernel
  have no : forcedGraph [(0, 4), (1, 3), (4, 2), (5, 5)] false = [93, 238, 183, 91, 13, 6, 11, 6] := by decide +kernel
  have bad : conflictMasks [162, 17, 72, 164, 194, 201, 52, 57] [93, 238, 183, 91, 13, 6, 11, 6] = [160, 16, 64, 160, 194, 201, 52, 57] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_142 :
    passingFast (forcedGraph [(0, 5)] true) (forcedGraph [(0, 5)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5)] true = [664, 1024, 704, 1217, 65, 384, 28, 45, 32, 5, 10] := by decide +kernel
  have no : forcedGraph [(0, 5)] false = [1383, 961, 1281, 768, 1920, 1601, 35, 18, 31, 58, 53] := by decide +kernel
  have bad : conflictMasks [664, 1024, 704, 1217, 65, 384, 28, 45, 32, 5, 10] [1383, 961, 1281, 768, 1920, 1601, 35, 18, 31, 58, 53] = [136, 0, 704, 1217, 64, 128, 28, 45, 0, 4, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_143 :
    passingFast (forcedGraph [(0, 5), (5, 0)] true) (forcedGraph [(0, 5), (5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (5, 0)] true = [368, 248, 512, 322, 579, 3, 27, 2, 9, 20] := by decide +kernel
  have no : forcedGraph [(0, 5), (5, 0)] false = [655, 775, 451, 641, 384, 960, 36, 61, 54, 43] := by decide +kernel
  have bad : conflictMasks [368, 248, 512, 322, 579, 3, 27, 2, 9, 20] [655, 775, 451, 641, 384, 960, 36, 61, 54, 43] = [112, 120, 0, 322, 579, 3, 27, 0, 8, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_144 :
    passingFast (forcedGraph [(0, 5), (5, 4)] true) (forcedGraph [(0, 5), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (5, 4)] true = [688, 404, 2, 704, 195, 65, 56, 27, 2, 9] := by decide +kernel
  have no : forcedGraph [(0, 5), (5, 4)] false = [335, 619, 961, 259, 768, 898, 7, 36, 61, 54] := by decide +kernel
  have bad : conflictMasks [688, 404, 2, 704, 195, 65, 56, 27, 2, 9] [335, 619, 961, 259, 768, 898, 7, 36, 61, 54] = [144, 144, 0, 704, 195, 64, 56, 27, 0, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_145 :
    passingFast (forcedGraph [(0, 5), (4, 1)] true) (forcedGraph [(0, 5), (4, 1)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (4, 1)] true = [274, 121, 512, 322, 579, 130, 26, 32, 9, 20] := by decide +kernel
  have no : forcedGraph [(0, 5), (4, 1)] false = [749, 902, 451, 641, 384, 833, 37, 31, 54, 43] := by decide +kernel
  have bad : conflictMasks [274, 121, 512, 322, 579, 130, 26, 32, 9, 20] [749, 902, 451, 641, 384, 833, 37, 31, 54, 43] = [18, 121, 0, 322, 579, 2, 26, 0, 8, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_146 :
    passingFast (forcedGraph [(0, 5), (4, 1), (5, 0)] true) (forcedGraph [(0, 5), (4, 1), (5, 0)] false) 4 = [345] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (4, 1), (5, 0)] true = [162, 53, 114, 256, 134, 263, 4, 17, 40] := by decide +kernel
  have no : forcedGraph [(0, 5), (4, 1), (5, 0)] false = [349, 458, 397, 199, 321, 192, 59, 46, 23] := by decide +kernel
  have bad : conflictMasks [162, 53, 114, 256, 134, 263, 4, 17, 40] [349, 458, 397, 199, 321, 192, 59, 46, 23] = [34, 53, 50, 0, 134, 263, 0, 16, 32] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_147 :
    passingFast (forcedGraph [(0, 5), (4, 3)] true) (forcedGraph [(0, 5), (4, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (4, 3)] true = [146, 73, 512, 194, 705, 384, 26, 57, 32, 20] := by decide +kernel
  have no : forcedGraph [(0, 5), (4, 3)] false = [877, 950, 451, 769, 258, 579, 37, 6, 31, 43] := by decide +kernel
  have bad : conflictMasks [146, 73, 512, 194, 705, 384, 26, 57, 32, 20] [877, 950, 451, 769, 258, 579, 37, 6, 31, 43] = [144, 72, 0, 194, 705, 128, 26, 57, 0, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_148 :
    passingFast (forcedGraph [(0, 5), (4, 3), (5, 4)] true) (forcedGraph [(0, 5), (4, 3), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (4, 3), (5, 4)] true = [162, 81, 424, 4, 194, 197, 50, 53, 4] := by decide +kernel
  have no : forcedGraph [(0, 5), (4, 3), (5, 4)] false = [349, 430, 87, 451, 261, 258, 13, 10, 59] := by decide +kernel
  have bad : conflictMasks [162, 81, 424, 4, 194, 197, 50, 53, 4] [349, 430, 87, 451, 261, 258, 13, 10, 59] = [160, 80, 160, 0, 194, 197, 50, 53, 0] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_149 :
    passingFast (forcedGraph [(0, 5), (3, 3)] true) (forcedGraph [(0, 5), (3, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (3, 3)] true = [146, 713, 512, 194, 65, 384, 26, 43, 32, 6] := by decide +kernel
  have no : forcedGraph [(0, 5), (3, 3)] false = [877, 310, 451, 769, 898, 579, 37, 20, 31, 57] := by decide +kernel
  have bad : conflictMasks [146, 713, 512, 194, 65, 384, 26, 43, 32, 6] [877, 310, 451, 769, 898, 579, 37, 20, 31, 57] = [130, 713, 0, 194, 64, 128, 26, 43, 0, 2] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_150 :
    passingFast (forcedGraph [(0, 5), (2, 2)] true) (forcedGraph [(0, 5), (2, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (2, 2)] true = [408, 480, 512, 705, 65, 130, 26, 43, 3, 12] := by decide +kernel
  have no : forcedGraph [(0, 5), (2, 2)] false = [615, 543, 451, 258, 898, 833, 37, 20, 60, 51] := by decide +kernel
  have bad : conflictMasks [408, 480, 512, 705, 65, 130, 26, 43, 3, 12] [615, 543, 451, 258, 898, 833, 37, 20, 60, 51] = [392, 480, 0, 705, 64, 130, 26, 43, 3, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_151 :
    passingFast (forcedGraph [(0, 5), (2, 2), (5, 0)] true) (forcedGraph [(0, 5), (2, 2), (5, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (2, 2), (5, 0)] true = [240, 196, 114, 256, 325, 5, 23, 3, 24] := by decide +kernel
  have no : forcedGraph [(0, 5), (2, 2), (5, 0)] false = [271, 315, 397, 199, 130, 450, 40, 60, 39] := by decide +kernel
  have bad : conflictMasks [240, 196, 114, 256, 325, 5, 23, 3, 24] [271, 315, 397, 199, 130, 450, 40, 60, 39] = [240, 196, 114, 0, 325, 5, 23, 3, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_152 :
    passingFast (forcedGraph [(0, 5), (2, 4)] true) (forcedGraph [(0, 5), (2, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (2, 4)] true = [664, 716, 2, 195, 65, 384, 26, 43, 32, 3] := by decide +kernel
  have no : forcedGraph [(0, 5), (2, 4)] false = [359, 307, 961, 768, 898, 579, 37, 20, 31, 60] := by decide +kernel
  have bad : conflictMasks [664, 716, 2, 195, 65, 384, 26, 43, 32, 3] [359, 307, 961, 768, 898, 579, 37, 20, 31, 60] = [648, 712, 0, 195, 64, 128, 26, 43, 0, 3] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_153 :
    passingFast (forcedGraph [(0, 5), (2, 4), (3, 3)] true) (forcedGraph [(0, 5), (2, 4), (3, 3)] false) 4 = [361] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (2, 4), (3, 3)] true = [148, 204, 195, 2, 65, 384, 22, 39, 32] := by decide +kernel
  have no : forcedGraph [(0, 5), (2, 4), (3, 3)] false = [363, 307, 316, 453, 390, 71, 41, 24, 31] := by decide +kernel
  have bad : conflictMasks [148, 204, 195, 2, 65, 384, 22, 39, 32] [363, 307, 316, 453, 390, 71, 41, 24, 31] = [132, 196, 195, 0, 64, 128, 22, 39, 0] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_154 :
    passingFast (forcedGraph [(0, 5), (1, 0)] true) (forcedGraph [(0, 5), (1, 0)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (1, 0)] true = [344, 540, 322, 579, 3, 192, 45, 32, 5, 10] := by decide +kernel
  have no : forcedGraph [(0, 5), (1, 0)] false = [679, 483, 641, 384, 960, 771, 18, 31, 58, 53] := by decide +kernel
  have bad : conflictMasks [344, 540, 322, 579, 3, 192, 45, 32, 5, 10] [679, 483, 641, 384, 960, 771, 18, 31, 58, 53] = [88, 540, 322, 579, 3, 64, 45, 0, 4, 10] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_155 :
    passingFast (forcedGraph [(0, 5), (1, 0), (2, 4)] true) (forcedGraph [(0, 5), (1, 0), (2, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (1, 0), (2, 4)] true = [344, 28, 330, 71, 3, 192, 45, 32, 5] := by decide +kernel
  have no : forcedGraph [(0, 5), (1, 0), (2, 4)] false = [167, 483, 181, 384, 452, 263, 18, 31, 58] := by decide +kernel
  have bad : conflictMasks [344, 28, 330, 71, 3, 192, 45, 32, 5] [167, 483, 181, 384, 452, 263, 18, 31, 58] = [344, 28, 330, 71, 3, 64, 45, 0, 5] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_156 :
    passingFast (forcedGraph [(0, 5), (1, 2)] true) (forcedGraph [(0, 5), (1, 2)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (1, 2)] true = [408, 544, 448, 705, 65, 130, 28, 45, 5, 10] := by decide +kernel
  have no : forcedGraph [(0, 5), (1, 2)] false = [615, 479, 515, 258, 898, 833, 35, 18, 58, 53] := by decide +kernel
  have bad : conflictMasks [408, 544, 448, 705, 65, 130, 28, 45, 5, 10] [615, 479, 515, 258, 898, 833, 35, 18, 58, 53] = [136, 0, 448, 705, 64, 128, 28, 45, 4, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_157 :
    passingFast (forcedGraph [(0, 5), (1, 2), (5, 4)] true) (forcedGraph [(0, 5), (1, 2), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (1, 2), (5, 4)] true = [432, 4, 146, 448, 197, 65, 56, 29, 9] := by decide +kernel
  have no : forcedGraph [(0, 5), (1, 2), (5, 4)] false = [79, 507, 365, 7, 258, 390, 7, 34, 54] := by decide +kernel
  have bad : conflictMasks [432, 4, 146, 448, 197, 65, 56, 29, 9] [79, 507, 365, 7, 258, 390, 7, 34, 54] = [144, 0, 144, 448, 197, 64, 56, 29, 8] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_158 :
    passingFast (forcedGraph [(0, 5), (1, 2), (4, 1)] true) (forcedGraph [(0, 5), (1, 2), (4, 1)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (1, 2), (4, 1)] true = [148, 288, 121, 196, 325, 6, 28, 9, 18] := by decide +kernel
  have no : forcedGraph [(0, 5), (1, 2), (4, 1)] false = [363, 223, 390, 259, 130, 449, 35, 54, 45] := by decide +kernel
  have bad : conflictMasks [148, 288, 121, 196, 325, 6, 28, 9, 18] [363, 223, 390, 259, 130, 449, 35, 54, 45] = [20, 32, 121, 196, 325, 6, 28, 8, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_159 :
    passingFast (forcedGraph [(0, 5), (1, 2), (4, 3)] true) (forcedGraph [(0, 5), (1, 2), (4, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (1, 2), (4, 3)] true = [148, 288, 73, 196, 449, 130, 28, 57, 18] := by decide +kernel
  have no : forcedGraph [(0, 5), (1, 2), (4, 3)] false = [363, 223, 438, 259, 6, 325, 35, 6, 45] := by decide +kernel
  have bad : conflictMasks [148, 288, 73, 196, 449, 130, 28, 57, 18] [363, 223, 438, 259, 6, 325, 35, 6, 45] = [144, 0, 72, 196, 449, 128, 28, 57, 16] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_160 :
    passingFast (forcedGraph [(0, 5), (1, 2), (4, 3), (5, 4)] true) (forcedGraph [(0, 5), (1, 2), (4, 3), (5, 4)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (1, 2), (4, 3), (5, 4)] true = [164, 8, 81, 162, 196, 201, 52, 57] := by decide +kernel
  have no : forcedGraph [(0, 5), (1, 2), (4, 3), (5, 4)] false = [91, 247, 174, 93, 11, 6, 11, 6] := by decide +kernel
  have bad : conflictMasks [164, 8, 81, 162, 196, 201, 52, 57] [91, 247, 174, 93, 11, 6, 11, 6] = [160, 0, 80, 160, 196, 201, 52, 57] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem forced_161 :
    passingFast (forcedGraph [(0, 5), (1, 2), (3, 3)] true) (forcedGraph [(0, 5), (1, 2), (3, 3)] false) 4 = [] := by
  unfold passingFast
  have yes : forcedGraph [(0, 5), (1, 2), (3, 3)] true = [148, 288, 457, 196, 65, 130, 28, 45, 6] := by decide +kernel
  have no : forcedGraph [(0, 5), (1, 2), (3, 3)] false = [363, 223, 54, 259, 390, 325, 35, 18, 57] := by decide +kernel
  have bad : conflictMasks [148, 288, 457, 196, 65, 130, 28, 45, 6] [363, 223, 54, 259, 390, 325, 35, 18, 57] = [132, 256, 457, 196, 64, 128, 28, 45, 6] := by decide +kernel
  rw [yes, no, bad]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem matching_certificate : matchings = [
    [],
    [(5, 0)],
    [(5, 3)],
    [(5, 4)],
    [(5, 5)],
    [(4, 1)],
    [(4, 1), (5, 0)],
    [(4, 1), (5, 5)],
    [(4, 2)],
    [(4, 2), (5, 0)],
    [(4, 2), (5, 5)],
    [(4, 3)],
    [(4, 3), (5, 4)],
    [(4, 4)],
    [(4, 4), (5, 3)],
    [(3, 2)],
    [(3, 2), (5, 0)],
    [(3, 2), (5, 4)],
    [(3, 2), (5, 5)],
    [(3, 2), (4, 3)],
    [(3, 2), (4, 3), (5, 4)],
    [(3, 3)],
    [(3, 3), (4, 2)],
    [(2, 2)],
    [(2, 2), (5, 0)],
    [(2, 2), (5, 3)],
    [(2, 2), (4, 4)],
    [(2, 2), (4, 4), (5, 3)],
    [(2, 4)],
    [(2, 4), (5, 5)],
    [(2, 4), (4, 2)],
    [(2, 4), (4, 2), (5, 5)],
    [(2, 4), (3, 3)],
    [(2, 4), (3, 3), (4, 2)],
    [(2, 5)],
    [(2, 5), (5, 4)],
    [(2, 5), (4, 1)],
    [(2, 5), (4, 3)],
    [(2, 5), (4, 3), (5, 4)],
    [(2, 5), (3, 3)],
    [(1, 0)],
    [(1, 0), (5, 3)],
    [(1, 0), (5, 5)],
    [(1, 0), (4, 4)],
    [(1, 0), (4, 4), (5, 3)],
    [(1, 0), (2, 4)],
    [(1, 0), (2, 4), (5, 5)],
    [(1, 1)],
    [(1, 1), (5, 4)],
    [(1, 1), (4, 2)],
    [(1, 1), (4, 3)],
    [(1, 1), (4, 3), (5, 4)],
    [(1, 1), (2, 4)],
    [(1, 1), (2, 4), (4, 2)],
    [(1, 2)],
    [(1, 2), (5, 4)],
    [(1, 2), (4, 1)],
    [(1, 2), (4, 3)],
    [(1, 2), (4, 3), (5, 4)],
    [(1, 2), (3, 3)],
    [(1, 2), (2, 5)],
    [(1, 2), (2, 5), (5, 4)],
    [(1, 2), (2, 5), (4, 1)],
    [(1, 2), (2, 5), (4, 3)],
    [(1, 2), (2, 5), (4, 3), (5, 4)],
    [(1, 2), (2, 5), (3, 3)],
    [(1, 3)],
    [(1, 3), (5, 0)],
    [(1, 3), (5, 5)],
    [(1, 3), (4, 1)],
    [(1, 3), (4, 1), (5, 0)],
    [(1, 3), (4, 1), (5, 5)],
    [(1, 3), (4, 2)],
    [(1, 3), (4, 2), (5, 0)],
    [(1, 3), (4, 2), (5, 5)],
    [(1, 3), (3, 2)],
    [(1, 3), (3, 2), (5, 0)],
    [(1, 3), (3, 2), (5, 5)],
    [(1, 3), (2, 4)],
    [(1, 3), (2, 4), (5, 5)],
    [(1, 3), (2, 4), (4, 2)],
    [(1, 3), (2, 4), (4, 2), (5, 5)],
    [(1, 5)],
    [(1, 5), (5, 0)],
    [(1, 5), (5, 3)],
    [(1, 5), (4, 4)],
    [(1, 5), (4, 4), (5, 3)],
    [(1, 5), (2, 2)],
    [(1, 5), (2, 2), (5, 0)],
    [(1, 5), (2, 2), (5, 3)],
    [(1, 5), (2, 2), (4, 4)],
    [(1, 5), (2, 2), (4, 4), (5, 3)],
    [(0, 0)],
    [(0, 0), (5, 4)],
    [(0, 0), (5, 5)],
    [(0, 0), (4, 1)],
    [(0, 0), (4, 1), (5, 5)],
    [(0, 0), (4, 3)],
    [(0, 0), (4, 3), (5, 4)],
    [(0, 0), (3, 3)],
    [(0, 0), (1, 2)],
    [(0, 0), (1, 2), (5, 4)],
    [(0, 0), (1, 2), (4, 1)],
    [(0, 0), (1, 2), (4, 3)],
    [(0, 0), (1, 2), (4, 3), (5, 4)],
    [(0, 0), (1, 2), (3, 3)],
    [(0, 0), (1, 5)],
    [(0, 2)],
    [(0, 2), (5, 3)],
    [(0, 2), (4, 4)],
    [(0, 2), (4, 4), (5, 3)],
    [(0, 2), (2, 4)],
    [(0, 2), (2, 5)],
    [(0, 2), (1, 0)],
    [(0, 2), (1, 0), (5, 3)],
    [(0, 2), (1, 0), (4, 4)],
    [(0, 2), (1, 0), (4, 4), (5, 3)],
    [(0, 2), (1, 0), (2, 4)],
    [(0, 2), (1, 5)],
    [(0, 2), (1, 5), (5, 3)],
    [(0, 2), (1, 5), (4, 4)],
    [(0, 2), (1, 5), (4, 4), (5, 3)],
    [(0, 4)],
    [(0, 4), (5, 0)],
    [(0, 4), (5, 5)],
    [(0, 4), (4, 2)],
    [(0, 4), (4, 2), (5, 0)],
    [(0, 4), (4, 2), (5, 5)],
    [(0, 4), (3, 3)],
    [(0, 4), (3, 3), (4, 2)],
    [(0, 4), (2, 2)],
    [(0, 4), (2, 2), (5, 0)],
    [(0, 4), (2, 5)],
    [(0, 4), (2, 5), (3, 3)],
    [(0, 4), (1, 1)],
    [(0, 4), (1, 1), (4, 2)],
    [(0, 4), (1, 3)],
    [(0, 4), (1, 3), (5, 0)],
    [(0, 4), (1, 3), (5, 5)],
    [(0, 4), (1, 3), (4, 2)],
    [(0, 4), (1, 3), (4, 2), (5, 0)],
    [(0, 4), (1, 3), (4, 2), (5, 5)],
    [(0, 5)],
    [(0, 5), (5, 0)],
    [(0, 5), (5, 4)],
    [(0, 5), (4, 1)],
    [(0, 5), (4, 1), (5, 0)],
    [(0, 5), (4, 3)],
    [(0, 5), (4, 3), (5, 4)],
    [(0, 5), (3, 3)],
    [(0, 5), (2, 2)],
    [(0, 5), (2, 2), (5, 0)],
    [(0, 5), (2, 4)],
    [(0, 5), (2, 4), (3, 3)],
    [(0, 5), (1, 0)],
    [(0, 5), (1, 0), (2, 4)],
    [(0, 5), (1, 2)],
    [(0, 5), (1, 2), (5, 4)],
    [(0, 5), (1, 2), (4, 1)],
    [(0, 5), (1, 2), (4, 3)],
    [(0, 5), (1, 2), (4, 3), (5, 4)],
    [(0, 5), (1, 2), (3, 3)]
  ] := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem candidate_certificate :
    matchings.flatMap (fun m =>
      (passingFast (forcedGraph m true) (forcedGraph m false) 4).map (Prod.mk m)) = [
    ([(4, 2), (5, 0)], 797),
    ([(2, 5)], 1894),
    ([(2, 5), (4, 3)], 876),
    ([(1, 2), (2, 5), (5, 4)], 333),
    ([(1, 2), (2, 5), (4, 3), (5, 4)], 89),
    ([(1, 3), (2, 4)], 869),
    ([(1, 3), (2, 4), (5, 5)], 333),
    ([(1, 3), (2, 4), (4, 2), (5, 5)], 89),
    ([(0, 0)], 1718),
    ([(0, 0), (4, 1), (5, 5)], 348),
    ([(0, 0), (4, 3)], 940),
    ([(0, 0), (1, 2), (5, 4)], 302),
    ([(0, 0), (1, 2), (4, 3), (5, 4)], 154),
    ([(0, 4), (4, 2), (5, 0)], 283),
    ([(0, 4), (2, 5), (3, 3)], 361),
    ([(0, 4), (1, 3), (4, 2), (5, 0)], 149),
    ([(0, 5), (4, 1), (5, 0)], 345),
    ([(0, 5), (2, 4), (3, 3)], 361)
  ] := by
  rw [matching_certificate]
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append,
    forced_0, forced_1, forced_2, forced_3, forced_4, forced_5, forced_6, forced_7,
    forced_8, forced_9, forced_10, forced_11, forced_12, forced_13, forced_14, forced_15,
    forced_16, forced_17, forced_18, forced_19, forced_20, forced_21, forced_22, forced_23,
    forced_24, forced_25, forced_26, forced_27, forced_28, forced_29, forced_30, forced_31,
    forced_32, forced_33, forced_34, forced_35, forced_36, forced_37, forced_38, forced_39,
    forced_40, forced_41, forced_42, forced_43, forced_44, forced_45, forced_46, forced_47,
    forced_48, forced_49, forced_50, forced_51, forced_52, forced_53, forced_54, forced_55,
    forced_56, forced_57, forced_58, forced_59, forced_60, forced_61, forced_62, forced_63,
    forced_64, forced_65, forced_66, forced_67, forced_68, forced_69, forced_70, forced_71,
    forced_72, forced_73, forced_74, forced_75, forced_76, forced_77, forced_78, forced_79,
    forced_80, forced_81, forced_82, forced_83, forced_84, forced_85, forced_86, forced_87,
    forced_88, forced_89, forced_90, forced_91, forced_92, forced_93, forced_94, forced_95,
    forced_96, forced_97, forced_98, forced_99, forced_100, forced_101, forced_102, forced_103,
    forced_104, forced_105, forced_106, forced_107, forced_108, forced_109, forced_110, forced_111,
    forced_112, forced_113, forced_114, forced_115, forced_116, forced_117, forced_118, forced_119,
    forced_120, forced_121, forced_122, forced_123, forced_124, forced_125, forced_126, forced_127,
    forced_128, forced_129, forced_130, forced_131, forced_132, forced_133, forced_134, forced_135,
    forced_136, forced_137, forced_138, forced_139, forced_140, forced_141, forced_142, forced_143,
    forced_144, forced_145, forced_146, forced_147, forced_148, forced_149, forced_150, forced_151,
    forced_152, forced_153, forced_154, forced_155, forced_156, forced_157, forced_158, forced_159,
    forced_160, forced_161]

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem all_forced_refuted {m : Matching} {u : Nat} (hm : m ∈ matchings)
    (hu : u ∈ passingFast (forcedGraph m true) (forcedGraph m false) 4) :
    ∃ cert : Refutation, Refutation.check (forcedGraph m true) (forcedGraph m false) u cert = true := by
  have hit : (m, u) ∈ matchings.flatMap (fun m =>
      (passingFast (forcedGraph m true) (forcedGraph m false) 4).map (Prod.mk m)) := by
    exact List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr ⟨u, hu, rfl⟩⟩
  rw [candidate_certificate] at hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  change _ at hit
  rcases hit with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h
    exact ⟨(.split 2 5 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 1 3 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 2 4 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 3 4 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 4 5 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 2 3 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 3 4 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 4 5 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 2 3 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 4 5 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 3 4 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 3 4 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 4 5 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 4 5 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 6 7 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 4 5 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 4 5 .blocked .blocked), by decide +kernel⟩
  · cases h
    exact ⟨(.split 6 7 .blocked .blocked), by decide +kernel⟩

end Group4.L124261

namespace Group4.L124261

open PEqualNP.Outside.Group4LMeta124412

theorem Realization.excess_gt_four {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) : 4 < S.excess := by
  by_contra! bound
  obtain ⟨tree, verified⟩ := all_forced_refuted K.matching_listed (K.forced_passing bound)
  exact tree.sound bound K.extends_forced verified

end Group4.L124261

namespace Group4.L124261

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

abbrev Table (i : Fin 6) (j : Fin 6) : Bool := Nat.testBit 7009514506 (6 * i.val + j.val)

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

end Group4.L124261

namespace Group4.L124261.Full.Samples

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.Group4LMeta124412.OrderedBridge
open Group4.L124412

def target : BitVec 36 := 7009514506

def table (r : Fin 6) (c : Fin 6) : Bool := Nat.testBit 7009514506 (6*r.val+c.val)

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

end Group4.L124261.Full.Samples

namespace Group4.L124261

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.Group4LMeta124412
open OrderedBridge

set_option maxHeartbeats 800000 in
theorem lower16_of_used {C : Circuit} (mono : Monotone2 C) (binary : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size)
    (used : ∀ w < 12 + C.size, w ≠ C.output →
      ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (rep : Represents Table C) : 16 ≤ C.size := by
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
  have bound := K.excess_gt_four
  have count := S.excess_count (by omega : 0 < 12 + C.size)
  rw [raw_inputs_count] at count
  omega

theorem lower16_of_minimal {C : Circuit} (mono : Monotone2 C) (binary : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size) (rep : Represents Table C)
    (minimal : ∀ D : Circuit, Monotone2 D → earlierBinary 12 D →
      D.output + 1 = 12 + D.size → Represents Table D → C.size ≤ D.size) :
    16 ≤ C.size :=
  lower16_of_used mono binary last (all_used mono binary last rep minimal) rep

theorem mono_lower16 {C : Circuit} (mono : Monotone2 C) (rep : Represents Table C) :
    16 ≤ C.size := by
  obtain ⟨D, legal, hD, size, binary, last, minimal⟩ := Full.Samples.normal mono rep
  exact (lower16_of_minimal legal binary last hD (fun E hm _ _ hE => minimal E hm hE)).trans size

end Group4.L124261

namespace PEqualNP.Outside.Group4LMeta124261

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover

abbrev table : Fin 6 → Fin 6 → Bool :=
  fun i j => Nat.testBit 7009514506 (6 * i.val + j.val)

def witness : Circuit :=
  ⟨[⟨.and, [7, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [14, 9]⟩,
    ⟨.or, [13, 14]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [18, 11]⟩,
    ⟨.and, [16, 19]⟩, ⟨.or, [18, 17]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [21, 2]⟩,
    ⟨.or, [0, 22]⟩, ⟨.and, [24, 17]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [26, 25]⟩], 27⟩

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
theorem upper16 : ∃ C : Circuit,
    Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 16 ∧ Represents table C :=
  ⟨witness, monotone2B_sound witness (by decide +kernel), by decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.Group4LMeta124261

end PEqualNP.Outside.V_meta_124261__k16

theorem PEqualNP.Outside.V_meta_124261__k16 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7009514506 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7009514506 (6 * i.val + j.val)) C →
  16 ≤ C.size)) := by
  constructor
  · exact PEqualNP.Outside.V_meta_124261__k16.PEqualNP.Outside.Group4LMeta124261.upper16
  · exact fun _ h _ rep => PEqualNP.Outside.V_meta_124261__k16.Group4.L124261.mono_lower16 h rep
