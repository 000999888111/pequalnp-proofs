import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.MetaComplexityLgpMono
namespace PEqualNP.Outside.V_meta_124448__k18

namespace Group4LMeta124412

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

end Group4LMeta124412

namespace Group4LMeta124412.OrderedBridge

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

end Group4LMeta124412.OrderedBridge

namespace Group4.L124412.Sized

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open Group4LMeta124412.OrderedBridge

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

namespace CircuitMoves

open PEqualNP.CircuitLowerBounds

def eraseRedirect (n m p i : ℕ) : ℕ :=
  if i = n + m then p else if n + m < i then i - 1 else i

def eraseGate (n : ℕ) (C : Circuit) (m p : ℕ) : Circuit :=
  if m < C.gates.length then
    { gates := C.gates.take m ++
        (C.gates.drop (m + 1)).map (fun g => ⟨g.op, g.inputs.map (eraseRedirect n m p)⟩)
      output := eraseRedirect n m p C.output }
  else C

end CircuitMoves

namespace Group4LMeta124412.NoDeadWire

open PEqualNP.CircuitLowerBounds CircuitMoves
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

abbrev PairSample (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

def pairInput {n : ℕ} : PairSample n → Fin n → Bool
  | .inl a, i => decide (i = a)
  | .inr (a,b), i => decide (i = a ∨ i = b)

def pairTarget {n : ℕ} (graph : Fin n → Fin n → Bool) : PairSample n → Bool
  | .inl _ => false
  | .inr (a,b) => graph a b

abbrev Table (i j : Fin 6) : Bool := Nat.testBit 12658111608 (6 * i.val + j.val)

end Group4LMeta124412.NoDeadWire

namespace Group4LMeta124412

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

end Group4LMeta124412

namespace Group4LMeta124412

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

end Group4LMeta124412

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

namespace Group4LMeta124412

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

end Numbered

end Group4LMeta124412

namespace Group4.L124536

open Group4LMeta124412
open Group4.L124412.Finite (Matching Graph locate arcMasks neighborhoods arcs_testBit
  arc passingFast conflictMasks pays_relax complement)
open Finset

def table : Nat := 14106991574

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
open Group4.L124412.Finite
def shot0 : List Matching := [[],[(5, 1)],[(5, 4)],[(5, 5)],[(4, 0)],[(4, 1)],[(4, 1), (5, 4)],[(4, 1), (5, 5)]]
def shot1 : List Matching := [[(4, 2)],[(4, 4)],[(4, 4), (5, 1)],[(4, 4), (5, 5)],[(4, 5)],[(4, 5), (5, 1)],[(4, 5), (5, 4)],[(3, 1)]]
def shot2 : List Matching := [[(3, 3)],[(3, 3), (5, 4)],[(3, 3), (5, 5)],[(3, 3), (4, 0)],[(3, 3), (4, 2)],[(3, 3), (4, 4)],[(3, 3), (4, 4), (5, 5)],[(3, 3), (4, 5)]]
def shot3 : List Matching := [[(3, 3), (4, 5), (5, 4)],[(2, 1)],[(2, 1), (4, 2)],[(2, 2)],[(2, 2), (5, 4)],[(2, 2), (5, 5)],[(2, 2), (4, 1)],[(2, 2), (4, 1), (5, 4)]]
def shot4 : List Matching := [[(2, 2), (4, 1), (5, 5)],[(2, 2), (3, 3)],[(2, 2), (3, 3), (5, 4)],[(2, 2), (3, 3), (5, 5)],[(1, 4)],[(1, 4), (3, 1)],[(1, 4), (3, 3)],[(1, 4), (2, 1)]]
def shot5 : List Matching := [[(1, 4), (2, 2)],[(1, 4), (2, 2), (3, 3)],[(0, 0)],[(0, 0), (5, 1)],[(0, 0), (5, 4)],[(0, 0), (4, 5)],[(0, 0), (4, 5), (5, 1)],[(0, 0), (4, 5), (5, 4)]]
def shot6 : List Matching := [[(0, 0), (3, 1)],[(0, 0), (2, 1)],[(0, 0), (2, 2)],[(0, 0), (2, 2), (5, 4)],[(0, 0), (1, 4)],[(0, 0), (1, 4), (3, 1)],[(0, 0), (1, 4), (2, 1)],[(0, 0), (1, 4), (2, 2)]]
def shot7 : List Matching := [[(0, 3)],[(0, 3), (5, 1)],[(0, 3), (5, 4)],[(0, 3), (4, 1)],[(0, 3), (4, 1), (5, 4)],[(0, 3), (4, 2)],[(0, 3), (4, 4)],[(0, 3), (4, 4), (5, 1)]]
def shot8 : List Matching := [[(0, 3), (2, 1)],[(0, 3), (2, 1), (4, 2)],[(0, 3), (2, 2)],[(0, 3), (2, 2), (5, 4)],[(0, 3), (2, 2), (4, 1)],[(0, 3), (2, 2), (4, 1), (5, 4)],[(0, 3), (1, 4)],[(0, 3), (1, 4), (2, 1)]]
def shot9 : List Matching := [[(0, 3), (1, 4), (2, 2)],[(0, 5)],[(0, 5), (4, 0)],[(0, 5), (3, 1)],[(0, 5), (2, 1)],[(0, 5), (2, 2)],[(0, 5), (1, 4)],[(0, 5), (1, 4), (3, 1)]]
def shot10 : List Matching := [[(0, 5), (1, 4), (2, 1)],[(0, 5), (1, 4), (2, 2)]]
end Group4.L124536
namespace Group4.L124536

open Group4LMeta124412 OrderedCircuit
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

open Group4LMeta124412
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
  | .blocked => !(singleSpill g z u && pays g z u 6)
  | .closed => fullyLabeled g z && decide ((m,g,u) ∈ cases)
  | .split a b no yes =>
    decide (a < g.length ∧ b < g.length) &&
      (no.check cases m g (addEdge z a b) u && yes.check cases m (addEdge g a b) z u)

theorem Coverage.sound {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} (bound : S.excess ≤ 6) {cases : List (Matching × Graph × Nat)}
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
private def node0 : List (Nat×Nat) := [(0,0),(1,4),(2,2)]
private def node1 : List (Nat×Nat) := [(0,5),(1,4),(2,2)]
private def node2 : List (Nat×Nat) := [(1,4),(2,2),(3,3)]
private def node3 : List (Nat×Nat) := [(0,0),(2,2),(5,4)]
private def node4 : List (Nat×Nat) := [(0,3),(1,4),(2,2)]
private def node5 : List (Nat×Nat) := [(2,2),(3,3),(5,4)]
private def node6 : List (Nat×Nat) := [(2,2),(3,3),(5,5)]
private def node7 : List (Nat×Nat) := [(0,3),(2,2),(5,4)]
private def node8 : List (Nat×Nat) := [(0,5),(1,4),(3,1)]
private def node9 : List (Nat×Nat) := [(0,3),(2,2),(4,1),(5,4)]
private def node10 : List Nat := [110,461,427,311,136,141,3,54,14]
private def node11 : List Nat := [94,413,147,467,303,144,9,46,26]
private def node12 : List (Nat×Nat) := [(0,0),(1,4),(3,1)]
private def node13 : List (Nat×Nat) := [(0,0),(1,4),(2,1)]
private def node14 : List (Nat×Nat) := [(0,0),(1,4)]
private def node15 : List Nat := [110,461,427,263,128,133,3,54,14]
private def node16 : List (Nat×Nat) := [(0,5),(1,4),(2,1)]
private def node17 : List Nat := [110,461,427,295,128,141,3,54,14]
private def node18 : List Nat := [94,413,147,467,271,128,9,46,26]
private def node19 : List (Nat×Nat) := [(0,3),(1,4),(2,1)]
private def node20 : List Nat := [142,461,363,119,264,332,46,3,54]
private def node21 : List Nat := [142,461,363,71,256,324,46,3,54]
private def node22 : List Nat := [462,365,371,131,4,70,39,9,7]
private def node23 : List (Nat×Nat) := [(0,0),(5,4)]
private def node24 : List Nat := [110,461,427,263,128,133,259,54,78]
private def node25 : List Nat := [110,461,427,279,136,133,3,54,14]
private def node26 : List Nat := [142,461,363,103,256,332,46,3,54]
private def node27 : List Nat := [142,461,363,71,256,324,174,67,54]
private def node28 : List Nat := [182,461,363,326,1,69,46,3,14]
private def node29 : List Nat := [462,365,371,131,4,70,295,9,71]
private def node30 : List Nat := [110,461,427,263,128,133,131,118,14]
private def node31 : List Nat := [110,461,427,311,136,141,259,54,78]
private def node32 : List Nat := [142,461,363,119,264,332,174,67,54]
private def node33 : List Nat := [182,461,363,326,1,69,174,67,14]
private def node34 : List Nat := [462,365,371,131,4,70,167,329,135]
private def node35 : List Nat := [462,365,371,131,4,70,167,73,7]
private def node36 : List Nat := [94,413,147,467,303,144,265,46,90]
private def node37 : List Nat := [110,461,427,295,128,141,259,54,78]
private def node38 : List Nat := [142,461,363,103,256,332,174,67,54]
private def node39 : List Nat := [142,461,363,71,256,324,302,3,118]
private def node40 : List Nat := [142,461,363,71,256,324,430,67,118]
private def node41 : List Nat := [30,249,17,99,231,218,58,50]
private def node42 : List Nat := [350,373,75,149,459,2,23,24,19]
private def node43 : List Nat := [350,373,83,401,207,2,23,24,11]
private def node44 : List Nat := [462,365,371,131,4,70,39,265,135]
private def node45 : List Nat := [462,365,371,131,4,70,423,73,71]
private def node46 : List Nat := [462,365,371,163,4,78,39,9,7]
private def node47 : List Nat := [94,413,147,467,271,128,265,46,90]
private def node48 : List Nat := [110,461,427,263,128,133,3,310,142]
private def node49 : List Nat := [142,461,363,103,256,332,302,3,118]
private def node50 : List Nat := [174,349,83,467,334,1,30,9,26]
private def node51 : List Nat := [182,461,363,326,1,69,302,3,78]
private def node52 : List Nat := [182,461,363,358,1,77,46,3,14]
private def node53 : List Nat := [462,365,371,131,4,70,295,265,199]
private def node54 : List Nat := [94,413,147,451,263,128,9,46,26]
private def node55 : List Nat := [110,461,427,295,128,141,3,310,142]
private def node56 : List Nat := [142,461,363,119,264,332,302,3,118]
private def node57 : List Nat := [30,249,17,99,231,218,186,114]
private def node58 : List Nat := [350,373,75,149,459,2,151,88,19]
private def node59 : List Nat := [350,373,75,149,459,2,279,24,83]
private def node60 : List Nat := [350,373,83,385,199,2,23,24,11]
private def node61 : List Nat := [350,373,83,401,207,2,279,24,75]
private def node62 : List Nat := [462,365,371,163,4,78,167,73,7]
private def node63 : List Nat := [462,365,371,163,4,78,295,9,71]
private def node64 : List Nat := [94,413,147,467,271,128,9,302,154]
private def node65 : List Nat := [110,461,323,387,128,193,39,58,14]
private def node66 : List Nat := [110,461,387,323,128,193,43,54,14]
private def node67 : List Nat := [110,461,427,295,128,141,131,118,14]
private def node68 : List Nat := [110,461,427,311,136,141,3,310,142]
private def node69 : List Nat := [142,461,363,103,256,332,430,67,118]
private def node70 : List Nat := [142,461,363,71,256,324,46,259,182]
private def node71 : List Nat := [174,349,83,467,334,1,158,73,26]
private def node72 : List Nat := [174,349,83,467,334,1,286,9,90]
private def node73 : List Nat := [182,461,363,326,1,69,46,259,142]
private def node74 : List Nat := [182,461,363,358,1,77,174,67,14]
private def node75 : List Nat := [182,461,363,358,1,77,302,3,78]
private def node76 : List Nat := [350,373,75,133,451,2,151,88,19]
private def node77 : List Nat := [350,373,75,133,451,2,23,24,19]
private def node78 : List Nat := [350,373,75,149,459,2,407,88,83]
private def node79 : List Nat := [350,373,83,401,207,2,407,88,75]
private def node80 : List Nat := [462,365,371,131,4,70,423,329,199]
private def node81 : List Nat := [462,365,371,163,4,78,423,73,71]
private def node82 : List Nat := [94,413,147,467,271,128,137,110,26]
private def node83 : List Nat := [94,413,147,467,303,144,9,302,154]
private def node84 : List Nat := [110,461,323,387,128,193,423,122,78]
private def node85 : List Nat := [110,461,387,323,128,193,427,118,78]
private def node86 : List Nat := [110,461,427,263,128,133,387,118,78]
private def node87 : List Nat := [110,461,427,279,136,133,259,54,78]
private def node88 : List Nat := [142,461,195,323,256,448,174,359,186]
private def node89 : List Nat := [142,461,195,323,256,448,430,359,250]
private def node90 : List Nat := [142,461,323,195,256,448,174,363,182]
private def node91 : List Nat := [142,461,323,195,256,448,430,363,246]
private def node92 : List Nat := [142,461,363,119,264,332,430,67,118]
private def node93 : List Nat := [142,461,363,71,256,324,174,323,182]
private def node94 : List Nat := [142,461,363,71,256,324,430,323,246]
private def node95 : List Nat := [142,461,363,87,264,324,174,67,54]
private def node96 : List Nat := [182,461,323,450,1,193,174,363,142]
private def node97 : List Nat := [182,461,363,326,1,69,174,323,142]
private def node98 : List Nat := [350,373,75,133,451,2,279,24,83]
private def node99 : List Nat := [350,373,75,133,451,2,407,88,83]
private def node100 : List Nat := [350,373,83,385,199,2,279,24,75]
private def node101 : List Nat := [350,373,83,385,199,2,407,88,75]
private def node102 : List Nat := [350,373,83,401,207,2,23,280,139]
private def node103 : List Nat := [366,941,715,823,136,139,5,54,11,14]
private def node104 : List Nat := [72983967215927425,72473849653913729,49124393002]
private def node105 : List Nat := [142,461,195,323,256,448,46,39,58]
private def node106 : List Nat := [142,461,323,195,256,448,46,43,54]
private def node107 : List Nat := [142,461,363,87,264,324,46,3,54]
private def node108 : List Nat := [174,349,83,467,366,17,30,9,26]
private def node109 : List Nat := [182,461,363,374,9,77,46,3,14]
private def node110 : List Nat := [350,373,75,149,459,2,23,280,147]
private def node111 : List Nat := [350,373,75,181,459,10,23,24,19]
private def node112 : List Nat := [350,373,83,385,199,2,151,88,11]
private def node113 : List Nat := [350,373,83,401,207,2,151,88,11]
private def node114 : List Nat := [366,941,715,823,136,139,517,54,11,78]
private def node115 : List Nat := [462,365,371,163,4,78,39,265,135]
private def node116 : List Nat := [462,365,371,179,12,78,39,9,7]
private def node117 : List Nat := [72983967213830273,72473849653897345,49124393002]
private def node118 : List Nat := [72246718359879808,72413850569965598,72475433690775634,235]
private def node119 : List Nat := [72806739682705537,96268896272651649,72421017079431296,3637303]
private def node120 : List Nat := [72978229138980993,72421028267054337,59593572395]
private def node121 : List Nat := [72978263498735745,72421028535489921,59593572394]
namespace Group4.L124536
open Group4LMeta124412 Group4.L124412.Finite
def box0 : List (Matching × Graph × Nat) := [
( node5, node99,56),
( node5, node98,56),
( node5, node76,56),
( node5, node77,56),
( node5, node78,162),
( node5, node58,162),
( node5, node59,162),
( node5, node42,162),
( node5,[350,373,75,149,459,2,407,344,211],164),
( node5,[350,373,75,133,451,2,407,344,211],164),
( node5,[350,373,75,149,459,2,151,344,147],164),
( node5,[350,373,75,133,451,2,151,344,147],164),
( node5,[350,373,75,149,459,2,279,280,211],164),
( node5,[350,373,75,133,451,2,279,280,211],164),
( node5, node110,164),
( node5,[350,373,75,133,451,2,23,280,147],164),
( node5, node78,164),
( node5, node99,164),
( node5, node58,164),
( node5, node76,164),
( node5, node59,164),
( node5, node98,164),
( node5, node42,164),
( node5, node77,164)]
def box1 : List (Matching × Graph × Nat) := [
( node5, node110,224),
( node5, node59,224),
( node5, node42,224),
( node5, node78,296),
( node5, node59,296),
( node5, node99,296),
( node5, node98,296),
( node5, node58,296),
( node5, node42,296),
( node5, node76,296),
( node5, node77,296),
( node5, node110,360),
( node5,[350,373,75,133,451,2,23,280,147],360),
( node5, node58,360),
( node5, node76,360),
( node5, node42,360),
( node5, node77,360),
( node5, node78,416),
( node5, node59,416),
( node5,[350,373,75,181,459,10,151,88,19],416),
( node5, node58,416),
( node5, node111,416),
( node5, node42,416),
( node5, node78,420)]
def box2 : List (Matching × Graph × Nat) := [
( node5, node99,420),
( node5, node59,420),
( node5, node98,420),
( node5,[350,373,75,181,459,10,151,88,19],420),
( node5, node58,420),
( node5, node76,420),
( node5, node111,420),
( node5, node42,420),
( node5, node77,420),
( node5, node111,480),
( node5, node42,480),
( node6,[350,373,83,401,207,2,407,344,203],44),
( node6,[350,373,83,401,207,2,279,280,203],44),
( node6,[350,373,83,401,207,2,151,344,139],44),
( node6, node102,44),
( node6, node79,44),
( node6, node61,44),
( node6, node113,44),
( node6, node43,44),
( node6,[350,373,83,385,199,2,407,344,203],44),
( node6,[350,373,83,385,199,2,279,280,203],44),
( node6,[350,373,83,385,199,2,151,344,139],44),
( node6,[350,373,83,385,199,2,23,280,139],44),
( node6, node101,44)]
def box3 : List (Matching × Graph × Nat) := [
( node6, node100,44),
( node6, node112,44),
( node6, node60,44),
( node6, node101,56),
( node6, node100,56),
( node6, node60,56),
( node6, node102,104),
( node6, node43,104),
( node6,[350,373,83,385,199,2,23,280,139],104),
( node6, node60,104),
( node6, node79,162),
( node6, node61,162),
( node6, node43,162),
( node6,[350,373,83,401,207,2,407,344,203],164),
( node6,[350,373,83,401,207,2,279,280,203],164),
( node6, node102,164),
( node6, node79,164),
( node6, node61,164),
( node6, node43,164),
( node6, node102,224),
( node6, node61,224),
( node6, node43,224),
( node6, node79,416),
( node6, node101,416)]
def box4 : List (Matching × Graph × Nat) := [
( node6, node61,416),
( node6, node100,416),
( node6, node113,416),
( node6, node112,416),
( node6, node43,416),
( node6, node60,416),
( node6, node79,420),
( node6, node101,420),
( node6, node61,420),
( node6, node100,420),
( node6, node113,420),
( node6, node112,420),
( node6, node43,420),
( node6, node60,420),
( node6, node43,480),
( node6, node60,480),
( node2, node80,28),
( node2, node53,28),
( node2, node34,28),
( node2, node44,28),
( node2, node45,28),
( node2, node29,28),
( node2, node35,28),
( node2, node22,28)]
def box5 : List (Matching × Graph × Nat) := [
( node2, node80,56),
( node2, node53,56),
( node2, node34,56),
( node2, node44,56),
( node2, node45,56),
( node2, node29,56),
( node2, node35,56),
( node2, node22,56),
( node2, node53,88),
( node2, node29,88),
( node2, node44,88),
( node2, node22,88),
( node2, node80,148),
( node2, node34,148),
( node2, node53,148),
( node2, node44,148),
( node2, node81,148),
( node2, node45,148),
( node2, node62,148),
( node2, node35,148),
( node2, node63,148),
( node2, node29,148),
( node2, node46,148),
( node2, node22,148)]
def box6 : List (Matching × Graph × Nat) := [
( node2,[462,365,371,163,4,78,423,329,199],176),
( node2,[462,365,371,163,4,78,167,329,135],176),
( node2, node80,176),
( node2, node34,176),
( node2,[462,365,371,163,4,78,295,265,199],176),
( node2, node115,176),
( node2, node53,176),
( node2, node44,176),
( node2, node81,176),
( node2, node62,176),
( node2, node45,176),
( node2, node35,176),
( node2, node63,176),
( node2, node46,176),
( node2, node29,176),
( node2, node22,176),
( node2, node53,208),
( node2, node115,208),
( node2, node44,208),
( node2, node63,208),
( node2, node29,208),
( node2, node46,208),
( node2, node22,208),
( node2, node81,280)]
def box7 : List (Matching × Graph × Nat) := [
( node2, node63,280),
( node2, node45,280),
( node2, node29,280),
( node2, node62,280),
( node2, node46,280),
( node2, node35,280),
( node2, node22,280),
( node2, node80,312),
( node2, node53,312),
( node2, node34,312),
( node2, node44,312),
( node2, node45,312),
( node2, node29,312),
( node2, node35,312),
( node2, node22,312),
( node2, node115,344),
( node2, node44,344),
( node2, node62,344),
( node2, node35,344),
( node2, node46,344),
( node2, node22,344),
( node2, node81,400),
( node2, node45,400),
( node2, node63,400)]
def box8 : List (Matching × Graph × Nat) := [
( node2, node29,400),
( node2,[462,365,371,179,12,78,167,73,7],400),
( node2, node62,400),
( node2, node35,400),
( node2, node116,400),
( node2, node46,400),
( node2, node22,400),
( node2, node81,432),
( node2, node45,432),
( node2, node63,432),
( node2, node29,432),
( node2,[462,365,371,179,12,78,167,73,7],432),
( node2, node62,432),
( node2,[462,365,371,147,12,70,167,73,7],432),
( node2, node35,432),
( node2, node116,432),
( node2, node46,432),
( node2,[462,365,371,147,12,70,39,9,7],432),
( node2, node22,432),
( node2, node116,464),
( node2, node46,464),
( node2, node22,464),
([(0,0)],[750,1485,1827,1699,256,397,3,43,54,13,14],2000),
( node23,[222,409,985,791,687,272,5,791,174,156],864)]
def box9 : List (Matching × Graph × Nat) := [
( node23,[222,409,985,791,655,256,5,791,174,156],864),
( node23,[222,409,985,791,655,256,5,535,46,156],864),
( node23,[222,409,985,791,687,272,5,279,174,28],864),
( node23,[222,409,985,791,655,256,5,279,174,28],864),
( node23,[222,409,985,791,655,256,5,23,46,28],864),
( node23,[222,409,985,791,687,272,5,23,46,28],992),
( node23,[222,409,985,791,655,256,5,23,46,28],992),
( node23,[222,409,985,775,647,256,5,23,46,28],992),
([(0,0),(3,1)],[366,837,715,901,128,193,39,60,11,14],976),
([(0,0),(2,1)],[366,901,715,837,128,193,45,54,11,14],976),
([(0,0),(2,2)], node114,912),
([(0,0),(2,2)], node103,912),
([(0,0),(2,2)],[366,941,747,823,136,143,5,54,11,14],976),
([(0,0),(2,2)], node103,976),
( node3, node11,98),
( node3, node18,98),
( node3,[94,413,147,467,303,144,265,302,218],100),
( node3, node36,100),
( node3,[94,413,147,467,271,128,265,302,218],100),
( node3, node47,100),
( node3,[94,413,147,451,263,128,265,46,90],100),
( node3, node83,100),
( node3, node11,100),
( node3, node64,100)]
def box10 : List (Matching × Graph × Nat) := [
( node3, node18,100),
( node3, node54,100),
( node3, node82,112),
( node3,[94,413,147,451,263,128,137,110,26],112),
( node3, node18,112),
( node3, node54,112),
( node3, node11,208),
( node3, node18,208),
( node3, node54,208),
( node3, node83,224),
( node3, node64,224),
( node3, node36,224),
( node3, node47,224),
( node3, node11,224),
( node3, node18,224),
( node3, node64,240),
( node3,[94,413,147,451,263,128,9,302,154],240),
( node3, node47,240),
( node3,[94,413,147,451,263,128,265,46,90],240),
( node3, node18,240),
( node3, node54,240),
( node3, node83,289),
( node3, node64,289),
( node3, node11,289)]
def box11 : List (Matching × Graph × Nat) := [
( node3, node18,289),
( node3, node36,292),
( node3, node47,292),
( node3, node11,292),
( node3, node18,292),
( node3, node11,324),
( node3, node83,352),
( node3, node64,352),
( node3,[94,413,147,467,303,144,137,110,26],352),
( node3, node82,352),
( node3, node11,352),
( node3, node18,352),
( node3, node83,356),
( node3, node64,356),
( node3,[94,413,147,451,263,128,9,302,154],356),
( node3,[94,413,147,467,303,144,137,110,26],356),
( node3, node82,356),
( node3,[94,413,147,451,263,128,137,110,26],356),
( node3, node11,356),
( node3,[94,413,147,451,295,144,9,46,26],356),
( node3, node18,356),
( node3, node54,356),
( node3, node11,385),
( node3, node18,385)]
def box12 : List (Matching × Graph × Nat) := [
( node3, node36,416),
( node3, node47,416),
( node3, node82,416),
( node3, node11,416),
( node3, node18,416),
( node3, node36,417),
( node3, node47,417),
( node3, node82,417),
( node3, node11,417),
( node3, node18,417),
( node3, node11,448),
( node3, node18,448),
( node3, node54,448),
( node3, node11,480),
( node3, node18,480),
( node3, node54,480),
( node14,[238,973,811,695,264,397,3,811,182,142],848),
( node14,[238,973,811,679,256,397,3,811,182,142],848),
( node14,[238,973,811,647,256,389,3,811,182,142],848),
( node14,[238,973,811,679,256,397,3,555,54,142],848),
( node14,[238,973,811,647,256,389,3,555,54,142],848),
( node14,[238,973,811,695,264,397,3,299,182,14],848),
( node14,[238,973,811,679,256,397,3,299,182,14],848),
( node14,[238,973,811,647,256,389,3,299,182,14],848)]
def box13 : List (Matching × Graph × Nat) := [
( node14,[238,973,811,679,256,397,3,43,54,14],848),
( node14,[238,973,811,647,256,389,3,43,54,14],848),
( node14,[238,973,811,695,264,397,3,43,54,14],976),
( node14,[238,973,779,695,264,393,3,43,54,14],976),
( node14,[238,973,811,679,256,397,3,43,54,14],976),
( node14,[238,973,803,675,256,397,3,43,54,14],976),
( node14,[238,973,779,679,256,393,3,43,54,14],976),
( node14,[238,973,771,675,256,393,3,43,54,14],976),
( node14,[238,973,811,647,256,389,3,43,54,14],976),
( node14,[238,973,803,643,256,389,3,43,54,14],976),
( node14,[238,973,779,647,256,385,3,43,54,14],976),
( node14,[238,973,771,643,256,385,3,43,54,14],976),
( node12,[110,461,323,419,128,201,423,122,78],52),
( node12, node84,52),
( node12,[110,461,323,387,128,193,423,378,206],60),
( node12, node84,60),
( node12,[110,461,323,387,128,193,295,58,78],60),
( node12,[110,461,323,387,128,193,167,122,14],60),
( node12, node65,60),
( node12, node65,88),
( node12,[110,461,323,419,128,201,423,122,78],148),
( node12, node84,148),
( node12,[110,461,323,419,128,201,295,58,78],148),
( node12,[110,461,323,387,128,193,295,58,78],148)]
def box14 : List (Matching × Graph × Nat) := [
( node12,[110,461,323,419,128,201,39,58,14],148),
( node12, node65,148),
( node12, node84,304),
( node12,[110,461,323,387,128,193,167,122,14],304),
( node12, node65,304),
( node12,[110,461,323,419,128,201,39,58,14],464),
( node12, node65,464),
( node13, node85,56),
( node13,[110,461,387,323,128,193,427,374,206],60),
( node13, node85,60),
( node13,[110,461,387,323,128,193,299,54,78],60),
( node13,[110,461,387,323,128,193,171,118,14],60),
( node13, node66,60),
( node13,[110,461,387,355,128,201,43,54,14],84),
( node13, node66,84),
( node13, node85,152),
( node13,[110,461,387,323,128,193,299,54,78],152),
( node13, node66,152),
( node13, node85,304),
( node13,[110,461,387,323,128,193,171,118,14],304),
( node13, node66,304),
( node13,[110,461,387,355,128,201,43,54,14],464),
( node13, node66,464),
( node0, node86,56)]
def box15 : List (Matching × Graph × Nat) := [
( node0, node24,56),
( node0, node30,56),
( node0, node15,56),
( node0, node10,84),
( node0, node17,84),
( node0, node15,84),
( node0, node67,88),
( node0, node30,88),
( node0, node17,88),
( node0, node15,88),
( node0, node25,104),
( node0, node15,104),
( node0,[110,461,427,311,136,141,259,310,206],112),
( node0, node31,112),
( node0,[110,461,427,295,128,141,259,310,206],112),
( node0, node37,112),
( node0,[110,461,427,279,136,133,259,310,206],112),
( node0, node87,112),
( node0,[110,461,427,263,128,133,259,310,206],112),
( node0, node24,112),
( node0, node68,112),
( node0, node10,112),
( node0, node55,112),
( node0, node17,112)]
def box16 : List (Matching × Graph × Nat) := [
( node0,[110,461,427,279,136,133,3,310,142],112),
( node0, node25,112),
( node0, node48,112),
( node0, node15,112),
( node0,[110,461,427,263,128,133,387,374,206],120),
( node0, node86,120),
( node0,[110,461,427,263,128,133,259,310,206],120),
( node0, node24,120),
( node0,[110,461,427,263,128,133,131,374,142],120),
( node0, node30,120),
( node0, node48,120),
( node0, node15,120),
( node0, node86,152),
( node0, node30,152),
( node0, node24,152),
( node0, node15,152),
( node0, node10,200),
( node0, node17,200),
( node0, node25,200),
( node0, node15,200),
( node0, node68,208),
( node0, node55,208),
( node0, node48,208),
( node0, node31,208)]
def box17 : List (Matching × Graph × Nat) := [
( node0, node37,208),
( node0, node24,208),
( node0, node10,208),
( node0, node17,208),
( node0, node15,208),
( node0, node55,216),
( node0, node48,216),
( node0, node37,216),
( node0, node24,216),
( node0, node17,216),
( node0, node15,216),
( node0, node68,273),
( node0, node55,273),
( node0, node48,273),
( node0, node10,273),
( node0, node25,273),
( node0, node17,273),
( node0, node15,273),
( node0, node31,304),
( node0, node37,304),
( node0, node87,304),
( node0, node86,304),
( node0, node24,304),
( node0, node10,304)]
def box18 : List (Matching × Graph × Nat) := [
( node0, node17,304),
( node0, node25,304),
( node0, node30,304),
( node0, node15,304),
( node0, node68,336),
( node0, node55,336),
( node0, node48,336),
( node0,[110,461,427,311,136,141,131,118,14],336),
( node0, node67,336),
( node0, node30,336),
( node0, node10,336),
( node0, node25,336),
( node0, node17,336),
( node0, node15,336),
( node0, node10,352),
( node0, node25,352),
( node0, node15,352),
( node0, node68,368),
( node0, node55,368),
( node0,[110,461,427,279,136,133,3,310,142],368),
( node0, node48,368),
( node0,[110,461,427,311,136,141,131,118,14],368),
( node0, node67,368),
( node0,[110,461,427,279,136,133,131,118,14],368)]
def box19 : List (Matching × Graph × Nat) := [
( node0, node30,368),
( node0, node10,368),
( node0, node17,368),
( node0, node25,368),
( node0, node15,368),
( node0, node10,385),
( node0, node17,385),
( node0, node15,385),
( node0, node31,400),
( node0, node37,400),
( node0, node24,400),
( node0, node67,400),
( node0, node30,400),
( node0, node10,400),
( node0, node17,400),
( node0, node15,400),
( node0, node31,401),
( node0, node37,401),
( node0, node24,401),
( node0, node67,401),
( node0, node30,401),
( node0, node10,401),
( node0, node17,401),
( node0, node15,401)]
def box20 : List (Matching × Graph × Nat) := [
( node0, node10,448),
( node0, node17,448),
( node0, node25,448),
( node0, node15,448),
( node0, node10,464),
( node0, node17,464),
( node0, node15,464),
( node7, node71,176),
( node7,[174,349,83,451,326,1,158,73,26],176),
( node7, node72,176),
( node7, node50,176),
( node7,[174,349,83,451,326,1,286,9,90],176),
( node7,[174,349,83,451,326,1,30,9,26],176),
( node7,[174,349,83,467,334,1,30,265,154],224),
( node7, node72,224),
( node7, node50,224),
( node7,[174,349,83,467,334,1,414,73,90],289),
( node7, node72,289),
( node7, node71,289),
( node7, node50,289),
( node7,[174,349,83,467,334,1,30,265,154],353),
( node7, node71,353),
( node7, node50,353),
( node7, node72,416)]
def box21 : List (Matching × Graph × Nat) := [
( node7,[174,349,83,467,366,17,158,73,26],416),
( node7, node71,416),
( node7, node108,416),
( node7, node50,416),
( node7, node72,420),
( node7,[174,349,83,451,326,1,286,9,90],420),
( node7,[174,349,83,467,366,17,158,73,26],420),
( node7, node71,420),
( node7,[174,349,83,451,326,1,158,73,26],420),
( node7, node108,420),
( node7, node50,420),
( node7,[174,349,83,451,326,1,30,9,26],420),
( node7, node108,480),
( node7, node50,480),
( node9, node57,12),
( node9, node41,12),
( node9, node57,36),
( node9, node41,36),
( node9,[30,249,17,99,199,202,186,114],36),
( node9,[30,249,17,99,199,202,58,50],36),
( node9, node57,68),
( node9, node41,68),
( node9, node57,129),
( node9, node41,129)]
def box22 : List (Matching × Graph × Nat) := [
( node9, node57,132),
( node9, node41,132),
( node9, node57,140),
( node9,[30,249,17,99,199,202,186,114],140),
( node9, node41,140),
( node9,[30,249,17,99,199,202,58,50],140),
( node9, node41,193),
( node9, node41,196),
( node19,[182,461,323,450,1,193,430,363,206],25),
( node19, node96,25),
( node19, node96,56),
( node19, node96,60),
( node19,[182,461,323,450,1,193,46,299,142],60),
( node19,[182,461,323,450,1,193,174,107,14],60),
( node19,[182,461,323,450,1,193,46,43,14],60),
( node19, node96,304),
( node19,[182,461,323,450,1,193,174,107,14],304),
( node19,[182,461,323,450,1,193,46,43,14],304),
( node4,[182,461,363,326,1,69,430,323,206],25),
( node4,[182,461,363,326,1,69,302,259,206],25),
( node4, node97,25),
( node4, node73,25),
( node4,[182,461,363,326,1,69,430,67,78],25),
( node4, node51,25)]
def box23 : List (Matching × Graph × Nat) := [
( node4, node33,25),
( node4, node28,25),
( node4, node97,56),
( node4, node33,56),
( node4, node28,56),
( node4, node74,152),
( node4, node33,152),
( node4, node75,152),
( node4, node52,152),
( node4, node51,152),
( node4, node28,152),
( node4, node97,184),
( node4,[182,461,363,326,1,69,302,259,206],184),
( node4, node73,184),
( node4, node33,184),
( node4, node51,184),
( node4, node28,184),
( node4,[182,461,363,358,1,77,46,259,142],208),
( node4, node73,208),
( node4, node75,208),
( node4, node51,208),
( node4, node52,208),
( node4, node28,208),
( node4,[182,461,363,358,1,77,430,67,78],273)]
def box24 : List (Matching × Graph × Nat) := [
( node4,[182,461,363,326,1,69,430,67,78],273),
( node4, node75,273),
( node4, node51,273),
( node4, node74,273),
( node4, node33,273),
( node4, node52,273),
( node4, node28,273),
( node4, node97,304),
( node4, node73,304),
( node4, node33,304),
( node4, node28,304),
( node4,[182,461,363,358,1,77,46,259,142],337),
( node4, node73,337),
( node4, node74,337),
( node4, node33,337),
( node4, node52,337),
( node4, node28,337),
( node4, node75,400),
( node4, node51,400),
( node4,[182,461,363,374,9,77,174,67,14],400),
( node4, node74,400),
( node4, node33,400),
( node4, node109,400),
( node4, node52,400)]
def box25 : List (Matching × Graph × Nat) := [
( node4, node28,400),
( node4, node75,432),
( node4,[182,461,363,342,9,69,302,3,78],432),
( node4, node51,432),
( node4,[182,461,363,374,9,77,174,67,14],432),
( node4, node74,432),
( node4,[182,461,363,342,9,69,174,67,14],432),
( node4, node33,432),
( node4, node109,432),
( node4, node52,432),
( node4,[182,461,363,342,9,69,46,3,14],432),
( node4, node28,432),
( node4, node109,464),
( node4,[182,461,363,342,9,69,46,3,14],464),
( node4, node52,464),
( node4, node28,464),
( node8, node89,49),
( node8, node88,49),
( node8,[142,461,195,355,256,456,430,359,250],52),
( node8,[142,461,195,355,256,456,174,359,186],52),
( node8, node89,52),
( node8, node88,52),
( node8, node89,60),
( node8, node88,60)]
def box26 : List (Matching × Graph × Nat) := [
( node8,[142,461,195,323,256,448,46,295,186],60),
( node8,[142,461,195,323,256,448,430,103,122],60),
( node8,[142,461,195,323,256,448,174,103,58],60),
( node8, node105,60),
( node8,[142,461,195,355,256,456,430,359,250],276),
( node8, node89,276),
( node8,[142,461,195,355,256,456,174,359,186],276),
( node8, node88,276),
( node8,[142,461,195,355,256,456,430,103,122],276),
( node8,[142,461,195,323,256,448,430,103,122],276),
( node8,[142,461,195,355,256,456,174,103,58],276),
( node8,[142,461,195,323,256,448,174,103,58],276),
( node8,[142,461,195,355,256,456,46,39,58],276),
( node8, node105,276),
( node8, node105,464),
( node16, node91,49),
( node16, node90,49),
( node16, node91,56),
( node16, node90,56),
( node16, node91,60),
( node16, node90,60),
( node16,[142,461,323,195,256,448,46,299,182],60),
( node16,[142,461,323,195,256,448,430,107,118],60),
( node16,[142,461,323,195,256,448,174,107,54],60)]
def box27 : List (Matching × Graph × Nat) := [
( node16, node106,60),
( node16, node91,280),
( node16, node90,280),
( node16,[142,461,323,195,256,448,430,107,118],280),
( node16,[142,461,323,195,256,448,174,107,54],280),
( node16, node106,280),
( node16, node106,464),
( node1, node92,49),
( node1, node56,49),
( node1, node32,49),
( node1, node20,49),
( node1, node69,49),
( node1, node49,49),
( node1, node38,49),
( node1, node26,49),
( node1,[142,461,363,87,264,324,430,67,118],49),
( node1,[142,461,363,87,264,324,302,3,118],49),
( node1, node95,49),
( node1, node107,49),
( node1, node94,49),
( node1,[142,461,363,71,256,324,302,259,246],49),
( node1, node93,49),
( node1, node70,49),
( node1, node40,49)]
def box28 : List (Matching × Graph × Nat) := [
( node1, node39,49),
( node1, node27,49),
( node1, node21,49),
( node1, node94,56),
( node1, node93,56),
( node1, node40,56),
( node1, node27,56),
( node1, node56,81),
( node1, node49,81),
( node1, node39,81),
( node1, node20,81),
( node1, node107,81),
( node1, node26,81),
( node1, node21,81),
( node1, node92,176),
( node1, node32,176),
( node1, node69,176),
( node1, node38,176),
( node1,[142,461,363,87,264,324,430,67,118],176),
( node1, node95,176),
( node1, node40,176),
( node1, node27,176),
( node1, node56,176),
( node1, node20,176)]
def box29 : List (Matching × Graph × Nat) := [
( node1, node49,176),
( node1, node26,176),
( node1,[142,461,363,87,264,324,302,3,118],176),
( node1, node107,176),
( node1, node39,176),
( node1, node21,176),
( node1, node94,184),
( node1, node93,184),
( node1,[142,461,363,71,256,324,302,259,246],184),
( node1, node70,184),
( node1, node40,184),
( node1, node27,184),
( node1, node39,184),
( node1, node21,184),
( node1,[142,461,363,103,256,332,46,259,182],208),
( node1, node70,208),
( node1, node56,208),
( node1, node49,208),
( node1, node39,208),
( node1, node20,208),
( node1, node26,208),
( node1, node21,208),
( node1, node92,273),
( node1, node56,273)]
def box30 : List (Matching × Graph × Nat) := [
( node1, node69,273),
( node1, node40,273),
( node1, node49,273),
( node1, node39,273),
( node1, node32,273),
( node1, node20,273),
( node1, node38,273),
( node1, node27,273),
( node1, node26,273),
( node1, node21,273),
( node1, node94,280),
( node1, node93,280),
( node1, node70,280),
( node1, node40,280),
( node1, node27,280),
( node1, node21,280),
( node1, node20,321),
( node1, node26,321),
( node1, node21,321),
( node1,[142,461,363,103,256,332,46,259,182],337),
( node1, node70,337),
( node1, node32,337),
( node1, node38,337),
( node1, node27,337)]
def box31 : List (Matching × Graph × Nat) := [
( node1, node20,337),
( node1, node26,337),
( node1, node21,337),
( node1, node92,400),
( node1, node69,400),
( node1, node40,400),
( node1, node56,400),
( node1, node49,400),
( node1, node39,400),
( node1, node32,400),
( node1, node38,400),
( node1, node27,400),
( node1, node20,400),
( node1, node26,400),
( node1, node21,400),
( node1, node69,408),
( node1, node40,408),
( node1, node49,408),
( node1, node39,408),
( node1, node38,408),
( node1, node27,408),
( node1, node26,408),
( node1, node21,408),
( node1, node20,448)]
def box32 : List (Matching × Graph × Nat) := [
( node1, node26,448),
( node1, node21,448),
( node1, node20,464),
( node1, node26,464),
( node1, node21,464)]
def sixCases : List (Matching × Graph × Nat) := box0 ++ box1 ++ box2 ++ box3 ++ box4 ++ box5 ++ box6 ++ box7 ++ box8 ++ box9 ++ box10 ++ box11 ++ box12 ++ box13 ++ box14 ++ box15 ++ box16 ++ box17 ++ box18 ++ box19 ++ box20 ++ box21 ++ box22 ++ box23 ++ box24 ++ box25 ++ box26 ++ box27 ++ box28 ++ box29 ++ box30 ++ box31 ++ box32
def unpackTreeDigit (v : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => if v≤1 then [] else v%128 :: unpackTreeDigit (v/128) k

def treeStep (xs : List Coverage) (v : Nat) : List Coverage :=
  if v=0 then .blocked::xs else if v=1 then .closed::xs else
    match xs with
    | r::l::rest => (.split ((v-2)/12) ((v-2)%12) l r)::rest
    | _=>[]

def fromDigits (words : List Nat) : Coverage :=
  ((words.flatMap (fun w=>unpackTreeDigit w 8)).foldl treeStep []).headD .blocked

abbrev TreePacket := Matching × Nat × List Nat
def TreePacket.key (p : TreePacket) : Matching × Nat := (p.1,p.2.1)
def testPacket (p : TreePacket) :=
  (fromDigits p.2.2).check sixCases p.1 (forcedGraph p.1 true) (forcedGraph p.1 false) p.2.1
def packets0 : List TreePacket := [
( node5,56,[72421017262506113,804854054944862]),
( node5,162,[118017214879121536,976381090119722]),
( node5,164,[72982627185492097,72979614533702913,72627770812814593,72473815648583850,2998315]),
( node5,224,[125335529913860224,919206485475370]),
( node5,296,[72808045355483265,72419698706245761,59593572395]),
( node5,360,[72978229138980993,72246735440712961,3440695]),
( node5,416,[117845690983399552,72245141033992321,3637303]),
( node5,420,[72811103369461889,72978274503890177,96267236450260225,59593572434]),
( node5,480,[72299497960521856,59594014801]),
( node6,44,[72983967215927425,73036799607335041,72627781281802369,72245563988394193,2998315]),
( node6,56,[72421017262505985,804854054944862]),
( node6,104,[72245542078873729,923611511504939])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem testedPackets0 : packets0.all testPacket=true := by decide +kernel
def packets1 : List TreePacket := [
( node6,162,[118017214610686080,976381090119722]),
( node6,164,[118017214610686080,125333949195255937,49124393002]),
( node6,224,[125335529913860224,919206485475370]),
( node6,416, node120),
( node6,420, node120),
( node6,480,[72299498139451521,59594014801]),
( node2,28, node104),
( node2,56, node104),
( node2,88,[72421463939317889,919206485475370]),
( node2,148,[72982661545246849,72979614802138497,96267247187683585,49124376670]),
( node2,176,[72812477761749121,72978285241329921,72626441520441601,72473805263487186,2998314]),
( node2,208,[72982661545246849,72473839451264385,56103911466])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem testedPackets1 : packets1.all testPacket=true := by decide +kernel
def packets2 : List TreePacket := [
( node2,280,[72812443401994369,72419733065984129,59593572394]),
( node2,312, node104),
( node2,344,[72978263498735745,72242337394201985,3440695]),
( node2,400,[72806739682705537,72978240412587393,95704286765274497,59593572434]),
( node2,432,[72811103371559041,72978274503906561,95704286765274497,59593572434]),
( node2,464,[72243789729284225,976388338499639]),
([(0,0)],2000,[89584359408926720,72136766660067371,72413850569965598,72471032959909970,72532611785293919,248]),
( node23,864,[72626831825567744,103024288646328119,72193944817463262,72422653911384107,235]),
( node23,992,[95705901404536832,72246718359899831,72471032691458129,3850335]),
([(0,0),(3,1)],976, node118),
([(0,0),(2,1)],976, node118),
([(0,0),(2,2)],912,[72187989515567104,72243342874230866,72475433690742839,235])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem testedPackets2 : packets2.all testPacket=true := by decide +kernel
def packets3 : List TreePacket := [
([(0,0),(2,2)],976,[96393050806288384,72413850569969408,72475433690775634,235]),
( node3,98,[72471021799620736,56372772907]),
( node3,100,[72472453788106881,95705939341443201,124979322263601280,919203264895914]),
( node3,112,[72811103101026433,72471032243426561,3440695]),
( node3,208,[72300929974173825,976388338499627]),
( node3,224,[118461417520119936,72245563819409537,3424299]),
( node3,240,[72982627185492097,72246735442810113,3424311]),
( node3,289,[125216816961175680,923601311383594]),
( node3,292,[118461417520119936,976377869516842]),
( node3,324,[72300964152885248,59594014801]),
( node3,352,[117898467566698624,72245563550974081,3440683]),
( node3,356,[72863879929692289,72978686820750593,117658441327056129,56372150366])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem testedPackets3 : packets3.all testPacket=true := by decide +kernel
def packets4 : List TreePacket := [
( node3,385,[72246721427554432,59593998418]),
( node3,416,[117898433206960256,72245151234113665,3637291]),
( node3,417,[117898433206960256,72245151234113665,3637291]),
( node3,448,[72300929974173825,976388338499627]),
( node3,480,[72300929974173825,976388338499627]),
( node14,848,[72805273489653760,73035415017231745,72246744754165121,72194955611379073,72418255596011550,3850323]),
( node14,976,[72757880136614017,72247782976540289,72243797309800576,72418255596011550,1033566433017939]),
( node12,52,[72421028535484416,49124376670]),
( node12,60,[72421017262506113,72242337397620864,2998315]),
( node12,88,[72246721313734657,56372772919]),
( node12,148,[72419711591825537,72242333907337345,3637303]),
( node12,304,[72421017260408961,976381090119722])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem testedPackets4 : packets4.all testPacket=true := by decide +kernel
def packets5 : List TreePacket := [
( node12,464,[72299497871032449,59594014801]),
( node13,56,[72471032591564800,49124393002]),
( node13,60,[72421017262506113,72242337397620864,2998315]),
( node13,84,[72242337225031809,56372772919]),
( node13,152,[72416653573652609,976381090119722]),
( node13,304,[72421017260408961,976381090119722]),
( node13,464,[72299497871032449,59594014801]),
( node0,56,[72421017262506113,804854054944862]),
( node0,84,[72243789729284225,923611511504990]),
( node0,88,[72415313545314433,923604531970142]),
( node0,104,[72471032422367361,56103911467]),
( node0,112,[72808492032295041,72811128335396609,72626410381930241,72419722792026334,3424311])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem testedPackets5 : packets5.all testPacket=true := by decide +kernel
def packets6 : List TreePacket := [
( node0,120,[72980015846228097,72421042225704705,49124393002]),
( node0,152,[72416653575749761,976381090119722]),
( node0,200,[72248153418137729,976388338499639]),
( node0,208,[72806739682705537,72982638459098497,118220944872314241,56103911518]),
( node0,216,[72982661545246849,72242337396299137,3424311]),
( node0,273,[72806739684802689,72472465063810433,56372346961]),
( node0,304,[72808045087047809,117660984383902977,72242346708975617,976381090764241]),
( node0,336,[72806739684802689,72978240412587393,117657994918892929,56372346974]),
( node0,352,[72248153416040577,976388338499639]),
( node0,368,[72811103371559041,72978274503906561,117658029010212097,56372346974]),
( node0,385,[72248153418137601,976388070080567]),
( node0,400, node119)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem testedPackets6 : packets6.all testPacket=true := by decide +kernel
def packets7 : List TreePacket := [
( node0,401, node119),
( node0,448,[72248153418137729,976388338499639]),
( node0,464,[72243789729284225,976388338499639]),
( node7,176,[72808079715238017,72246731953149185,3637303]),
( node7,224,[125335529913860224,919206485475370]),
( node7,289,[118575766783934592,976381090119722]),
( node7,353,[125331131865251968,923604531986474]),
( node7,416,[117898467566698624,72245151234113537,3637291]),
( node7,420,[72863879927595137,72978686820750593,72421017105995009,3637291]),
( node7,480,[72246721427554432,59594014801]),
( node9,12,[49293574272]),
( node9,36,[807625922199681])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem testedPackets7 : packets7.all testPacket=true := by decide +kernel
def packets8 : List TreePacket := [
( node9,68,[49293574272]),
( node9,129,[49293574272]),
( node9,132,[49293574272]),
( node9,140,[921081777864833]),
( node9,193,[56103911552]),
( node9,196,[56103911552]),
( node19,25,[72473815562600448,49124393002]),
( node19,56,[72473828078403584,49124393002]),
( node19,60,[72473793820639361,804854054944850]),
( node19,304,[72473793818542209,923604531986474]),
( node4,25, node104),
( node4,56,[72473793818542209,804854054944850])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem testedPackets8 : packets8.all testPacket=true := by decide +kernel
def packets9 : List TreePacket := [
( node4,152,[72812477761749121,72242333906638209,3637303]),
( node4,184,[72979603260735617,72473815560513793,49124393002]),
( node4,208,[72982661545246849,72242337396299137,3424311]),
( node4,273, node121),
( node4,304,[72473793820639361,923604531986474]),
( node4,337,[72978263498735745,72242337394201985,3440695]),
( node4,400,[72806739682705537,72978240412587393,72421017078732161,3637303]),
( node4,432,[72811103371559041,72978274503906561,117658029008114945,59593572434]),
( node4,464,[72243789731381377,976388338499639]),
( node8,49,[72473815562600448,49124393002]),
( node8,52,[118223944638545920,804853787371691]),
( node8,60, node117)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem testedPackets9 : packets9.all testPacket=true := by decide +kernel
def packets10 : List TreePacket := [
( node8,276,[72415313545314433,72624964220141697,72473815650681003,2998314]),
( node8,464,[72299497871032321,59594014801]),
( node16,49,[72473815562600448,49124393002]),
( node16,56,[72473815562600448,49124393002]),
( node16,60, node117),
( node16,280,[72421017260408961,72242337395540097,2998315]),
( node16,464,[72299497871032321,59594014801]),
( node1,49,[72983967215927425,73036799607335041,124977728903473281,118575766783934634,96064915306201217,49124404992]),
( node1,56,[125335564273598592,804854054944849]),
( node1,81,[72806739684802689,72419688505677185,56103911518]),
( node1,176,[72808079715238017,72811125114169601,72626407160703233,72415324720349394,3637303]),
( node1,184,[72979603529171073,72473815562610945,49124393002])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem testedPackets10 : packets10.all testPacket=true := by decide +kernel
def packets11 : List TreePacket := [
( node1,208,[72806739682705537,72982638459098497,72473827996603777,3424311]),
( node1,273,[72415313545314433,96268885807087745,117660972841877633,976381090764075]),
( node1,280, node117),
( node1,321,[72248153418137601,976388338499639]),
( node1,337,[72806739682705537,72978240412587393,72473793636865409,3440695]),
( node1,400,[72806739682705537,72978240412587393,72626396691699073,72421028355129387,3637303]),
( node1,408, node121),
( node1,448,[72248153418137601,976388338499639]),
( node1,464,[72243789729284225,976388338499639])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem testedPackets11 : packets11.all testPacket=true := by decide +kernel
def allPackets : List TreePacket := packets0++packets1++packets2++packets3++packets4++packets5++packets6++packets7++packets8++packets9++packets10++packets11
def sixStarts : List (Matching×Nat) := allPackets.map TreePacket.key
theorem packetGood (p) (hp:p∈allPackets) : testPacket p=true := by
  have all : allPackets.all testPacket=true := by
    simp only [allPackets,List.all_append,testedPackets0,testedPackets1,testedPackets2,testedPackets3,testedPackets4,testedPackets5,testedPackets6,testedPackets7,testedPackets8,testedPackets9,testedPackets10,testedPackets11,Bool.and_self]
  exact List.all_eq_true.mp all _ hp
def sixStartTest (m : Matching) := (passingFast (forcedGraph m true) (forcedGraph m false) 6).all (fun u=>decide ((m,u)∈sixStarts))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sixStart0 : shot0.all sixStartTest=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sixStart1 : shot1.all sixStartTest=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sixStart2 : shot2.all sixStartTest=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sixStart3 : shot3.all sixStartTest=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sixStart4 : shot4.all sixStartTest=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sixStart5 : shot5.all sixStartTest=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sixStart6 : shot6.all sixStartTest=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sixStart7 : shot7.all sixStartTest=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sixStart8 : shot8.all sixStartTest=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sixStart9 : shot9.all sixStartTest=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sixStart10 : shot10.all sixStartTest=true := by decide +kernel
theorem six_cover : matchings.all sixStartTest=true := by
  have eq : matchings = shot0 ++ shot1 ++ shot2 ++ shot3 ++ shot4 ++ shot5 ++ shot6 ++ shot7 ++ shot8 ++ shot9 ++ shot10 := by decide +kernel
  rw [eq]
  simp only [List.all_append,sixStart0,sixStart1,sixStart2,sixStart3,sixStart4,sixStart5,sixStart6,sixStart7,sixStart8,sixStart9,sixStart10,Bool.and_self]
end Group4.L124536
namespace Group4.L124536
open Group4LMeta124412 Group4.L124412.Finite
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem Realization.bounded_182 {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (bound : S.excess ≤ 6) :
    (K.matching,K.numbered.actualGraph,K.numbered.unbranchMask) ∈ sixCases := by
  have all := List.all_eq_true.mp six_cover K.matching K.matching_listed
  have hit := of_decide_eq_true (List.all_eq_true.mp all _ (K.forced_passing bound))
  have get {m : Matching} {u : Nat} (inc : (m,u)∈sixStarts) :
      ∃ t : Coverage, t.check sixCases m (forcedGraph m true) (forcedGraph m false) u = true := by
    obtain ⟨p,hp,he⟩:=List.mem_map.mp inc
    obtain ⟨m',u',words⟩:=p
    cases he
    exact ⟨fromDigits words,packetGood _ hp⟩
  obtain ⟨tree,ok⟩:=get hit
  exact tree.sound bound K.extends_forced ok
end Group4.L124536
namespace Group4LMeta124412.OrderedCircuit.Sparse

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

end Group4LMeta124412.OrderedCircuit.Sparse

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
open Group4LMeta124412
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
open Group4LMeta124412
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

end Group4.L124412.CutCheck
namespace Group4.L124536

open Group4LMeta124412
open Group4.L124412.CutCheck

theorem numbered_has_cut_model {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (Q : Numbered S n) (within : S.excess ≤ 6) :
    ∃ model : Model (rootCaps Q.actualGraph.length 6 Q.actualGraph Q.unbranchMask),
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
  have model : ∃ model : Model (rootCaps n 6 Q.actualGraph Q.unbranchMask),
      Feasible model (rootCuts n Q.actualGraph Q.unbranchMask) :=
    ⟨_, rootCuts_feasible S Q.classWire Q.classWire_raw separate Q.actualGraph
      Q.unbranchMask 6 edge label within⟩
  exact Eq.mp (congrArg (fun k =>
    ∃ model : Model (rootCaps k 6 Q.actualGraph Q.unbranchMask),
      Feasible model (rootCuts k Q.actualGraph Q.unbranchMask)) Q.graph_length.symm) model

end Group4.L124536
namespace Group4.L124412.CutCheck.Tag

def merge (a b : Cut) : Option Cut :=
  let r : Cut := ⟨a.posA ||| b.posA, a.posB ||| b.posB, a.negA ||| b.negA,
    a.negB ||| b.negB, a.pinA ||| b.pinA, a.pinB ||| b.pinB⟩
  if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
      (a.pinA != 0 && b.pinA != 0 && a.pinA != b.pinA) || (a.pinB != 0 && b.pinB != 0 && a.pinB != b.pinB)
  then none else some r

def next (v : Nat) (cuts : List Cut) : List (List Cut) :=
  let used := cuts.filter (touches v)
  let other := cuts.filter (fun c => !touches v c)
  (selectPairs used).filterMap fun (a,b,rest) =>
    (merge (aligned v a) (aligned v b)).map fun output => output :: (rest ++ other)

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

def Fits (g h code pin : Nat) := pin=0 ∨ (pin=1 ∧ code=g) ∨ (pin=2 ∧ code=h)

def Marks (g h code : Nat) (c : Cut) := Fits g h code c.pinA ∧ Fits g h code c.pinB

def Possible {cap : List Nat} (M : Model cap) (g h : Nat) (board : List Cut) :=
  ∀ c∈board, ∃ k : Nat × Bool, Paints M c k.1 k.2 ∧ Marks g h k.1 c

private theorem tagPair {g h k a b : Nat} (ne : g≠h) (x : Fits g h k a) (y : Fits g h k b) :
    (a != 0 && b != 0 && a != b)=false ∧ Fits g h k (a ||| b) := by
  rcases x with rfl | ⟨rfl,xa⟩ | ⟨rfl,xa⟩ <;>
    rcases y with rfl | ⟨rfl,ya⟩ | ⟨rfl,ya⟩ <;> simp_all [Fits]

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

private theorem marksAlign {c : Cut} {g h k : Nat} (mk : Marks g h k c) (v : Nat) :
    Marks g h k (aligned v c) := by
  by_cases on : c.posA.testBit v=true
  · simpa [aligned,on] using mk
  · simpa [aligned,on,Marks,flip] using And.intro mk.2 mk.1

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
    (x y : Nat) (ne : x ≠ y) (pa : Marks x y g a) (pb : Marks x y g b) : ∃ r, merge a b = some r ∧ Marks x y g r ∧ Paints M r g o := by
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
  have A := tagPair ne pa.1 pb.1
  have B := tagPair ne pa.2 pb.2
  refine ⟨r,?_,?_,all⟩
  · change
      (if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
        (a.pinA != 0 && b.pinA != 0 && a.pinA != b.pinA) || (a.pinB != 0 && b.pinB != 0 && a.pinB != b.pinB)
      then none else some r) = some r
    simp [cross,absentA,absentB,A.1,B.1]
  · exact ⟨A.2,B.2⟩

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

theorem possibleCanonical {x y : Nat} {cap : List Nat} {M : Model cap} {board : List Cut}
    (h : Possible M x y board) : Possible M x y (canonical board) := by
  induction board with
  | nil => intro c hc; cases hc
  | cons a list ih =>
    have tail : Possible M x y list := fun c hc => h c (List.mem_cons_of_mem _ hc)
    intro c hc
    change c ∈ insert (if noLater a (flip a) then a else flip a) (canonical list) at hc
    rcases insert_mem hc with new | old
    · obtain ⟨s,actual,pins⟩ := h a List.mem_cons_self
      rw [new]
      by_cases earlier : noLater a (flip a) = true
      · simpa [earlier] using h a List.mem_cons_self
      · simp only [earlier]
        exact ⟨⟨s.1,!s.2⟩,paintedFlip actual,pins.2,pins.1⟩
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

theorem stepCovers {cap : List Nat} (M : Model cap) {x y : Nat} (ne : x≠y) {board : List Cut} {v : Nat}
    (possible : Possible M x y board) (over : 0 < excessAt cap board v) :
    ∃ child ∈ next v board, Possible M x y child := by
  classical
  let used := board.filter (touches v)
  let code (c : Cut) : Nat × Bool :=
    if h : c ∈ board then Classical.choose (possible c h) else (0,false)
  have paint (c : Cut) (hc : c ∈ board) : Paints M c (code c).1 (code c).2 := by
    have chosen := (Classical.choose_spec (possible c hc)).1
    simpa [code,hc] using chosen
  have marked (c : Cut) (hc : c ∈ board) : Marks x y (code c).1 c := by
    simpa [code,hc] using (Classical.choose_spec (possible c hc)).2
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
    x y ne (marksAlign (marked a aTest.1) v) (same ▸ marksAlign (marked b bTest.1) v)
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
    · exact ⟨⟨(code a).1,oa⟩,outPainted,outZero⟩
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

def markedCut (t pin : Nat) : Cut := ⟨t,0,0,0,pin,0⟩

theorem rejects {cap : List Nat} (M : Model cap) (base : List Cut) (ok : Feasible M base)
    (t g h : Nat) (ne : g≠h) (og oh : Bool)
    (pg : ∀ v, t.testBit v=true → M.side g v og=true)
    (ph : ∀ v, t.testBit v=true → M.side h v oh=true)
    {trace : List Nat}
    (done : let cs := canonical (markedCut t 1 :: markedCut t 2 :: base)
            check cap (cs.length+1) cs trace=some []) : False := by
  apply check_sound (P:=Possible M g h) (fun possible over=>by
    obtain ⟨child,mem,valid⟩:=stepCovers M ne possible over
    exact ⟨child,mem,possibleCanonical valid⟩) done
  apply possibleCanonical
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨(g,og),⟨pg,by simp [markedCut],by simp [markedCut],by simp [markedCut]⟩,
      by simp [Marks,Fits,markedCut]⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨(h,oh),⟨ph,by simp [markedCut],by simp [markedCut],by simp [markedCut]⟩,
      by simp [Marks,Fits,markedCut]⟩
  · obtain ⟨bare,k,paint⟩:=ok c hc
    exact ⟨k,paint,Or.inl bare.1,Or.inl bare.2⟩

end Group4.L124412.CutCheck.Tag
namespace Group4LMeta124412.OrderedCircuit.Sparse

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

end Group4LMeta124412.OrderedCircuit.Sparse

namespace Group4LMeta124412.OrderedCircuit.Sparse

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

theorem common_branch_surplus (T X : Finset (Fin N)) (count : T.card = 5)
    (within : S.excess ≤ 6) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w)
    (nonempty : X.Nonempty) (input : X ⊆ D.input)
    (enough : ∀ v ∈ X, (S.active v ∩ T).card + 2 ≤ (leaving D.parents (S.active v)).card) :
    ∃ p, 2 ≤ D.outdeg p ∧ ∀ v ∈ X, p ∈ S.active v ∧ S.TightBoundary v := by
  classical
  let fee := otherExcess D T
  have globalSplit := split_excess univ T hT
  rw [univ_inter,count] at globalSplit
  have budget : ∑ w : Fin N, fee w ≤ 1 := by
    change (∑ w : Fin N, (D.outdeg w - 1)) ≤ 6 at within
    exact (by dsimp only [fee]; omega)
  have data (v : Fin N) (hv : v ∈ X) :
      S.TightBoundary v ∧ ∃ w ∈ S.active v, 0 < fee w := by
    have activeFee : ∑ w ∈ S.active v, fee w ≤ 1 :=
      (Finset.sum_le_sum_of_subset (f := fee) (subset_univ _)).trans budget
    have activeSplit : S.activeExcess v = (S.active v ∩ T).card + ∑ w ∈ S.active v, fee w :=
      split_excess (S.active v) T hT
    have under := S.boundary_le_active_excess (input hv)
    have lower := enough v hv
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

end Group4LMeta124412.OrderedCircuit.Sparse
namespace Group4.L124536.Surplus
open Group4LMeta124412 Group4.L124412.Finite Group4.L124412.CutCheck Finset
def lowered (n : Nat) (g : Graph) (u v : Nat) : List Nat := List.ofFn (fun i : Fin n=>
  rootCap n 6 g u i.val - (if i.val=v then 1 else 0))
def subsetCuts (g : Graph) (u h : Nat) :=
  (canonical (rootCuts g.length g u)).zipIdx.filterMap (fun ⟨c,i⟩=>if h.testBit i then some c else none)
def checkedDrop (g : Graph) (u v h : Nat) (recipe : List Nat) :=
  let cs := subsetCuts g u h
  check (lowered g.length g u v) (cs.length+1) cs recipe == some []
theorem subsetFeasible {cap : List Nat} {g : Graph} {u h : Nat} (M : Model cap) (good : Feasible M (rootCuts g.length g u)) :
    Feasible M (subsetCuts g u h) := by
  intro c hc
  obtain ⟨⟨x,i⟩,hx,hit⟩:=List.mem_filterMap.mp hc
  change (if h.testBit i then some x else none)=some c at hit
  by_cases p : h.testBit i=true
  · obtain rfl : x=c := Option.some.inj (by simpa [p] using hit)
    exact feasible_canonical good x (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hx))
  · simp [p] at hit
noncomputable def model {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n) (lim : S.excess≤6) :=
  numberedRootModel S Q.classWire Q.classWire_raw Q.classWire_end_injective Q.actualGraph Q.unbranchMask 6
    Q.graph_bit Q.unbranch_mask_bit lim
theorem modelFeasible {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n) (lim : S.excess≤6) :
    Feasible (model Q lim) (rootCuts Q.actualGraph.length Q.actualGraph Q.unbranchMask) := by
  rw [Q.graph_length]
  exact rootCuts_feasible S Q.classWire Q.classWire_raw Q.classWire_end_injective _ _ _ Q.graph_bit Q.unbranch_mask_bit lim
theorem saturated {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n)
    (lim : S.excess≤6) (v : Fin n) {h : Nat} {p : List Nat}
    (checked : checkedDrop Q.actualGraph Q.unbranchMask v.val h p=true) :
    rootCap n 6 Q.actualGraph Q.unbranchMask v.val ≤ (leaving D.parents (S.active (Q.classWire v))).card := by
  classical
  by_contra! small
  let g:=Q.actualGraph
  let u:=Q.unbranchMask
  let cap:=lowered n g u v.val
  have enough (a : Fin n) (A : Finset (Fin N)) (all : ∀ w∈A, ∃ z,S.OnSide w (Q.classWire a) z) :
      A.card≤cap.getD a.val 0 := by
    change A.card ≤ (List.ofFn _).getD a.val 0
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
    by_cases eq : a=v
    · subst a
      have sub : A⊆ leaving D.parents (S.active (Q.classWire v)) := by
        intro w hw
        obtain ⟨z,good⟩:=all w hw
        exact S.onSide_boundary good
      have less: A.card < rootCap n 6 g u v.val := lt_of_le_of_lt (card_le_card sub) small
      simp; omega
    · have eq' : a.val ≠ v.val := fun h=>eq (Fin.ext h)
      have hu:=root_capacity S Q.classWire Q.classWire_raw Q.classWire_end_injective g u 6
        Q.graph_bit Q.unbranch_mask_bit lim a A all
      simpa only [rootCaps_get _ _ _ a.isLt,eq',ite_false,Nat.sub_zero] using hu
  let M : Model cap := {
    side := actualSide S Q.classWire
    opposite := actualSide_opposite S Q.classWire
    capacity := actualSide_capacity S Q.classWire cap enough }
  have feas0:=modelFeasible Q lim
  have feas : Feasible M (rootCuts g.length g u) := by
    intro c hc
    obtain ⟨bare,code,paint⟩:=feas0 c hc
    exact ⟨bare,code,⟨paint.left,paint.right,paint.forbidsLeft,paint.forbidsRight⟩⟩
  unfold checkedDrop at checked
  have wt : lowered g.length g u v.val=cap := by change lowered Q.actualGraph.length _ _ _ = _; rw [Q.graph_length]
  change (check (lowered g.length g u v.val) ((subsetCuts g u h).length+1) (subsetCuts g u h) p == some [])=true at checked
  rw [wt] at checked
  exact model_excluded (beq_iff_eq.mp checked) M (subsetFeasible M feas)
end Group4.L124536.Surplus
namespace Group4.L124536.Surplus
open Group4LMeta124412 Group4.L124412.Finite Group4.L124412.CutCheck Finset
private theorem count_mask (n : Nat) (p : Nat → Bool) :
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
theorem markedBranchSet {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n) :
    ∃ T : Finset (Fin N), (∀ w∈T, ∃ v:Fin n,Q.unbranchMask.testBit v.val=false ∧ D.value {Q.classWire v} w=true) ∧ T.card = rootBranchCount n Q.unbranchMask ∧
    (∀ w∈T, 2≤D.outdeg w) ∧ ∀ v:Fin n, (S.active (Q.classWire v)∩T).card≤
      (List.range n).countP (rootEligible n Q.actualGraph Q.unbranchMask v.val) := by
  classical
  let rep := Q.classWire
  let u := Q.unbranchMask
  let graph := Q.actualGraph
  have separate := Q.classWire_end_injective
  have unbranchSpec := Q.unbranch_mask_bit
  have edgeSpec := Q.graph_bit
  have input := Q.classWire_raw
  let forked := (univ : Finset (Fin n)).filter (fun w => !u.testBit w.val = true)
  let terminal (w : Fin n) := D.endWire (rep w)
  let branch := forked.image terminal
  have cardBranch : branch.card = rootBranchCount n u := by
    change (forked.image terminal).card = _
    rw [card_image_of_injective forked (show Function.Injective terminal from separate)]
    exact (count_mask n (fun w => !u.testBit w)).symm
  have each : ∀ w ∈ branch, 2 ≤ D.outdeg w := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    have off : !u.testBit j.val = true := (mem_filter.mp hj).2
    have warm : S.Branch (rep j) := by
      by_contra no
      rw [(unbranchSpec j).mpr no] at off
      contradiction
    exact warm
  have marked (w : Fin N) (hw:w∈branch) : ∃ v:Fin n,Q.unbranchMask.testBit v.val=false ∧ D.value {Q.classWire v} w=true := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hw
    have off : !u.testBit i.val=true:=(mem_filter.mp hi).2
    exact ⟨i,by simpa [u] using off,S.own_end (Q.classWire_raw i)⟩
  refine ⟨branch,marked,cardBranch,each,?_⟩
  intro v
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
      ((count_mask n (rootEligible n graph u v.val)).symm.le))
  exact sigCount

theorem branchSet {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n) :
    ∃ T : Finset (Fin N), T.card = rootBranchCount n Q.unbranchMask ∧
    (∀ w∈T, 2≤D.outdeg w) ∧ ∀ v:Fin n, (S.active (Q.classWire v)∩T).card≤
      (List.range n).countP (rootEligible n Q.actualGraph Q.unbranchMask v.val) := by
  obtain ⟨s,_,h⟩:=markedBranchSet Q
  exact ⟨s,h⟩
def three (a b c : Nat) := (1<<<a) ||| (1<<<b) ||| (1<<<c)
theorem gates {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n)
    (lim : S.excess≤6) (ct : rootBranchCount n Q.unbranchMask=5)
    (a b c : Fin n)
    (off : ∀ i:Fin n, i=a ∨ i=b ∨ i=c → Q.unbranchMask.testBit i.val=false)
    (sat : ∀ i:Fin n, i=a ∨ i=b ∨ i=c → rootCap n 6 Q.actualGraph Q.unbranchMask i.val ≤
      (leaving D.parents (S.active (Q.classWire i))).card) :
    ∃ (g h : Nat) (_ : g≠h) (og oh : Bool),
      (∀ v,(three a.val b.val c.val).testBit v=true → (model Q lim).side g v og=true) ∧
      (∀ v,(three a.val b.val c.val).testBit v=true → (model Q lim).side h v oh=true) := by
  classical
  obtain ⟨T,card,each,points⟩ := branchSet Q
  let X : Finset (Fin N) := {Q.classWire a,Q.classWire b,Q.classWire c}
  have choose {w} (hw:w∈X) : ∃ i:Fin n,(i=a ∨ i=b ∨ i=c) ∧ w=Q.classWire i := by
    simp only [X,mem_insert,mem_singleton] at hw
    rcases hw with v|v|v
    · exact ⟨a,Or.inl rfl,v⟩
    · exact ⟨b,Or.inr (Or.inl rfl),v⟩
    · exact ⟨c,Or.inr (Or.inr rfl),v⟩
  have e (i:Fin n) (hi : i=a ∨ i=b ∨ i=c) :
      (S.active (Q.classWire i)∩T).card + 2 ≤ (leaving D.parents (S.active (Q.classWire i))).card := by
    have k := sat i hi
    simp only [rootCap,off i hi, Bool.false_eq_true,ite_false,ct] at k
    have p:=points i
    omega
  obtain ⟨p,branch,reach⟩:=S.common_branch_surplus T X (card.trans ct) lim each
    ⟨Q.classWire a, by simp [X]⟩ (by
      intro w hw; obtain ⟨i,_,rfl⟩:=choose hw; exact Q.classWire_raw i) (by
      intro w hw; obtain ⟨i,hi,rfl⟩:=choose hw; exact e i hi)
  have aa:=reach (Q.classWire a) (by simp [X])
  have bb:=reach (Q.classWire b) (by simp [X])
  have cc:=reach (Q.classWire c) (by simp [X])
  obtain ⟨g,h,ne,⟨o,ga,gb,gc⟩,⟨r,ha,hb,hc⟩⟩ := S.tight_common_boundary_two (Q.classWire_raw a)
    (Q.classWire_raw b) (Q.classWire_raw c) aa.2 bb.2 cc.2 aa.1 bb.1 cc.1 branch
  have paint (g o : Fin N) (ga:S.OnSide g (Q.classWire a) o)
      (gb:S.OnSide g (Q.classWire b) o) (gc:S.OnSide g (Q.classWire c) o) (v:Nat)
      (bit:(three a.val b.val c.val).testBit v=true) :
      (model Q lim).side g.val v (wireColor D g o)=true := by
    simp only [three,Nat.testBit_or, Bool.or_eq_true,one_shift_test,decide_eq_true_eq] at bit
    rcases bit with (ea|eb)|ec
    · subst v; exact (actualSide_iff S Q.classWire g a _).mpr ⟨o,ga,rfl⟩
    · subst v; exact (actualSide_iff S Q.classWire g b _).mpr ⟨o,gb,rfl⟩
    · subst v; exact (actualSide_iff S Q.classWire g c _).mpr ⟨o,gc,rfl⟩
  exact ⟨g.val,h.val,fun eq=>ne (Fin.ext eq),_,_,paint g o ga gb gc,paint h r ha hb hc⟩
end Group4.L124536.Surplus
namespace Group4.L124536.Surplus
open Group4LMeta124412 Group4.L124412.Finite Group4.L124412.CutCheck
structure Drop where
  v : Nat
  mask : Nat
  plan : List Nat
structure Proof where
  a : Drop
  b : Drop
  c : Drop
  mask : Nat
  plan : List Nat
def Drop.valid (x : Drop) (g : Graph) (u : Nat) := decide (x.v<g.length ∧ u.testBit x.v=false ∧
    checkedDrop g u x.v x.mask x.plan=true)
def Proof.valid (x : Proof) (g : Graph) (u : Nat) :=
  let t := three x.a.v x.b.v x.c.v
  let base := subsetCuts g u x.mask
  let cs := canonical (Tag.markedCut t 1 :: Tag.markedCut t 2 :: base)
  decide (rootBranchCount g.length u=5 ∧ x.a.valid g u=true ∧ x.b.valid g u=true ∧ x.c.valid g u=true ∧
    Tag.check (rootCaps g.length 6 g u) (cs.length+1) cs x.plan=some [])
theorem Proof.reject {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n)
    (lim : S.excess≤6) (x : Proof) (h : x.valid Q.actualGraph Q.unbranchMask=true) : False := by
  let g:=Q.actualGraph
  let u:=Q.unbranchMask
  obtain ⟨ct,ha,hb,hc,tag⟩:=of_decide_eq_true h
  obtain ⟨la,oa,sa⟩:=of_decide_eq_true ha
  obtain ⟨lb,ob,sb⟩:=of_decide_eq_true hb
  obtain ⟨lc,oc,sc⟩:=of_decide_eq_true hc
  rw [Q.graph_length] at la lb lc ct
  let a : Fin n:=⟨x.a.v,la⟩
  let b : Fin n:=⟨x.b.v,lb⟩
  let c : Fin n:=⟨x.c.v,lc⟩
  obtain ⟨gate1,gate2,ne,o1,o2,p1,p2⟩:=gates Q lim ct a b c (by
    intro i hi; rcases hi with rfl|rfl|rfl
    · exact oa
    · exact ob
    · exact oc) (by
    intro i hi; rcases hi with rfl|rfl|rfl
    · exact saturated Q lim _ sa
    · exact saturated Q lim _ sb
    · exact saturated Q lim _ sc)
  refine Tag.rejects (trace:=x.plan) (model Q lim) (subsetCuts g u x.mask)
    (subsetFeasible _ (modelFeasible Q lim)) (three a.val b.val c.val) gate1 gate2 ne o1 o2 p1 p2 ?_
  simpa only [Q.graph_length] using tag
end Group4.L124536.Surplus
namespace Group4.L124536
open Group4LMeta124412 Group4.L124412.Finite
open Group4.L124412.CutCheck
def budgetCut (g : Graph) (u chosen : Nat) (p : List Nat) : Bool :=
  let all := canonical (rootCuts g.length g u)
  let c := all.zipIdx.filterMap (fun ⟨e,i⟩=>if chosen.testBit i then some e else none)
  check (rootCaps g.length 6 g u) (c.length+1) c p == some []
theorem budgetCut_sound {g : Graph} {u chosen : Nat} {p : List Nat}
    (checked : budgetCut g u chosen p=true) (M : Model (rootCaps g.length 6 g u))
    (good : Feasible M (rootCuts g.length g u)) : False := by
  unfold budgetCut at checked
  apply model_excluded (beq_iff_eq.mp checked) M
  intro c hc
  obtain ⟨⟨x,i⟩,hx,hit⟩ := List.mem_filterMap.mp hc
  change (if chosen.testBit i then some x else none) = some c at hit
  by_cases incl : chosen.testBit i = true
  · have eq : x=c := Option.some.inj (by simpa [incl] using hit)
    subst c
    exact feasible_canonical good x (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hx))
  · simp [incl] at hit
end Group4.L124536
namespace Group4.L124536
open Group4LMeta124412 Group4.L124412.Finite Group4.L124412.CutCheck
def lastCases : List (Matching × Graph × Nat) := [( node2, node34,28),
( node2, node34,56),
([(0,0),(2,2)], node114,912),
([(0,0),(2,2)], node103,912),
( node3, node36,292),
( node3, node47,292),
( node3, node11,292),
( node3, node18,292),
( node3, node11,385),
( node3, node36,416),
( node3, node11,416),
( node3, node11,417),
( node3, node11,448),
( node3, node11,480),
( node0, node31,304),
( node0, node37,304),
( node0, node87,304),
( node0, node24,304),
( node0, node10,304),
( node0, node17,304),
( node0, node25,304),
( node0, node15,304),
( node0, node10,385),
( node0, node31,400),
( node0, node10,400),
( node0, node10,401),
( node0, node10,448),
( node0, node10,464),
( node1, node32,49),
( node1, node38,49),
( node1, node95,49),
( node1, node27,49),
( node1, node32,273),
( node1, node20,321),
( node1, node20,337)]

inductive FilterPlan
  | plain (choice:Nat) (trace:List Nat)
  | shared (certificate:Surplus.Proof)
  | keep
def FilterPlan.check (a : Matching × Graph × Nat) : FilterPlan→Bool
  | .keep=> decide (a∈lastCases)
  | .plain w tr=>budgetCut a.2.1 a.2.2 w tr
  | .shared proof=> proof.valid a.2.1 a.2.2
def batch (rows : List (Matching × Graph × Nat)) (cuts : List FilterPlan) :=
  rows.zipIdx.all (fun ⟨q,i⟩=>FilterPlan.check q (cuts.getD i .keep))
theorem batchUse {rows cuts} (ok:batch rows cuts=true) {q} (h:q∈rows) :
    ∃ cut,FilterPlan.check q cut=true := by
  obtain ⟨i,eq⟩:=List.mem_iff_get.mp h
  have p : (q,i.val)∈rows.zipIdx:=List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [←eq])
  exact ⟨_,List.all_eq_true.mp ok _ p⟩
end Group4.L124536
namespace Group4.L124536
open Group4LMeta124412 Group4.L124412.Finite Group4.L124412.CutCheck
def plans0 : List FilterPlan := [
.plain 7703 [1,2],
.plain 3974 [0,2],
.plain 1567 [1,2],
.plain 1933 [1,8],
.plain 3668 [0,8],
.plain 2932 [0,8],
.plain 383 [2,6],
.plain 4291 [0,2],
.plain 16963 [0,1,3],
.plain 8739 [0,1,3],
.plain 8771 [0,1,3],
.plain 6434 [4,8],
.plain 17055 [1,6],
.plain 671 [1,6],
.plain 8863 [1,6],
.plain 671 [1,6],
.plain 16963 [0,1,3],
.plain 9859 [6,0,1,3],
.plain 13059 [0,1,3],
.plain 5667 [0,1,3],
.plain 8863 [1,6],
.plain 5763 [0,1,3],
.plain 8771 [0,1,3],
.plain 5667 [0,1,3]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved0 : batch box0 plans0=true := by decide +kernel
def plans1 : List FilterPlan := [
.plain 4159 [1,2],
.plain 8255 [1,2],
.plain 4159 [1,2],
.plain 8591 [1,6,6,6],
.plain 6693 [0,1],
.plain 8495 [1,4],
.plain 4909 [1,4],
.plain 4639 [1,2],
.plain 7923 [0,2],
.plain 4639 [1,2],
.plain 4773 [0,4],
.plain 847 [1,2],
.plain 847 [1,2],
.plain 847 [1,2],
.plain 847 [1,2],
.plain 847 [1,2],
.plain 847 [1,2],
.plain 25123 [0,1],
.plain 24863 [1,6],
.plain 32707 [0,3,3,2,6,6,4,1,6,4,1,4,4,6,6,6,3,2,6,6,4,1,6,4,1,4,4,6,6,6,3,2,6,6,4,1,6,4,1,4,4,6,6,6],
.plain 8227 [0,1],
.plain 8227 [0,1],
.plain 8227 [0,1],
.plain 1225 [0,1]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved1 : batch box1 plans1=true := by decide +kernel
def plans2 : List FilterPlan := [
.plain 917 [0,1],
.plain 2255 [1,6],
.plain 1231 [1,6],
.shared ⟨⟨0,1506,[0]⟩,⟨4,3347,[4]⟩,⟨6,2151,[6]⟩,527,[4,6]⟩,
.shared ⟨⟨0,3201,[0]⟩,⟨3,3235,[0,1,3]⟩,⟨4,3091,[4]⟩,2310,[0,3,3,3,3]⟩,
.plain 661 [0,1],
.shared ⟨⟨0,3137,[0]⟩,⟨3,2369,[3]⟩,⟨4,3347,[4]⟩,3153,[1,3,0,4,4,4,0,0,0,4,4,4,0,0,3,4,0,4,0]⟩,
.shared ⟨⟨0,3201,[0]⟩,⟨3,3235,[0,1,3]⟩,⟨4,3091,[4]⟩,2310,[0,3,3,3,3]⟩,
.plain 661 [0,1],
.plain 1555 [0,1],
.plain 1555 [0,1],
.plain 799 [4,1],
.plain 799 [4,1],
.plain 799 [4,1],
.plain 799 [4,1],
.plain 799 [4,1],
.plain 799 [4,1],
.plain 799 [4,1],
.plain 799 [4,1],
.plain 799 [1,4],
.plain 799 [1,4],
.plain 799 [1,4],
.plain 799 [1,4],
.plain 799 [1,4]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved2 : batch box2 plans2=true := by decide +kernel
def plans3 : List FilterPlan := [
.plain 799 [1,4],
.plain 799 [1,4],
.plain 799 [1,4],
.plain 1295 [2,6],
.plain 1295 [2,6],
.plain 1295 [2,6],
.plain 6709 [0,4],
.plain 4070 [0,2],
.plain 2319 [2,4],
.plain 2319 [2,4],
.plain 1746 [0,8],
.plain 383 [2,6],
.plain 383 [2,6],
.plain 17061 [0,4,1,1],
.plain 17055 [1,6],
.plain 671 [1,6],
.plain 17061 [0,4,1,1],
.plain 671 [1,6],
.plain 671 [1,6],
.plain 4159 [1,2],
.plain 8255 [1,2],
.plain 4159 [1,2],
.plain 25123 [0,1],
.plain 12129 [4,4,6,2,4,6,2,4,6,2]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved3 : batch box3 plans3=true := by decide +kernel
def plans4 : List FilterPlan := [
.plain 24863 [1,6],
.plain 14580 [0,3,6],
.plain 21027 [0,1],
.plain 10787 [0,1],
.plain 21027 [0,1],
.plain 10787 [0,1],
.plain 1225 [0,1],
.plain 917 [0,1],
.plain 2255 [1,6],
.plain 1231 [1,6],
.plain 713 [0,1],
.plain 917 [0,1],
.plain 713 [0,1],
.plain 917 [0,1],
.plain 1683 [0,1],
.plain 787 [0,1],
.plain 1329 [5,6],
.plain 1329 [5,6],
.keep,
.plain 815 [1,6],
.plain 1329 [5,6],
.plain 815 [1,6],
.plain 847 [1,8],
.plain 847 [1,8]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved4 : batch box4 plans4=true := by decide +kernel
def plans5 : List FilterPlan := [
.plain 4704 [2,6],
.plain 23137 [2,6],
.keep,
.plain 6753 [2,6],
.plain 3251 [0,0,1,2,0,1,2,0,1,2],
.plain 6753 [2,6],
.plain 15520 [1,2],
.plain 6752 [1,2],
.plain 3347 [0,1],
.plain 2353 [2,5],
.plain 3347 [0,1],
.plain 2353 [2,5],
.plain 5986 [1,5],
.plain 1632 [1,5],
.plain 1644 [1,5],
.plain 2033 [5,6],
.plain 1584 [1,5],
.plain 1632 [1,5],
.plain 1584 [1,5],
.plain 1632 [1,5],
.plain 1584 [1,5],
.plain 2666 [1,5],
.plain 3632 [1,5],
.plain 1679 [1,8]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved5 : batch box5 plans5=true := by decide +kernel
def plans6 : List FilterPlan := [
.plain 21088 [1,2,3],
.plain 12896 [1,2,3],
.plain 5280 [1,2],
.plain 5280 [1,2],
.plain 21600 [1,2,3],
.plain 13408 [1,2,3],
.plain 21605 [2,0,3,1,1,1,1,1,1],
.plain 13413 [2,0,3,1,1,1,1,1,1],
.plain 21088 [1,2,3],
.plain 14432 [1,2,3],
.plain 5280 [1,2],
.plain 16179 [8,0,0,0,1,1,1,0,1,1,1,0,0,0,0,1,1,1,1],
.plain 13408 [1,2,3],
.plain 14432 [1,2,3],
.plain 13413 [2,0,3,1,1,1,1,1,1],
.plain 16179 [8,0,0,0,1,1,1,0,1,1,1,0,0,0,0,1,1,1,1],
.plain 2079 [1,2],
.plain 4863 [5,2,2,2],
.plain 2641 [2,5],
.plain 15498 [0,2],
.plain 4732 [2,5],
.plain 8959 [5,2,2,2],
.plain 8030 [1,5],
.plain 8719 [2,6]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved6 : batch box6 plans6=true := by decide +kernel
def plans7 : List FilterPlan := [
.plain 5894 [0,6],
.plain 11539 [0,1],
.plain 5151 [1,2],
.plain 3347 [0,1],
.plain 3347 [0,1],
.plain 3103 [1,2],
.plain 3103 [1,2],
.plain 2737 [2,6],
.plain 2034 [1,6],
.shared ⟨⟨0,2817,[0]⟩,⟨2,2323,[0,2]⟩,⟨7,3071,[7]⟩,2840,[0,0,2,0,2,0,2,0,2]⟩,
.plain 1968 [1,2],
.plain 2737 [2,6],
.plain 1970 [1,6],
.shared ⟨⟨0,1793,[0]⟩,⟨1,1808,[1]⟩,⟨2,1853,[2]⟩,3857,[0,0,2,0,2,0,2,0,2]⟩,
.shared ⟨⟨0,769,[0]⟩,⟨1,2014,[1]⟩,⟨2,1352,[2]⟩,1809,[0,0,2,0,2,0,2,0,2]⟩,
.plain 911 [1,2],
.plain 911 [1,2],
.plain 911 [1,2],
.plain 911 [1,2],
.plain 911 [1,2],
.plain 911 [1,2],
.plain 25615 [6,2],
.plain 13327 [6,2],
.plain 17423 [2,6]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved7 : batch box7 plans7=true := by decide +kernel
def plans8 : List FilterPlan := [
.plain 11279 [2,6],
.plain 32275 [1,0,3,6,2,2,2,2,2,2],
.plain 2067 [1,2],
.plain 16147 [1,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
.plain 1043 [1,2],
.plain 2067 [1,2],
.plain 15891 [1,0,2,2,2,2,2,2,2,2,2,2],
.plain 1880 [1,2],
.plain 1880 [1,2],
.plain 3409 [2,6],
.plain 3409 [2,6],
.shared ⟨⟨0,3330,[0]⟩,⟨1,3344,[1]⟩,⟨6,3207,[6]⟩,79,[1,6]⟩,
.shared ⟨⟨0,3586,[0]⟩,⟨1,3600,[1]⟩,⟨3,3760,[1,2,3]⟩,485,[0,3]⟩,
.shared ⟨⟨0,3330,[0]⟩,⟨1,3344,[1]⟩,⟨6,3207,[6]⟩,79,[1,6]⟩,
.shared ⟨⟨0,3586,[0]⟩,⟨1,3600,[1]⟩,⟨3,3765,[2,0,3,1,1,1,1,1]⟩,551,[3,1,1,1]⟩,
.shared ⟨⟨0,2818,[0]⟩,⟨1,2320,[1]⟩,⟨3,3651,[3]⟩,2085,[0,1,1,1,1]⟩,
.shared ⟨⟨0,3586,[0]⟩,⟨1,3600,[1]⟩,⟨3,3760,[1,2,3]⟩,373,[0,3]⟩,
.shared ⟨⟨0,2818,[0]⟩,⟨1,2320,[1]⟩,⟨3,3861,[2,3,0,1]⟩,2085,[0,3]⟩,
.shared ⟨⟨0,3586,[0]⟩,⟨1,3600,[1]⟩,⟨3,3765,[2,0,3,1,1,1,1,1]⟩,295,[1,3]⟩,
.plain 2191 [1,2],
.plain 2319 [1,2],
.plain 1295 [1,2],
.plain 5700 [0,3],
.plain 100641 [2,3,1]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved8 : batch box8 plans8=true := by decide +kernel
def plans9 : List FilterPlan := [
.plain 110688 [3,1],
.plain 110688 [3,1],
.plain 87967 [1,7,7,7],
.plain 86115 [3,4],
.plain 86115 [3,4],
.shared ⟨⟨0,15617,[0]⟩,⟨2,9535,[2]⟩,⟨3,11411,[3]⟩,13327,[5,3]⟩,
.plain 11555 [2,0,1],
.plain 5907 [2,0,1],
.shared ⟨⟨0,577,[0]⟩,⟨1,591,[1]⟩,⟨5,1791,[5]⟩,1535,[4,5]⟩,
.shared ⟨⟨0,577,[0]⟩,⟨1,1103,[1]⟩,⟨5,1791,[5]⟩,1535,[4,5]⟩,
.keep,
.keep,
.plain 23056 [1,2],
.shared ⟨⟨0,15617,[1,0]⟩,⟨2,15632,[1,2]⟩,⟨3,15363,[3]⟩,15632,[1,4,3,3,3]⟩,
.plain 3976 [3,7,8],
.plain 31 [2,4],
.plain 28821 [1,4,0,0],
.plain 11736 [1,1,4,3,3,8,3,8,3,3,3,1,4,3,3,8,3,8,3,3,3,1,4,3,3,3,3,8,8,8,3,3,8,3,8,1,4,3,3,8,3,8,3,3,3,4,3,3,3,3,8,8,8,3,3,8,3,8],
.plain 21143 [1,4],
.plain 12439 [1,4],
.plain 407 [1,4],
.plain 32405 [1,3,0,0,0],
.plain 16088 [4,7,8,1,1,1,1,1,1,1,8,1,1,1,1,1,1,1,7,8,3,3,3,1,1,1,1,3,3,3,3,1,1,1,3,3,3,1,3,3,3],
.plain 25239 [1,4]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved9 : batch box9 plans9=true := by decide +kernel
def plans10 : List FilterPlan := [
.plain 15511 [1,3,4,4,4],
.plain 1431 [1,4],
.plain 8018 [1,8],
.plain 4054 [1,8],
.plain 2646 [1,8],
.plain 7852 [1,2],
.plain 847 [1,2],
.plain 847 [1,2],
.plain 847 [1,2],
.plain 24607 [1,2],
.plain 16671 [1,2,2,2],
.plain 29715 [1,2],
.plain 32604 [1,2],
.plain 31763 [1,2],
.plain 22079 [2,1,1,1],
.plain 1359 [1,2],
.plain 1359 [1,2],
.plain 655 [1,2],
.plain 655 [1,2],
.plain 1295 [1,2],
.plain 1295 [1,2],
.plain 2091 [1,2],
.plain 2111 [4,2],
.plain 1067 [1,2]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved10 : batch box10 plans10=true := by decide +kernel
def plans11 : List FilterPlan := [
.plain 1087 [4,2],
.keep,
.keep,
.keep,
.keep,
.plain 2645 [1,4,0,0,0,0,0],
.plain 32603 [3,1,1,0,0,2,2,2,0,0,2,2,2,1,0,0,2,2,2,0,0,2,2,2,1,0,0,2,2,2,0,0,2,2,2,1,1,0,0,0,1,0,0,0,1,0,0,0],
.plain 16719 [1,4,4,4],
.plain 20816 [1,4],
.plain 20816 [1,4],
.plain 12635 [2,1,1,1,0,0,0,0,1,0,0,0,0,4,0,1,0,0,0,1,0,0,0,0,1,1,1,1,1,1,1,1],
.plain 31056 [1,4],
.shared ⟨⟨0,2133,[1,0]⟩,⟨3,2567,[3]⟩,⟨4,3181,[4]⟩,3398,[7,0,0,0,3,4,0,3,4,0,3,0,0,0]⟩,
.plain 2135 [1,4],
.plain 1239 [1,4],
.shared ⟨⟨0,2772,[0]⟩,⟨1,2640,[1]⟩,⟨3,2689,[3]⟩,15,[1,3]⟩,
.shared ⟨⟨1,592,[1]⟩,⟨3,2689,[3]⟩,⟨7,3167,[7]⟩,296,[1,3]⟩,
.shared ⟨⟨1,328,[1]⟩,⟨3,1972,[3]⟩,⟨7,1238,[7]⟩,169,[3,7]⟩,
.shared ⟨⟨0,1621,[1,0,0,0,0,0,0]⟩,⟨1,1616,[1]⟩,⟨3,3800,[1,3,3,3,3,3,3]⟩,11,[0,1]⟩,
.plain 2008 [1,4,3],
.shared ⟨⟨0,3700,[1,0,4]⟩,⟨1,1104,[1]⟩,⟨3,1753,[4,3,3,3,3,3,3]⟩,3083,[0,1,1,1,1]⟩,
.shared ⟨⟨1,584,[1]⟩,⟨3,929,[3]⟩,⟨7,744,[1,7]⟩,169,[3,7]⟩,
.keep,
.plain 415 [2,4]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved11 : batch box11 plans11=true := by decide +kernel
def plans12 : List FilterPlan := [
.keep,
.plain 14268 [1,2],
.plain 11968 [1,4],
.keep,
.plain 12192 [1,2],
.shared ⟨⟨2,271,[2]⟩,⟨6,767,[6]⟩,⟨6,767,[6]⟩,967,[1,3,5,2,2,2]⟩,
.plain 795 [1,2],
.plain 671 [2,4],
.keep,
.plain 667 [1,2],
.keep,
.plain 3280 [1,4],
.plain 1744 [1,4],
.keep,
.shared ⟨⟨0,5851,[2,1,1,1,0,0,0,0,1,0,0,0,0,4,1,1,0,0,1,0,0,0,0,0,1,1,1,1,1,1,1,1]⟩,⟨1,5136,[1]⟩,⟨2,6096,[1,2]⟩,6159,[5,1]⟩,
.shared ⟨⟨0,3002,[1,3,2,0]⟩,⟨2,2768,[1,2]⟩,⟨4,2768,[1,4]⟩,143,[2,4]⟩,
.plain 99624 [1,2,5],
.plain 98913 [2,3],
.plain 49761 [2,3],
.plain 98913 [2,3],
.plain 49761 [2,3],
.plain 106623 [5,7],
.plain 74337 [2,3],
.plain 37473 [2,3]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved12 : batch box12 plans12=true := by decide +kernel
def plans13 : List FilterPlan := [
.plain 74337 [2,3],
.plain 37473 [2,3],
.shared ⟨⟨0,15425,[0]⟩,⟨1,12367,[1]⟩,⟨2,13329,[2]⟩,14351,[4,2]⟩,
.shared ⟨⟨0,2753,[0]⟩,⟨3,7705,[3]⟩,⟨5,6911,[5]⟩,5375,[4,5]⟩,
.plain 13897 [1,0,5],
.plain 6857 [1,0,5],
.plain 6833 [2,3],
.plain 3529 [1,0,5],
.shared ⟨⟨0,6337,[0]⟩,⟨2,4625,[2]⟩,⟨5,6399,[5]⟩,271,[2,5]⟩,
.plain 3529 [1,0,5],
.plain 3505 [2,3],
.shared ⟨⟨0,577,[0]⟩,⟨1,1615,[1]⟩,⟨5,1791,[5]⟩,1535,[4,5]⟩,
.plain 2760 [1,8],
.plain 2760 [1,8],
.plain 2810 [1,8],
.shared ⟨⟨1,99,[1]⟩,⟨6,291,[6]⟩,⟨8,1023,[8]⟩,880,[1,1,6,1,6,1,6,1,6]⟩,
.plain 628 [1,8],
.shared ⟨⟨1,99,[1]⟩,⟨6,825,[6]⟩,⟨7,455,[7]⟩,881,[6,6,7,6,7,6,7,6,7]⟩,
.shared ⟨⟨0,358,[0]⟩,⟨1,99,[1]⟩,⟨6,290,[6]⟩,7,[1,6]⟩,
.plain 1167 [1,2],
.plain 8351 [1,3],
.plain 4255 [1,3],
.plain 4255 [1,3],
.plain 2207 [1,3]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved13 : batch box13 plans13=true := by decide +kernel
def plans14 : List FilterPlan := [
.plain 4255 [1,3],
.plain 2207 [1,3],
.plain 10576 [1,2],
.plain 5386 [0,6],
.plain 1360 [1,2],
.shared ⟨⟨0,1612,[5,0]⟩,⟨3,1187,[3]⟩,⟨5,1599,[5]⟩,95,[3,5]⟩,
.shared ⟨⟨1,848,[1]⟩,⟨2,337,[2]⟩,⟨3,611,[3]⟩,675,[4,3]⟩,
.plain 2888 [1,8],
.plain 2417 [0,1,8],
.shared ⟨⟨1,99,[1]⟩,⟨6,323,[6]⟩,⟨8,1023,[8]⟩,1009,[7,8,8,8,6,6,8,6,8,6,8,6,8]⟩,
.plain 628 [1,8],
.shared ⟨⟨1,99,[1]⟩,⟨6,841,[6]⟩,⟨7,423,[7]⟩,540,[6,7]⟩,
.shared ⟨⟨0,510,[0]⟩,⟨1,99,[1]⟩,⟨6,322,[6]⟩,7,[1,6]⟩,
.plain 2127 [1,3],
.plain 1103 [1,3],
.plain 4383 [1,2],
.plain 2335 [1,2],
.plain 2335 [1,2],
.plain 8604 [1,2],
.plain 1632 [1,3],
.plain 1632 [1,3],
.shared ⟨⟨0,1612,[5,0]⟩,⟨1,1680,[1]⟩,⟨2,1169,[2]⟩,1282,[4,2]⟩,
.shared ⟨⟨1,848,[1]⟩,⟨2,593,[2]⟩,⟨3,355,[3]⟩,657,[4,2]⟩,
.plain 2888 [1,8]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved14 : batch box14 plans14=true := by decide +kernel
def plans15 : List FilterPlan := [
.plain 2888 [1,8],
.plain 2888 [1,8],
.plain 840 [1,8],
.plain 1768 [8,1,3],
.plain 391 [3,5],
.plain 425 [3,8],
.plain 583 [2,5],
.plain 4905 [2,8],
.plain 1159 [2,5],
.plain 1577 [2,8],
.plain 1457 [0,1,8],
.plain 1457 [0,1,8],
.plain 30791 [1,7,8],
.plain 14040 [2,2,3,1,1,1,1,1,8,1,8,2,3,1,1,1,1,1,8,1,8,2,3,1,1,1,1,1,8,1,8,1,8,8,8,2,3,1,1,1,1,1,8,1,8,3,1,1,1,1,1,8,1,8,1,8,8,8],
.plain 22663 [2,3],
.plain 14471 [2,3],
.plain 30791 [1,7,8],
.plain 13021 [8,0,3,2,2,2,2,2,1,2,1,2,2,2,1,1,1,1,2,1,1,1,1,2,2,2,3,1,1,1,1,1,1,2,3,1,1,1,1,1,1,0,3,2,2,2,2,2,2,2,3,2,2,1,1,1,2,1,1,1,2,1,1,1,2,1,1,1,1,1,1,2,2,2,2,2,2,2,3,2,2,2,2,2,2,2],
.plain 30791 [1,7,8],
.plain 13021 [8,0,3,2,2,2,2,2,1,2,1,2,2,2,1,1,1,1,2,1,1,1,1,2,2,2,3,1,1,1,1,1,1,2,3,1,1,1,1,1,1,0,3,2,2,2,2,2,2,2,3,2,2,1,1,1,2,1,1,1,2,1,1,1,2,1,1,1,1,1,1,2,2,2,2,2,2,2,3,2,2,2,2,2,2,2],
.plain 30982 [0,2],
.plain 16360 [3,8,1,1,1,2,2,2,2,1,2,2,2,2,1,1,2,2,1,7,7,1,2,2,7,7,8,1,1,1,7,2,2,2,2,7,2,1,7,2,2,2,2,7,2,1,1,7,7,1,7,7,7,1,7,7,7,7,7,1,1,7,7,2,2,2,1,7,7,2,2,2,1,2,2,2,2,2,2,2,2,2,2,1,7,7,2,2,2,2,2,2,2,2,2,2,2,2,2],
.plain 28935 [2,3],
.plain 15617 [2,3]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved15 : batch box15 plans15=true := by decide +kernel
def plans16 : List FilterPlan := [
.plain 30982 [0,2],
.plain 16360 [3,8,1,1,1,2,2,2,2,1,2,2,2,2,1,1,2,2,1,7,7,1,2,2,7,7,8,1,1,1,7,2,2,2,2,7,2,1,7,2,2,2,2,7,2,1,1,7,7,1,7,7,7,1,7,7,7,7,7,1,1,7,7,2,2,2,1,7,7,2,2,2,1,2,2,2,2,2,2,2,2,2,2,1,7,7,2,2,2,2,2,2,2,2,2,2,2,2,2],
.plain 28934 [0,2],
.plain 11736 [3,2,2,2,1,1,1,2,1,1,1,8,1,1,2,2,2,2,1,2,2,2,2,2,2,8,2,2,2,2,2,2,2],
.plain 3224 [1,8],
.shared ⟨⟨1,1155,[1]⟩,⟨2,643,[2]⟩,⟨8,1215,[8]⟩,85,[2,8]⟩,
.plain 3224 [1,8],
.shared ⟨⟨1,1155,[1]⟩,⟨2,643,[2]⟩,⟨8,1215,[8]⟩,85,[2,8]⟩,
.plain 3802 [0,1,2,8],
.shared ⟨⟨1,1155,[1]⟩,⟨2,643,[2]⟩,⟨7,1863,[7]⟩,45,[2,7]⟩,
.plain 4081 [0,1,2,8],
.shared ⟨⟨1,291,[1]⟩,⟨2,1283,[2]⟩,⟨8,1460,[8,1,2]⟩,149,[2,8]⟩,
.plain 4639 [1,2],
.plain 2591 [1,2],
.plain 2591 [1,2],
.plain 2591 [1,2],
.plain 839 [2,5],
.plain 839 [2,5],
.plain 839 [2,5],
.plain 921 [2,8],
.plain 25103 [2,5],
.plain 19329 [2,5],
.plain 12911 [2,5],
.plain 28943 [2,5]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved16 : batch box16 plans16=true := by decide +kernel
def plans17 : List FilterPlan := [
.plain 31087 [2,5],
.plain 13691 [5,2,2,2],
.plain 31311 [2,4,5,5,5,5],
.plain 17135 [2,5],
.plain 14863 [2,5],
.plain 1351 [2,5],
.plain 1433 [2,8],
.plain 679 [2,5],
.shared ⟨⟨2,647,[2]⟩,⟨5,679,[2,5]⟩,⟨8,1983,[8]⟩,803,[4,5]⟩,
.plain 1351 [2,5],
.shared ⟨⟨2,1287,[2]⟩,⟨5,1351,[2,5]⟩,⟨8,1433,[2,8]⟩,1697,[4,2]⟩,
.plain 2207 [2,7],
.plain 2111 [2,3],
.plain 1087 [2,3],
.plain 865 [2,5],
.plain 319 [2,3],
.plain 575 [2,3],
.plain 319 [2,3],
.keep,
.keep,
.keep,
.plain 10544 [1,3],
.keep,
.keep]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved17 : batch box17 plans17=true := by decide +kernel
def plans18 : List FilterPlan := [
.keep,
.keep,
.plain 13548 [0,3,7,1,1,1,1,1,6,7,1,1,1],
.keep,
.plain 31031 [7,1,2,2,2,0,2,2,2,2,2,2,2,2,2],
.plain 16655 [2,3],
.plain 8463 [2,3],
.plain 26801 [2,3],
.plain 19905 [2,3],
.plain 13489 [2,3],
.plain 7054 [5,2,2,2,0,0,0,0,2,0,0,0,0,3,0,0,2,0,0,2,0,0,0,0,2,2,2,2,2,2,2,2],
.plain 10617 [2,3],
.plain 6641 [2,3,3,3],
.plain 10617 [2,3],
.plain 5318 [2,3,0,0,0,0,0],
.plain 5318 [2,3,0,0,0,0,0],
.plain 3012 [2,0,3],
.shared ⟨⟨0,3206,[2,0]⟩,⟨1,3271,[1]⟩,⟨3,3951,[3]⟩,3621,[7,1,3,0,1,3,0,1,0,0,0,0,0,0]⟩,
.plain 3207 [2,3],
.shared ⟨⟨0,3206,[2,0]⟩,⟨3,2638,[3]⟩,⟨3,2638,[3]⟩,3588,[0,3,3,3,3,3,3]⟩,
.shared ⟨⟨0,3206,[2,0]⟩,⟨3,3783,[2,3]⟩,⟨3,3783,[2,3]⟩,3718,[2,0,0,3,0,3,0,3,0,3]⟩,
.shared ⟨⟨0,3412,[0]⟩,⟨1,3344,[1]⟩,⟨2,3393,[2]⟩,15,[1,2]⟩,
.shared ⟨⟨1,3344,[1]⟩,⟨2,1345,[2]⟩,⟨7,3615,[7]⟩,168,[1,2]⟩,
.shared ⟨⟨0,3132,[0]⟩,⟨1,3344,[1]⟩,⟨2,3393,[2]⟩,3087,[1,1,2,2,2,1,2,2,2,1,2,2,2,2,2,2,1]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved18 : batch box18 plans18=true := by decide +kernel
def plans19 : List FilterPlan := [
.shared ⟨⟨1,3344,[1]⟩,⟨2,3393,[2]⟩,⟨7,3615,[7]⟩,168,[1,2]⟩,
.shared ⟨⟨0,2758,[2,0,0,0,0,0,0]⟩,⟨1,2656,[1]⟩,⟨2,3793,[2]⟩,11,[0,1]⟩,
.shared ⟨⟨0,4068,[2,0,3]⟩,⟨1,2656,[1]⟩,⟨2,2769,[2]⟩,3599,[1,1,2,2,2,1,2,2,2,1,2,2,2,2,2,2,1]⟩,
.shared ⟨⟨0,2758,[2,0,0,0,0,0,0]⟩,⟨1,2776,[2,1,1,1,1,1,1]⟩,⟨3,3032,[3,1,2,2,2,2,2,2]⟩,3860,[0,1,3,3,3,1,3,3,3]⟩,
.shared ⟨⟨0,2758,[2,0,0,0,0,0,0]⟩,⟨2,2689,[2]⟩,⟨3,3032,[3,1,2,2,2,2,2,2]⟩,135,[2,3]⟩,
.keep,
.plain 415 [2,3],
.plain 223 [2,3],
.keep,
.plain 16277 [2,5],
.plain 6496 [1,2],
.plain 12036 [2,5],
.plain 5473 [2,3],
.keep,
.plain 12225 [2,5],
.plain 5472 [1,2],
.shared ⟨⟨5,319,[5]⟩,⟨6,767,[6]⟩,⟨6,767,[6]⟩,939,[1,2,4,5,5,5]⟩,
.plain 791 [1,2],
.plain 407 [1,2],
.plain 671 [2,3],
.plain 351 [2,3],
.keep,
.plain 663 [1,2],
.plain 343 [1,2]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved19 : batch box19 plans19=true := by decide +kernel
def plans20 : List FilterPlan := [
.keep,
.plain 3313 [2,3],
.plain 3313 [2,3],
.plain 1777 [2,3],
.keep,
.shared ⟨⟨0,6094,[5,2,2,2,0,0,0,0,2,0,0,0,0,3,2,2,0,0,2,0,0,0,0,0,2,2,2,2,2,2,2,2]⟩,⟨2,5137,[2]⟩,⟨5,6113,[2,5]⟩,6399,[4,5]⟩,
.shared ⟨⟨1,2736,[1,2]⟩,⟨2,2577,[2]⟩,⟨3,2801,[2,3]⟩,3089,[4,2]⟩,
.plain 3103 [1,2],
.plain 3103 [1,2],
.plain 7505 [2,6],
.plain 5151 [1,2],
.plain 15700 [1,2],
.plain 5151 [1,2],
.plain 15906 [4,8],
.plain 8665 [2,4],
.plain 10076 [1,2],
.plain 16018 [3,7],
.plain 6912 [4,6],
.plain 4215 [2,4],
.plain 5335 [1,4],
.plain 831 [2,4],
.plain 831 [2,4],
.plain 831 [2,4],
.plain 17232 [1,4]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved20 : batch box20 plans20=true := by decide +kernel
def plans21 : List FilterPlan := [
.plain 32523 [1,3,4,4,6,2,6,4,6,2,6,2,6,6,6,0,0],
.plain 25424 [1,4],
.plain 16552 [1,4],
.plain 29520 [1,2,4,4,4,4,4,4,4],
.plain 3199 [4,6],
.plain 1256 [1,6],
.shared ⟨⟨1,3178,[1]⟩,⟨3,3075,[3]⟩,⟨6,2863,[6]⟩,149,[3,6]⟩,
.shared ⟨⟨0,2172,[0]⟩,⟨1,3143,[1]⟩,⟨3,3079,[3]⟩,2063,[1,3,3,3,3]⟩,
.shared ⟨⟨0,1610,[0]⟩,⟨1,583,[1]⟩,⟨3,1895,[3]⟩,15,[1,3]⟩,
.shared ⟨⟨0,1464,[0]⟩,⟨1,2339,[1]⟩,⟨3,2307,[3]⟩,2079,[0,3,3,3]⟩,
.shared ⟨⟨0,1020,[0]⟩,⟨1,2631,[1]⟩,⟨3,2567,[3]⟩,2059,[0,1,1,1]⟩,
.shared ⟨⟨0,378,[0]⟩,⟨1,1095,[1]⟩,⟨3,1287,[3]⟩,15,[1,3]⟩,
.plain 3176 [1,4],
.plain 3280 [1,4],
.plain 2303 [5,6],
.plain 2249 [0,1,5],
.plain 2571 [1,3],
.plain 2191 [1,3],
.plain 2860 [1,3],
.plain 2191 [1,3],
.plain 5135 [1,3],
.plain 4904 [1,3],
.plain 3475 [1,3],
.plain 2509 [1,4]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved21 : batch box21 plans21=true := by decide +kernel
def plans22 : List FilterPlan := [
.plain 8616 [1,5],
.plain 8616 [1,5],
.plain 1663 [5,6],
.plain 724 [1,6],
.shared ⟨⟨1,1091,[1]⟩,⟨4,1059,[4]⟩,⟨5,1151,[5]⟩,141,[4,5]⟩,
.shared ⟨⟨0,98,[0]⟩,⟨1,579,[1]⟩,⟨4,547,[4]⟩,31,[0,4]⟩,
.plain 431 [3,5],
.plain 1704 [1,5],
.plain 383 [2,6],
.plain 335 [1,2],
.plain 3728 [1,8],
.shared ⟨⟨1,199,[1]⟩,⟨7,399,[7]⟩,⟨8,1023,[8]⟩,495,[8,8,7,8,7,8,7,8,7]⟩,
.plain 752 [1,8],
.shared ⟨⟨0,378,[0]⟩,⟨1,199,[1]⟩,⟨7,399,[7]⟩,23,[1,7]⟩,
.shared ⟨⟨0,380,[0]⟩,⟨1,199,[1]⟩,⟨7,431,[7]⟩,23,[1,7]⟩,
.plain 10271 [1,2],
.plain 6175 [1,2],
.plain 3103 [1,2],
.plain 703 [2,6],
.plain 703 [2,6],
.plain 831 [2,8],
.plain 703 [2,6],
.plain 703 [2,6],
.plain 703 [2,6]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved22 : batch box22 plans22=true := by decide +kernel
def plans23 : List FilterPlan := [
.plain 831 [2,8],
.plain 831 [2,8],
.plain 3728 [1,8],
.plain 3728 [1,8],
.plain 3728 [1,8],
.plain 1167 [2,5],
.plain 5713 [2,8],
.plain 7280 [2,8],
.plain 2319 [2,5],
.plain 2609 [2,6],
.plain 7249 [2,8],
.shared ⟨⟨1,1287,[1]⟩,⟨2,775,[2]⟩,⟨8,1407,[8]⟩,169,[2,8]⟩,
.plain 1985 [2,6],
.shared ⟨⟨1,1287,[1]⟩,⟨2,775,[2]⟩,⟨6,847,[6]⟩,89,[2,6]⟩,
.shared ⟨⟨0,1788,[0]⟩,⟨1,1287,[1]⟩,⟨2,775,[2]⟩,15,[1,2]⟩,
.plain 4037 [2,6],
.shared ⟨⟨0,1532,[0]⟩,⟨1,583,[1]⟩,⟨2,1543,[2]⟩,15,[1,2]⟩,
.plain 14707 [3,8],
.plain 3777 [2,3],
.plain 12904 [3,8],
.plain 4401 [2,3],
.plain 12243 [3,5],
.plain 4401 [2,3],
.plain 13170 [1,7]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved23 : batch box23 plans23=true := by decide +kernel
def plans24 : List FilterPlan := [
.plain 4223 [2,3],
.plain 6547 [2,5],
.plain 2175 [2,3],
.plain 2639 [1,2],
.plain 1151 [2,3],
.plain 2639 [1,2],
.plain 1151 [2,3],
.plain 10633 [1,7],
.plain 6537 [1,7],
.plain 6448 [1,3],
.plain 6448 [1,3],
.plain 831 [2,3],
.plain 447 [2,3],
.plain 831 [2,3],
.plain 447 [2,3],
.plain 831 [2,3],
.plain 447 [2,3],
.plain 20591 [3,6],
.plain 10351 [3,6],
.plain 31817 [0,2,1,3,3],
.plain 20657 [2,3],
.plain 10417 [2,3],
.plain 8344 [2,3],
.plain 31024 [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved24 : batch box24 plans24=true := by decide +kernel
def plans25 : List FilterPlan := [
.plain 6448 [2,3,3,3,3],
.plain 4047 [3,6],
.plain 3521 [2,6],
.plain 4052 [2,6],
.shared ⟨⟨1,3587,[1]⟩,⟨2,1569,[2]⟩,⟨6,3471,[6]⟩,85,[2,6]⟩,
.shared ⟨⟨0,3132,[0]⟩,⟨1,3591,[1]⟩,⟨2,3591,[2]⟩,3087,[1,1,2,2,2,1,2,2,2,1,2,2,2,2,2,2,1]⟩,
.shared ⟨⟨1,3587,[1]⟩,⟨2,3587,[2]⟩,⟨6,3215,[6]⟩,3587,[0,6,2,1,1,1,2,2,2,1,1,1,2,2,6,1,2,1,2,6,2,1,2,1]⟩,
.shared ⟨⟨0,3580,[0]⟩,⟨1,3591,[1]⟩,⟨2,3591,[2]⟩,3087,[1,1,2,2,2,1,2,2,2,1,2,2,2,2,2,2,1]⟩,
.shared ⟨⟨0,2744,[0]⟩,⟨1,3107,[1]⟩,⟨2,3075,[2]⟩,3103,[0,0,2,2,0,2,2,0,2,2,2,2,0]⟩,
.shared ⟨⟨0,2556,[0]⟩,⟨1,3143,[1]⟩,⟨2,3079,[2]⟩,3087,[1,1,2,2,2,1,2,2,2,1,2,2,2,2,2,2]⟩,
.shared ⟨⟨0,2812,[0]⟩,⟨1,3107,[1]⟩,⟨2,3331,[2]⟩,3103,[0,0,2,2,0,2,2,0,2,2,2,2,0]⟩,
.shared ⟨⟨0,2556,[0]⟩,⟨1,3143,[1]⟩,⟨2,3591,[2]⟩,2063,[1,2,2,2,2]⟩,
.plain 3161 [2,3],
.plain 1625 [2,3],
.plain 3249 [2,3],
.plain 1713 [2,3],
.plain 2195 [1,2],
.plain 2195 [1,2],
.plain 2187 [0,1],
.plain 2187 [0,1],
.plain 2443 [0,1],
.plain 2443 [0,1],
.shared ⟨⟨0,97,[0]⟩,⟨1,99,[1]⟩,⟨7,1319,[7]⟩,31,[0,7]⟩,
.shared ⟨⟨0,97,[0]⟩,⟨1,99,[1]⟩,⟨7,295,[7]⟩,31,[0,7]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved25 : batch box25 plans25=true := by decide +kernel
def plans26 : List FilterPlan := [
.plain 107 [0,1],
.plain 107 [0,1],
.plain 107 [0,1],
.plain 107 [0,1],
.plain 8271 [1,3],
.plain 4175 [1,3],
.plain 8271 [1,3],
.plain 4175 [1,3],
.plain 101 [0,7],
.plain 101 [0,7],
.plain 101 [0,7],
.plain 101 [0,7],
.plain 101 [0,7],
.plain 101 [0,7],
.plain 463 [1,2],
.plain 2211 [1,2],
.plain 2275 [1,8,2,2,2],
.plain 2699 [0,1],
.plain 2699 [0,1],
.shared ⟨⟨0,97,[0]⟩,⟨1,99,[1]⟩,⟨7,1351,[7]⟩,31,[0,7]⟩,
.shared ⟨⟨0,97,[0]⟩,⟨1,99,[1]⟩,⟨7,327,[7]⟩,31,[0,7]⟩,
.plain 107 [0,1],
.plain 107 [0,1],
.plain 107 [0,1]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved26 : batch box26 plans26=true := by decide +kernel
def plans27 : List FilterPlan := [
.plain 107 [0,1],
.plain 4239 [1,2],
.plain 4239 [1,2],
.plain 165 [0,7],
.plain 165 [0,7],
.plain 165 [0,7],
.plain 463 [1,2],
.plain 16320 [2,8,8,6,6,6,6,6,6,6,6,6,6,8,6,6,6,6,6,6,6,6,6,6,8,6,6,6,6,6,6,6,6,6,6,8,8,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,8,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,8,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,8,8,8],
.plain 2753 [2,6],
.keep,
.plain 2753 [2,6],
.plain 15385 [8,1,6,6,6,7,6,6],
.plain 2755 [3,6],
.keep,
.plain 2755 [3,6],
.plain 15385 [8,1,6,6,6,7,6,6],
.plain 2753 [2,6],
.keep,
.plain 3797 [2,6],
.plain 18503 [1,3],
.plain 16141 [1,3],
.plain 2119 [1,3],
.plain 7239 [1,3],
.plain 15385 [8,1,6,6,6,7,6,6]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved27 : batch box27 plans27=true := by decide +kernel
def plans28 : List FilterPlan := [
.plain 2753 [2,6],
.keep,
.plain 2753 [2,6],
.plain 2571 [0,1],
.plain 2571 [0,1],
.plain 2571 [0,1],
.plain 2571 [0,1],
.plain 2207 [2,8],
.plain 2111 [2,3],
.plain 1087 [2,3],
.plain 2401 [2,5],
.plain 1087 [2,3],
.plain 2111 [2,3],
.plain 1087 [2,3],
.plain 13056 [2,8],
.plain 12447 [2,2,3,0,0,0,1,1,0,0,1,2,3,0,0,0,1,1,0,0,1,3,1,1,0,0,1,1,1,1,1,0,0,0,2,3,0,0,0,1,1,0,0,1,2,3,1,1,0,0,1,1,1,1,1,0,0,0],
.plain 30855 [2,3],
.plain 12423 [2,3],
.plain 13056 [2,8],
.plain 15499 [0,1,2,2,2,1,3,2,2,2,2,2,2,3],
.plain 32752 [2,2,3,1,1,6,6,6,1,6,6,6,1,6,6,6,1,1,6,6,6,1,1,6,6,6,2,3,1,1,6,6,6,1,6,6,6,1,6,6,6,1,1,6,6,6,1,1,6,6,6,2,3,1,1,6,6,6,1,6,6,6,1,6,6,6,1,1,6,6,6,1,1,6,6,6],
.plain 12447 [3,0,0,1,2,2,0,1,2,2,2,2,0,1,2,2,2,2,0,1,2,2,1,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,1,1,1],
.plain 29071 [8,3,1,2,2,2,2,2,1,2,2,0,0,2,0,0,2,2,2],
.plain 14731 [3,0,1,2,2,1,2,2,2,2,0,1,2,2,1,2,2,2]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved28 : batch box28 plans28=true := by decide +kernel
def plans29 : List FilterPlan := [
.plain 8455 [2,3],
.plain 8455 [2,3],
.plain 26271 [6,8],
.plain 14731 [0,1,2,2,2,1,3,2,2,2,2,2,2,3],
.plain 26271 [6,8],
.plain 14751 [2,2,0,0,1,0,0,1,2,0,0,1,0,0,1,0,0,1,1,0,1,1,1,1,0,1,1,1,1,0,1,1,2,0,0,1,0,0,1,2,0,0,1,1,0,1,1,1,1,0,1,1,1,1,0,1,1],
.shared ⟨⟨0,2177,[0]⟩,⟨1,2691,[1]⟩,⟨2,643,[2]⟩,31,[0,2]⟩,
.shared ⟨⟨0,1153,[0]⟩,⟨1,1155,[1]⟩,⟨2,643,[2]⟩,31,[0,2]⟩,
.plain 1761 [2,6],
.shared ⟨⟨0,1153,[0]⟩,⟨1,1155,[1]⟩,⟨2,643,[2]⟩,31,[0,2]⟩,
.shared ⟨⟨0,2177,[0]⟩,⟨1,2179,[1]⟩,⟨2,643,[2]⟩,31,[0,2]⟩,
.shared ⟨⟨0,1153,[0]⟩,⟨1,1155,[1]⟩,⟨2,643,[2]⟩,31,[0,2]⟩,
.plain 4033 [2,6],
.shared ⟨⟨1,291,[1]⟩,⟨2,1283,[2]⟩,⟨6,1351,[6]⟩,77,[2,6]⟩,
.plain 4167 [2,3],
.plain 2119 [2,3],
.plain 13151 [5,8],
.plain 8327 [2,3],
.plain 4231 [2,3],
.plain 16241 [2,5,5,5],
.plain 8327 [2,3],
.plain 4231 [2,3],
.plain 11463 [5,6],
.plain 4255 [2,6]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved29 : batch box29 plans29=true := by decide +kernel
def plans30 : List FilterPlan := [
.plain 8545 [2,5],
.plain 4135 [1,2],
.plain 4255 [2,6],
.plain 2207 [2,6],
.keep,
.plain 4235 [1,2],
.plain 4449 [2,5],
.plain 2343 [1,2],
.plain 4449 [2,5],
.plain 2343 [1,2],
.plain 4367 [1,2],
.plain 4367 [1,2],
.plain 2319 [1,2],
.plain 5391 [1,2],
.plain 2319 [1,2],
.plain 2319 [1,2],
.keep,
.plain 415 [2,3],
.plain 223 [2,3],
.plain 799 [2,3],
.plain 415 [2,3],
.shared ⟨⟨5,831,[5]⟩,⟨7,767,[7]⟩,⟨7,767,[7]⟩,939,[1,2,4,5,5,5]⟩,
.plain 791 [1,2],
.plain 407 [1,2]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved30 : batch box30 plans30=true := by decide +kernel
def plans31 : List FilterPlan := [
.keep,
.plain 791 [1,2],
.plain 407 [1,2],
.plain 30863 [5,4,1,2,2,2,2,2,2],
.plain 21920 [2,5],
.plain 12213 [2,5],
.plain 25375 [5,6],
.plain 27855 [5,6],
.plain 14084 [2,5],
.plain 32419 [1,2,4,0,3,5,5,5,3,5,5,5],
.plain 8901 [2,5],
.plain 15233 [2,5],
.plain 32075 [4,1,0,2,2,2,0,2,2,2,2,3,5,5,5],
.plain 24767 [2,2,0,3,2,0,3,2,0,3],
.plain 14261 [5,2,2,2],
.plain 1393 [2,5],
.shared ⟨⟨0,577,[0]⟩,⟨2,1091,[2]⟩,⟨5,1393,[2,5]⟩,1279,[4,5]⟩,
.plain 1229 [2,6],
.plain 1229 [2,6],
.plain 881 [2,5],
.shared ⟨⟨0,1917,[0]⟩,⟨2,579,[2]⟩,⟨5,881,[2,5]⟩,767,[4,5]⟩,
.plain 2040 [2,5],
.shared ⟨⟨2,1155,[2]⟩,⟨5,2033,[2,5]⟩,⟨6,1229,[2,6]⟩,615,[5,6]⟩,
.plain 3151 [3,0,2,2,2,2,2,2]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved31 : batch box31 plans31=true := by decide +kernel
def plans32 : List FilterPlan := [
.plain 1625 [2,3],
.plain 838 [2,3],
.shared ⟨⟨2,3079,[2]⟩,⟨3,3599,[3]⟩,⟨5,3327,[5]⟩,451,[3,5]⟩,
.plain 3521 [2,5],
.plain 1631 [1,2,2,2,3,2,2,2,2,2,2,2,2,2]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem proved32 : batch box32 plans32=true := by decide +kernel
end Group4.L124536
namespace Group4.L124536
open Group4LMeta124412 Group4.L124412.Finite Group4.L124412.CutCheck
theorem Realization.last35 {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K:Realization S) (lim:S.excess≤6) :
    (K.matching,K.numbered.actualGraph,K.numbered.unbranchMask)∈lastCases := by
  let q := (K.matching,K.numbered.actualGraph,K.numbered.unbranchMask)
  have known : q∈sixCases:=K.bounded_182 lim
  have join {a b : List (Matching×Graph×Nat)} (l:∀ q∈a,∃ cut, FilterPlan.check q cut=true)
      (r:∀ q∈b,∃ cut, FilterPlan.check q cut=true) : ∀ q∈a++b,∃ cut, FilterPlan.check q cut=true :=
      fun q h=>(List.mem_append.mp h).elim (l q) (r q)
  have tested : ∃ cut,FilterPlan.check q cut=true :=
    (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (fun _ h=>batchUse proved0 h) (fun _ h=>batchUse proved1 h)) (fun _ h=>batchUse proved2 h)) (fun _ h=>batchUse proved3 h)) (fun _ h=>batchUse proved4 h)) (fun _ h=>batchUse proved5 h)) (fun _ h=>batchUse proved6 h)) (fun _ h=>batchUse proved7 h)) (fun _ h=>batchUse proved8 h)) (fun _ h=>batchUse proved9 h)) (fun _ h=>batchUse proved10 h)) (fun _ h=>batchUse proved11 h)) (fun _ h=>batchUse proved12 h)) (fun _ h=>batchUse proved13 h)) (fun _ h=>batchUse proved14 h)) (fun _ h=>batchUse proved15 h)) (fun _ h=>batchUse proved16 h)) (fun _ h=>batchUse proved17 h)) (fun _ h=>batchUse proved18 h)) (fun _ h=>batchUse proved19 h)) (fun _ h=>batchUse proved20 h)) (fun _ h=>batchUse proved21 h)) (fun _ h=>batchUse proved22 h)) (fun _ h=>batchUse proved23 h)) (fun _ h=>batchUse proved24 h)) (fun _ h=>batchUse proved25 h)) (fun _ h=>batchUse proved26 h)) (fun _ h=>batchUse proved27 h)) (fun _ h=>batchUse proved28 h)) (fun _ h=>batchUse proved29 h)) (fun _ h=>batchUse proved30 h)) (fun _ h=>batchUse proved31 h)) (fun _ h=>batchUse proved32 h)) q known
  obtain ⟨p,checked⟩:=tested
  cases p with
  | keep=>exact of_decide_eq_true checked
  | shared cert=>exact False.elim (cert.reject K.numbered lim checked)
  | plain choice trace=>
    obtain ⟨M,good⟩:=numbered_has_cut_model K.numbered lim
    exact False.elim (budgetCut_sound checked M good)
end Group4.L124536
namespace Group4.L124536.Trim
open Group4LMeta124412 Relation
theorem orPathComparable {N} (D : OrderedCircuit N) {x a : Fin N} (p : D.orPath x a)
    {b : Fin N} (s : D.orPath x b) : D.orPath a b ∨ D.orPath b a := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact Or.inl s
  | @head x t h tail ih =>
    rcases s.cases_head with e|⟨v,hv,rest⟩
    · subst b; exact Or.inr (tail.head h)
    · obtain rfl:=D.successor_eq h hv
      exact ih rest
theorem soleParent {N} {D : OrderedCircuit N} (S : D.Sparse) {x g a b : Fin N}
    (ix : x∈D.input) (u : ¬S.Branch x) (ha : a∈D.parents g) (hb : b∈D.parents g)
    (ne : a≠b) : ¬(D.value {x} a=true ∧ D.value {x} b=true) := by
  rintro ⟨aa,bb⟩
  obtain ⟨out,exit⟩:=S.find_and_exit ix u
  have no {p q} (hp : p∈D.parents g) (hq : q∈D.parents g) (diff : p≠q) : ¬D.orPath p q := by
    intro pq
    rcases pq.cases_head with eq|⟨v,step,tail⟩
    · exact diff eq
    · have e:=D.unique_user step.1 hp
      exact (not_lt_of_ge (D.path_le tail)) (e ▸ D.earlier hq)
  rcases orPathComparable D ((D.unbranch_singleton ix exit a).mp aa)
    ((D.unbranch_singleton ix exit b).mp bb) with h|h
  · exact no ha hb ne h
  · exact no hb ha ne.symm h

theorem onlyGate {N} {D : OrderedCircuit N} (S : D.Sparse) {x : Fin N} (ix : x∈D.input)
    (u : ¬S.Branch x) : ∃ e : Fin N, ∀ w, D.isOr w=false →
      ∀ a ∈ D.parents w, D.value {x} a=true → w=e := by
  obtain ⟨out,exit⟩:=S.find_and_exit ix u
  refine ⟨out,?_⟩
  intro w gate a ha aa
  have path := (D.unbranch_singleton ix exit a).mp aa
  rcases D.end_or_follow (D.end_spec x) a path with done|⟨z,zp⟩
  · subst a
    exact D.unique_user exit.1 ha
  · have eq:=D.unique_user zp.1 ha
    exact (Bool.false_ne_true (gate.symm.trans (eq ▸ zp.2))).elim
end Group4.L124536.Trim
namespace Group4LMeta124412.OrderedCircuit.Sparse
open Finset
open scoped BigOperators
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
def Reads (_S : D.Sparse) (x w : Fin N) := D.isOr w=false ∧ ∃ p∈D.parents w,D.value {x} p=true

theorem readBudget {x : Fin N} (hx : x∈D.input) (F : Finset (Fin N))
    (each : ∀ w∈F,S.Reads x w) : F.card≤1+S.activeExcess x := by
  classical
  let A:=S.active x
  let f (w : Fin N):=(D.parents w∩A).card
  have xin : x∈A:=S.active_eq.mpr (by simp [D.inputValue _ _ hx])
  have one (w : Fin N) (hw:w∈A.erase x) : 1≤f w :=
    card_pos.mpr (S.active_parent hx w (mem_of_mem_erase hw) (ne_of_mem_erase hw))
  have other (w : Fin N) (hw:w∈F) : 1≤f w := by
    obtain ⟨_,p,hp,yes⟩:=each w hw
    exact card_pos.mpr ⟨p,mem_inter.mpr ⟨hp,S.active_eq.mpr yes⟩⟩
  have double (w : Fin N) (a:w∈A.erase x) (b:w∈F) : 2≤f w := by
    have on:=S.active_eq.mp (mem_of_mem_erase a)
    obtain ⟨op,p,hp,_⟩:=each w b
    have non : w∉D.input := by intro iw; simpa [D.inputParents _ iw] using hp
    have all : D.parents w ⊆ A := by
      rw [D.gateValue _ _ non] at on
      exact fun p hp=>S.active_eq.mpr ((by simpa [op] using on : ∀ p∈D.parents w,D.value {x} p=true) p hp)
    simp [f,inter_eq_left.mpr all,D.parentsCard _ non]
  have charge : ∀ w : Fin N, (if w∈A.erase x then 1 else 0)+(if w∈F then 1 else 0)≤f w := by
    intro w
    by_cases ha:w∈A.erase x <;> by_cases hb:w∈F
    · simpa [ha,hb] using double w ha hb
    · simpa [ha,hb] using one w ha
    · simpa [ha,hb] using other w hb
    · simp [ha,hb]
  have tot : (∑ w : Fin N,f w) = S.activeExcess x + A.card := by
    change (∑ w : Fin N,(D.parents w∩A).card)=_+_
    rw [← sum_uses D.parents A]
    change (∑ w ∈ A,D.outdeg w)=(∑ w ∈ A,(D.outdeg w-1))+A.card
    rw [card_eq_sum_ones A, ← sum_add_distrib]
    exact sum_congr rfl fun w hw=>(Nat.sub_add_cancel (S.active_used hx hw)).symm
  have fold:=Finset.sum_le_sum (s:=(univ:Finset (Fin N))) (fun w _=>charge w)
  rw [sum_add_distrib,tot] at fold
  have cardScore (B : Finset (Fin N)) : (∑ w : Fin N, if w∈B then 1 else 0)=B.card := by simp
  rw [cardScore,cardScore,card_erase_of_mem xin] at fold
  have pos : 0<A.card:=card_pos.mpr ⟨x,xin⟩
  omega
end Group4LMeta124412.OrderedCircuit.Sparse
namespace Group4LMeta124412.OrderedCircuit.Sparse
open Finset
open scoped BigOperators
theorem activeSpend {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (x : Fin N) (T : Finset (Fin N))
    (ht:∀w∈T,2≤D.outdeg w) : S.activeExcess x≤(S.active x∩T).card+(S.excess-T.card) := by
  classical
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
  have ss:=split (S.active x)
  change S.activeExcess x = _ at ss
  omega
end Group4LMeta124412.OrderedCircuit.Sparse

namespace Group4.L124536.Surplus
open Group4LMeta124412 Group4.L124412.Finite Group4.L124412.CutCheck Finset
theorem strongCapacity {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n) (lim : S.excess≤6)
    (v : Fin n) (G : Finset (Fin N)) (all : ∀w∈G,S.Reads (Q.classWire v) w) :
    G.card≤rootCap n 6 Q.actualGraph Q.unbranchMask v.val := by
  classical
  by_cases h: Q.unbranchMask.testBit v.val=true
  · obtain ⟨w,only⟩:=Trim.onlyGate S (Q.classWire_raw v) ((Q.unbranch_mask_bit v).mp h)
    have s : G ⊆ {w} := by
      intro z hz
      obtain ⟨op,p,hp,pv⟩:=all z hz
      exact mem_singleton.mpr (only z op p hp pv)
    simpa [rootCap,h] using card_le_card s
  · obtain ⟨T,card,big,score⟩:=branchSet Q
    have cost:=S.activeSpend (Q.classWire v) T big
    have got:=S.readBudget (Q.classWire_raw v) G all
    have sc:=score v
    simp only [rootCap,h,Bool.false_eq_true,ite_false]
    omega
end Group4.L124536.Surplus
namespace Group4.L124536.Anchor
open Group4LMeta124412 Finset
structure Physical {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n) where
  gate : Fin N
  l : Fin N
  r : Fin N
  left : Nat
  right : Nat
  op : D.isOr gate=false
  pl : l∈D.parents gate
  pr : r∈D.parents gate
  diff : l≠r
  sl : ∀ i:Fin n,D.value {Q.classWire i} l=left.testBit i.val
  sr : ∀ i:Fin n,D.value {Q.classWire i} r=right.testBit i.val
def Physical.label {N n} {D : OrderedCircuit N} {S : D.Sparse} {Q : Numbered S n} (a : Physical Q) :=
  (a.left,a.right)
def Exhausts {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n) (bs : List (Physical Q)) : Prop :=
  ∀ w, (∃ i:Fin n, S.Reads (Q.classWire i) w) → w∈bs.map Physical.gate
def Marked {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n) : Prop :=
  ∀ w, 2≤D.outdeg w → ∃ v:Fin n,Q.unbranchMask.testBit v.val=false ∧ D.value {Q.classWire v} w=true
end Group4.L124536.Anchor
namespace Group4.L124536.Anchor
open Group4LMeta124412 Group4.L124412.Finite Group4.L124412.CutCheck Finset
private theorem count_mask (n : Nat) (p : Nat → Bool) :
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

theorem markAll {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n) (lim:S.excess≤6)
    (ct:rootBranchCount n Q.unbranchMask=6) : Marked Q := by
  classical
  let B:Finset (Fin n):=univ.filter (fun i=>!Q.unbranchMask.testBit i.val=true)
  let ending (i:Fin n):=D.endWire (Q.classWire i)
  let T:=B.image ending
  have size:T.card=6 := by
    change (B.image ending).card=6
    rw [card_image_of_injective _ (show Function.Injective ending from Q.classWire_end_injective)]
    exact (count_mask n (fun i=>!Q.unbranchMask.testBit i)).symm.trans ct
  have branches : ∀ q∈T,2≤D.outdeg q := by
    intro q hq
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
    have neg : !Q.unbranchMask.testBit i.val=true:=(mem_filter.mp hi).2
    have exist : S.Branch (Q.classWire i) := by
      by_contra no
      rw [(Q.unbranch_mask_bit i).mpr no] at neg; contradiction
    exact exist
  intro w hw
  have existsEnd : w∈T := by
    by_contra ne
    let U:=insert w T
    have read : ∀ i∈U,1≤D.outdeg i-1 := by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · omega
      · have := branches i hi; omega
    have lower:=sum_le_sum (s:=U) read
    have upper := sum_le_sum_of_subset (f:=fun i=>D.outdeg i-1) (subset_univ U)
    change _≤S.excess at upper
    have lo : U.card≤S.excess := by simpa using lower.trans upper
    dsimp only [U] at lo
    rw [card_insert_of_notMem ne,size] at lo; omega
  obtain ⟨i,hi,rfl⟩:=mem_image.mp existsEnd
  have off : !Q.unbranchMask.testBit i.val=true:=(mem_filter.mp hi).2
  exact ⟨i,by simpa using off,S.own_end (Q.classWire_raw i)⟩
end Group4.L124536.Anchor
namespace Group4.L124536.Surplus
open Group4LMeta124412 Group4.L124412.Finite Group4.L124412.CutCheck Finset
theorem markFive {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n) (lim : S.excess≤6)
    (ct : rootBranchCount n Q.unbranchMask=5) (x : Fin n) (off : Q.unbranchMask.testBit x.val=false)
    (sat : rootCap n 6 Q.actualGraph Q.unbranchMask x.val ≤ (leaving D.parents (S.active (Q.classWire x))).card) :
    Anchor.Marked Q := by
  classical
  obtain ⟨T,marked,card,each,points⟩:=markedBranchSet Q
  have size : T.card=5:=card.trans ct
  have enough : (S.active (Q.classWire x)∩T).card+2 ≤ (leaving D.parents (S.active (Q.classWire x))).card := by
    have pp:=points x
    simp [rootCap,off,ct] at sat
    omega
  intro w hw
  by_cases hin : w∈T
  · exact marked w hin
  · refine ⟨x,off,S.active_eq.mp ?_⟩
    by_contra outside
    let U:=insert w T
    have all (p:Fin N) (hp:p∈U) : 2≤D.outdeg p := by
      rcases mem_insert.mp hp with rfl|hp
      · exact hw
      · exact each p hp
    have b:=S.boundary_le_branch_excess (Q.classWire_raw x) U all
    have same : S.active (Q.classWire x)∩U=S.active (Q.classWire x)∩T := by
      ext z
      by_cases eq : z=w
      · subst z; simp [outside]
      · simp [U,eq]
    rw [same,show U.card=6 by dsimp [U]; rw [card_insert_of_notMem hin,size]] at b
    omega
end Group4.L124536.Surplus
namespace Group4.L124536.Anchor
open Group4LMeta124412 Group4.L124412.Finite Group4.L124412.CutCheck OrderedCircuit Finset

abbrev Label := Nat × Nat

def Label.touchAt (a : Label) (v : Nat) : Bool := (a.1 ||| a.2).testBit v

def Label.sideAt (a : Label) (o : Bool) (v : Nat) : Bool :=
  if o then a.2.testBit v && !a.1.testBit v else a.1.testBit v && !a.2.testBit v

def Label.paints (n : Nat) (c : Cut) (a : Label) (o : Bool) : Prop :=
  ∀ i : Fin n, (c.posA.testBit i.val = true → a.sideAt o i.val = true) ∧
    (c.posB.testBit i.val = true → a.sideAt (!o) i.val = true) ∧
    (c.negA.testBit i.val = true → a.sideAt o i.val = false) ∧
    (c.negB.testBit i.val = true → a.sideAt (!o) i.val = false)

structure Admitted (n : Nat) (cap : List Nat) (board : List Cut) (labels : List Label) : Prop where
  nonempty : ∀ a∈labels, ∃ i : Fin n, a.touchAt i.val = true
  narrow : ∀ a∈labels, ∀ j, n≤j → a.1.testBit j=false ∧ a.2.testBit j=false
  budget : ∀ i : Fin n, (labels.filter (fun a=>a.touchAt i.val)).length ≤ cap.getD i.val 0
  covers : ∀ c∈board, ∃ a∈labels, ∃ o, Label.paints n c a o

private theorem labelRead {N n} {D : OrderedCircuit N} {S : D.Sparse} {Q : Numbered S n}
    (b : Physical Q) (i : Fin n) : Label.touchAt b.label i.val=true ↔ S.Reads (Q.classWire i) b.gate := by
  simp only [Physical.label,Label.touchAt,Nat.testBit_or,Bool.or_eq_true,←b.sl,←b.sr]
  constructor
  · rintro (hl|hr)
    · exact ⟨b.op,b.l,b.pl,hl⟩
    · exact ⟨b.op,b.r,b.pr,hr⟩
  · rintro ⟨_,p,hp,hv⟩
    rw [parent_pair_of_card b.pl b.pr b.diff,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact Or.inl hv
    · exact Or.inr hv

private theorem eqSide {N n} {D : OrderedCircuit N} {S : D.Sparse} {Q : Numbered S n}
    (b : Physical Q) (i : Fin n) (o : Bool) :
    Label.sideAt b.label o i.val=actualSide S Q.classWire b.gate.val i.val
      (if o then wireColor D b.gate b.r else wireColor D b.gate b.l) := by
  have gen (p q : Fin N) (hp:p∈D.parents b.gate) (hq:q∈D.parents b.gate) (ne:p≠q) :
      (D.value {Q.classWire i} p && !D.value {Q.classWire i} q)=
      actualSide S Q.classWire b.gate.val i.val (wireColor D b.gate p) := by
    apply Bool.eq_iff_iff.mpr
    rw [actualSide_iff]
    constructor
    · intro h
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      refine ⟨p,⟨b.op,hp,h.1,?_⟩,rfl⟩
      intro s hs ns
      rw [parent_pair_of_card hp hq ne,mem_insert,mem_singleton] at hs
      exact (hs.resolve_left ns) ▸ h.2
    · rintro ⟨s,⟨_,hs,on,off⟩,color⟩
      rw [parent_pair_of_card hp hq ne,mem_insert,mem_singleton] at hs
      rcases hs with rfl|rfl
      · simp [on,off q hq ne.symm]
      · have bad:=wireColor_other hp hq ne
        rw [color] at bad
        cases he:wireColor D b.gate p <;> simp [he] at bad
  cases o <;> simp only [Label.sideAt,Physical.label,Bool.false_eq_true,ite_false,ite_true,←b.sl,←b.sr]
  · exact gen b.l b.r b.pl b.pr b.diff
  · exact gen b.r b.l b.pr b.pl b.diff.symm

theorem allSlotsOrdered {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n) (lim : S.excess≤6)
    (board : List Cut) (feas : Feasible (Surplus.model Q lim) board)
    (pick : ∀ c∈board,∃ i:Fin n, c.posA.testBit i.val=true) :
    ∃ bs : List (Physical Q), (bs.map Physical.gate).Nodup ∧ Exhausts Q bs ∧ (∀ b∈bs,b.left≤b.right) ∧
      Admitted n (rootCaps n 6 Q.actualGraph Q.unbranchMask) board (bs.map Physical.label) := by
  classical
  let F : Finset (Fin N) := univ.filter (fun w=>∃ i : Fin n,S.Reads (Q.classWire i) w)
  have memF (w : Fin N) : w∈F ↔ ∃ i:Fin n,S.Reads (Q.classWire i) w := by simp [F]
  let mask (p : Fin N) := rootMask n (fun i=>if h:i<n then D.value {Q.classWire ⟨i,h⟩} p else false)
  have maskBit (p : Fin N) (i : Fin n) : (mask p).testBit i.val=D.value {Q.classWire i} p := by
    apply Bool.eq_iff_iff.mpr
    simp [mask,rootMask_bit,i.isLt]
  have choose (x : F) : ∃ b : Physical Q, b.gate=x.val ∧ b.left=mask b.l ∧ b.right=mask b.r ∧ b.left≤b.right := by
    obtain ⟨i,op,p,hp,on⟩ := (memF x.val).mp x.property
    have raw : x.val∉D.input := by intro iw; simp [D.inputParents _ iw] at hp
    have nc : 0 < ((D.parents x.val).erase p).card := by
      rw [card_erase_of_mem hp,D.parentsCard _ raw]; decide
    obtain ⟨q,hq⟩:=card_pos.mp nc
    by_cases ord : mask p≤mask q
    · exact ⟨⟨x.val,p,q,mask p,mask q,op,hp,mem_of_mem_erase hq,(ne_of_mem_erase hq).symm,
        fun j=>(maskBit p j).symm,fun j=>(maskBit q j).symm⟩,rfl,rfl,rfl,ord⟩
    · exact ⟨⟨x.val,q,p,mask q,mask p,op,mem_of_mem_erase hq,hp,ne_of_mem_erase hq,
        fun j=>(maskBit q j).symm,fun j=>(maskBit p j).symm⟩,rfl,rfl,rfl,le_of_not_ge ord⟩
  choose anchor gate left right ord using choose
  let as := F.attach.toList
  let bs := as.map anchor
  have gates : bs.map Physical.gate=as.map Subtype.val := by
    simp only [bs,List.map_map]; apply List.map_congr_left; intro z _; exact gate z
  have nd : (bs.map Physical.gate).Nodup := by
    rw [gates]; exact (Finset.nodup_toList _).map Subtype.val_injective
  have ids (w : Fin N) : w∈bs.map Physical.gate ↔ w∈F := by simp [gates,as]
  refine ⟨bs,nd,fun w hw=>(ids w).mpr ((memF w).mpr hw),?_,?_⟩
  · intro b hb; obtain ⟨x,_,rfl⟩:=List.mem_map.mp hb; exact ord x
  constructor
  · intro a ha
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    have iw := (ids b.gate).mp (List.mem_map.mpr ⟨b,hb,rfl⟩)
    obtain ⟨i,hi⟩:=(memF _).mp iw
    exact ⟨i,(labelRead b i).mpr hi⟩
  · intro a ha j hj
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp hb
    simp [Physical.label,left,right,mask,Bool.eq_false_iff,rootMask_bit,Nat.not_lt.mpr hj]
  · intro i
    let xs:=bs.filter (fun b=>Label.touchAt b.label i.val)
    have sub : xs.Sublist bs := List.filter_sublist
    have nxs : (xs.map Physical.gate).Nodup := (sub.map _).nodup nd
    have cost:=Surplus.strongCapacity Q lim i (xs.map Physical.gate).toFinset (by
      intro w hw
      obtain ⟨b,hb,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hw)
      exact (labelRead b i).mp (List.mem_filter.mp hb).2)
    rw [List.toFinset_card_of_nodup nxs,List.length_map,←rootCaps_get 6 _ _ i.isLt] at cost
    simpa [xs,List.filter_map,Function.comp_def] using cost
  · intro c hc
    obtain ⟨_,⟨g,o⟩,paint⟩:=feas c hc
    obtain ⟨i,hit⟩:=pick c hc
    have pos:=paint.left _ hit
    let w : Fin N := ⟨g,(actualSide_bounds S Q.classWire pos).1⟩
    obtain ⟨p, ⟨op,hp,on,_⟩,_⟩:=(actualSide_iff S Q.classWire w i o).mp pos
    have wi: w∈bs.map Physical.gate := (ids w).mpr ((memF w).mpr ⟨i,op,p,hp,on⟩)
    obtain ⟨b,hb,eq⟩:=List.mem_map.mp wi
    have gw : b.gate.val=g := congrArg Fin.val eq
    let ori := decide (o=wireColor D b.gate b.r)
    have color (k:Bool) : (if k then wireColor D b.gate b.r else wireColor D b.gate b.l)=
        (if k=ori then o else !o) := by
      have rr := wireColor_other b.pl b.pr b.diff
      cases k <;> cases o <;> cases hh:wireColor D b.gate b.l <;> simp [ori,rr,hh]
    have live (j : Fin n) (k : Bool) : Label.sideAt b.label k j.val =
        (Surplus.model Q lim).side g j.val (if k=ori then o else !o) := by
      rw [eqSide,color,gw]; rfl
    refine ⟨b.label,List.mem_map.mpr ⟨b,hb,rfl⟩,ori,?_⟩
    intro j
    simp only [live,ite_true,Bool.not_eq_self,ite_false]
    exact ⟨paint.left _,paint.right _,paint.forbidsLeft _,paint.forbidsRight _⟩
theorem allSlots {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n) (lim : S.excess≤6)
    (board : List Cut) (feas : Feasible (Surplus.model Q lim) board)
    (pick : ∀ c∈board,∃ i:Fin n, c.posA.testBit i.val=true) :
    ∃ bs : List (Physical Q), (bs.map Physical.gate).Nodup ∧ Exhausts Q bs ∧
      Admitted n (rootCaps n 6 Q.actualGraph Q.unbranchMask) board (bs.map Physical.label) := by
  obtain ⟨bs,nd,ex,_,ok⟩:=allSlotsOrdered Q lim board feas pick
  exact ⟨bs,nd,ex,ok⟩
end Group4.L124536.Anchor
namespace Group4.L124536.Anchor
open Group4.L124412.CutCheck

def Rep (n : Nat) (cs : List Cut) (stock : List Label) : Prop :=
  ∃ used rem : List Label, (used++rem).Perm stock ∧ List.Forall₂ (fun c a=>∃ o, Label.paints n c a o) cs used

def binJoin (a b : Cut) : Cut :=
  ⟨a.posA ||| b.posA,a.posB ||| b.posB,a.negA ||| b.negA,a.negB ||| b.negB,0,0⟩

def binOK (n : Nat) (c : Cut) := (List.range n).all fun i=>
  !(c.posA.testBit i && c.posB.testBit i || c.posA.testBit i && c.negA.testBit i ||
    c.posB.testBit i && c.negB.testBit i)

def validBins (n : Nat) (cap : List Nat) (cs : List Cut) :=
  cs.all (binOK n) && (List.range n).all (fun i=> (cs.filter (touches i)).length ≤ cap.getD i 0)

def joined (c : Cut) : List Cut → List (List Cut)
  | []=>[]
  | d::ds=> (binJoin d c::ds)::(binJoin d (flip c)::ds)::((joined c ds).map (d::·))

def putBin (n : Nat) (cap : List Nat) (c : Cut) (bs : List Cut) : List (List Cut) :=
  ((c::bs)::joined c bs).filter (validBins n cap)

def placeBins (n : Nat) (cap : List Nat) : List Cut → List Cut → List (List Cut)
  | [],bs=>[bs]
  | c::cs,bs=>(putBin n cap c bs).flatMap (placeBins n cap cs)
end Group4.L124536.Anchor
namespace Group4.L124536.Anchor
open Group4LMeta124412 Group4.L124412.Finite Group4.L124412.CutCheck Finset

private theorem flipPaint {n c a o} (p : Label.paints n c a o) : Label.paints n (flip c) a (!o) := by
  intro j
  obtain ⟨l,r,bl,br⟩:=p j
  simpa [Group4.L124412.CutCheck.flip] using And.intro r (And.intro l (And.intro br bl))

private theorem joinPaint {n c d a o} (p : Label.paints n c a o) (q : Label.paints n d a o) :
    Label.paints n (binJoin c d) a o := by
  intro j
  obtain ⟨l,r,fl,fr⟩:=p j
  obtain ⟨k,s,fk,fs⟩:=q j
  simp only [binJoin,Nat.testBit_or,Bool.or_eq_true]
  exact ⟨fun x=>x.elim l k,fun x=>x.elim r s,fun x=>x.elim fl fk,fun x=>x.elim fr fs⟩

private theorem okPaint {n c a o} (h : Label.paints n c a o) : binOK n c=true := by
  apply List.all_eq_true.mpr
  intro i hi
  let j : Fin n := ⟨i,List.mem_range.mp hi⟩
  obtain ⟨l,r,bl,br⟩:=h j
  dsimp only [j] at *
  have opp : ¬(a.sideAt o i=true ∧ a.sideAt (!o) i=true) := by
    cases o <;> cases k:a.1.testBit i <;> cases t:a.2.testBit i <;> simp [Label.sideAt,k,t]
  cases s:c.posA.testBit i <;> cases t:c.posB.testBit i <;>
    cases u:c.negA.testBit i <;> cases v:c.negB.testBit i <;>
    simp_all

private theorem touchPaint {n c a o} (h : Label.paints n c a o) (i : Fin n)
    (t : touches i.val c=true) : Label.touchAt a i.val=true := by
  obtain ⟨l,r,_,_⟩:=h i
  simp only [touches,Nat.testBit_or,Bool.or_eq_true] at t
  simp only [Label.sideAt] at l r
  cases o <;> cases p:a.1.testBit i.val <;> cases q:a.2.testBit i.val <;>
    simp_all [Label.touchAt,Nat.testBit_or]

private theorem fitCounts {n : Nat} {cs : List Cut} {us : List Label} (i:Fin n)
    (h : List.Forall₂ (fun c a=>∃ o, Label.paints n c a o) cs us) :
    (cs.filter (touches i.val)).length ≤ (us.filter (fun a=>a.touchAt i.val)).length := by
  induction h with
  | nil=>simp
  | cons h hs ih=>
    obtain ⟨o,h⟩:=h
    next c a _ _ =>
      by_cases tt : touches i.val c=true
      · have yes:=touchPaint h i tt
        simpa [List.filter_cons,tt,yes] using ih
      · cases pp:a.touchAt i.val <;> simp_all <;> omega

private theorem repValid {n cap board stock cs} (adm : Admitted n cap board stock) (rep : Rep n cs stock) :
    validBins n cap cs=true := by
  obtain ⟨us,rem,perm,paired⟩:=rep
  rw [validBins,Bool.and_eq_true]
  refine ⟨?_,List.all_eq_true.mpr ?_⟩
  · apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hc
    obtain ⟨o,h⟩:=paired.get i.isLt (paired.length_eq ▸ i.isLt)
    exact hi ▸ okPaint h
  · intro j hj
    let i : Fin n:=⟨j,List.mem_range.mp hj⟩
    have count:=fitCounts i paired
    have l:=adm.budget i
    have e:=(perm.filter (fun a=>a.touchAt i.val)).length_eq
    rw [List.filter_append,List.length_append] at e
    exact decide_eq_true (by dsimp only [i] at *; omega)

private theorem joinedMem {n c a} (paint : ∃o,Label.paints n c a o)
    {cs us} (p : List.Forall₂ (fun d b=>∃ o,Label.paints n d b o) cs us) (ha:a∈us) :
    ∃ ds∈joined c cs, List.Forall₂ (fun d b=>∃ o,Label.paints n d b o) ds us := by
  induction p with
  | nil=>cases ha
  | cons h tail ih=>
    next d b ds ys =>
      rcases List.mem_cons.mp ha with same|later
      · subst b
        obtain ⟨t,hd⟩:=h
        obtain ⟨o,hc⟩:=paint
        by_cases eq:o=t
        · subst t
          exact ⟨_,List.mem_cons_self,.cons ⟨_,joinPaint hd hc⟩ tail⟩
        · have eq':(!o)=t := by cases o <;> cases t <;> simp_all
          have cf:=flipPaint hc
          rw [eq'] at cf
          exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,.cons ⟨_,joinPaint hd cf⟩ tail⟩
      · obtain ⟨bs,hb,hp⟩:=ih later
        exact ⟨d::bs, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨bs,hb,rfl⟩)),.cons h hp⟩

theorem putRep {n cap board stock cs c} (adm : Admitted n cap board stock)
    (hc:c∈board) (h:Rep n cs stock) : ∃ ds∈putBin n cap c cs, Rep n ds stock := by
  classical
  obtain ⟨us,rem,perm,paired⟩:=h
  obtain ⟨a,ha,paint⟩:=adm.covers c hc
  have mem':=perm.mem_iff.mpr ha
  rcases List.mem_append.mp mem' with first|last
  · obtain ⟨ds,member,fit⟩:=joinedMem paint paired first
    have rr:Rep n ds stock:=⟨_,_,perm,fit⟩
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ member,repValid adm rr⟩,rr⟩
  · have lift : (a::us++rem.erase a).Perm (us++rem) :=
      ((List.perm_middle).symm.trans ((List.perm_cons_erase last).symm.append_left us))
    have rr:Rep n (c::cs) stock:=⟨a::us,rem.erase a,lift.trans perm,.cons paint paired⟩
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_cons_self,repValid adm rr⟩,rr⟩

theorem placeRep {n cap board stock} (adm : Admitted n cap board stock) (todo bs : List Cut)
    (scope : ∀ c∈todo,c∈board) (p:Rep n bs stock) :
    ∃ ds∈placeBins n cap todo bs,Rep n ds stock := by
  induction todo generalizing bs with
  | nil=>exact ⟨_,List.mem_cons_self,p⟩
  | cons c cs ih=>
    obtain ⟨ds,hd,rd⟩:=putRep adm (scope c List.mem_cons_self) p
    obtain ⟨es,he,re⟩:=ih ds (fun x hx=>scope x (List.mem_cons_of_mem _ hx)) rd
    exact ⟨_,List.mem_flatMap.mpr ⟨ds,hd,he⟩,re⟩
end Group4.L124536.Anchor
namespace Group4.L124536.Anchor
open Group4LMeta124412 Group4.L124412.Finite Group4.L124412.CutCheck
structure Layout where
  g : Graph
  u : Nat
  indices : List Nat
  v : Nat
  h : Nat
  tr : List Nat

def Layout.cs (z : Layout) := canonical (rootCuts z.g.length z.g z.u)
def Layout.todo (z : Layout) :=
  z.indices.filterMap fun j=>z.cs[j]?
def Layout.cap (z : Layout) := rootCaps z.g.length 6 z.g z.u
def Layout.bins (z : Layout) := placeBins z.g.length z.cap z.todo []
def Layout.checked (z : Layout) := decide (z.g.length≤12) &&
  (z.cs.all fun c=>(List.range z.g.length).any (fun i=>c.posA.testBit i)) &&
  (rootBranchCount z.g.length z.u==6 || (rootBranchCount z.g.length z.u==5 &&
    decide (z.v<z.g.length) && !z.u.testBit z.v && Surplus.checkedDrop z.g z.u z.v z.h z.tr))
def layout4 : Layout := ⟨ node34,28,[8,9,0,2,4,7,10,5,1,11,3,6,12],0,0,[]⟩
def layout5 : Layout := ⟨ node34,56,[11,12,5,8,9,6,10,7,0,1,2,3,4,13,14],0,0,[]⟩
def layout20 : Layout := ⟨ node114,912,[13,14,11,12,0,2,4,5,1,6,7,3,8,9,10],0,0,[]⟩
def layout21 : Layout := ⟨ node103,912,[14,11,12,13,0,2,4,5,1,6,7,3,8,9,10],0,0,[]⟩
def layout23 : Layout := ⟨ node36,292,[7,12,11,6,5,0,2,3,1,4,8,9,10],0,0,[]⟩
def layout24 : Layout := ⟨ node47,292,[7,12,5,6,11,2,0,3,1,4,8,9,10],0,0,[]⟩
def layout25 : Layout := ⟨ node11,292,[7,11,12,6,5,0,2,3,1,4,8,9,10],0,0,[]⟩
def layout26 : Layout := ⟨ node18,292,[7,11,5,6,12,2,0,3,1,4,8,9,10],0,0,[]⟩
def layout34 : Layout := ⟨ node11,385,[0,9,8,1,2,6,3,4,5,7],0,0,[]⟩
def layout35 : Layout := ⟨ node36,416,[12,13,11,5,1,0,6,2,10,4,3,7,8,9],0,0,[]⟩
def layout36 : Layout := ⟨ node11,416,[13,11,12,5,1,0,6,2,10,4,3,7,8,9],0,0,[]⟩
def layout38 : Layout := ⟨ node11,417,[0,9,7,8,1,2,6,3,4,5],1,643,[1]⟩
def layout39 : Layout := ⟨ node11,448,[12,11,9,1,2,0,4,5,3,6,7,8,10],0,0,[]⟩
def layout40 : Layout := ⟨ node11,480,[12,10,9,11,1,2,5,4,0,6,3,7,8],1,7696,[1]⟩
def layout63 : Layout := ⟨ node31,304,[11,12,10,9,8,1,2,3,0,4,5,6,7],0,0,[]⟩
def layout64 : Layout := ⟨ node37,304,[11,12,8,9,10,2,1,3,0,4,5,6,7],0,0,[]⟩
def layout65 : Layout := ⟨ node87,304,[12,11,10,9,8,1,2,3,0,4,5,6,7],0,0,[]⟩
def layout66 : Layout := ⟨ node24,304,[12,11,8,9,10,1,2,3,0,4,5,6,7],0,0,[]⟩
def layout67 : Layout := ⟨ node10,304,[12,10,11,9,8,1,2,3,0,4,5,6,7],0,0,[]⟩
def layout68 : Layout := ⟨ node17,304,[12,10,8,9,11,2,1,3,0,4,5,6,7],0,0,[]⟩
def layout69 : Layout := ⟨ node25,304,[10,12,11,9,8,1,2,3,0,4,5,6,7],0,0,[]⟩
def layout70 : Layout := ⟨ node15,304,[10,12,8,9,11,1,2,3,0,4,5,6,7],0,0,[]⟩
def layout82 : Layout := ⟨ node10,385,[0,9,8,1,3,5,2,4,6,7],0,0,[]⟩
def layout83 : Layout := ⟨ node31,400,[12,13,11,5,7,9,3,1,0,4,2,8,6,10],0,0,[]⟩
def layout84 : Layout := ⟨ node10,400,[13,11,12,5,7,9,3,1,0,4,2,8,6,10],0,0,[]⟩
def layout86 : Layout := ⟨ node10,401,[0,9,7,8,1,3,5,2,6,4],1,643,[1]⟩
def layout87 : Layout := ⟨ node10,448,[12,11,6,0,3,1,4,8,2,7,5,9,10],0,0,[]⟩
def layout88 : Layout := ⟨ node10,464,[12,10,6,11,0,4,8,1,3,7,2,9,5],2,7697,[2]⟩
def layout118 : Layout := ⟨ node32,49,[0,11,10,8,6,1,2,4,5,12,3,7,9],0,0,[]⟩
def layout119 : Layout := ⟨ node38,49,[0,11,6,8,10,9,7,12,1,2,3,4,5],0,0,[]⟩
def layout120 : Layout := ⟨ node95,49,[0,11,10,8,6,1,2,4,5,9,3,7,12],0,0,[]⟩
def layout121 : Layout := ⟨ node27,49,[0,11,6,8,10,1,2,4,5,9,3,7,12],0,0,[]⟩
def layout128 : Layout := ⟨ node32,273,[0,12,10,1,4,6,11,7,3,13,2,8,5,9],0,0,[]⟩
def layout129 : Layout := ⟨ node20,321,[0,8,9,1,3,5,2,4,6,7],0,0,[]⟩
def layout131 : Layout := ⟨ node20,337,[0,8,9,7,1,3,5,2,6,4],1,771,[1]⟩
def issuedLayouts : List Layout := [layout4,layout5,layout20,layout21,layout23,layout24,layout25,layout26,layout34,layout35,layout36,layout38,layout39,layout40,layout63,layout64,layout65,layout66,layout67,layout68,layout69,layout70,layout82,layout83,layout84,layout86,layout87,layout88,layout118,layout119,layout120,layout121,layout128,layout129,layout131]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem layoutChecked : issuedLayouts.all Layout.checked=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem layoutCovered : lastCases.all (fun c=>issuedLayouts.any (fun z=>decide ((z.g,z.u)=c.2)))=true := by decide +kernel
theorem realizeLayout {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q:Numbered S n) (lim : S.excess≤6)
    (z : Layout) (hz : z∈issuedLayouts) (hg : Q.actualGraph=z.g) (hu:Q.unbranchMask=z.u) :
    n≤12 ∧ Marked Q ∧ ∃ (bs : List (Physical Q)) (bins : List Cut),
      (bs.map Physical.gate).Nodup ∧ Exhausts Q bs ∧ (∀ b∈bs,b.left≤b.right) ∧
      Admitted n z.cap z.cs (bs.map Physical.label) ∧ bins∈z.bins ∧ Rep n bins (bs.map Physical.label) := by
  have len : z.g.length=n:=hg ▸ Q.graph_length
  obtain ⟨⟨small,positive⟩,mark⟩ := (by
    simpa only [Layout.checked,Bool.and_eq_true,decide_eq_true_eq] using
      (List.all_eq_true.mp layoutChecked z hz) :
    (z.g.length≤12 ∧ (z.cs.all fun c=>(List.range z.g.length).any fun i=>c.posA.testBit i)=true) ∧ _)
  refine ⟨len ▸ small,?_,?_⟩
  · rcases Bool.or_eq_true_iff.mp mark with six|five
    · apply markAll Q lim
      simpa [←hg,←hu,Q.graph_length] using (beq_iff_eq.mp six)
    · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.not_eq_true'] at five
      obtain ⟨⟨⟨ct,vlt⟩,off⟩,drop⟩:=five
      let v : Fin n := ⟨z.v,len ▸ vlt⟩
      apply Surplus.markFive Q lim (by simpa [hg,hu,←len] using ct) v (hu ▸ off)
      exact Surplus.saturated Q lim v (by simpa [hg,hu,v] using drop)
  · have feas := feasible_canonical (Surplus.modelFeasible Q lim)
    change Feasible (Surplus.model Q lim) (canonical (rootCuts Q.actualGraph.length Q.actualGraph Q.unbranchMask)) at feas
    have csEq : canonical (rootCuts Q.actualGraph.length Q.actualGraph Q.unbranchMask)=z.cs := by simp [Layout.cs,hg,hu]
    rw [csEq] at feas
    have pick (c) (hc:c∈z.cs) : ∃i:Fin n,c.posA.testBit i.val=true := by
      obtain ⟨j,jr,p⟩:=List.any_eq_true.mp (List.all_eq_true.mp positive _ hc)
      exact ⟨⟨j,len ▸ List.mem_range.mp jr⟩,p⟩
    obtain ⟨bs,nd,full,ord,ad⟩:=allSlotsOrdered Q lim z.cs feas pick
    have caps : rootCaps n 6 Q.actualGraph Q.unbranchMask=z.cap := by simp [Layout.cap,hg,hu,len]
    rw [caps] at ad
    have rep0 : Rep n [] (bs.map Physical.label) := ⟨[],_,List.Perm.refl _,List.Forall₂.nil⟩
    obtain ⟨bins,mem,rep⟩:=placeRep ad z.todo [] (by
      intro c hc; obtain ⟨j,_,eq⟩:=List.mem_filterMap.mp hc
      exact List.mem_of_getElem? eq) rep0
    exact ⟨bs,bins,nd,full,ord,ad,by simpa [Layout.bins,len] using mem,rep⟩

theorem forRealization {N} {D : OrderedCircuit N} {S : D.Sparse} (K:Realization S) (lim:S.excess≤6) :
    ∃ z∈issuedLayouts, (z.g,z.u)=(K.numbered.actualGraph,K.numbered.unbranchMask) := by
  obtain ⟨z,hz,e⟩:=List.any_eq_true.mp (List.all_eq_true.mp layoutCovered _ (K.last35 lim))
  exact ⟨z,hz,of_decide_eq_true e⟩
end Group4.L124536.Anchor
namespace Group4.L124536

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4LMeta124412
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

abbrev Table (i : Fin 6) (j : Fin 6) : Bool := Nat.testBit 14106991574 (6 * i.val + j.val)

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
open Group4LMeta124412.OrderedBridge
open Group4.L124412

def target : BitVec 36 := 14106991574

def table (r : Fin 6) (c : Fin 6) : Bool := Nat.testBit 14106991574 (6*r.val+c.val)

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
open Group4LMeta124412
open OrderedBridge

end Group4.L124536
namespace Group4.L124536
open Group4LMeta124412
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover OrderedBridge
open Group4.L124412.Finite
set_option maxHeartbeats 800000 in
theorem sparse18Used (hyp : ∀ {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S), 6<S.excess) {C : Circuit} (mono : Monotone2 C) (binary : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size)
    (used : ∀ w < 12 + C.size, w ≠ C.output →
      ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (rep : Represents Table C) : 18 ≤ C.size := by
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
  have bound := hyp K
  have count := S.excess_count (by omega : 0 < 12 + C.size)
  rw [raw_inputs_count] at count
  omega

theorem sparse18Min (hyp : ∀ {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S), 6<S.excess) {C : Circuit} (mono : Monotone2 C) (binary : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size) (rep : Represents Table C)
    (minimal : ∀ D : Circuit, Monotone2 D → earlierBinary 12 D →
      D.output + 1 = 12 + D.size → Represents Table D → C.size ≤ D.size) :
    18 ≤ C.size :=
  sparse18Used hyp mono binary last (all_used mono binary last rep minimal) rep

theorem sparse18Mono (hyp : ∀ {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S), 6<S.excess) {C : Circuit} (mono : Monotone2 C) (rep : Represents Table C) :
    18 ≤ C.size := by
  obtain ⟨D, legal, hD, size, binary, last, minimal⟩ := Full.Samples.normal mono rep
  exact (sparse18Min hyp legal binary last hD (fun E hm _ _ hE => minimal E hm hE)).trans size

end Group4.L124536

namespace Group4.L124536.Anchor
inductive Expr
  | bot
  | pin (i : Nat)
  | join (a b : Expr)
  | meet (a b : Expr)

def Expr.eval : Expr → (Nat→Bool) → Bool
  | .bot,_ => false
  | .pin i,v => v i
  | .join a b,v => a.eval v || b.eval v
  | .meet a b,v => a.eval v && b.eval v

def Expr.uses : Expr → Nat → Prop
  | .bot,_ => False
  | .pin i,j => i=j
  | .join a b,j | .meet a b,j => a.uses j ∨ b.uses j

structure Step where
  left : Nat
  right : Nat
  f : Expr
  g : Expr

def run (s : List Step) (p q : Nat) : List Bool := s.foldl (fun acc st => acc ++
  [((st.left.testBit p || st.left.testBit q) || st.f.eval (fun k=>acc.getD k false)) &&
   ((st.right.testBit p || st.right.testBit q) || st.g.eval (fun k=>acc.getD k false))]) []

def ports (ss : List Step) (out : Expr) : List (Expr×Nat) :=
  ss.flatMap (fun s=>[(s.f,s.left),(s.g,s.right)]) ++ [(out,0)]

def fits (g : List Nat) (ss : List Step) (out : Expr) : Prop :=
  ∀p<g.length,∀q<g.length, out.eval (fun k=>(run ss p q).getD k false) = (g.getD p 0).testBit q

def fan (u : Nat) (ss : List Step) (out : Expr) : Prop :=
  ∀ v (a b : Fin (ports ss out).length), a≠b → ((ports ss out).get a).1.uses v →
    ((ports ss out).get b).1.uses v → ∃ j<12, u.testBit j=false ∧
    ((ports ss out).get a).2.testBit j=true ∧ ((ports ss out).get b).2.testBit j=true

def shape (ss : List Step) (raw : List (Nat×Nat)) : Prop := (ss.map (fun t=>(t.left,t.right))).Perm raw
end Group4.L124536.Anchor

namespace Group4.L124536.Anchor

abbrev ScriptPort := Expr × Nat
abbrev Log := List (List Nat × Nat)
def overlap (u a b : Nat) := (List.range 12).any fun i=> !u.testBit i && a.testBit i && b.testBit i

def consistent (u : Nat) (h : Log) (args : List Nat) (arm : Nat) :=
  h.all fun row=>overlap u row.2 arm || !(args.any row.1.contains)

def Allowed (u : Nat) (h : Log) (xs : List ScriptPort) : Prop :=
  (∀ row∈h,∀ e∈xs,∀i∈row.1,e.1.uses i → overlap u row.2 e.2=true) ∧
  xs.Pairwise (fun p q => ∀i,p.1.uses i→q.1.uses i → overlap u p.2 q.2=true)

theorem initial {u ss out} (hh:fan u ss out) : Allowed u [] (ports ss out) := by
  refine ⟨by simp, List.pairwise_iff_get.mpr ?_⟩
  intro a b lt v ua ub
  obtain ⟨j,jb,hj,on,yes⟩:=hh v a b (fun e => by subst b; exact Nat.lt_irrefl _ lt) ua ub
  exact List.any_eq_true.mpr ⟨j,List.mem_range.mpr jb,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by simp [hj],on⟩,yes⟩⟩

theorem useFirst {u h e xs n} (ok : Allowed u h (e::xs)) :
    ∃ args∈(List.range n).sublists, (∀i<n,e.1.uses i→args.contains i=true) ∧
      consistent u h args e.2=true ∧ Allowed u ((args,e.2)::h) xs := by
  classical
  let args:=(List.range n).filter (fun i=> decide (e.1.uses i))
  have mk (i) : i∈args ↔ i<n ∧ e.1.uses i := by simp [args]
  refine ⟨args,List.mem_sublists.mpr List.filter_sublist,fun i hi hu=>List.contains_iff_mem.mpr ((mk i).mpr ⟨hi,hu⟩),?_,?_⟩
  · apply List.all_eq_true.mpr
    intro row hr
    by_cases ex:∃i∈args,i∈row.1
    · obtain ⟨i,h,hi⟩:=ex
      exact Bool.or_eq_true_iff.mpr (Or.inl (ok.1 _ hr _ List.mem_cons_self i hi ((mk i).mp h).2))
    · apply Bool.or_eq_true_iff.mpr
      right
      simp only [Bool.not_eq_true',List.any_eq_false]
      intro i hi yes
      exact ex ⟨i,hi,List.contains_iff_mem.mp yes⟩
  · obtain ⟨hd,tl⟩:=List.pairwise_cons.mp ok.2
    refine ⟨?_,tl⟩
    intro row hr q hq i hi uses
    rcases List.mem_cons.mp hr with rfl|old
    · exact hd q hq i ((mk i).mp hi).2 uses
    · exact ok.1 _ old _ (List.mem_cons_of_mem _ hq) i hi uses

def pack : List Bool → Nat
  | []=>0
  | b::bs=>Nat.bit b (pack bs)
theorem packBit (s : List Bool) (i : Nat) : (pack s).testBit i = s.getD i false := by
  induction s generalizing i with
  | nil => simp [pack,List.getD_eq_getElem?_getD]
  | cons b s ih => cases i with
    | zero => simp [pack,List.getD_eq_getElem?_getD]
    | succ i => simpa [pack,Nat.testBit_bit_succ,List.getD_eq_getElem?_getD] using ih i

theorem lookupMap {α β : Type*} (f:α→β) (xs:List α) (i:Nat) (d:α) :
    (xs.map f).getD i (f d)=f (xs.getD i d) := by
  induction xs generalizing i with
  | nil=>simp [List.getD_eq_getElem?_getD]
  | cons a xs ih=>cases i with
    | zero=>simp [List.getD_eq_getElem?_getD]
    | succ i=>simp [List.getD_eq_getElem?_getD]

abbrev Pts := List (Nat × Nat)
def armWord (pts:Pts) (a:Nat) := pack (pts.map (fun p=> a.testBit p.1 || a.testBit p.2))
def targetWord (pts:Pts) (g:List Nat) := pack (pts.map (fun p=>(g.getD p.1 0).testBit p.2))
theorem armBit (pts:Pts) (a r:Nat) (hr:r<pts.length) : (armWord pts a).testBit r =
    (a.testBit pts[r].1 || a.testBit pts[r].2) := by
  simp [armWord,packBit,List.getD_eq_getElem?_getD,hr]
theorem targetBit (pts:Pts) (g:List Nat) (r:Nat) (hr:r<pts.length) : (targetWord pts g).testBit r =
    (g.getD pts[r].1 0).testBit pts[r].2 := by
  simp [targetWord,packBit,List.getD_eq_getElem?_getD,hr]
end Group4.L124536.Anchor

namespace Group4.L124536.Anchor
abbrev Generator := List Nat → (Nat → Bool) → List Nat
def Complete (choices : Generator) : Prop :=
  ∀ (xs : List Nat) (use : Nat → Bool) (e : Expr), (∀ i<xs.length, e.uses i → use i=true) →
    ∃ w∈choices xs use,∀ r,w.testBit r=e.eval (fun i=>(xs.getD i 0).testBit r)

theorem Expr.distinguishes {v w : Nat→Bool} (e : Expr) (a:e.eval v=true) (b:e.eval w=false) :
    ∃ i,e.uses i ∧ v i=true ∧ w i=false := by
  induction e with
  | bot=>simp [Expr.eval] at a
  | pin i=>exact ⟨i,rfl,a,b⟩
  | join l r il ir=>
    obtain ⟨v1,v2⟩:=Bool.or_eq_false_iff.mp b
    rcases Bool.or_eq_true_iff.mp a with yes|yes
    · obtain ⟨i,mem,p,n⟩:=il yes v1
      exact ⟨i,Or.inl mem,p,n⟩
    · obtain ⟨i,mem,p,n⟩:=ir yes v2
      exact ⟨i,Or.inr mem,p,n⟩
  | meet l r il ir=>
    obtain ⟨v1,v2⟩:=Bool.and_eq_true_iff.mp a
    rcases Bool.and_eq_false_iff.mp b with no|no
    · obtain ⟨i,mem,p,n⟩:=il v1 no
      exact ⟨i,Or.inl mem,p,n⟩
    · obtain ⟨i,mem,p,n⟩:=ir v2 no
      exact ⟨i,Or.inr mem,p,n⟩

def terminal (count target : Nat) (vals : List Nat) (h : Log) :=
  let free:=((List.range vals.length).filter (fun i=> !(h.any fun a=>a.1.contains i))).map (fun i=>vals.getD i 0)
  (List.range count).all fun p=> !target.testBit p || (List.range count).all fun n=>
    target.testBit n || free.any (fun w=>w.testBit p && !w.testBit n)

def extend (gen : Generator) (u : Nat) (h : Log) (vals : List Nat) (label : Nat)
    (next : Nat→Log→Bool) :=
  (List.range vals.length).sublists.any fun args=>
    consistent u h args label && (gen vals args.contains).any (fun x=>next x ((args,label)::h))

def checkSeq (gen : Generator) (pts : Pts) (u target : Nat) :
    List (Nat×Nat) → List Nat → Log → Bool
  | [],vals,h=>terminal pts.length target vals h
  | (a,b)::tail,vals,h=>extend gen u h vals a fun x h1=>extend gen u h1 vals b fun y h2=>
      checkSeq gen pts u target tail (vals++[((armWord pts a ||| x) &&& (armWord pts b ||| y))]) h2

def evalRest (ss : List Step) (p q : Nat) (start : List Bool) := ss.foldl (fun acc st=>acc ++
  [((st.left.testBit p || st.left.testBit q) || st.f.eval (fun k=>acc.getD k false)) &&
   ((st.right.testBit p || st.right.testBit q) || st.g.eval (fun k=>acc.getD k false))]) start

def continues (pts : Pts) (target : Nat) (ss : List Step) (out : Expr) (vals : List Nat) :=
  ∀ (r : Nat) (hr:r<pts.length),out.eval (fun k=>(evalRest ss pts[r].1 pts[r].2
    (vals.map (fun w=>w.testBit r))).getD k false) = target.testBit r

theorem bitGet (xs:List Nat) (i r:Nat) : (xs.map (fun w=>w.testBit r)).getD i false=(xs.getD i 0).testBit r := by
  have h:=lookupMap (fun w : Nat=>w.testBit r) xs i 0
  simpa using h

theorem terminalSound {pts target ss out vals h u} (empty : ss=[]) (go : continues pts target ss out vals)
    (ok : Allowed u h (ports ss out)) : terminal pts.length target vals h=true := by
  subst ss
  have endeq (r : Nat) (hr:r<pts.length) : out.eval (fun i=>(vals.getD i 0).testBit r)=target.testBit r := by
    simpa only [evalRest,List.foldl_nil,bitGet] using go r hr
  apply List.all_eq_true.mpr
  intro p pm
  by_cases pp:target.testBit p=true
  · apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro n nm
    by_cases nn:target.testBit n=true
    · exact Bool.or_eq_true_iff.mpr (Or.inl nn)
    apply Bool.or_eq_true_iff.mpr
    right
    obtain ⟨i,use,yes,no⟩:=out.distinguishes ((endeq p (List.mem_range.mp pm)).trans pp)
      ((endeq n (List.mem_range.mp nm)).trans (Bool.eq_false_iff.mpr nn))
    have ib:i<vals.length := by
      by_contra! too
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none too] at yes
    have unused : (!(h.any (fun a=>a.1.contains i)))=true := by
      simp only [Bool.not_eq_true',List.any_eq_false]
      intro row rm used
      have conflict:=ok.1 row rm (out,0) (by simp [ports]) i (List.contains_iff_mem.mp used) use
      simp [overlap] at conflict
    exact List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr ib,unused⟩,rfl⟩,
      Bool.and_eq_true_iff.mpr ⟨yes,by rw [no]; rfl⟩⟩
  · simp [Bool.eq_false_iff.mpr pp]

theorem extendSound {gen u h e xs vals next} (known : Complete gen) (ok : Allowed u h (e::xs))
    (more : ∀ w h', (∀r,w.testBit r=e.1.eval (fun i=>(vals.getD i 0).testBit r)) →
      Allowed u h' xs → next w h'=true) : extend gen u h vals e.2 next=true := by
  obtain ⟨args,sub,bound,allow,rest⟩:=useFirst (n:=vals.length) ok
  obtain ⟨w,mem,bits⟩:=known vals args.contains e.1 bound
  exact List.any_eq_true.mpr ⟨args,sub,Bool.and_eq_true_iff.mpr ⟨allow,List.any_eq_true.mpr
    ⟨w,mem,more w _ bits rest⟩⟩⟩
end Group4.L124536.Anchor

namespace Group4.L124536.Anchor

theorem seqSound {gen pts u target ss out vals h} (known : Complete gen)
    (ok : Allowed u h (ports ss out)) (go : continues pts target ss out vals) :
    checkSeq gen pts u target (ss.map fun t=>(t.left,t.right)) vals h=true := by
  induction ss generalizing h vals with
  | nil=>exact terminalSound rfl go ok
  | cons st ss ih=>
    have first : Allowed u h ((st.f,st.left)::(st.g,st.right)::ports ss out) := ok
    apply extendSound known first
    intro x h1 ex o1
    apply extendSound known o1
    intro y h2 ey o2
    apply ih o2
    intro i hi
    have g:=go i hi
    let p:=pts[i]
    let prior:=vals.map (fun w=>w.testBit i)
    have sx: x.testBit i=st.f.eval (fun k=>prior.getD k false) := by simpa only [prior,bitGet] using ex i
    have sy: y.testBit i=st.g.eval (fun k=>prior.getD k false) := by simpa only [prior,bitGet] using ey i
    simpa only [evalRest,List.foldl_cons,List.map_append,List.map_cons,List.map_nil,Nat.testBit_and,
      Nat.testBit_or,armBit pts _ i hi,sx,sy] using g

theorem evalFits {pts : Pts} {g : List Nat} {ss out} (bounded : ∀p∈pts,p.1<g.length ∧ p.2<g.length)
    (data : fits g ss out) : continues pts (targetWord pts g) ss out [] := by
  intro r hr
  obtain ⟨xb,yb⟩:=bounded _ (List.getElem_mem hr)
  simpa only [List.map_nil,evalRest,run,targetBit pts g r hr] using data _ xb _ yb

theorem checkOf {gen pts} {g : List Nat} {u raw ss out} (known : Complete gen) (bo : ∀p∈pts,p.1<g.length ∧ p.2<g.length)
    (hraw : (ss.map fun t=>(t.left,t.right))=raw) (cf : fits g ss out) (f : fan u ss out) :
    checkSeq gen pts u (targetWord pts g) raw [] []=true :=
  hraw ▸ seqSound known (initial f) (evalFits bo cf)
end Group4.L124536.Anchor

namespace Group4.L124536.Anchor

def semipool (op : Nat→Nat→Nat) : List Nat → List Nat
  | [] => []
  | x::xs => let t:=semipool op xs; (x :: (t ++ t.map (op x))).eraseDups

private theorem poolMem {op x xs w} :
    w∈semipool op (x::xs) ↔ w=x ∨ w∈semipool op xs ∨ ∃y∈semipool op xs, op x y=w := by
  simp [semipool]

private theorem poolContains {op x xs} (hx : x∈xs) : x∈semipool op xs := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact poolMem.mpr (Or.inl rfl)
    · exact poolMem.mpr (Or.inr (Or.inl (ih h)))

private theorem poolClosed (op : Nat→Nat→Nat)
    (assoc : ∀x y z,op (op x y) z=op x (op y z)) (comm : ∀x y,op x y=op y x)
    (idem : ∀x,op x x=x) {xs : List Nat} {a b : Nat}
    (ha : a∈semipool op xs) (hb : b∈semipool op xs) : op a b ∈ semipool op xs := by
  induction xs generalizing a b with
  | nil => cases ha
  | cons x xs ih =>
    have lc (a b c) : op a (op b c) = op b (op a c) :=
      (assoc a b c).symm.trans ((congrArg (fun v=>op v c) (comm a b)).trans (assoc b a c))
    have du (z) : op x (op x z)=op x z := (assoc x x z).symm.trans (congrArg (fun v=>op v z) (idem x))
    apply poolMem.mpr
    rcases poolMem.mp ha with rfl|ha0|⟨u,hu,rfl⟩ <;> rcases poolMem.mp hb with rfl|hb|⟨v,hv,rfl⟩
    · exact Or.inl (idem _)
    · exact Or.inr (Or.inr ⟨_,hb,rfl⟩)
    · exact Or.inr (Or.inr ⟨_,hv,(du _).symm⟩)
    · exact Or.inr (Or.inr ⟨_,ha0,comm ..⟩)
    · exact Or.inr (Or.inl (ih ha0 hb))
    · exact Or.inr (Or.inr ⟨_,ih ha0 hv,(lc _ _ _).symm⟩)
    · exact Or.inr (Or.inr ⟨_,hu,((comm _ _).trans (du _)).symm⟩)
    · exact Or.inr (Or.inr ⟨_,ih hu hb,(assoc _ _ _).symm⟩)
    · exact Or.inr (Or.inr ⟨_,ih hu hv,by rw [assoc x u (op x v),lc u x v,du]⟩)

inductive JoinSpan (terms : List Nat) : Nat → Prop
  | zero : JoinSpan terms 0
  | atom {w} (h : w∈terms) : JoinSpan terms w
  | join {u v} : JoinSpan terms u → JoinSpan terms v → JoinSpan terms (u ||| v)

private theorem spanMeet {terms a b}
    (closed : ∀u∈terms,∀v∈terms,u &&& v ∈ terms)
    (ha : JoinSpan terms a) (hb : JoinSpan terms b) : JoinSpan terms (a &&& b) := by
  induction ha with
  | zero => simpa using (JoinSpan.zero : JoinSpan terms 0)
  | atom h =>
    induction hb with
    | zero => simpa using (JoinSpan.zero : JoinSpan terms 0)
    | atom h' => exact .atom (closed _ h _ h')
    | join _ _ ia ib => rw [Nat.and_or_distrib_left]; exact .join ia ib
  | join _ _ ia ib => rw [Nat.and_or_distrib_right]; exact .join ia ib

def choices (vals : List Nat) (use : Nat→Bool) : List Nat :=
  let pins:=((List.range vals.length).filter use).map (fun i=>vals.getD i 0)
  semipool (· ||| ·) (0 :: semipool (· &&& ·) pins)

theorem choices_complete {vals : List Nat} {use : Nat→Bool} (e : Expr)
    (allowed : ∀ i<vals.length,e.uses i → use i=true) :
    ∃ w∈choices vals use, ∀ r, w.testBit r=e.eval (fun i=>(vals.getD i 0).testBit r) := by
  let pins:=((List.range vals.length).filter use).map (fun i=>vals.getD i 0)
  let ts:=semipool (· &&& ·) pins
  have closed {a b : Nat} (ha:a∈ts) (hb:b∈ts) : a &&& b∈ts :=
    poolClosed (· &&& ·) Nat.and_assoc Nat.and_comm Nat.and_self ha hb
  have span : ∃w, JoinSpan ts w ∧ ∀ r,w.testBit r=e.eval (fun i=>(vals.getD i 0).testBit r) := by
    induction e with
    | bot => exact ⟨0,.zero,by simp [Expr.eval]⟩
    | pin i =>
      by_cases h:i<vals.length
      · exact ⟨vals.getD i 0,.atom (poolContains (List.mem_map.mpr ⟨i,
          List.mem_filter.mpr ⟨List.mem_range.mpr h,allowed i h rfl⟩,rfl⟩)),fun _=>rfl⟩
      · exact ⟨0,.zero,by simp [Expr.eval,List.getD,List.getElem?_eq_none (Nat.le_of_not_gt h)]⟩
    | join a b ia ib =>
      obtain ⟨w,hw,eq⟩:=ia (fun i l h=>allowed i l (Or.inl h))
      obtain ⟨v,hv,ev⟩:=ib (fun i l h=>allowed i l (Or.inr h))
      exact ⟨w ||| v,.join hw hv,by simp [Nat.testBit_or,Expr.eval,eq,ev]⟩
    | meet a b ia ib =>
      obtain ⟨w,hw,eq⟩:=ia (fun i l h=>allowed i l (Or.inl h))
      obtain ⟨v,hv,ev⟩:=ib (fun i l h=>allowed i l (Or.inr h))
      exact ⟨w &&& v,spanMeet (fun _ h _ h'=>closed h h') hw hv,
        by simp [Nat.testBit_and,Expr.eval,eq,ev]⟩
  obtain ⟨w,hw,ev⟩:=span
  refine ⟨w,?_,ev⟩
  clear ev

  induction hw with
  | zero => exact poolContains List.mem_cons_self
  | atom h => exact poolContains (List.mem_cons_of_mem _ h)
  | join _ _ ih jh => exact poolClosed (· ||| ·) Nat.or_assoc Nat.or_comm Nat.or_self ih jh

end Group4.L124536.Anchor

namespace Group4.L124536.Anchor
structure Packet where
  graph : List Nat
  unbranched : Nat
  raw : List (Nat × Nat)
  entries : List (List (Nat × Nat) × Pts)

def checked (gen : Generator) (s : Packet) := s.entries.all fun e=>
  e.2.all (fun p=>decide (p.1<s.graph.length ∧ p.2<s.graph.length)) && !checkSeq gen e.2 s.unbranched (targetWord e.2 s.graph) e.1 [] []

def arrangements : Nat → List (Nat×Nat) → List (List (Nat×Nat))
  | 0,_=>[[]]
  | k+1,l=>l.flatMap (fun a=>(arrangements k (l.erase a)).map (a::·))

theorem appears {raw os : List (Nat×Nat)} (h : os.Perm raw) : os∈arrangements os.length raw := by
  induction os generalizing raw with
  | nil=>simp [arrangements]
  | cons a xs ih=>
    have am:a∈raw:=h.mem_iff.mp List.mem_cons_self
    have eq:xs.Perm (raw.erase a):=by simpa using h.erase a
    exact List.mem_flatMap.mpr ⟨a,am,List.mem_map.mpr ⟨xs,ih eq,rfl⟩⟩

def completeOrders (s : Packet) := (arrangements s.raw.length s.raw).all (fun os=>s.entries.any (fun b=>b.1==os))

theorem Packet.reject {gen : Generator} (known : Complete gen) (s : Packet) {ss out}
    (orders : completeOrders s=true) (passed : checked gen s=true)
    (sh : shape ss s.raw) (cf : fits s.graph ss out) (f : fan s.unbranched ss out) : False := by
  let os:=ss.map (fun t=>(t.left,t.right))
  have eq : os.length=s.raw.length:=sh.length_eq
  have seen : os∈arrangements s.raw.length s.raw := eq ▸ appears sh
  have found:=List.all_eq_true.mp orders os seen
  obtain ⟨b,mem,eq⟩:=List.any_eq_true.mp found
  have good:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp passed b mem)
  have ok:=checkOf known (fun p hp=>of_decide_eq_true (List.all_eq_true.mp good.1 p hp))
    (beq_iff_eq.mp eq).symm cf f
  have impossible:=good.2
  rw [ok] at impossible
  contradiction

end Group4.L124536.Anchor

namespace Group4.L124536.Anchor

abbrev Site := Nat × Nat

def armOn (p : Site) (a : Nat) := a.testBit p.1 || a.testBit p.2

def shotPair (p q : Site) (last : Bool × Bool) (arms : Nat × Nat) :=
  let lp := armOn p arms.1
  let rp := armOn p arms.2
  let lq := armOn q arms.1
  let rq := armOn q arms.2
  (last.1 || (lp && rp),
   last.2 || (lp && !lq && (rp || last.1)) || (rp && !rq && (lp || last.1)))

def sepPair (p q : Site) (arms : List (Nat × Nat)) :=
  (arms.foldl (shotPair p q) (false,false)).2

def seeded (p : Site) (arms : List (Nat × Nat)) :=
  arms.any (fun a=>armOn p a.1 && armOn p a.2)

def compPair (p q : Site) (arms : List (Nat × Nat)) :=
  arms.any (fun a=>(armOn p a.1 && !armOn q a.1) || (armOn p a.2 && !armOn q a.2))

theorem Expr.positive {v : Nat→Bool} (e : Expr) (h:e.eval v=true) : ∃i, v i=true := by
  induction e with
  | bot => simp [Expr.eval] at h
  | pin i => exact ⟨i,h⟩
  | join a b ia ib => rcases Bool.or_eq_true_iff.mp h with ha|hb; exact ia ha; exact ib hb
  | meet a b ia _ => exact ia (Bool.and_eq_true_iff.mp h).1

def ScopePair (p q : List Bool) (s : Bool×Bool) :=
  (∀i,p.getD i false=true → s.1=true) ∧ (∀i,p.getD i false=true → q.getD i false=false → s.2=true)

def appendValue (site : Site) (row : List Bool) (s : Step) :=
  (armOn site s.left || s.f.eval (fun k=>row.getD k false)) &&
  (armOn site s.right || s.g.eval (fun k=>row.getD k false))

theorem shotReal {p q : Site} {a b : List Bool} {s : Bool × Bool} (scope : ScopePair a b s)
    (step : Step) :
    (appendValue p a step=true → (shotPair p q s (step.left,step.right)).1=true) ∧
    (appendValue p a step=true → appendValue q b step=false → (shotPair p q s (step.left,step.right)).2=true) := by
  let x := fun k=>a.getD k false
  let y := fun k=>b.getD k false
  have pos (e : Expr) (h : e.eval x=true) : s.1=true := by
    obtain ⟨i,hi⟩:= e.positive h
    exact scope.1 i hi
  have sep (e : Expr) (h : e.eval x=true) (off : e.eval y=false) : s.2=true := by
    obtain ⟨i,_,hp,hq⟩:= e.distinguishes h off
    exact scope.2 i hp hq
  have arm (w : Nat) (e : Expr) (on : (armOn p w || e.eval x)=true) :
      armOn p w=true ∨ s.1=true := (Bool.or_eq_true_iff.mp on).imp_right (pos e)
  have flip (w : Nat) (e : Expr) (on : (armOn p w || e.eval x)=true)
      (off : (armOn q w || e.eval y)=false) : (armOn p w=true ∧ armOn q w=false) ∨ s.2=true := by
    obtain ⟨aq,eq⟩:=Bool.or_eq_false_iff.mp off
    exact (Bool.or_eq_true_iff.mp on).imp (fun ap=>⟨ap,aq⟩) (fun ep=>sep e ep eq)
  constructor
  · intro yes
    obtain ⟨lp,rp⟩:= Bool.and_eq_true_iff.mp yes
    have l:=arm _ _ lp
    have r:=arm _ _ rp
    simp only [shotPair,Bool.or_eq_true,Bool.and_eq_true]
    tauto
  · intro yes no
    obtain ⟨lp,rp⟩:= Bool.and_eq_true_iff.mp yes
    have l:=arm _ _ lp
    have r:=arm _ _ rp
    rcases Bool.and_eq_false_iff.mp no with z|z
    · have lim:=flip _ _ lp z
      simp only [shotPair,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true']
      tauto
    · have lim:=flip _ _ rp z
      simp only [shotPair,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true']
      tauto

theorem snocScope {s t : Bool × Bool} {a b : List Bool} {x y : Bool}
    (len : a.length=b.length) (h : ScopePair a b s) (le : s.1=true → t.1=true)
    (lg : s.2=true → t.2=true) (xok : x=true → t.1=true) (yok : x=true → y=false → t.2=true) :
    ScopePair (a++[x]) (b++[y]) t := by
  constructor
  · intro i hi
    by_cases k : i<a.length
    · exact le (h.1 i (by simpa [List.getD_eq_getElem?_getD,List.getElem?_append,k] using hi))
    · by_cases eq : i=a.length
      · subst i; exact xok (by simpa using hi)
      · have out : a.length+1≤ i := by omega
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simpa using out : (a++[x]).length≤ i)] at hi
  · intro i hi hj
    by_cases k : i<a.length
    · have kb : i<b.length:=len ▸ k
      exact lg (h.2 i (by simpa [List.getD_eq_getElem?_getD,List.getElem?_append,k] using hi)
        (by simpa [List.getD_eq_getElem?_getD,List.getElem?_append,kb] using hj))
    · by_cases eq : i=a.length
      · subst i; exact yok (by simpa using hi) (by simpa [len] using hj)
      · have out : a.length+1≤ i := by omega
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simpa using out : (a++[x]).length≤ i)] at hi

def forward (p : Site) (st : List Bool) (s : Step) := st ++ [appendValue p st s]

theorem scopeFold (ss : List Step) {p q : Site} {a b : List Bool} {s : Bool × Bool}
    (len : a.length=b.length) (h : ScopePair a b s) :
    ScopePair (ss.foldl (forward p) a) (ss.foldl (forward q) b)
      ((ss.map (fun v=>(v.left,v.right))).foldl (shotPair p q) s) := by
  induction ss generalizing a b s with
  | nil => exact h
  | cons v tail ih =>
    simp only [List.map_cons,List.foldl_cons]
    apply ih (by simp [forward,len])
    obtain ⟨hc,hd⟩:=shotReal h v (p:=p) (q:=q)
    apply snocScope len h _ _ hc hd
    · intro z; simp [shotPair,z]
    · intro z; simp [shotPair,z]

theorem scopeRun (ss : List Step) (p q : Site) :
    ScopePair (run ss p.1 p.2) (run ss q.1 q.2)
      ((ss.map (fun v=>(v.left,v.right))).foldl (shotPair p q) (false,false)) :=
  scopeFold ss (a:=[]) (b:=[]) rfl (by simp [ScopePair])

theorem mustSeparate {ss : List Step} {out : Expr} {g : List Nat} (h : fits g ss out)
    (p q : Site) (pb : p.1<g.length ∧ p.2<g.length) (qb : q.1<g.length ∧ q.2<g.length)
    (tp : (g.getD p.1 0).testBit p.2=true) (tq : (g.getD q.1 0).testBit q.2=false) :
    sepPair p q (ss.map (fun t=>(t.left,t.right)))=true := by
  obtain ⟨i,_,hp,hq⟩:=out.distinguishes ((h _ pb.1 _ pb.2).trans tp) ((h _ qb.1 _ qb.2).trans tq)
  exact (scopeRun ss p q).2 _ hp hq

theorem weakBound (p q : Site) (ls : List (Nat×Nat)) (s : Bool×Bool) :
    (ls.foldl (shotPair p q) s).2=true → s.2=true ∨ compPair p q ls=true := by
  induction ls generalizing s with
  | nil => exact Or.inl
  | cons a ls ih =>
    intro h
    rcases ih _ h with first|rest
    · simp only [shotPair,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at first
      simp only [compPair,List.any_cons,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true']
      tauto
    · exact Or.inr (by simp only [compPair,List.any_cons,Bool.or_eq_true] at *; exact Or.inr rest)

theorem compareOf {ss out g raw} (sh : shape ss raw) (h : fits g ss out)
    (p q : Site) (pb : p.1<g.length ∧ p.2<g.length) (qb : q.1<g.length ∧ q.2<g.length)
    (tp : (g.getD p.1 0).testBit p.2=true) (tq : (g.getD q.1 0).testBit q.2=false) :
    compPair p q raw=true := by
  obtain yes|yes := weakBound p q _ _ (mustSeparate h p q pb qb tp tq)
  · contradiction
  · obtain ⟨w,hw,yes⟩:=List.any_eq_true.mp yes
    exact List.any_eq_true.mpr ⟨w,sh.mem_iff.mp hw,yes⟩

end Group4.L124536.Anchor

namespace Group4.L124536.Anchor
open Group4LMeta124412 Finset
theorem Exhausts.carry {N n} {D : OrderedCircuit N} {S : D.Sparse} {Q : Numbered S n}
    {bs : List (Physical Q)} (scope : Exhausts Q bs) {a b : Fin N} (p : a∈D.parents b)
    (off : b∉(bs.map Physical.gate).toFinset) (v : Fin n) (on : D.value {Q.classWire v} a=true) :
    D.value {Q.classWire v} b=true := by
  have ori : D.isOr b=true := by
    cases h:D.isOr b with
    | false => exact False.elim (off (List.mem_toFinset.mpr (scope b ⟨v,h,a,p,on⟩)))
    | true => rfl
  have ng : b∉D.input := by intro hb; simpa [D.inputParents _ hb] using p
  rw [D.gateValue _ _ ng]
  simpa [ori] using (show ∃ z∈D.parents b,D.value {Q.classWire v} z=true from ⟨a,p,on⟩)
end Group4.L124536.Anchor

namespace Group4.L124536.Anchor
open Group4LMeta124412 Finset Relation

variable {N : Nat} {D : OrderedCircuit N}

def SafeStep (D : OrderedCircuit N) (marked : Finset (Fin N)) (a b : Fin N) :=
  a∈D.parents b ∧ b∉marked
abbrev Path (D : OrderedCircuit N) (marked : Finset (Fin N)) := ReflTransGen (SafeStep D marked)

def ValidEnd (S : D.Sparse) (marked : Finset (Fin N)) (tip : Fin N) : Option (Fin N) → Prop
  | none => tip=S.output
  | some gate => gate∈marked ∧ tip∈D.parents gate

private theorem twoUsers {w a b : Fin N} (wa : w∈D.parents a) (wb : w∈D.parents b) (ne : a≠b) :
    2≤D.outdeg w := (Finset.one_lt_card).mpr ⟨a,D.mem_users.mpr wa,b,D.mem_users.mpr wb,ne⟩

private theorem endOther {S : D.Sparse} {mark : Finset (Fin N)} {tip child : Fin N} {gate}
    (valid : ValidEnd S mark tip gate) (next : SafeStep D mark tip child) : 2≤D.outdeg tip := by
  cases gate with
  | none =>
    change tip=S.output at valid
    have hu := D.mem_users.mpr next.1
    simp [valid,S.outputNoUsers] at hu
  | some g =>
    exact twoUsers valid.2 next.1 (fun eq=>next.2 (eq ▸ valid.1))

private theorem endEnd {S : D.Sparse} {mark : Finset (Fin N)} {tip : Fin N} {g h}
    (vg : ValidEnd S mark tip g) (vh : ValidEnd S mark tip h) (sep : g≠h) : 2≤D.outdeg tip := by
  cases g with
  | none =>
    cases h with
    | none => exact False.elim (sep rfl)
    | some h =>
      have no := D.mem_users.mpr vh.2
      change tip=S.output at vg
      simp [vg,S.outputNoUsers] at no
  | some g =>
    cases h with
    | none =>
      have no := D.mem_users.mpr vg.2
      change tip=S.output at vh
      simp [vh,S.outputNoUsers] at no
    | some h => exact twoUsers vg.2 vh.2 (fun eq=>sep (congrArg some eq))

theorem sharedFork {S : D.Sparse} {mark : Finset (Fin N)} {u p q : Fin N} {g h : Option (Fin N)}
    (vp : ValidEnd S mark p g) (vq : ValidEnd S mark q h) (different : (p,g)≠(q,h))
    (toP : Path D mark u p) (toQ : Path D mark u q) :
    ∃ w, 2≤D.outdeg w ∧ Path D mark w p ∧ Path D mark w q := by
  induction toP using ReflTransGen.head_induction_on with
  | refl =>
    rcases toQ.cases_head with eq|⟨b,step,path⟩
    · subst q
      exact ⟨p,endEnd vp vq (fun eq=>different (congrArg (Prod.mk p) eq)),.refl,.refl⟩
    · exact ⟨p,endOther vp step,.refl,path.head step⟩
  | @head u a step path ih =>
    rcases toQ.cases_head with eq|⟨b,bStep,bPath⟩
    · subst q
      exact ⟨u,endOther vq step,path.head step,.refl⟩
    · by_cases same : a=b
      · subst b
        exact ih bPath
      · exact ⟨u,twoUsers step.1 bStep.1 same,path.head step,bPath.head bStep⟩

abbrev Port (N : Nat) := Fin N × Option (Fin N)

def PortOK (S : D.Sparse) (A : Finset (Fin N)) (p : Port N) : Prop :=
  ValidEnd S A p.1 p.2

theorem forkAt {n : Nat} {S : D.Sparse} (Q : Numbered S n) (A : Finset (Fin N))
    (mark : ∀ w, 2≤D.outdeg w → ∃ v : Fin n, Q.unbranchMask.testBit v.val=false ∧
      D.value {Q.classWire v} w=true)
    (carry : ∀ {a b}, a∈D.parents b → b∉A → ∀ v : Fin n,
      D.value {Q.classWire v} a=true → D.value {Q.classWire v} b=true)
    {x : Fin N} {p q : Port N} (_hx : x∈A) (hp : PortOK S A p) (hq : PortOK S A q)
    (ne : p ≠ q) (xp : Path D A x p.1) (xq : Path D A x q.1) :
    ∃ v : Fin n, Q.unbranchMask.testBit v.val=false ∧
        D.value {Q.classWire v} p.1=true ∧ D.value {Q.classWire v} q.1=true := by
  obtain ⟨w,fan,wp,wq⟩:=sharedFork hp hq ne xp xq
  obtain ⟨v,branch,atW⟩:=mark w fan
  have follows {u} (run : Path D A w u) : D.value {Q.classWire v} u=true := by
    induction run with
    | refl => exact atW
    | tail _ step ih => exact carry step.1 step.2 v ih
  exact ⟨v,branch,follows wp,follows wq⟩

end Group4.L124536.Anchor

namespace Group4.L124536.Anchor
open Group4LMeta124412 Finset
variable {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n)

def paired (p q : Fin n) (w : Fin N) := D.value {Q.classWire p, Q.classWire q} w
def single (p : Fin n) (w : Fin N) := D.value {Q.classWire p} w
def readVals (xs : List (Fin N)) (p q : Fin n) := xs.map (paired Q p q)

def RealWord (xs : List (Fin N)) (w : Fin N) (e : Expr) : Prop :=
  (∀ p q, paired Q p q w =
    (single Q p w || single Q q w || e.eval (fun k => (readVals Q xs p q).getD k false))) ∧
  ∀ j, e.uses j → ∃ hj : j<xs.length, Path D xs.toFinset xs[j] w

def stepFor {Q : Numbered S n} (f : Fin N → Expr) (a : Physical Q) : Step :=
  ⟨a.left,a.right,f a.l,f a.r⟩

theorem path_le {A : Finset (Fin N)} {x y : Fin N} (h : Path D A x y) : x≤y := by
  induction h with
  | refl => exact le_rfl
  | tail _ step ih => exact ih.trans (le_of_lt (D.earlier step.1))

theorem paired_parents {w a b : Fin N} (non : w∉D.input)
    (pp : D.parents w={a,b}) (P : Finset (Fin N)) :
    D.value P w=if D.isOr w then (D.value P a || D.value P b) else (D.value P a && D.value P b) := by
  rw [D.gateValue _ _ non,pp]
  cases D.isOr w <;> simp

theorem normalizedWord (bs : List (Physical Q)) (ex : Exhausts Q bs) (w : Fin N) :
    ∃ e, RealWord Q (bs.map Physical.gate) w e := by
  classical
  let xs:=bs.map Physical.gate
  change ∃ e, RealWord Q xs w e
  induction w using (measure (fun v : Fin N=>v.val)).wf.induction with
  | h w ih =>
    by_cases marked : w∈xs
    · let j:=xs.idxOf w
      have hj : j<xs.length := List.idxOf_lt_length_of_mem marked
      have eq : xs[j]=w := List.getElem_idxOf hj
      refine ⟨.pin j,?_,?_⟩
      · intro p q
        have e : (readVals Q xs p q).getD j false=paired Q p q w := by
          simp [readVals,hj,eq]
        have a : single Q p w=true → paired Q p q w=true :=
          D.value_mono (by simp) w
        have b : single Q q w=true → paired Q p q w=true :=
          D.value_mono (by simp) w
        simp only [Expr.eval,e]
        cases h1 : single Q p w <;> cases h2 : single Q q w <;> simp_all
      · intro i hi
        obtain rfl : j=i := hi
        exact ⟨hj,eq ▸ Relation.ReflTransGen.refl⟩
    · by_cases raw : w∈D.input
      · refine ⟨.bot,?_,fun _ h=>False.elim h⟩
        intro p q
        simp [paired,single,D.inputValue _ _ raw,Expr.eval]
      · obtain ⟨a,b,_,ps⟩:=Finset.card_eq_two.mp (D.parentsCard _ raw)
        have pa : a∈D.parents w:=by simp [ps]
        have pb : b∈D.parents w:=by simp [ps]
        obtain ⟨ea,va,pathsA⟩:=ih a (D.earlier pa)
        obtain ⟨eb,vb,pathsB⟩:=ih b (D.earlier pb)
        have paths (j : Nat) (u : ea.uses j ∨ eb.uses j) :
            ∃ hj : j<xs.length, Path D xs.toFinset xs[j] w := by
          rcases u with ha|hb
          · obtain ⟨h,path⟩:=pathsA j ha
            exact ⟨h,path.tail ⟨pa,by simpa using marked⟩⟩
          · obtain ⟨h,path⟩:=pathsB j hb
            exact ⟨h,path.tail ⟨pb,by simpa using marked⟩⟩
        have pv (p q): paired Q p q w = if D.isOr w then
            (paired Q p q a || paired Q p q b) else (paired Q p q a && paired Q p q b) :=
          paired_parents raw ps _
        have sv (p): single Q p w = if D.isOr w then
            (single Q p a || single Q p b) else (single Q p a && single Q p b) :=
          paired_parents raw ps _
        cases op : D.isOr w with
        | true =>
          refine ⟨.join ea eb,?_,paths⟩
          intro p q
          simp only [pv,sv,op,ite_true,va p q,vb p q,Expr.eval]
          ac_rfl
        | false =>
          have off (p : Fin n) (v : Fin N) (h : v∈D.parents w) : single Q p v=false := by
            apply Bool.eq_false_iff.mpr
            exact fun yes=>marked (ex w ⟨p,op,v,h,yes⟩)
          refine ⟨.meet ea eb,?_,paths⟩
          intro p q
          simp [pv,sv,op,va p q,vb p q,off _ _ pa,off _ _ pb,Expr.eval]
end Group4.L124536.Anchor

namespace Group4.L124536.Anchor
open Group4LMeta124412 Finset
variable {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} {Q : Numbered S n}

theorem eval_agree (e : Expr) {x y : Nat → Bool}
    (same : ∀ k, e.uses k → x k=y k) : e.eval x=e.eval y := by
  induction e with
  | bot => rfl
  | pin i => exact same i rfl
  | join a b ih jh =>
    change (a.eval x || b.eval x) = (a.eval y || b.eval y)
    rw [ih (fun k h=>same k (Or.inl h)),jh (fun k h=>same k (Or.inr h))]
  | meet a b ih jh =>
    change (a.eval x && b.eval x) = (a.eval y && b.eval y)
    rw [ih (fun k h=>same k (Or.inl h)),jh (fun k h=>same k (Or.inr h))]

def increasing (bs : List (Physical Q)) := bs.Pairwise fun a b=>a.gate≤b.gate

theorem priorRead {bs : List (Physical Q)} (ord : increasing bs)
    (f : Fin N → Expr) (hf : ∀ w,RealWord Q (bs.map Physical.gate) w (f w))
    {i : Nat} (hi : i<bs.length) {x : Fin N} (hx : x∈D.parents bs[i].gate)
    (p q : Fin n) :
    (f x).eval (fun k=>((readVals Q (bs.map Physical.gate) p q).take i).getD k false) =
    (f x).eval (fun k=>(readVals Q (bs.map Physical.gate) p q).getD k false) := by
  apply eval_agree
  intro k uses
  obtain ⟨hk,path⟩:=(hf x).2 k uses
  have hkb : k<bs.length:=by simpa using hk
  have lt : bs[k].gate<bs[i].gate:=by
    simpa using lt_of_le_of_lt (path_le path) (D.earlier hx)
  have ki : k < i := by
    by_contra! bad
    rcases eq_or_lt_of_le bad with eq|less
    · subst k; exact lt_irrefl _ lt
    · exact (not_le_of_gt lt) ((List.pairwise_iff_getElem.mp ord) i k hi hkb less)
  have hkv : k<(readVals Q (bs.map Physical.gate) p q).length := by simpa [readVals] using hkb
  simp [ki,hkv]

theorem prefixRun (bs : List (Physical Q)) (ord : increasing bs)
    (f : Fin N → Expr) (hf : ∀ w,RealWord Q (bs.map Physical.gate) w (f w)) (p q : Fin n) :
    ∀ i≤bs.length, run ((bs.take i).map (stepFor f)) p.val q.val =
      (readVals Q (bs.map Physical.gate) p q).take i := by
  intro i
  induction i with
  | zero => simp [run]
  | succ i ih =>
    intro lim
    have hi : i<bs.length := by omega
    have hi' : i<(readVals Q (bs.map Physical.gate) p q).length := by simpa [readVals] using hi
    let a := bs[i]
    have ih' := ih (by omega)
    rw [List.take_succ_eq_append_getElem hi,List.take_succ_eq_append_getElem hi']
    simp only [List.map_append,List.map_cons,List.map_nil]
    unfold run at ih' ⊢
    rw [List.foldl_append,ih']
    simp only [List.foldl_cons,List.foldl_nil,readVals,List.getElem_map]
    apply congrArg (fun v=>((bs.map Physical.gate).map (paired Q p q)).take i ++ [v])
    let short := fun k => ((readVals Q (bs.map Physical.gate) p q).take i).getD k false
    change ((a.left.testBit p.val || a.left.testBit q.val || (f a.l).eval short) &&
             (a.right.testBit p.val || a.right.testBit q.val || (f a.r).eval short))=paired Q p q a.gate
    dsimp only [short]
    rw [priorRead ord f hf hi a.pl p q,priorRead ord f hf hi a.pr p q]
    have left := (hf a.l).1 p q
    have right := (hf a.r).1 p q
    rw [show single Q p a.l=a.left.testBit p.val from a.sl p,
      show single Q q a.l=a.left.testBit q.val from a.sl q] at left
    rw [show single Q p a.r=a.right.testBit p.val from a.sr p,
      show single Q q a.r=a.right.testBit q.val from a.sr q] at right
    rw [←left,←right]
    have raw : a.gate∉D.input := fun mem=>by
      have h:=a.pl
      simp [D.inputParents a.gate mem] at h
    have gate:=paired_parents raw (OrderedCircuit.parent_pair_of_card a.pl a.pr a.diff)
      ({Q.classWire p,Q.classWire q})
    simpa [a.op,paired] using gate.symm

theorem fitsOfPhysical {Q : Numbered S n} (bs : List (Physical Q)) (ord : increasing bs)
    (f : Fin N → Expr) (hf : ∀ w,RealWord Q (bs.map Physical.gate) w (f w)) :
    fits Q.actualGraph (bs.map (stepFor f)) (f S.output) := by
  intro a ha b hb
  let p : Fin n:=⟨a,Q.graph_length ▸ ha⟩
  let q : Fin n:=⟨b,Q.graph_length ▸ hb⟩
  have r:=prefixRun bs ord f hf p q bs.length (Nat.le_refl _)
  have size : (readVals Q (bs.map Physical.gate) p q).length = bs.length := by simp [readVals]
  rw [List.take_of_length_le (Nat.le_refl _),List.take_of_length_le size.le] at r
  change (f S.output).eval (fun k=>(run (bs.map (stepFor f)) p.val q.val).getD k false)=_
  rw [r]
  have v:=(hf S.output).1 p q
  have sp : single Q p S.output=false := S.singletonFalse _ (Q.classWire_raw p)
  have sq : single Q q S.output=false := S.singletonFalse _ (Q.classWire_raw q)
  simp only [sp,sq,Bool.false_or] at v
  rw [←v]
  exact Bool.eq_iff_iff.mpr (Q.graph_bit p q).symm

theorem orderedSlots (bs : List (Physical Q)) : ∃ cs, cs.Perm bs ∧ increasing cs := by
  let cmp (a b : Physical Q) := decide (a.gate≤b.gate)
  refine ⟨bs.mergeSort cmp,List.mergeSort_perm _ _,?_⟩
  have trans (a b c : Physical Q) : cmp a b → cmp b c → cmp a c := by
    simpa [cmp] using (le_trans : a.gate≤b.gate → b.gate≤c.gate → a.gate≤c.gate)
  have total (a b : Physical Q) : (cmp a b || cmp b a)=true := by simp [cmp,le_total]
  simpa [increasing,cmp] using List.pairwise_mergeSort trans total bs

end Group4.L124536.Anchor

namespace Group4.L124536.Anchor
open Group4LMeta124412 Finset
variable {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} {Q : Numbered S n}

def physicalPorts (out : Fin N) : List (Physical Q) → List (Port N × Nat)
  | [] => [((out,none),0)]
  | b::bs => ((b.l,some b.gate),b.left) :: ((b.r,some b.gate),b.right) :: physicalPorts out bs

theorem physicalPortsMap (f : Fin N → Expr) (out : Fin N) (bs : List (Physical Q)) :
    ports (bs.map (stepFor f)) (f out) =
      (physicalPorts out bs).map (fun b => (f b.1.1,b.2)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change _ :: _ :: ports (bs.map (stepFor f)) (f out) =
      _ :: _ :: (physicalPorts out bs).map _
    rw [ih]
    rfl

private theorem physicalPortsCases {b : Port N × Nat} {out : Fin N} {bs : List (Physical Q)}
    (mem : b∈physicalPorts out bs) :
    b=((out,none),0) ∨ ∃ a∈bs,b=((a.l,some a.gate),a.left) ∨ b=((a.r,some a.gate),a.right) := by
  induction bs with
  | nil => exact Or.inl (List.mem_singleton.mp mem)
  | cons a bs ih =>
    rcases List.mem_cons.mp mem with rfl|rest
    · exact Or.inr ⟨a,List.mem_cons_self,Or.inl rfl⟩
    rcases List.mem_cons.mp rest with rfl|h
    · exact Or.inr ⟨a,List.mem_cons_self,Or.inr rfl⟩
    rcases ih h with top|⟨k,km,kp⟩
    · exact Or.inl top
    · exact Or.inr ⟨k,List.mem_cons_of_mem _ km,kp⟩

theorem physicalPortsNodup {bs : List (Physical Q)} (nd : (bs.map Physical.gate).Nodup) (out : Fin N) :
    ((physicalPorts out bs).map Prod.fst).Nodup := by
  induction bs with
  | nil => simp [physicalPorts]
  | cons b bs ih =>
    obtain ⟨new,tail⟩:=List.nodup_cons.mp nd
    have fresh (w : Fin N) : (w,some b.gate)∉(physicalPorts out bs).map Prod.fst := by
      intro h
      obtain ⟨v,vm,eq⟩:=List.mem_map.mp h
      rcases physicalPortsCases vm with rfl|⟨a,am,rfl|rfl⟩
      · simp at eq
      all_goals exact new (List.mem_map.mpr ⟨a,am,Option.some.inj (congrArg Prod.snd eq)⟩)
    simp [physicalPorts,b.diff,fresh,ih tail]

theorem physicalPortsValid {bs : List (Physical Q)} {p : Port N × Nat}
    (mem : p∈physicalPorts S.output bs) :
    PortOK S (bs.map Physical.gate).toFinset p.1 ∧ ∀ i : Fin n,
      D.value {Q.classWire i} p.1.1=p.2.testBit i.val := by
  rcases physicalPortsCases mem with rfl | ⟨z,zm,rfl|rfl⟩
  · exact ⟨rfl,fun i=>by simpa using S.singletonFalse _ (Q.classWire_raw i)⟩
  · exact ⟨⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,zm,rfl⟩),z.pl⟩,z.sl⟩
  · exact ⟨⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,zm,rfl⟩),z.pr⟩,z.sr⟩

theorem fanOfPhysical {Q : Numbered S n} (bound : n≤12) (bs : List (Physical Q))
    (nd : (bs.map Physical.gate).Nodup) (ex : Exhausts Q bs) (marked : Marked Q)
    (f : Fin N → Expr) (hf : ∀w,RealWord Q (bs.map Physical.gate) w (f w)) :
    fan Q.unbranchMask (bs.map (stepFor f)) (f S.output) := by
  unfold fan
  rw [physicalPortsMap]
  let raw:=physicalPorts S.output bs
  intro v a b ne useA useB
  let ia : Fin raw.length := ⟨a.val,by simpa [raw] using a.isLt⟩
  let ib : Fin raw.length := ⟨b.val,by simpa [raw] using b.isLt⟩
  let pa := raw.get ia
  let pb := raw.get ib
  have oa : ((physicalPorts S.output bs).map (fun b => (f b.1.1,b.2))).get a = (f pa.1.1,pa.2) := by
    simp [pa,ia,raw,List.get_eq_getElem]
  have ob : ((physicalPorts S.output bs).map (fun b => (f b.1.1,b.2))).get b = (f pb.1.1,pb.2) := by
    simp [pb,ib,raw,List.get_eq_getElem]
  rw [oa] at useA ⊢
  rw [ob] at useB ⊢
  have dport : pa.1≠pb.1 := by
    intro h
    have vn := physicalPortsNodup nd S.output
    have eq : (raw.map Prod.fst)[a.val]'(by simpa [ia] using ia.isLt) =
        (raw.map Prod.fst)[b.val]'(by simpa [ib] using ib.isLt) := by
      simpa [pa,pb,List.get_eq_getElem,ia,ib] using h
    exact ne (Fin.ext (vn.getElem_inj.mp eq))
  obtain ⟨va,la⟩ := (hf pa.1.1).2 v useA
  obtain ⟨_,lb⟩ := (hf pb.1.1).2 v useB
  have ag:=physicalPortsValid (bs:=bs) (p:=pa) (List.get_mem raw ia)
  have bg:=physicalPortsValid (bs:=bs) (p:=pb) (List.get_mem raw ib)
  obtain ⟨j,nbranch,jp,jq⟩:=forkAt Q _ marked ex.carry
    (List.mem_toFinset.mpr (List.getElem_mem va)) ag.1 bg.1 dport la lb
  exact ⟨j.val,lt_of_lt_of_le j.isLt bound,nbranch,(ag.2 j).symm.trans jp,(bg.2 j).symm.trans jq⟩

end Group4.L124536.Anchor

namespace Group4.L124536.Anchor
open Group4LMeta124412 Finset

def Normalizer : Prop := ∀ {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n)
  (bs : List (Physical Q)), n≤12 → (bs.map Physical.gate).Nodup → Exhausts Q bs → Marked Q →
    ∃ ss out, shape ss (bs.map Physical.label) ∧ fits Q.actualGraph ss out ∧ fan Q.unbranchMask ss out

theorem physicalNormalizer : Normalizer := by
  classical
  intro N n D S Q bs bound nd ex marked
  obtain ⟨cs,perm,ord⟩:=orderedSlots bs
  have p := perm.map Physical.gate
  have csnd := p.nodup_iff.mpr nd
  have csex : Exhausts Q cs := fun w h=>p.mem_iff.mpr (ex w h)
  choose f hf using normalizedWord Q cs csex
  refine ⟨cs.map (stepFor f),f S.output,?_,fitsOfPhysical cs ord f hf,fanOfPhysical bound cs csnd csex marked f hf⟩
  unfold shape
  rw [List.map_map]
  exact perm.map Physical.label

end Group4.L124536.Anchor

namespace Group4.L124536
open Group4LMeta124412 Finset
open scoped BigOperators
namespace Trim
def paid {N : Nat} (D : OrderedCircuit N) (Z : Finset (Fin N)) :=
  (univ : Finset (Fin N)).filter fun w=>w∉D.input ∧ w∉Z ∧ (D.parents w ∩ Z)=∅
end Trim
end Group4.L124536
namespace Group4.L124536.Dictionary
open Finset

def Build (goals : Finset Nat) : Nat → Finset Nat → Prop
  | 0, S => goals ⊆ S
  | k+1,S => Build goals k S ∨ ∃ a∈S, ∃ b∈S, ∃ d:Bool,
      Build goals k (insert (if d then a ||| b else a &&& b) S)
def arms (ls : List (Nat×Nat)) := (ls.flatMap (fun z=>[z.1,z.2])).toFinset
def roots (n : Nat) := (range n).image (fun v=>1<<<v)
def inters (ls : List (Nat×Nat)) := (ls.map (fun z=>z.1 &&& z.2)).toFinset
def newCount (ls : List (Nat×Nat)) := ls.countP (fun z=> z.1!=0 && z.2!=0 && (z.1 &&& z.2)==0)
def overlapCount (ls : List (Nat×Nat)) := ls.countP (fun z=>(z.1 &&& z.2)!=0)
end Group4.L124536.Dictionary
namespace Group4.L124536
open Group4LMeta124412 Finset
open scoped BigOperators
namespace Dictionary
def fresh {N : Nat} (D : OrderedCircuit N) (Z : Finset (Fin N)) :=
  (univ : Finset (Fin N)).filter fun w=>w∉D.input ∧ w∈Z ∧ (D.parents w ∩ Z)=∅
theorem numSingleton {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (Z : Finset (Fin N)) (n : Nat)
    (inputs : (D.input \ Z).card ≤ n)
    (zero : ∀ w∉D.input, D.parents w ⊆ Z → w∈Z) :
    (Trim.paid D Z).card+2*(fresh D Z).card ≤ S.excess+n := by
  classical
  have edges : Z.card ≤ (∑ w : Fin N, (D.parents w ∩ Z).card)+1 := by
    rw [←sum_uses D.parents Z]
    change Z.card ≤ (∑ w ∈ Z,D.outdeg w)+1
    have used : (Z.erase S.output).card ≤ ∑ w ∈ Z.erase S.output,D.outdeg w := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun w hw=>S.everyWireUsed w (ne_of_mem_erase hw)
    have incl:=Finset.sum_le_sum_of_subset (f:=D.outdeg) (Finset.erase_subset S.output Z)
    have size : Z.card ≤ (Z.erase S.output).card+1 := by
      by_cases inside:S.output∈Z
      · rw [Finset.card_erase_of_mem inside];omega
      · rw [Finset.erase_eq_of_notMem inside];omega
    omega
  have bound : (∑ w : Fin N, (D.parents w ∩ Z).card) + (Trim.paid D Z).card + 2*(fresh D Z).card + D.input.card
      ≤ N + (Z \ D.input).card := by
    let count (A : Finset (Fin N)) := ∑ w : Fin N, (if w∈A then 1 else 0)
    have num (A : Finset (Fin N)) : count A=A.card := by simp [count]
    rw [two_mul, ← num (Trim.paid D Z), ← num (fresh D Z), ← num D.input, ← num (Z \ D.input)]
    have size : N = ∑ _ : Fin N, 1 := by simp
    apply le_trans (b := (∑ _ : Fin N, 1) + count (Z \ D.input)) _ (by rw [←size])
    unfold count
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    by_cases inp : w∈D.input
    · simp [D.inputParents _ inp,Trim.paid,fresh,inp]
    · have deg:=D.parentsCard w inp
      have lim: (D.parents w ∩ Z).card ≤ 2 := deg ▸ Finset.card_le_card (Finset.inter_subset_left : D.parents w ∩ Z ⊆ D.parents w)
      by_cases zw : w∈Z
      · by_cases empty : D.parents w ∩ Z=∅
        · simp [Trim.paid,fresh,inp,zw,empty]
        · simp [Trim.paid,fresh,inp,zw,empty];omega
      · by_cases empty : D.parents w ∩ Z=∅
        · simp [Trim.paid,fresh,inp,zw,empty]
        · have less : (D.parents w ∩ Z).card < 2 := by
            by_contra! opposite
            have same:=Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : D.parents w ∩ Z ⊆ D.parents w) (by omega : (D.parents w).card ≤ (D.parents w ∩ Z).card)
            exact zw (zero w inp (Finset.inter_eq_left.mp same))
          simp [Trim.paid,fresh,inp,zw,empty]; omega
  have a:=Finset.card_sdiff_add_card_inter Z D.input
  have b:=Finset.card_sdiff_add_card_inter D.input Z
  rw [Finset.inter_comm D.input Z] at b
  have positive : 0<N := Nat.zero_lt_of_lt S.output.isLt
  have count:=S.excess_count positive
  have leN : D.input.card ≤ N := by simpa using Finset.card_le_card (Finset.subset_univ D.input)
  omega
end Dictionary
end Group4.L124536
namespace Group4.L124536.Dictionary
open Group4LMeta124412 Group4.L124412.Finite Finset Anchor
variable {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n)

private def sigBit (w : Fin N) (i : Nat) : Bool :=
  if h : i<n then D.value {Q.classWire ⟨i,h⟩} w else false
def sig (w : Fin N) := maskOf ((List.range n).filter (sigBit Q w))
theorem sigTest (w : Fin N) (i : Nat) : (sig Q w).testBit i = sigBit Q w i := by
  unfold sig
  rw [maskOf_bit]
  by_cases h : i<n <;> simp [sigBit,h]

theorem sigLow {w : Fin N} {a : Nat} (small : a<2^n)
    (h : ∀ i : Fin n, D.value {Q.classWire i} w = a.testBit i.val) : sig Q w=a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [sigTest]
  by_cases lb:i<n
  · simpa [sigBit,lb] using h ⟨i,lb⟩
  · simpa [sigBit,lb] using (Nat.testBit_lt_two_pow (small.trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt lb)))).symm

theorem sigRaw {w : Fin N} (hw : w∈D.input) :
    sig Q w=0 ∨ ∃ i:Fin n,w=Q.classWire i ∧ sig Q w=1<<<i.val := by
  by_cases hv:∃ i:Fin n,w=Q.classWire i
  · obtain ⟨i,rfl⟩:=hv
    refine Or.inr ⟨i,rfl,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    rw [sigTest,one_shift_test]
    by_cases h:j<n
    · simp only [sigBit,h,dite_eq_left,D.inputValue _ _ hw,mem_singleton]
      rw [decide_eq_decide]
      constructor
      · intro e
        exact (congrArg Fin.val (Q.classWire_injective e)).symm
      · intro e
        apply congrArg Q.classWire
        exact Fin.ext e.symm
    · simp [sigBit,h,show j≠i.val by omega]
  · left
    apply Nat.eq_of_testBit_eq
    intro j
    rw [sigTest]
    by_cases h:j<n
    · have ne:w≠Q.classWire ⟨j,h⟩:=fun eq=>hv ⟨_,eq⟩
      simp [sigBit,h,D.inputValue _ _ hw,ne]
    · simp [sigBit,h]

theorem sigPair {w a b : Fin N} (hw : w∉D.input) (parents : D.parents w={a,b}) :
    sig Q w=if D.isOr w then (sig Q a ||| sig Q b) else (sig Q a &&& sig Q b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have eq (P : Finset (Fin N)) :
      D.value P w=if D.isOr w then (D.value P a || D.value P b) else (D.value P a && D.value P b) := by
    rw [D.gateValue _ _ hw,parents]
    cases D.isOr w <;> simp
  cases hg : D.isOr w <;> by_cases h:i<n <;> simp [hg,Nat.testBit_and,Nat.testBit_or,sigTest,sigBit,h,eq]

theorem sigParents (p : Physical Q) : D.parents p.gate={p.l,p.r} := by
  have non:p.gate∉D.input := by
    intro h
    have v:=p.pl
    rw [D.inputParents _ h] at v
    exact notMem_empty _ v
  symm
  apply Finset.eq_of_subset_of_card_le _ (by simp [non,p.diff,D.parentsCard])
  exact (insert_subset_iff.mpr ⟨p.pl,singleton_subset_iff.mpr p.pr⟩)

theorem sigGate (p : Physical Q) :
    sig Q p.gate = (sig Q p.l &&& sig Q p.r) := by
  have non:p.gate∉D.input := by
    intro h
    have v:=p.pl
    rw [D.inputParents _ h] at v
    exact notMem_empty _ v
  rw [sigPair Q non (sigParents Q p),p.op]
  rfl
end Group4.L124536.Dictionary
namespace Group4.L124536.Dictionary
open Finset
theorem scanWires {N : Nat} (val : Fin N → Nat) (paid : Finset (Fin N))
    (base goals : Finset Nat)
    (done : ∀ g∈goals, g∈base ∨ ∃ i, val i=g)
    (step : ∀ w∈paid,∃ a<w, ∃ b<w, ∃ d:Bool,val w=if d then val a ||| val b else val a &&& val b)
    (copy : ∀ w∉paid,val w∈base ∨ ∃ a<w,val w=val a) :
    Build goals paid.card base := by
  classical
  have scan (j:Nat) (ss:Finset Nat) (hb:base ⊆ ss) (prev:∀ v:Fin N,v.val<j → val v∈ss) :
      Build goals (paid.filter (fun z=>j≤z.val)).card ss := by
    induction hj : N-j using Nat.strong_induction_on generalizing j ss with
    | ind k ih =>
      by_cases lt:j<N
      · let w:Fin N:=⟨j,lt⟩
        have next : N-(j+1)<k := by omega
        have only : ∀ v:Fin N,v.val<j+1 → v≠w → v.val<j := by
          intro v hv ne
          have hne:v.val≠j:=fun eq=>ne (Fin.ext eq)
          omega
        by_cases mem:w∈paid
        · obtain ⟨a,ha,b,hh,d,hw⟩:=step w mem
          have eq : paid.filter (fun z=>j≤z.val) = insert w (paid.filter (fun z=>j+1≤z.val)) := by
            ext v
            by_cases h:v=w
            · subst v; simp [w,mem]
            · have hne:v.val≠j:=fun e=>h (Fin.ext e)
              simp only [mem_filter,mem_insert]
              constructor
              · rintro ⟨hr,hl⟩; exact Or.inr ⟨hr,by omega⟩
              · rintro (e|⟨hv,hl⟩); exact (h e).elim; exact ⟨hv,by omega⟩
          rw [eq,card_insert_of_notMem (by simp [w])]
          refine Or.inr ⟨_,prev a ha,_,prev b hh,d,?_⟩
          rw [←hw]
          refine ih _ next (j+1) _ (hb.trans (subset_insert _ _)) ?_ rfl
          intro v hv
          by_cases e:v=w
          · simp [e]
          · exact mem_insert_of_mem (prev v (only v hv e))
        · have eq : paid.filter (fun z=>j≤z.val) = paid.filter (fun z=>j+1≤z.val) := by
            ext v
            simp only [mem_filter]
            by_cases e:v=w
            · subst v; simp [mem]
            · have hne:v.val≠j:=fun h=>e (Fin.ext h)
              exact and_congr_right fun _=> ⟨fun lo=>Nat.succ_le_of_lt (lt_of_le_of_ne lo (Ne.symm hne)), Nat.le_trans (Nat.le_succ j)⟩
          rw [eq]
          refine ih _ next (j+1) ss hb ?_ rfl
          intro v hv
          by_cases e:v=w
          · subst v
            obtain (raw|⟨v,hs,matchv⟩):=copy w mem
            · exact hb raw
            · exact matchv ▸ prev v hs
          · exact prev v (only v hv e)
      · have emp : paid.filter (fun z=>j≤z.val)=∅ := by
          apply filter_eq_empty_iff.mpr
          intro z _
          have:=z.isLt
          omega
        rw [emp,card_empty]
        intro g hg
        rcases done g hg with h|⟨i,rfl⟩
        · exact hb h
        · exact prev i (lt_of_lt_of_le i.isLt (Nat.le_of_not_gt lt))
  simpa using scan 0 base (fun _ h=>h) (by simp)
end Group4.L124536.Dictionary
namespace Group4.L124536.Dictionary
open Group4LMeta124412 Finset Anchor
variable {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n)

def tagged (bs : List (Physical Q)) (p : Nat×Nat→Bool) :=
    ((bs.filter (fun z=>p z.label)).map Physical.gate).toFinset

theorem taggedCard {bs : List (Physical Q)} (nd : (bs.map Physical.gate).Nodup) (p : Nat×Nat→Bool) :
    (tagged Q bs p).card = (bs.map Physical.label).countP p := by
  unfold tagged
  rw [List.toFinset_card_of_nodup (nd.sublist ((List.filter_sublist).map Physical.gate))]
  simp [List.countP_eq_length_filter,List.filter_map,Function.comp_def]

theorem signatureBound (bs : List (Physical Q)) (nd : (bs.map Physical.gate).Nodup)
    (bound : ∀ p∈bs,p.left<2^n ∧ p.right<2^n) :
    ∃ k, k+overlapCount (bs.map Physical.label)+2*newCount (bs.map Physical.label)≤S.excess+n ∧
      Build (arms (bs.map Physical.label)) k (insert 0 (roots n ∪ inters (bs.map Physical.label))) := by
  classical
  let ls:=bs.map Physical.label
  let Z := (univ : Finset (Fin N)).filter (fun w=>sig Q w=0)
  let O := tagged Q bs (fun z=>(z.1 &&& z.2)!=0)
  let F := tagged Q bs (fun z=> z.1!=0 && z.2!=0 && (z.1 &&& z.2)==0)
  let T := (Trim.paid D Z) \ O
  let init := insert 0 (roots n ∪ inters ls)
  have faces {p : Physical Q} (m:p∈bs) :
      sig Q p.l=p.left ∧ sig Q p.r=p.right ∧ sig Q p.gate=p.left &&& p.right := by
    obtain ⟨a,b⟩ := bound p m
    have l:=sigLow Q a p.sl
    have r:=sigLow Q b p.sr
    exact ⟨l,r,by rw [sigGate Q p,l,r]⟩
  have notRaw (p:Physical Q) :p.gate∉D.input := by
    intro h
    have v:=p.pl
    rw [D.inputParents _ h] at v
    exact notMem_empty _ v
  have oo : O⊆Trim.paid D Z := by
    intro w hw
    obtain ⟨p,mem,hg,rfl⟩ : ∃ p,p∈bs ∧ (p.left &&& p.right)≠0 ∧ p.gate=w := by
      simpa [O,tagged,Physical.label,and_assoc] using hw
    obtain ⟨l,r,t⟩:=faces mem
    have lne:p.left≠0 := by intro eq; simp [eq] at hg
    have rne:p.right≠0 := by intro eq; simp [eq] at hg
    simp [Trim.paid,notRaw p,Z,t,hg,sigParents Q p,l,r,lne,rne,Finset.disjoint_left,←disjoint_iff_inter_eq_empty]
  have ff : F⊆fresh D Z := by
    intro w hw
    obtain ⟨p,mem,la,rb,zero,rfl⟩ : ∃ p,p∈bs ∧ p.left≠0 ∧ p.right≠0 ∧ p.left &&& p.right=0 ∧ p.gate=w := by
      simpa [F,tagged,Physical.label,and_assoc] using hw
    obtain ⟨l,r,t⟩:=faces mem
    simp [fresh,Z,notRaw p,t,zero,sigParents Q p,l,r,la,rb,Finset.disjoint_left,←disjoint_iff_inter_eq_empty]
  have inp : (D.input \ Z).card≤n := by
    calc
      _ ≤ ((univ : Finset (Fin n)).image Q.classWire).card := by
        apply card_le_card
        intro w h
        obtain ⟨hr,hn⟩:=mem_sdiff.mp h
        obtain (hz|⟨i,rfl,_⟩):=sigRaw Q hr
        · exact (hn (by simp [Z,hz])).elim
        · exact mem_image_of_mem _ (mem_univ _)
      _ ≤ _ := by simpa using (card_image_le (f:=Q.classWire) (s:=univ))
  have zclosed : ∀w∉D.input,D.parents w⊆Z → w∈Z := by
    intro w hw sub
    obtain ⟨a,b,_,ps⟩:=Finset.card_eq_two.mp (D.parentsCard _ hw)
    have za:sig Q a=0 := by simpa [Z] using sub (by simp [ps] : a∈D.parents w)
    have zb:sig Q b=0 := by simpa [Z] using sub (by simp [ps] : b∈D.parents w)
    simp [Z,sigPair Q hw ps,za,zb]
  have num:=numSingleton S Z n inp zclosed
  refine ⟨T.card,?_,?_⟩
  · have split := card_sdiff_of_subset oo
    have ocard : O.card=overlapCount ls := taggedCard Q nd _
    have fcard : F.card=newCount ls := taggedCard Q nd _
    have sizeO := card_le_card oo
    have sizeF := card_le_card ff
    change (Trim.paid D Z \ O).card+overlapCount ls+2*newCount ls≤S.excess+n
    omega
  · apply scanWires (sig Q) T init
    · intro g hg
      obtain ⟨p,hp,e⟩ : ∃p∈bs,g=p.left ∨ g=p.right := by
        simpa [arms,ls,Physical.label,List.mem_flatMap,and_or_left,exists_or,or_assoc] using hg
      obtain ⟨l,r,_⟩:=faces hp
      exact Or.inr (e.elim (fun e=>⟨_,l.trans e.symm⟩) (fun e=>⟨_,r.trans e.symm⟩))
    · intro w hw
      have non := ((mem_filter.mp (mem_sdiff.mp hw).1).2).1
      obtain ⟨a,b,_,ps⟩:=card_eq_two.mp (D.parentsCard _ non)
      exact ⟨a,D.earlier (by simp [ps]),b,D.earlier (by simp [ps]),D.isOr w,sigPair Q non ps⟩
    · intro w out
      by_cases free : w∈O
      · obtain ⟨p,hp,_,rfl⟩ : ∃p,p∈bs ∧ (p.left &&& p.right)≠0 ∧ p.gate=w := by
          simpa [O,tagged,Physical.label,and_assoc] using free
        left
        have e := (faces hp).2.2
        simp only [init,mem_insert,mem_union,inters,List.mem_toFinset,List.mem_map,ls]
        exact Or.inr (Or.inr ⟨_,⟨p,hp,rfl⟩,e.symm⟩)
      · by_cases ra:w∈D.input
        · obtain (eq|⟨i,_,eq⟩):=sigRaw Q ra
          · left; simp [init,eq]
          · left; apply mem_insert_of_mem; apply mem_union_left
            exact eq ▸ mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,rfl⟩
        · by_cases zero:sig Q w=0
          · left; simp [init,zero]
          · have hp : (D.parents w ∩ Z)≠∅ := by
              intro empty
              exact out (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ra,by simpa [Z] using zero,empty⟩,free⟩)
            obtain ⟨a,b,_,ps⟩:=card_eq_two.mp (D.parentsCard _ ra)
            have one : sig Q a=0 ∨ sig Q b=0 := by
              obtain ⟨v,hv⟩:=nonempty_iff_ne_empty.mpr hp
              obtain ⟨inpar,inh⟩:=mem_inter.mp hv
              simp [ps] at inpar
              rcases inpar with rfl|rfl <;> simp_all [Z]
            right
            have val:=sigPair Q ra ps
            rcases one with h|h
            · refine ⟨b,D.earlier (by simp [ps]),?_⟩
              cases o:D.isOr w <;> simp_all
            · refine ⟨a,D.earlier (by simp [ps]),?_⟩
              cases o:D.isOr w <;> simp_all
end Group4.L124536.Dictionary
namespace Group4.L124536
open Group4LMeta124412 Anchor Finset
namespace Dictionary

def Feasible (n : Nat) (ls : List (Nat×Nat)) := ∃ k,
    k+overlapCount ls+2*newCount ls≤n+6 ∧ Build (arms ls) k (insert 0 (roots n∪inters ls))

theorem Feasible.perm {n p q} (f : Feasible n p) (eq:p.Perm q) : Feasible n q := by
  obtain ⟨k,hk,h⟩:=f
  have aa : arms p = arms q := by
    ext v;exact (List.mem_toFinset.trans ((eq.flatMap_right _).mem_iff.trans List.mem_toFinset.symm))
  have ii : inters p = inters q := by
    ext v;exact (List.mem_toFinset.trans ((eq.map _).mem_iff.trans List.mem_toFinset.symm))
  rw [aa,ii] at h
  rw [overlapCount,newCount,List.Perm.countP_eq _ eq,List.Perm.countP_eq _ eq] at hk
  exact ⟨k,hk,h⟩

theorem boardSubs {N n} {D : OrderedCircuit N} {S : D.Sparse} (Q : Numbered S n)
    (bound : S.excess≤6) (bs : List (Physical Q)) (nd : (bs.map Physical.gate).Nodup)
    (short : ∀ p∈bs,p.left<2^n ∧ p.right<2^n) (cs : List (Nat×Nat))
    (sub : cs.Subperm (bs.map Physical.label)) : Feasible n cs := by
  obtain ⟨part,pr,sb⟩:=sub
  obtain ⟨xs,hx,rfl⟩:=List.sublist_map_iff.mp sb
  obtain ⟨k,fee,built⟩:=signatureBound Q xs (nd.sublist (hx.map _)) (fun p hp=>short p (hx.subset hp))
  have paid : Feasible n (xs.map Physical.label) := ⟨k,by omega,built⟩
  exact paid.perm pr

end Dictionary
end Group4.L124536
namespace Group4.L124536.Anchor
open Group4.L124412.CutCheck
open scoped BigOperators

def normLabel (a : Label) : Label := (min a.1 a.2,max a.1 a.2)
theorem normTouch (a : Label) (v : Nat) : (normLabel a).touchAt v=a.touchAt v := by
  by_cases h:a.1≤a.2
  · simp [normLabel,Label.touchAt,min_eq_left h,max_eq_right h]
  · have t:=Nat.le_of_not_ge h
    simp [normLabel,Label.touchAt,min_eq_right t,max_eq_left t,Nat.or_comm]

def reserve (bins : List Cut) (i : Nat) :=
  (bins.filter (fun c=>(c.posA ||| c.posB).testBit i)).length

def afterLabel (n : Nat) (cap : List Nat) (a : Label) :=
  (List.range n).map (fun i=>cap.getD i 0 - (a.touchAt i).toNat)

theorem afterAt {n : Nat} (cap : List Nat) (a : Label) (i : Fin n) :
    (afterLabel n cap a).getD i.val 0 = cap.getD i.val 0 - (a.touchAt i.val).toNat := by
  simp [afterLabel,List.getD_eq_getElem?_getD,i.isLt]

def paintBit (c : Cut) (i : Nat) (o a b : Bool) : Bool :=
  let left := if o then b && !a else a && !b
  let right := if o then a && !b else b && !a
  decide ((c.posA.testBit i=true → left=true) ∧ (c.posB.testBit i=true → right=true) ∧
    (c.negA.testBit i=true → left=false) ∧ (c.negB.testBit i=true → right=false))

def slotOK (cap : List Nat) (rest : List Cut) (c : Option Cut) (o : Bool)
    (i : Nat) (a b : Bool) : Bool :=
  (!(a || b) || decide (reserve rest i < cap.getD i 0)) &&
    (match c with | none=>true | some k=>paintBit k i o a b)

def addDigit (j : Nat) (v : Nat) (b : Bool) := if b then v ||| (1<<<j) else v
def buildLabels (ok : Nat→Bool→Bool→Bool) : Nat → List Label
  | 0 => [(0,0)]
  | j+1 =>
    let prev := buildLabels ok j
    ([(false,false),(true,false),(false,true),(true,true)] : List (Bool×Bool)).flatMap fun s=>
      if ok j s.1 s.2 then prev.map (fun a=>(addDigit j a.1 s.1,addDigit j a.2 s.2)) else []

def slotLabels (n : Nat) (cap : List Nat) (rest : List Cut) (c : Option Cut) : List Label :=
  let off := buildLabels (slotOK cap rest c false) n
  let all := if c.isSome then off ++ buildLabels (slotOK cap rest c true) n else off
  ((all.filter (fun a=> a.1!=0 || a.2!=0)).map normLabel).eraseDups

def labelQuota (n : Nat) (cap : List Nat) := ∑ i : Fin n,cap.getD i.val 0

def extraLabels (n : Nat) : Nat→List Nat→List (List Label)
  | 0,_ => [[]]
  | fuel+1,cap =>
    [] :: (slotLabels n cap [] none).flatMap (fun a=>
      (extraLabels n fuel (afterLabel n cap a)).map (a::·))

def completeLabels (n : Nat) (cap : List Nat) : List Cut → List (List Label)
  | [] => extraLabels n (labelQuota n cap) cap
  | c::rs => (slotLabels n cap rs (some c)).flatMap (fun a=>
      (completeLabels n (afterLabel n cap a) rs).map (a::·))
end Group4.L124536.Anchor
namespace Group4.L124536.Anchor
open Group4.L124412.CutCheck Group4.L124412.Finite

private theorem digitMod (x j : Nat) :
    addDigit j (x%2^j) (x.testBit j) = x%2^(j+1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have one : (1<<<j).testBit i = decide (i=j) := one_shift_test j i
  unfold addDigit
  split <;> simp only [Nat.testBit_or,Nat.testBit_mod_two_pow,one]
  all_goals
    rcases Nat.lt_trichotomy i j with h|rfl|h
    · simp_all only [Nat.ne_of_lt h,decide_false,Bool.or_false,decide_true,Nat.lt_succ_of_lt h]
    · simp_all
    · have ne:i≠j:=Nat.ne_of_gt h
      have n1:¬i<j+1:=by omega
      simp_all only [decide_false,Bool.or_false,Nat.not_lt.mpr h.le,Bool.false_and]

theorem labelsMod (ok : Nat→Bool→Bool→Bool) (a : Label) (k : Nat)
    (h : ∀ i<k,ok i (a.1.testBit i) (a.2.testBit i)=true) :
    (a.1%2^k,a.2%2^k) ∈ buildLabels ok k := by
  induction k with
  | zero => simp [buildLabels,Nat.mod_one]
  | succ j ih =>
    apply List.mem_flatMap.mpr
    let b:Bool×Bool := (a.1.testBit j, a.2.testBit j)
    refine ⟨b,?_,?_⟩
    · dsimp [b]
      cases a.1.testBit j <;> cases a.2.testBit j <;> simp
    · simp only [b,h j (Nat.lt_succ_self _),ite_true,List.mem_map]
      exact ⟨_,ih (fun i hi=>h i (Nat.lt_succ_of_lt hi)),Prod.ext (digitMod _ _) (digitMod _ _)⟩

theorem narrowBound {n z : Nat} (h : ∀ i : Nat, n ≤ i → z.testBit i=false) : z<2^n := by
  by_contra! ge
  obtain ⟨i,hi,hz⟩:=Nat.exists_ge_and_testBit_of_ge_two_pow ge
  rw [h i hi] at hz
  contradiction

theorem paintsBit {n : Nat} {c : Cut} {a : Label} {o:Bool}
    (paint : Label.paints n c a o) (i:Fin n) :
    paintBit c i.val o (a.1.testBit i.val) (a.2.testBit i.val)=true := by
  unfold paintBit
  apply decide_eq_true
  cases o <;> simpa only [Label.sideAt,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] using paint i

theorem slotComplete {n : Nat} {cap : List Nat} {rest : List Cut} {c : Option Cut}
    (a : Label) (ne : ∃ i:Fin n,a.touchAt i=true)
    (narrow : ∀ i : Nat, n ≤ i → a.1.testBit i=false ∧ a.2.testBit i=false)
    (avail : ∀ i : Fin n, a.touchAt i=true → reserve rest i < cap.getD i.val 0)
    (paint : ∀ k : Cut, c = some k → ∃ o,Label.paints n k a o) :
    normLabel a ∈ slotLabels n cap rest c := by
  have al := narrowBound (fun i hi=>(narrow i hi).1)
  have ar := narrowBound (fun i hi=>(narrow i hi).2)
  have pos : a.1≠0 ∨ a.2≠0 := by
    by_contra! both
    obtain ⟨i,h⟩:=ne
    simp [Label.touchAt,both.1,both.2] at h
  have bound' (i:Fin n) :
      (!(a.1.testBit i.val || a.2.testBit i.val) || decide (reserve rest i.val < cap.getD i.val 0))=true := by
    by_cases yes : a.touchAt i.val=true
    · rw [Bool.or_eq_true]; exact Or.inr (decide_eq_true (avail i yes))
    · have off : (a.1.testBit i.val || a.2.testBit i.val)=false := by
        simpa only [Label.touchAt,Nat.testBit_or,Bool.not_eq_true] using yes
      simp [off]
  apply List.mem_eraseDups.mpr
  apply List.mem_map.mpr
  refine ⟨a,List.mem_filter.mpr ⟨?_,by simpa using pos⟩,rfl⟩
  cases c with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
    have d:=labelsMod (slotOK cap rest none false) a n (fun i hi=>by
      simpa [slotOK] using bound' ⟨i,hi⟩)
    simpa [Nat.mod_eq_of_lt al,Nat.mod_eq_of_lt ar] using d
  | some c =>
    obtain ⟨o,hp⟩:=paint c rfl
    have d:=labelsMod (slotOK cap rest (some c) o) a n (fun i hi=>by
      simp only [slotOK,Bool.and_eq_true]
      exact ⟨bound' ⟨i,hi⟩,paintsBit hp ⟨i,hi⟩⟩)
    have m : a∈buildLabels (slotOK cap rest (some c) o) n :=
      by simpa [Nat.mod_eq_of_lt al,Nat.mod_eq_of_lt ar] using d
    cases o <;> simp [m]
end Group4.L124536.Anchor
namespace Group4.L124536.Anchor
open Group4.L124412.CutCheck Finset
open scoped BigOperators

def labelCost (xs : List Label) (i : Nat) := xs.countP (fun v=>v.touchAt i)
theorem costCons (a : Label) (ys : List Label) (i : Nat) :
    labelCost (a::ys) i = labelCost ys i + (a.touchAt i).toNat := by
  cases h:a.touchAt i <;> simp [labelCost,h]
theorem costAppend (xs ys : List Label) (i : Nat) :
    labelCost (xs++ys) i=labelCost xs i+labelCost ys i := List.countP_append

structure SlotsOK (n : Nat) (cap : List Nat) (xs : List Label) : Prop where
  pos : ∀ a∈xs, ∃ i : Fin n, a.touchAt i.val=true
  narrow : ∀ a∈xs, ∀ j : Nat, n ≤ j → a.1.testBit j=false ∧ a.2.testBit j=false
  cost : ∀ i : Fin n, labelCost xs i.val ≤ cap.getD i.val 0

theorem SlotsOK.next {n cap a xs} (ok : SlotsOK n cap (a::xs)) :
    SlotsOK n (afterLabel n cap (normLabel a)) xs := by
  refine ⟨fun x hx=>ok.pos x (List.mem_cons_of_mem _ hx),
    fun x hx=>ok.narrow x (List.mem_cons_of_mem _ hx),?_⟩
  intro i
  rw [afterAt,normTouch]
  have hc:=ok.cost i
  rw [costCons] at hc
  omega

theorem SlotsOK.room {n cap a xs} (ok : SlotsOK n cap (a::xs)) (i : Fin n) (touch : a.touchAt i.val=true) :
    labelCost xs i.val < cap.getD i.val 0 := by
  have hc:=ok.cost i
  rw [costCons,touch] at hc
  exact hc

theorem numSlots {n : Nat} {cap : List Nat} {xs : List Label} (ok : SlotsOK n cap xs) :
    xs.length ≤ labelQuota n cap := by
  have claimed (ys : List Label) (pos : ∀a∈ys,∃ i : Fin n,a.touchAt i.val=true) :
      ys.length ≤ ∑ i : Fin n,labelCost ys i.val := by
    induction ys with
    | nil => simp [labelCost]
    | cons a ys ih =>
      obtain ⟨j,hj⟩:=pos a (by simp)
      have once : 1 ≤ ∑ i : Fin n,(a.touchAt i.val).toNat := by
        have lower: (a.touchAt j.val).toNat ≤ ∑ i : Fin n,(a.touchAt i.val).toNat :=
          Finset.single_le_sum (f:=fun i : Fin n=>(a.touchAt i.val).toNat)
            (fun _ _=>Nat.zero_le _) (mem_univ j)
        simpa only [hj,Bool.toNat_true] using lower
      have hires:=ih (fun x hx=>pos x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons,costCons,Finset.sum_add_distrib]
      omega
  exact (claimed xs ok.pos).trans (sum_le_sum (fun i _=>ok.cost i))

theorem paintTouch {n : Nat} {c : Cut} {a : Label} {o : Bool}
    (p : Label.paints n c a o) (i : Fin n) :
    (c.posA ||| c.posB).testBit i.val=true → a.touchAt i.val=true := by
  intro h
  obtain ⟨l,r,_,_⟩:=p i
  cases e:o <;> cases x:a.1.testBit i.val <;> cases y:a.2.testBit i.val <;>
    simp_all [Label.touchAt,Label.sideAt,Nat.testBit_or]

theorem reserveLe {n : Nat} {cs : List Cut} {used : List Label}
    (p : List.Forall₂ (fun c a=>∃ o,Label.paints n c a o) cs used) (i : Fin n) :
    reserve cs i.val ≤ labelCost used i.val := by
  induction p with
  | nil => simp [reserve,labelCost]
  | @cons c a cs used h _ ih =>
    obtain ⟨o,paint⟩:=h
    have move:=paintTouch paint i
    rw [costCons]
    unfold reserve at ih ⊢
    by_cases yes : (c.posA ||| c.posB).testBit i.val=true
    · simp only [List.filter_cons,yes,ite_true,move yes,List.length_cons,Bool.toNat_true]
      exact Nat.succ_le_succ ih
    · simp only [List.filter_cons,yes,Bool.false_eq_true,ite_false]
      omega
end Group4.L124536.Anchor
namespace Group4.L124536.Anchor
open Group4.L124412.CutCheck

theorem extraMem {n : Nat} {xs : List Label} {fuel : Nat} {cap : List Nat}
    (ok : SlotsOK n cap xs) (space : xs.length ≤ fuel) :
    xs.map normLabel ∈ extraLabels n fuel cap := by
  induction xs generalizing fuel cap with
  | nil => cases fuel <;> simp [extraLabels]
  | cons a xs ih =>
    cases fuel with
    | zero => simp at space
    | succ k =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      have sel : normLabel a∈slotLabels n cap [] none := by
        refine slotComplete a (ok.pos _ (by simp)) (ok.narrow _ (by simp)) ?_ (by simp)
        intro i ht
        exact lt_of_le_of_lt (by simp [reserve]) (ok.room i ht)
      refine ⟨_,sel,List.mem_map.mpr ⟨_,ih ok.next (by simpa using space),rfl⟩⟩

theorem repMem {n : Nat} {cs : List Cut} {used rem : List Label} {cap : List Nat}
    (p : List.Forall₂ (fun c a=>∃o,Label.paints n c a o) cs used)
    (ok : SlotsOK n cap (used++rem)) :
    (used++rem).map normLabel ∈ completeLabels n cap cs := by
  induction p generalizing cap with
  | nil => exact extraMem ok (numSlots ok)
  | @cons c a cs ys h hr ih =>
    apply List.mem_flatMap.mpr
    have go : normLabel a∈slotLabels n cap cs (some c) := by
      refine slotComplete a (ok.pos _ (by simp)) (ok.narrow _ (by simp)) ?_ ?_
      · intro i atv
        calc
          reserve cs i.val ≤ labelCost ys i.val := reserveLe hr i
          _ ≤ labelCost (ys++rem) i.val := by rw [costAppend]; omega
          _ < cap.getD i.val 0 := ok.room i atv
      · intro d eq
        cases eq
        exact h
    exact ⟨_,go,List.mem_map.mpr ⟨_,ih ok.next,rfl⟩⟩

theorem completeLabels_ok {n : Nat} {cap : List Nat} {board bins : List Cut} {stock : List Label}
    (rep : Rep n bins stock) (ad : Admitted n cap board stock) :
    ∃ cs∈completeLabels n cap bins, (stock.map normLabel).Perm cs := by
  obtain ⟨used,rem,perm,paint⟩:=rep
  have ok : SlotsOK n cap (used++rem) := by
    refine ⟨fun a h=>ad.nonempty a (perm.mem_iff.mp h),fun a h=>ad.narrow a (perm.mem_iff.mp h),?_⟩
    intro i
    rw [labelCost,List.countP_eq_length_filter]
    exact ((perm.filter (fun a=>a.touchAt i.val)).length_eq.le).trans (ad.budget i)
  exact ⟨_,repMem paint ok,perm.symm.map normLabel⟩
end Group4.L124536.Anchor
namespace Group4.L124536.Anchor
open Group4LMeta124412 Group4.L124412.CutCheck
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def RejectLayouts : Prop :=
  ∀ z∈issuedLayouts, ∀ bins∈z.bins, ∀ raw∈completeLabels z.g.length z.cap bins,
    ∀ {ss out}, shape ss raw → fits z.g ss out → fan z.u ss out →
      (∀ cs,cs.Subperm raw → Dictionary.Feasible z.g.length cs) → False

theorem allExcessSeven (reject : RejectLayouts) {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) : 6<S.excess := by
  by_contra! lim
  obtain ⟨z,hz,eq⟩:=forRealization K lim
  have hg : K.numbered.actualGraph=z.g := (congrArg Prod.fst eq).symm
  have hu : K.numbered.unbranchMask=z.u := (congrArg Prod.snd eq).symm
  obtain ⟨small,mark,bs,bins,nd,ex,sorted,ad,binMem,chosen⟩:=realizeLayout K.numbered lim z hz hg hu
  obtain ⟨raw,mem,order⟩:=completeLabels_ok chosen ad
  have same:= K.numbered.graph_length
  rw [hg] at same
  have ident : (bs.map Physical.label).map normLabel=bs.map Physical.label := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a h
    have low:=sorted a h
    simp [normLabel,Physical.label,min_eq_left low,max_eq_right low]
  rw [ident] at order
  obtain ⟨ss,out,layout,computed,shared⟩:=physicalNormalizer K.numbered bs small nd ex mark
  apply reject z hz bins binMem raw (by simpa only [same] using mem)
    (layout.trans order) (by simpa only [hg] using computed) (by simpa only [hu] using shared)
  intro cs h
  rw [same]
  refine Dictionary.boardSubs K.numbered lim bs nd ?_ cs (h.trans order.symm.subperm)
  intro p hp
  have narrow:=ad.narrow p.label (List.mem_map.mpr ⟨p,hp,rfl⟩)
  exact ⟨narrowBound (fun j hj=>(narrow j hj).1),narrowBound (fun j hj=>(narrow j hj).2)⟩

theorem physical18 (reject : RejectLayouts) {C : Circuit} (mono : Monotone2 C)
    (tab : Represents Table C) : 18≤C.size :=
  sparse18Mono (allExcessSeven reject) mono tab
end Group4.L124536.Anchor

namespace Group4.L124536.Dictionary
open Finset
def combine (d : Bool) (a b : Nat) := if d then a ||| b else a &&& b
inductive Flow (goals : Finset Nat) : Nat → Finset Nat → Prop
  | done {e S} (ok : goals ⊆ S) : Flow goals e S
  | gate {e k S a b d} (ha : a∈S) (hb : b∈S)
      (pay : k+(if combine d a b∈S ∨ combine d a b∈goals then 0 else 1)≤e)
      (more : Flow goals k (insert (combine d a b) S)) : Flow goals e S
theorem flowOfBuild {t s : Finset Nat} {k : Nat} (live : Build t k s) :
    ∃ e, e+(t \ s).card≤k ∧ Flow t e s := by
  induction k generalizing s with
  | zero =>
    refine ⟨0,?_,.done live⟩
    have h : t \ s=∅ := sdiff_eq_empty_iff_subset.mpr live
    simp [h]
  | succ k ih =>
    rcases live with h|⟨a,ha,b,hb,d,run⟩
    · obtain ⟨e,lt,flow⟩:=ih h
      exact ⟨e,by omega,flow⟩
    · let z:=combine d a b
      change Build t k (insert z s) at run
      obtain ⟨e,lt,flow⟩:=ih run
      by_cases old : z∈s
      · refine ⟨e,?_, .gate (d:=d) ha hb (by simp [←show z=combine d a b from rfl,old]) flow⟩
        rw [insert_eq_of_mem old] at lt; omega
      · by_cases needed : z∈t
        · have hz : z∈t\s := mem_sdiff.mpr ⟨needed,old⟩
          have rem : t \ insert z s = (t\s).erase z := by ext w; simp [and_left_comm,ne_eq]
          rw [rem,card_erase_of_mem hz] at lt
          refine ⟨e,by omega,.gate (d:=d) ha hb (by simp [←show z=combine d a b from rfl,needed]) flow⟩
        · have rem : t\insert z s=t\s := by ext w; by_cases eq:w=z <;> simp [eq,needed]
          rw [rem] at lt
          exact ⟨e+1,by omega,.gate (d:=d) ha hb (by split <;> omega) flow⟩
def Closed (gs S : Finset Nat) := ∀ a∈S,∀ b∈S, ∀d,combine d a b∈gs → combine d a b∈S
theorem escape {t s : Finset Nat} {e : Nat} (h : Flow t e s) :
    ∀ (u : Finset Nat),s ⊆ u → Closed t u → t⊆u ∨
      ∃ a∈u, ∃ b∈u, ∃d, ∃v k, combine d a b∉u ∧ v⊆insert (combine d a b) u ∧ k<e ∧ Flow t k v := by
  induction h with
  | done sub=>intro u incl _; exact Or.inl (sub.trans incl)
  | @gate e k S a b d ha hb pay more ih =>
    intro u incl closed
    by_cases ok:combine d a b∈u
    · rcases ih u (insert_subset ok incl) closed with below|⟨a,ha,b,hb,d,v,k',absent,sub,less,fl⟩
      · exact Or.inl below
      · exact Or.inr ⟨a,ha,b,hb,d,v,k',absent,sub,by omega,fl⟩
    · have nog : combine d a b∉t := fun g=>ok (closed a (incl ha) b (incl hb) d g)
      have nos : combine d a b∉S := fun g=>ok (incl g)
      simp [nog,nos] at pay
      exact Or.inr ⟨a,incl ha,b,incl hb,d,_,k,ok,insert_subset_insert _ incl,by omega,more⟩
def adjacent (S : List Nat) : List Nat :=
  (S.flatMap (fun a=>S.flatMap (fun b=>[a ||| b,a &&& b]))).eraseDups
theorem adjacent_ok {a b : Nat} {S : List Nat} (ha:a∈S) (hb:b∈S) (d:Bool) : combine d a b∈adjacent S := by
  apply List.mem_eraseDups.mpr
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  cases d <;> simp [combine]
def made (S : List Nat) (w : Nat) : Bool :=
  S.any fun a => (a &&& w == a && S.any (fun b => a ||| b == w)) ||
    (a &&& w == w && S.any (fun b=> a &&& b == w))
theorem madeOK {a b : Nat} {S : List Nat} (ha:a∈S) (hb:b∈S) (d:Bool) : made S (combine d a b)=true := by
  apply List.any_eq_true.mpr
  refine ⟨a,ha,?_⟩
  cases d with
  | false =>
    apply Bool.or_eq_true_iff.mpr
    right
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_, List.any_eq_true.mpr ⟨b,hb,by simp [combine]⟩⟩
    apply beq_iff_eq.mpr
    simp [combine]
  | true =>
    apply Bool.or_eq_true_iff.mpr
    left
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,List.any_eq_true.mpr ⟨b,hb,by simp [combine]⟩⟩
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro i
    simp [combine,Nat.testBit_and,Nat.testBit_or]; exact Or.inl
def leak (G W : List Nat) := G.any fun z=> !W.contains z && made W z
theorem noLeak {G W : List Nat} (h : leak G W=false) : Closed G.toFinset W.toFinset := by
  intro a ha b hb d hg
  by_contra hn
  have bad : leak G W=true := List.any_eq_true.mpr ⟨_,List.mem_toFinset.mp hg,
    Bool.and_eq_true_iff.mpr ⟨by simpa using hn,madeOK (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) d⟩⟩
  exact Bool.noConfusion (h.symm.trans bad)
def addGoals (G S : List Nat) :=
  (G.filter fun v=> !S.contains v && made S v) ++ S
def grow (G : List Nat) : Nat → List Nat → List Nat
  | 0,S => S
  | k+1,S =>
    let U:=addGoals G S
    if U.length == S.length then S else grow G k U
theorem grows (G : List Nat) (r : Nat) (S : List Nat) : S.toFinset ⊆ (grow G r S).toFinset := by
  induction r generalizing S with
  | zero => exact fun _ h=>h
  | succ r ih =>
    simp only [grow]
    split
    · exact fun _ h=>h
    · apply Finset.Subset.trans _ (ih (addGoals G S))
      intro v hv
      exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hv))
def obstructed (G S : List Nat) : Bool :=
  G.any fun w=> !S.contains w && !made (S++G.filter (· != w)) w
theorem blockedNoFlow {G S : List Nat} {v : Finset Nat} (f : Flow G.toFinset 0 v) (avail:v⊆S.toFinset) :
    obstructed G S=false := by
  apply List.any_eq_false.mpr
  intro w hw bad
  obtain ⟨off,nom⟩:=Bool.and_eq_true_iff.mp bad
  let U:=S++G.filter (· != w)
  have non : w ∉ U.toFinset := by
    simpa [U] using off
  have enlarged:v⊆U.toFinset := by
    exact fun a ha=>List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (avail ha)))
  have closed : Closed G.toFinset U.toFinset := by
    intro a ha b hb d gz
    by_cases z:combine d a b=w
    · have on := madeOK (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) d
      rw [z] at on
      simp [U,on] at nom
    · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_toFinset.mp gz,by simpa using z⟩))
  rcases escape f _ enlarged closed with all|⟨_,_,_,_,_,_,_,_,_,lt,_⟩
  · exact non (all (List.mem_toFinset.mpr hw))
  · omega
def search (G : List Nat) (rounds : Nat) : Nat → List Nat → Bool
  | 0,S => !obstructed G S
  | k+1,S =>
    let W:=grow G rounds S
    let extra:= (adjacent W).filter fun z=> !W.contains z
    G.all W.contains || leak G W || extra.any (fun v=>search G rounds k (v::W))
theorem searchYes (G : List Nat) (rounds e : Nat) {v} (S : List Nat) {k} (le:k≤e)
    (flow:Flow G.toFinset k v) (avail:v⊆S.toFinset) : search G rounds e S=true := by
  induction e generalizing S k v with
  | zero =>
    obtain rfl:k=0:=by omega
    simp only [search,blockedNoFlow flow avail,Bool.not_false]
  | succ e ih =>
    let W:=grow G rounds S
    let extra:=(adjacent W).filter fun z=> !W.contains z
    change ((G.all W.contains || leak G W) || extra.any (fun x=>search G rounds e (x::W)))=true
    by_cases hit:(G.all W.contains || leak G W)=true
    · simp [hit]
    · have no:=Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hit)
      have closed:=noLeak no.2
      rcases escape flow W.toFinset (avail.trans (grows G rounds S)) closed with covered|⟨a,ha,b,hb,d,v,k',outside,inc,lt,fl⟩
      · exfalso
        exact Bool.noConfusion (no.1.symm.trans (List.all_eq_true.mpr (fun x hx=>List.contains_iff_mem.mpr (List.mem_toFinset.mp (covered (List.mem_toFinset.mpr hx))))))
      · apply Bool.or_eq_true_iff.mpr
        right
        have mem:=adjacent_ok (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) d
        refine List.any_eq_true.mpr ⟨_,List.mem_filter.mpr ⟨mem,by simpa using outside⟩,ih _ (by omega) fl ?_⟩
        simpa using inc
theorem flowMap {g s : Finset Nat} {e : Nat} (h : Flow g e s) (f : Nat→Nat)
    (keep : ∀ d a b, f (combine d a b)=combine d (f a) (f b)) : Flow (g.image f) e (s.image f) := by
  induction h with
  | done sub => exact .done (Finset.image_subset_image sub)
  | @gate e k S a b d ha hb pay more ih =>
    refine .gate (k:=k) (d:=d) (Finset.mem_image_of_mem f ha) (Finset.mem_image_of_mem f hb) ?_ ?_
    · rw [←keep]
      by_cases old : combine d a b∈S ∨ combine d a b∈g
      · have yes : f (combine d a b)∈S.image f ∨ f (combine d a b)∈g.image f :=
          old.imp (Finset.mem_image_of_mem f) (Finset.mem_image_of_mem f)
        rw [ite_eq_left_of_eq_true _ _ (eq_true yes)]
        simpa only [ite_eq_left_of_eq_true _ _ (eq_true old)] using pay
      · simp only [old,ite_false] at pay
        split <;> omega
    · simpa only [Finset.image_insert,keep] using ih
def crop (m : Nat) (w : Nat) := w &&& m
theorem cropCombine (m : Nat) (d:Bool) (a b : Nat) : crop m (combine d a b)=combine d (crop m a) (crop m b) := by
  apply Nat.eq_of_testBit_eq;intro i
  cases d <;> simp only [combine,crop,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_or,Nat.testBit_and]
  all_goals cases a.testBit i <;> cases b.testBit i <;> cases m.testBit i <;> rfl
def relevant (ls : List (Nat×Nat)) := (ls.flatMap (fun v=>[v.1,v.2])).dedup
def available (n : Nat) (ls : List (Nat×Nat)) :=
  (0:: ((List.range n).map fun i=>1<<<i) ++ ls.map (fun v=>v.1 &&& v.2)).eraseDups
def picked (m : Nat) (xs : List Nat) := (xs.map (crop m)).eraseDups
theorem relevantSet (ls : List (Nat×Nat)) : (relevant ls).toFinset=arms ls := by ext; simp [relevant,arms]
theorem availableSet (n : Nat) (ls : List (Nat×Nat)) : (available n ls).toFinset=insert 0 (roots n ∪ inters ls) := by
  ext;simp [roots,available,inters]
theorem pickedSet (m : Nat) (vs : List Nat) : (picked m vs).toFinset=vs.toFinset.image (crop m) := by ext; simp [picked]
def could (n : Nat) (ls : List (Nat×Nat)) (m : Nat) :=
  let gs:=relevant ls
  let stock:=available n ls
  let fee:=overlapCount ls+2*newCount ls+((gs.filter (fun a=> !stock.contains a)).length)
  decide (fee≤n+6) && search (picked m gs) gs.length (n+6-fee) (picked m stock)
theorem couldYes {n ls k} (budget : k+overlapCount ls+2*newCount ls≤n+6)
    (built:Build (arms ls) k (insert 0 (roots n∪inters ls))) (m : Nat) : could n ls m=true := by
  obtain ⟨e,le,flow⟩:=flowOfBuild built
  let gs:=relevant ls
  let stock:=available n ls
  have eq : ((gs.filter (fun w=> !stock.contains w)).length)=(arms ls \ insert 0 (roots n∪inters ls)).card := by
    rw [←relevantSet,←availableSet]
    have nd : gs.Nodup := List.nodup_dedup _
    have nd' := nd.filter (fun w => !stock.contains w)
    have same : (gs.filter (fun w=> !stock.contains w)).toFinset = gs.toFinset\stock.toFinset := by
      ext; simp
    simpa only [same,gs,stock] using (List.toFinset_card_of_nodup nd').symm
  have lifted:=flowMap flow (crop m) (cropCombine m)
  let fee:=overlapCount ls+2*newCount ls+(gs.filter (fun a=> !stock.contains a)).length
  have f : fee≤n+6 := by dsimp [fee];omega
  have small : e≤n+6-fee := by dsimp [fee];omega
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true f,?_⟩
  apply searchYes (picked m gs) gs.length _ (picked m stock) small
  · simpa only [pickedSet,relevantSet,gs] using lifted
  · rw [pickedSet,availableSet]
structure BlockedRow where
  n : Nat
  arms : List (Nat×Nat)
  crop : Nat
def RowOK (r : BlockedRow) := !could r.n r.arms r.crop
theorem denied {r : BlockedRow} (h : RowOK r=true) : ¬Feasible r.n r.arms := by
  rintro ⟨k,kc,run⟩
  simp [RowOK,couldYes kc run r.crop] at h
def rowHit (n : Nat) (s : List (Nat×Nat)) (r : BlockedRow) :=
  decide (r.n=n) && r.arms.all (fun a=>decide (r.arms.count a ≤ s.count a))
theorem hitSub {r n s} (h : rowHit n s r=true) : r.n=n ∧ r.arms.Subperm s := by
  have c:=Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true c.1,List.subperm_ext_iff.mpr (fun a ha=>of_decide_eq_true (List.all_eq_true.mp c.2 a ha))⟩
end Group4.L124536.Dictionary
namespace Group4.L124536.Dictionary
def case0 : List BlockedRow := [⟨9,[(3,12),(9,64),(26,257),(46,144)],38⟩,
  ⟨9,[(3,64),(5,34),(14,257),(54,136)],52⟩,
  ⟨9,[(1,94),(12,66),(26,256),(46,144)],62⟩,
  ⟨9,[(1,110),(14,256),(34,68),(54,136)],62⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case0OK : case0.all RowOK=true := by decide +kernel
def case1 : List BlockedRow := [⟨9,[(1,4),(13,66),(26,257),(46,144)],47⟩,
  ⟨9,[(1,32),(14,257),(35,68),(54,136)],55⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case1OK : case1.all RowOK=true := by decide +kernel
def case2 : List BlockedRow := [⟨9,[(2,12),(9,64),(26,257),(46,144)],62⟩,
  ⟨9,[(3,64),(4,34),(14,257),(54,136)],62⟩,
  ⟨9,[(3,28),(9,64),(26,257),(46,144)],38⟩,
  ⟨9,[(3,12),(9,80),(26,257),(46,144)],0⟩,
  ⟨9,[(9,64),(12,19),(26,257),(46,144)],38⟩,
  ⟨9,[(3,12),(9,64),(30,257),(46,144)],54⟩,
  ⟨9,[(3,12),(13,64),(26,257),(46,144)],38⟩,
  ⟨9,[(3,12),(25,64),(26,257),(46,144)],38⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case2OK : case2.all RowOK=true := by decide +kernel
def case3 : List BlockedRow := [⟨9,[(3,12),(25,80),(26,257),(46,144)],38⟩,
  ⟨9,[(1,12),(13,66),(26,257),(46,144)],38⟩,
  ⟨9,[(1,20),(13,66),(26,257),(46,144)],38⟩,
  ⟨9,[(4,17),(13,66),(26,257),(46,144)],38⟩,
  ⟨9,[(4,9),(13,66),(26,257),(46,144)],38⟩,
  ⟨9,[(9,12),(13,66),(26,257),(46,144)],38⟩,
  ⟨9,[(13,66),(17,20),(26,257),(46,144)],38⟩,
  ⟨9,[(2,12),(9,80),(30,257),(46,144)],54⟩,
  ⟨9,[(9,64),(12,18),(30,257),(46,144)],54⟩,
  ⟨9,[(2,12),(9,64),(16,16),(30,257),(46,144)],54⟩,
  ⟨9,[(3,64),(5,42),(14,257),(54,136)],52⟩,
  ⟨9,[(3,72),(5,34),(14,257),(54,136)],0⟩,
  ⟨9,[(3,64),(13,34),(14,257),(54,136)],52⟩,
  ⟨9,[(3,64),(5,34),(46,257),(54,136)],30⟩,
  ⟨9,[(5,34),(11,64),(14,257),(54,136)],52⟩,
  ⟨9,[(5,34),(11,72),(14,257),(54,136)],52⟩,
  ⟨9,[(5,34),(14,257),(35,64),(54,136)],52⟩,
  ⟨9,[(1,34),(14,257),(35,68),(54,136)],52⟩,
  ⟨9,[(3,72),(4,34),(46,257),(54,136)],30⟩,
  ⟨9,[(3,64),(12,34),(46,257),(54,136)],30⟩,
  ⟨9,[(3,64),(4,34),(8,8),(46,257),(54,136)],30⟩,
  ⟨9,[(1,40),(14,257),(35,68),(54,136)],52⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case3OK : case3.all RowOK=true := by decide +kernel
def case4 : List BlockedRow := [⟨9,[(9,32),(14,257),(35,68),(54,136)],52⟩,
  ⟨9,[(3,32),(14,257),(35,68),(54,136)],52⟩,
  ⟨9,[(3,34),(14,257),(35,68),(54,136)],52⟩,
  ⟨9,[(9,40),(14,257),(35,68),(54,136)],52⟩,
  ⟨9,[(1,94),(26,256),(28,66),(46,144)],30⟩,
  ⟨9,[(1,94),(12,82),(26,256),(46,144)],122⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case4OK : case4.all RowOK=true := by decide +kernel
def case5 : List BlockedRow := [⟨9,[(9,64),(19,28),(26,257),(46,144)],62⟩,
  ⟨9,[(1,28),(13,66),(26,256),(46,144)],31⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case5OK : case5.all RowOK=true := by decide +kernel
def case6 : List BlockedRow := [⟨9,[(1,12),(13,82),(26,256),(46,144)],122⟩,
  ⟨9,[(1,4),(26,257),(29,66),(46,144)],30⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case6OK : case6.all RowOK=true := by decide +kernel
def case7 : List BlockedRow := [⟨9,[(1,4),(13,82),(26,257),(46,144)],47⟩,
  ⟨9,[(2,13),(9,64),(30,257),(46,144)],63⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case7OK : case7.all RowOK=true := by decide +kernel
def case8 : List BlockedRow := [⟨9,[(2,28),(9,64),(30,257),(46,144)],62⟩,
  ⟨9,[(2,12),(25,64),(30,257),(46,144)],59⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case8OK : case8.all RowOK=true := by decide +kernel
def case9 : List BlockedRow := [⟨9,[(2,12),(25,80),(30,257),(46,144)],59⟩,
  ⟨9,[(3,13),(9,64),(30,257),(46,144)],63⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case9OK : case9.all RowOK=true := by decide +kernel
def case10 : List BlockedRow := [⟨9,[(9,64),(18,28),(30,257),(46,144)],62⟩,
  ⟨9,[(1,110),(14,256),(34,76),(54,136)],94⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case10OK : case10.all RowOK=true := by decide +kernel
def case11 : List BlockedRow := [⟨9,[(1,110),(14,256),(42,68),(54,136)],46⟩,
  ⟨9,[(3,64),(13,42),(14,257),(54,136)],62⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case11OK : case11.all RowOK=true := by decide +kernel
def case12 : List BlockedRow := [⟨9,[(1,42),(14,256),(35,68),(54,136)],47⟩,
  ⟨9,[(1,34),(14,256),(35,76),(54,136)],94⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case12OK : case12.all RowOK=true := by decide +kernel
def case13 : List BlockedRow := [⟨9,[(3,64),(4,35),(46,257),(54,136)],63⟩,
  ⟨9,[(3,64),(4,42),(46,257),(54,136)],62⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case13OK : case13.all RowOK=true := by decide +kernel
def case14 : List BlockedRow := [⟨9,[(4,34),(11,64),(46,257),(54,136)],31⟩,
  ⟨9,[(4,34),(11,72),(46,257),(54,136)],31⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case14OK : case14.all RowOK=true := by decide +kernel
def case15 : List BlockedRow := [⟨9,[(3,64),(5,35),(46,257),(54,136)],63⟩,
  ⟨9,[(3,64),(12,42),(46,257),(54,136)],62⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case15OK : case15.all RowOK=true := by decide +kernel
def case16 : List BlockedRow := [⟨9,[(1,32),(14,257),(43,68),(54,136)],46⟩,
  ⟨9,[(1,32),(14,257),(35,76),(54,136)],55⟩,
  ⟨9,[(1,1),(2,12),(9,64),(30,257),(46,144)],54⟩,
  ⟨9,[(1,1),(3,64),(4,34),(46,257),(54,136)],30⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case16OK : case16.all RowOK=true := by decide +kernel
def case17 : List BlockedRow := [⟨9,[(1,94),(26,256),(28,82),(46,144)],126⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case17OK : case17.all RowOK=true := by decide +kernel
def case18 : List BlockedRow := [⟨9,[(1,110),(14,256),(42,76),(54,136)],126⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case18OK : case18.all RowOK=true := by decide +kernel
def case19 : List BlockedRow := [⟨9,[(1,4),(26,257),(29,82),(46,144)],126⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case19OK : case19.all RowOK=true := by decide +kernel
def case20 : List BlockedRow := [⟨9,[(1,32),(14,257),(43,76),(54,136)],126⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case20OK : case20.all RowOK=true := by decide +kernel
def case21 : List BlockedRow := [⟨9,[(2,12),(9,64),(30,257),(32,32),(46,144)],54⟩,
  ⟨9,[(1,4),(1,24),(13,66),(26,256),(46,144)],0⟩,
  ⟨9,[(1,8),(1,20),(13,66),(26,256),(46,144)],0⟩,
  ⟨9,[(1,4),(1,8),(13,82),(26,256),(46,144)],38⟩,
  ⟨9,[(3,28),(9,64),(30,257),(46,144)],60⟩,
  ⟨9,[(3,28),(13,64),(26,257),(46,144)],38⟩,
  ⟨9,[(3,12),(13,80),(26,257),(46,144)],0⟩,
  ⟨9,[(3,12),(9,80),(30,257),(46,144)],0⟩,
  ⟨9,[(9,64),(12,19),(30,257),(46,144)],54⟩,
  ⟨9,[(12,19),(13,64),(26,257),(46,144)],38⟩,
  ⟨9,[(3,12),(25,64),(30,257),(46,144)],29⟩,
  ⟨9,[(3,12),(26,257),(29,64),(46,144)],38⟩,
  ⟨9,[(3,12),(25,80),(30,257),(46,144)],29⟩,
  ⟨9,[(3,12),(26,257),(29,80),(46,144)],38⟩,
  ⟨9,[(1,12),(26,257),(29,66),(46,144)],38⟩,
  ⟨9,[(1,12),(1,16),(13,66),(26,256),(46,144)],0⟩,
  ⟨9,[(1,28),(13,66),(26,257),(46,144)],38⟩,
  ⟨9,[(1,12),(13,82),(26,257),(46,144)],38⟩,
  ⟨9,[(12,17),(13,66),(26,257),(46,144)],0⟩,
  ⟨9,[(13,66),(17,28),(26,257),(46,144)],38⟩,
  ⟨9,[(1,4),(2,28),(9,64),(26,257),(46,144)],0⟩,
  ⟨9,[(1,4),(2,12),(9,80),(26,257),(46,144)],0⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case21OK : case21.all RowOK=true := by decide +kernel
def case22 : List BlockedRow := [⟨9,[(1,4),(9,64),(12,18),(26,257),(46,144)],0⟩,
  ⟨9,[(1,4),(2,12),(25,64),(26,257),(46,144)],0⟩,
  ⟨9,[(1,4),(2,12),(25,80),(26,257),(46,144)],0⟩,
  ⟨9,[(1,4),(9,64),(18,28),(26,257),(46,144)],0⟩,
  ⟨9,[(4,9),(26,257),(29,66),(46,144)],38⟩,
  ⟨9,[(9,12),(26,257),(29,66),(46,144)],38⟩,
  ⟨9,[(9,20),(13,66),(26,257),(46,144)],0⟩,
  ⟨9,[(9,28),(13,66),(26,257),(46,144)],38⟩,
  ⟨9,[(4,9),(13,82),(26,257),(46,144)],38⟩,
  ⟨9,[(9,12),(13,82),(26,257),(46,144)],38⟩,
  ⟨9,[(4,25),(13,66),(26,257),(46,144)],38⟩,
  ⟨9,[(12,25),(13,66),(26,257),(46,144)],38⟩,
  ⟨9,[(13,66),(20,25),(26,257),(46,144)],38⟩,
  ⟨9,[(13,66),(25,28),(26,257),(46,144)],38⟩,
  ⟨9,[(9,64),(13,18),(30,257),(46,144)],15⟩,
  ⟨9,[(2,13),(9,80),(30,257),(46,144)],15⟩,
  ⟨9,[(1,16),(2,12),(9,64),(30,257),(46,144)],0⟩,
  ⟨9,[(3,13),(9,80),(30,257),(46,144)],15⟩,
  ⟨9,[(0,17),(2,12),(9,64),(30,257),(46,144)],54⟩,
  ⟨9,[(1,17),(2,12),(9,64),(30,257),(46,144)],0⟩,
  ⟨9,[(2,12),(9,64),(16,17),(30,257),(46,144)],0⟩,
  ⟨9,[(2,12),(9,64),(17,17),(30,257),(46,144)],54⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case22OK : case22.all RowOK=true := by decide +kernel
def case23 : List BlockedRow := [⟨9,[(3,64),(4,34),(16,16),(46,257),(54,136)],30⟩,
  ⟨9,[(3,64),(5,42),(46,257),(54,136)],58⟩,
  ⟨9,[(5,42),(14,257),(35,64),(54,136)],52⟩,
  ⟨9,[(5,34),(14,257),(35,72),(54,136)],0⟩,
  ⟨9,[(3,72),(5,34),(46,257),(54,136)],0⟩,
  ⟨9,[(3,64),(13,34),(46,257),(54,136)],30⟩,
  ⟨9,[(13,34),(14,257),(35,64),(54,136)],52⟩,
  ⟨9,[(5,34),(11,64),(46,257),(54,136)],43⟩,
  ⟨9,[(5,34),(11,72),(46,257),(54,136)],43⟩,
  ⟨9,[(5,34),(14,257),(43,64),(54,136)],52⟩,
  ⟨9,[(5,34),(14,257),(43,72),(54,136)],52⟩,
  ⟨9,[(1,2),(1,40),(14,256),(35,68),(54,136)],0⟩,
  ⟨9,[(1,10),(1,32),(14,256),(35,68),(54,136)],0⟩,
  ⟨9,[(1,2),(1,32),(14,256),(35,76),(54,136)],52⟩,
  ⟨9,[(1,34),(14,257),(43,68),(54,136)],52⟩,
  ⟨9,[(1,8),(1,34),(14,256),(35,68),(54,136)],0⟩,
  ⟨9,[(1,42),(14,257),(35,68),(54,136)],52⟩,
  ⟨9,[(1,34),(14,257),(35,76),(54,136)],52⟩,
  ⟨9,[(9,34),(14,257),(35,68),(54,136)],0⟩,
  ⟨9,[(9,42),(14,257),(35,68),(54,136)],52⟩,
  ⟨9,[(3,64),(12,35),(46,257),(54,136)],30⟩,
  ⟨9,[(3,72),(4,35),(46,257),(54,136)],30⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case23OK : case23.all RowOK=true := by decide +kernel
def case24 : List BlockedRow := [⟨9,[(1,32),(3,64),(4,42),(14,257),(54,136)],0⟩,
  ⟨9,[(1,32),(3,72),(4,34),(14,257),(54,136)],0⟩,
  ⟨9,[(1,32),(3,64),(12,34),(14,257),(54,136)],0⟩,
  ⟨9,[(1,32),(4,34),(11,64),(14,257),(54,136)],0⟩,
  ⟨9,[(1,32),(4,34),(11,72),(14,257),(54,136)],0⟩,
  ⟨9,[(1,32),(3,64),(12,42),(14,257),(54,136)],0⟩,
  ⟨9,[(1,8),(3,64),(4,34),(46,257),(54,136)],0⟩,
  ⟨9,[(3,72),(5,35),(46,257),(54,136)],30⟩,
  ⟨9,[(0,9),(3,64),(4,34),(46,257),(54,136)],30⟩,
  ⟨9,[(1,9),(3,64),(4,34),(46,257),(54,136)],0⟩,
  ⟨9,[(3,64),(4,34),(8,9),(46,257),(54,136)],0⟩,
  ⟨9,[(3,64),(4,34),(9,9),(46,257),(54,136)],30⟩,
  ⟨9,[(3,32),(14,257),(43,68),(54,136)],52⟩,
  ⟨9,[(3,34),(14,257),(43,68),(54,136)],52⟩,
  ⟨9,[(3,40),(14,257),(35,68),(54,136)],0⟩,
  ⟨9,[(3,42),(14,257),(35,68),(54,136)],52⟩,
  ⟨9,[(3,32),(14,257),(35,76),(54,136)],52⟩,
  ⟨9,[(3,34),(14,257),(35,76),(54,136)],52⟩,
  ⟨9,[(11,32),(14,257),(35,68),(54,136)],52⟩,
  ⟨9,[(11,34),(14,257),(35,68),(54,136)],52⟩,
  ⟨9,[(11,40),(14,257),(35,68),(54,136)],52⟩,
  ⟨9,[(11,42),(14,257),(35,68),(54,136)],52⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case24OK : case24.all RowOK=true := by decide +kernel
def case25 : List BlockedRow := [⟨9,[(1,126),(12,66),(26,256),(46,144)],62⟩,
  ⟨9,[(1,94),(12,66),(46,144),(58,256)],54⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case25OK : case25.all RowOK=true := by decide +kernel
def case26 : List BlockedRow := [⟨9,[(2,12),(30,257),(41,64),(46,144)],59⟩,
  ⟨9,[(9,64),(19,28),(30,257),(46,144)],55⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case26OK : case26.all RowOK=true := by decide +kernel
def case27 : List BlockedRow := [⟨9,[(13,64),(19,28),(26,257),(46,144)],31⟩,
  ⟨9,[(1,28),(13,66),(27,256),(46,144)],47⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case27OK : case27.all RowOK=true := by decide +kernel
def case28 : List BlockedRow := [⟨9,[(1,28),(13,66),(27,257),(46,144)],47⟩,
  ⟨9,[(1,12),(13,82),(27,256),(46,144)],47⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case28OK : case28.all RowOK=true := by decide +kernel
def case29 : List BlockedRow := [⟨9,[(1,12),(13,82),(27,257),(46,144)],122⟩,
  ⟨9,[(1,12),(26,257),(29,82),(46,144)],55⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case29OK : case29.all RowOK=true := by decide +kernel
def case30 : List BlockedRow := [⟨9,[(4,9),(26,257),(29,82),(46,144)],55⟩,
  ⟨9,[(9,12),(26,257),(29,82),(46,144)],55⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case30OK : case30.all RowOK=true := by decide +kernel
def case31 : List BlockedRow := [⟨9,[(2,29),(9,64),(30,257),(46,144)],55⟩,
  ⟨9,[(2,13),(25,64),(30,257),(46,144)],31⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case31OK : case31.all RowOK=true := by decide +kernel
def case32 : List BlockedRow := [⟨9,[(2,13),(25,80),(30,257),(46,144)],31⟩,
  ⟨9,[(9,64),(18,29),(30,257),(46,144)],55⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case32OK : case32.all RowOK=true := by decide +kernel
def case33 : List BlockedRow := [⟨9,[(3,29),(9,64),(30,257),(46,144)],55⟩,
  ⟨9,[(9,64),(13,19),(30,257),(46,144)],55⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case33OK : case33.all RowOK=true := by decide +kernel
def case34 : List BlockedRow := [⟨9,[(3,13),(25,64),(30,257),(46,144)],61⟩,
  ⟨9,[(3,13),(25,80),(30,257),(46,144)],61⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case34OK : case34.all RowOK=true := by decide +kernel
def case35 : List BlockedRow := [⟨9,[(9,64),(19,29),(30,257),(46,144)],62⟩,
  ⟨9,[(1,126),(14,256),(34,68),(54,136)],62⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case35OK : case35.all RowOK=true := by decide +kernel
def case36 : List BlockedRow := [⟨9,[(1,110),(30,256),(34,68),(54,136)],60⟩,
  ⟨9,[(4,34),(19,64),(46,257),(54,136)],31⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case36OK : case36.all RowOK=true := by decide +kernel
def case37 : List BlockedRow := [⟨9,[(3,64),(13,42),(46,257),(54,136)],61⟩,
  ⟨9,[(13,42),(14,257),(35,64),(54,136)],31⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case37OK : case37.all RowOK=true := by decide +kernel
def case38 : List BlockedRow := [⟨9,[(1,42),(15,256),(35,68),(54,136)],55⟩,
  ⟨9,[(1,42),(15,257),(35,68),(54,136)],55⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case38OK : case38.all RowOK=true := by decide +kernel
def case39 : List BlockedRow := [⟨9,[(1,34),(15,256),(35,76),(54,136)],55⟩,
  ⟨9,[(1,34),(15,257),(35,76),(54,136)],94⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case39OK : case39.all RowOK=true := by decide +kernel
def case40 : List BlockedRow := [⟨9,[(1,34),(14,257),(43,76),(54,136)],61⟩,
  ⟨9,[(3,64),(4,43),(46,257),(54,136)],61⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case40OK : case40.all RowOK=true := by decide +kernel
def case41 : List BlockedRow := [⟨9,[(4,35),(11,64),(46,257),(54,136)],47⟩,
  ⟨9,[(4,35),(11,72),(46,257),(54,136)],47⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case41OK : case41.all RowOK=true := by decide +kernel
def case42 : List BlockedRow := [⟨9,[(3,64),(12,43),(46,257),(54,136)],61⟩,
  ⟨9,[(3,64),(5,43),(46,257),(54,136)],61⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case42OK : case42.all RowOK=true := by decide +kernel
def case43 : List BlockedRow := [⟨9,[(3,64),(13,35),(46,257),(54,136)],31⟩,
  ⟨9,[(5,35),(11,64),(46,257),(54,136)],59⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case43OK : case43.all RowOK=true := by decide +kernel
def case44 : List BlockedRow := [⟨9,[(5,35),(11,72),(46,257),(54,136)],59⟩,
  ⟨9,[(3,64),(13,43),(46,257),(54,136)],62⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case44OK : case44.all RowOK=true := by decide +kernel
def case45 : List BlockedRow := [⟨9,[(3,32),(14,257),(43,76),(54,136)],61⟩,
  ⟨9,[(3,34),(14,257),(43,76),(54,136)],61⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case45OK : case45.all RowOK=true := by decide +kernel
def badCases : List BlockedRow := [case0,case1,case2,case3,case4,case5,case6,case7,case8,case9,case10,case11,case12,case13,case14,case15,case16,case17,case18,case19,case20,case21,case22,case23,case24,case25,case26,case27,case28,case29,case30,case31,case32,case33,case34,case35,case36,case37,case38,case39,case40,case41,case42,case43,case44,case45].flatten
theorem badCasesOK : ∀ r∈badCases, RowOK r=true := by
  apply List.all_eq_true.mp
  simp only [badCases,List.all_flatten,List.all_cons,List.all_nil,Bool.true_and,case0OK,case1OK,case2OK,case3OK,case4OK,case5OK,case6OK,case7OK,case8OK,case9OK,case10OK,case11OK,case12OK,case13OK,case14OK,case15OK,case16OK,case17OK,case18OK,case19OK,case20OK,case21OK,case22OK,case23OK,case24OK,case25OK,case26OK,case27OK,case28OK,case29OK,case30OK,case31OK,case32OK,case33OK,case34OK,case35OK,case36OK,case37OK,case38OK,case39OK,case40OK,case41OK,case42OK,case43OK,case44OK,case45OK]
def badRow (i : Nat) : Nat × List (Nat×Nat) :=
  let row := badCases[i]?.getD ⟨0,[],0⟩
  (row.n,row.arms)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem badRowImpossible {i : Nat} (hi:i<202) : ¬Feasible (badRow i).1 (badRow i).2 := by
  have hl : badCases.length=202 := by decide
  have j : i<badCases.length := by omega
  have ok:=denied (badCasesOK _ (List.getElem_mem j))
  simpa [badRow,List.getElem?_eq_getElem j] using ok
def dictBlocked (n : Nat) (s : List (Nat×Nat)) := badCases.any (rowHit n s)
theorem dictBlockedSound {n s} (h : dictBlocked n s=true) : ∃ cs,cs.Subperm s ∧ ¬Feasible n cs := by
  obtain ⟨r,hr,ok⟩:=List.any_eq_true.mp h
  obtain ⟨rfl,sub⟩:=hitSub ok
  exact ⟨r.arms,sub,denied (badCasesOK r hr)⟩
def dictAt (n : Nat) (s : List (Nat×Nat)) (i : Nat) :=
  (badCases[i]?).any (rowHit n s)
theorem dictAtSound {n s i} (h : dictAt n s i=true) : ∃ cs,cs.Subperm s ∧ ¬Feasible n cs := by
  cases eq:badCases[i]? with
  | none=>simp [dictAt,eq] at h
  | some r=>
    have ok : rowHit n s r=true := by simpa [dictAt,eq] using h
    obtain ⟨rfl,sub⟩:=hitSub ok
    exact ⟨r.arms,sub,denied (badCasesOK r (List.mem_of_getElem? eq))⟩
end Group4.L124536.Dictionary
namespace Group4.L124536.Anchor
structure HardShape where
  graph : List Nat
  u : Nat
  raw : List (Nat×Nat)
  orderCuts : List (Site×Site)
  samples : Pts
def graphRows39 : List Nat := [94,413,147,467,303,144,9,46,26]
def graphRows40 : List Nat := [94,413,147,467,303,144,9,46,26]
def graphRows87 : List Nat := [110,461,427,311,136,141,3,54,14]
def graphRows88 : List Nat := [110,461,427,311,136,141,3,54,14]
def hs0 : HardShape := ⟨graphRows39,448,[(2,12),(9,64),(30,257),(46,144)],[((0,2),(2,8)),((1,8),(2,8)),((4,8),(2,8))],[(0,2),(1,2),(2,8),(4,8)]⟩
def hs1 : HardShape := ⟨graphRows39,448,[(0,32),(2,12),(9,64),(30,257),(46,144)],[((0,2),(2,8)),((1,8),(2,8)),((4,8),(2,8))],[(0,2),(1,2),(2,8),(4,8)]⟩
def hs2 : HardShape := ⟨graphRows39,448,[(2,12),(9,64),(46,144),(62,257)],[((0,2),(2,8)),((1,8),(2,8)),((4,8),(2,8))],[(0,2),(1,2),(2,8),(4,8)]⟩
def hs3 : HardShape := ⟨graphRows40,480,[(2,12),(9,64),(30,257),(46,144)],[((1,8),(2,8)),((3,8),(2,8)),((4,8),(2,8))],[(0,2),(1,2),(2,8),(4,8)]⟩
def hs4 : HardShape := ⟨graphRows40,480,[(0,1),(2,12),(9,64),(30,257),(46,144)],[((1,8),(2,8)),((3,8),(2,8)),((4,8),(2,8))],[(0,2),(1,2),(2,8),(4,8)]⟩
def hs5 : HardShape := ⟨graphRows40,480,[(0,1),(0,16),(2,12),(9,64),(30,257),(46,144)],[((1,8),(2,8)),((3,8),(2,8)),((4,8),(2,8))],[(0,2),(1,2),(2,8),(4,8)]⟩
def hs6 : HardShape := ⟨graphRows40,480,[(0,16),(2,12),(9,64),(30,257),(46,144)],[((1,8),(2,8)),((3,8),(2,8)),((4,8),(2,8))],[(0,2),(1,2),(2,8),(4,8)]⟩
def hs7 : HardShape := ⟨graphRows87,448,[(3,64),(4,34),(46,257),(54,136)],[((0,1),(5,8)),((3,8),(5,8)),((2,8),(5,8))],[(1,8),(2,8),(5,8)]⟩
def hs8 : HardShape := ⟨graphRows87,448,[(0,16),(3,64),(4,34),(46,257),(54,136)],[((0,1),(5,8)),((3,8),(5,8)),((2,8),(5,8))],[(1,8),(2,8),(5,8)]⟩
def hs9 : HardShape := ⟨graphRows87,448,[(3,64),(4,34),(54,136),(62,257)],[((0,1),(5,8)),((3,8),(5,8)),((2,8),(5,8))],[(1,8),(2,8),(5,8)]⟩
def hs10 : HardShape := ⟨graphRows88,464,[(3,64),(4,34),(46,257),(54,136)],[((1,8),(5,8)),((2,8),(5,8)),((3,8),(5,8))],[(1,8),(2,8),(5,8)]⟩
def hs11 : HardShape := ⟨graphRows88,464,[(0,1),(3,64),(4,34),(46,257),(54,136)],[((1,8),(5,8)),((2,8),(5,8)),((3,8),(5,8))],[(1,8),(2,8),(5,8)]⟩
def hs12 : HardShape := ⟨graphRows88,464,[(0,1),(0,8),(3,64),(4,34),(46,257),(54,136)],[((1,8),(5,8)),((2,8),(5,8)),((3,8),(5,8))],[(1,8),(2,8),(5,8)]⟩
def hs13 : HardShape := ⟨graphRows88,464,[(0,8),(3,64),(4,34),(46,257),(54,136)],[((1,8),(5,8)),((2,8),(5,8)),((3,8),(5,8))],[(1,8),(2,8),(5,8)]⟩
def hardBank : List HardShape := [hs0,hs1,hs2,hs3,hs4,hs5,hs6,hs7,hs8,hs9,hs10,hs11,hs12,hs13]
def hardOrders (g : List Nat) (u : Nat) (raw : List (Nat×Nat)) :=
  hardBank.any (fun h=>h.u==u && h.graph==g && h.raw==raw)
end Group4.L124536.Anchor
namespace Group4.L124536.Anchor

def screenSort (s : List Label) := List.insertionSort (fun a b : Label=>a.1<b.1 ∨ a.1=b.1 ∧ a.2≤b.2) s
theorem sortedPerm (s : List Label) : (screenSort s).Perm s := List.perm_insertionSort _ _

def screenPair (g : List Nat) (s : List Label) (p : Site×Site) : Bool :=
  decide (p.1.1<g.length ∧ p.1.2<g.length ∧ p.2.1<g.length ∧ p.2.2<g.length) &&
  (g.getD p.1.1 0).testBit p.1.2 && !(g.getD p.2.1 0).testBit p.2.2 && !compPair p.1 p.2 s

theorem screenPairNo {g s p ss out} (h:screenPair g s p=true)
    (sh:shape ss s) (cf:fits g ss out) : False := by
  simp only [screenPair,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨pa,pb,qa,qb⟩,pp⟩,qq⟩,no⟩:=h
  exact Bool.noConfusion (no.symm.trans (compareOf sh cf _ _ ⟨pa,pb⟩ ⟨qa,qb⟩ pp qq))

structure BinPlan where
  pairs : List (Site×Site)
  hints : List (List Nat)

def screenHit (z : Layout) (ps : List (Site×Site)) (raw : List Label) (v : Nat) : Bool :=
  if v=0 then hardOrders z.g z.u (screenSort raw) else
  if v≤ps.length then screenPair z.g raw (ps.getD (v-1) ((0,0),(0,0)))
  else Dictionary.dictAt z.g.length raw (v-ps.length-1)

def checkBin (z : Layout) (p : BinPlan) (cs : List Group4.L124412.CutCheck.Cut) (j : Nat) :=
  (completeLabels z.g.length z.cap cs).zipIdx.all (fun e=>screenHit z p.pairs e.1 ((p.hints.getD j []).getD e.2 0))

def binSection (z : Layout) (p : BinPlan) (a s : Nat) :=
  (((z.bins.eraseDups.zipIdx).drop a).take s).all (fun e=>checkBin z p e.1 e.2)

theorem binHit {z p cs raw j} (valid:checkBin z p cs j=true) (mem:raw∈completeLabels z.g.length z.cap cs) :
    ∃ v,screenHit z p.pairs raw v=true := by
  obtain ⟨i,e⟩:=List.mem_iff_get.mp mem
  have hit : (raw,i.val)∈(completeLabels z.g.length z.cap cs).zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [←e])
  exact ⟨_,List.all_eq_true.mp valid _ hit⟩

theorem sectionHit {z p a s cs j} (valid:binSection z p a s=true)
    (eq : (z.bins.eraseDups)[j]?=some cs) (lo:a≤j) (hi:j<a+s) : checkBin z p cs j=true := by
  have idx : (z.bins.eraseDups.zipIdx)[j]?=some (cs,j) := by simp [List.getElem?_zipIdx,eq]
  have klt : j-a<s := by omega
  have ix : ((((z.bins.eraseDups.zipIdx).drop a).take s)[j-a]?)=some (cs,j) := by
    rw [List.getElem?_take,List.getElem?_drop]; simp [klt,show a+(j-a)=j by omega,idx]
  exact List.all_eq_true.mp valid _ (List.mem_of_getElem? ix)

def BinPlan.total (z : Layout) (p : BinPlan) := ∀ (j : Nat) (cs), (z.bins.eraseDups)[j]?=some cs → checkBin z p cs j=true

theorem verdictLayouts (tested : ∀ z∈issuedLayouts,∃ p : BinPlan,p.total z)
    (hard : ∀ {g u raw ss out}, hardOrders g u raw=true → shape ss raw → fits g ss out → fan u ss out → False) :
    RejectLayouts := by
  intro z hz bins hb raw hr ss out sh cf f feasible
  obtain ⟨p,ok⟩:=tested z hz
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp (List.mem_eraseDups.mpr hb)
  obtain ⟨v,vh⟩:=binHit (ok i.val bins (by simp [←hi])) hr
  unfold screenHit at vh
  split at vh
  · exact hard vh (sh.trans (sortedPerm _).symm) cf f
  split at vh
  · exact screenPairNo vh sh cf
  · obtain ⟨cs,sub,wrong⟩:=Dictionary.dictAtSound vh
    exact wrong (feasible cs sub)

theorem totalFromAll {z : Layout} {p : BinPlan}
    (covered : z.bins.eraseDups.zipIdx.all (fun e=>checkBin z p e.1 e.2)=true) : p.total z := by
  intro j cs eq
  exact List.all_eq_true.mp covered _ (List.mk_mem_zipIdx_iff_getElem?.mpr eq)

def enoughSections (z : Layout) (ss : List (Nat×Nat)) :=
  (List.range z.bins.eraseDups.length).all (fun j=>ss.any (fun t=>t.1≤j && j<t.1+t.2))

theorem totalFromSections {z : Layout} {p : BinPlan} (ss : List (Nat×Nat))
    (all : enoughSections z ss=true) (ok : ∀ t∈ss,binSection z p t.1 t.2=true) : p.total z := by
  intro j cs eq
  have lt : j<z.bins.eraseDups.length:=by
    by_contra! small
    rw [List.getElem?_eq_none small] at eq
    contradiction
  obtain ⟨t,mem,b⟩:=List.any_eq_true.mp (List.all_eq_true.mp all j (List.mem_range.mpr lt))
  simp only [Bool.and_eq_true,decide_eq_true_eq] at b
  exact sectionHit (ok t mem) eq b.1 b.2

end Group4.L124536.Anchor
namespace Group4.L124536.Anchor
def flag4 : BinPlan := ⟨[((0,1),(5,7))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag4Done : flag4.total layout4 := totalFromAll (by decide +kernel)
def flag5 : BinPlan := ⟨[((0,7),(5,7))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag5Done : flag5.total layout5 := totalFromAll (by decide +kernel)
def flag20 : BinPlan := ⟨[((1,2),(5,6))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag20Done : flag20.total layout20 := totalFromAll (by decide +kernel)
def flag21 : BinPlan := ⟨[((0,6),(6,9))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag21Done : flag21.total layout21 := totalFromAll (by decide +kernel)
def flag23 : BinPlan := ⟨[((3,6),(2,6))],[[1,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag23Done : flag23.total layout23 := totalFromAll (by decide +kernel)
def flag24 : BinPlan := ⟨[((1,4),(4,5))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag24Done : flag24.total layout24 := totalFromAll (by decide +kernel)
def flag25 : BinPlan := ⟨[((0,6),(6,8))],[[1,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag25Done : flag25.total layout25 := totalFromAll (by decide +kernel)
def flag26 : BinPlan := ⟨[((0,6),(6,8))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag26Done : flag26.total layout26 := totalFromAll (by decide +kernel)
def flag34 : BinPlan := ⟨[((1,2),(3,5)),((0,1),(1,5)),((1,8),(1,5)),((1,2),(1,5))],[[7,7,7,165,2,166,3,1,4,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag34Done : flag34.total layout34 := totalFromAll (by decide +kernel)
def flag35 : BinPlan := ⟨[((1,2),(2,6))],[[1],[1],[1,1,1,1,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag35Done : flag35.total layout35 := totalFromAll (by decide +kernel)
def flag36 : BinPlan := ⟨[((0,6),(6,8))],[[1],[1],[1,1,1,1,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag36Done : flag36.total layout36 := totalFromAll (by decide +kernel)
def flag38 : BinPlan := ⟨[((1,2),(2,6)),((1,4),(4,6))],[[43,43,43,2,1,1],[44,44,44,2,1,1],[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,2,2,1,1,1,1,1,1,44,44,44,2,1,1,43,43,43,2,1,1,71,71,71,2,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag38Done : flag38.total layout38 := totalFromAll (by decide +kernel)
def flag39 : BinPlan := ⟨[((0,2),(2,8)),((1,2),(1,5)),((0,2),(3,5)),((0,6),(0,5)),((1,2),(2,5))],[[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[0,0,78,0,3,168,4,5,2,2]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag39Done : flag39.total layout39 := totalFromAll (by decide +kernel)
def flag40 : BinPlan := ⟨[((1,2),(2,6)),((5,7),(0,0)),((3,8),(2,3)),((3,6),(2,3))],[[78],[79],[80],[13,13,13,81,3,82,4],[83],[14,14,14,84,3,83,4],[5],[15,15,15,85,3,86,4],[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,16,16,16,3,3,3,17,17,17,4,4,4,18,18,18,87,3,88,4,14,14,14,84,3,83,4,19,19,19,89,3,90,4,15,15,15,85,3,86,4,13,13,13,81,3,82,4,47,47,47,168,3,169,4],[91],[92],[48,48,48,2,170,93,171],[49,49,49,2,172,94,173],[95],[94],[20,20,20,91,94,174,95,93,96],[93],[97],[11],[98],[99],[11],[11,11,11,100,98,101,11,11,11,99,97,102],[50,50,50,103,91,104],[105],[21,21,21,105,93,106],[51,51,51,107,94,108],[22,22,22,109,95,110],[9],[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,50,50,50,51,51,51,75,75,75,23,23,23,103,107,175,20,20,20,91,94,174,24,24,24,104,108,176,22,22,22,109,95,110,21,21,21,105,93,106,25,25,25,111,96,112],[81],[84],[85],[16,16,16,87,84,89,85,81,168],[1],[1],[1],[1],[1,1,1,1,1,1,1,1,1],[177],[113],[114],[52,52,52,178,114,179,113,177,180],[53,53,53,2,81,177,181],[115],[26,26,26,2,84,114,116],[27,27,27,2,85,113,182],[0,0,0,28,71,71,28,0,0,71,117,115,118,28,28,28,119,120,2,2,2,54,54,54,2,26,26,26,2,55,55,55,2,16,16,16,87,84,89,52,52,52,178,114,179,56,56,56,183,116,184,27,27,27,2,85,113,182,53,53,53,2,81,177,181,57,57,57,2,168,180,185],[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[1],[1,1,1,1,1,1],[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem span40_0 : binSection layout40 flag40 0 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem span40_1 : binSection layout40 flag40 12 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem span40_2 : binSection layout40 flag40 24 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem span40_3 : binSection layout40 flag40 36 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem span40_4 : binSection layout40 flag40 48 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag40Done : flag40.total layout40 := by
  apply totalFromSections [(0,12),(12,12),(24,12),(36,12),(48,6)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact span40_0
  · exact span40_1
  · exact span40_2
  · exact span40_3
  · exact span40_4
def flag63 : BinPlan := ⟨[((1,6),(5,6))],[[1,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag63Done : flag63.total layout63 := totalFromAll (by decide +kernel)
def flag64 : BinPlan := ⟨[((1,6),(5,6))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag64Done : flag64.total layout64 := totalFromAll (by decide +kernel)
def flag65 : BinPlan := ⟨[((1,3),(3,5))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag65Done : flag65.total layout65 := totalFromAll (by decide +kernel)
def flag66 : BinPlan := ⟨[((1,3),(3,5))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag66Done : flag66.total layout66 := totalFromAll (by decide +kernel)
def flag67 : BinPlan := ⟨[((0,6),(6,8))],[[1,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag67Done : flag67.total layout67 := totalFromAll (by decide +kernel)
def flag68 : BinPlan := ⟨[((0,6),(6,8))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag68Done : flag68.total layout68 := totalFromAll (by decide +kernel)
def flag69 : BinPlan := ⟨[((0,6),(6,8))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag69Done : flag69.total layout69 := totalFromAll (by decide +kernel)
def flag70 : BinPlan := ⟨[((0,6),(6,8))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag70Done : flag70.total layout70 := totalFromAll (by decide +kernel)
def flag82 : BinPlan := ⟨[((1,2),(2,4)),((0,1),(1,4)),((1,8),(1,4)),((1,2),(1,4))],[[8,8,8,186,2,187,3,1,4,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag82Done : flag82.total layout82 := totalFromAll (by decide +kernel)
def flag83 : BinPlan := ⟨[((1,2),(5,6))],[[1],[1],[1,1,1,1,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag83Done : flag83.total layout83 := totalFromAll (by decide +kernel)
def flag84 : BinPlan := ⟨[((0,6),(6,8))],[[1],[1],[1,1,1,1,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag84Done : flag84.total layout84 := totalFromAll (by decide +kernel)
def flag86 : BinPlan := ⟨[((1,2),(5,6)),((2,3),(3,6))],[[56,56,56,2,1,1],[57,57,57,2,1,1],[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,2,2,1,1,1,1,1,1,57,57,57,2,1,1,56,56,56,2,1,1,72,72,72,2,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag86Done : flag86.total layout86 := totalFromAll (by decide +kernel)
def flag87 : BinPlan := ⟨[((0,5),(5,8)),((2,5),(2,4)),((0,1),(1,4)),((0,6),(0,4)),((1,2),(1,4))],[[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[0,0,122,0,3,189,4,2,5,2]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag87Done : flag87.total layout87 := totalFromAll (by decide +kernel)
def flag88 : BinPlan := ⟨[((2,5),(5,6)),((4,7),(0,0)),((1,8),(1,5)),((1,6),(1,5))],[[29,29,29,122,3,123,4],[124],[30,30,30,125,3,124,4],[6],[31,31,31,126,3,127,4],[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,32,32,32,3,3,3,33,33,33,128,3,30,30,30,125,3,34,34,34,129,3,35,35,35,130,124,131,4,4,4,4,4,4,31,31,31,126,3,127,4,29,29,29,122,3,123,4,60,60,60,189,3,190,4],[122],[125],[126],[32,32,32,128,125,129,126,122,189],[132],[133],[134],[135],[136],[61,61,61,2,191,137,192],[62,62,62,2,193,138,194],[139],[138],[36,36,36,135,138,195,139,137,140],[1],[1],[1],[1],[1,1,1,1,1,1,1,1,1],[137],[196],[141],[142],[63,63,63,197,142,198,196,141,199],[143],[12],[144],[12],[145],[12,12,12,146,144,147,143,145,148,12,12,12],[29,29,29,122,3,123,4],[124],[30,30,30,125,3,124,4],[6],[31,31,31,126,3,127,4],[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,32,32,32,3,3,3,33,33,33,128,3,30,30,30,125,3,34,34,34,129,3,35,35,35,130,124,131,4,4,4,4,4,4,29,29,29,122,3,123,4,31,31,31,126,3,127,4,60,60,60,189,3,190,4],[122],[64,64,64,2,196,122,200],[149],[37,37,37,2,142,125,150],[38,38,38,2,141,126,201],[0,0,0,39,72,72,39,0,0,72,151,149,152,39,39,39,153,154,2,2,2,65,65,65,2,37,37,37,2,66,66,66,2,63,63,63,197,142,198,32,32,32,128,125,129,67,67,67,202,150,203,64,64,64,2,196,122,200,38,38,38,2,141,126,201,68,68,68,2,199,189,204],[69,69,69,155,135,156],[157],[40,40,40,157,137,158],[70,70,70,159,138,160],[41,41,41,161,139,162],[10],[10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,69,69,69,70,70,70,76,76,76,42,42,42,155,159,205,36,36,36,135,138,195,43,43,43,156,160,206,41,41,41,161,139,162,40,40,40,157,137,158,44,44,44,163,140,164],[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[1],[1,1,1,1,1,1],[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem span88_0 : binSection layout88 flag88 0 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem span88_1 : binSection layout88 flag88 12 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem span88_2 : binSection layout88 flag88 24 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem span88_3 : binSection layout88 flag88 36 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem span88_4 : binSection layout88 flag88 48 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem span88_5 : binSection layout88 flag88 60 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag88Done : flag88.total layout88 := by
  apply totalFromSections [(0,12),(12,12),(24,12),(36,12),(48,12),(60,1)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact span88_0
  · exact span88_1
  · exact span88_2
  · exact span88_3
  · exact span88_4
  · exact span88_5
def flag118 : BinPlan := ⟨[((1,7),(5,7))],[[1,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag118Done : flag118.total layout118 := totalFromAll (by decide +kernel)
def flag119 : BinPlan := ⟨[((1,7),(5,7))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag119Done : flag119.total layout119 := totalFromAll (by decide +kernel)
def flag120 : BinPlan := ⟨[((1,3),(3,5))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag120Done : flag120.total layout120 := totalFromAll (by decide +kernel)
def flag121 : BinPlan := ⟨[((1,3),(3,5))],[[1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag121Done : flag121.total layout121 := totalFromAll (by decide +kernel)
def flag128 : BinPlan := ⟨[((1,2),(5,7))],[[1],[1],[1,1,1,1,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag128Done : flag128.total layout128 := totalFromAll (by decide +kernel)
def flag129 : BinPlan := ⟨[((1,2),(5,7))],[[1,1,1,1,1,1,1,1,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag129Done : flag129.total layout129 := totalFromAll (by decide +kernel)
def flag131 : BinPlan := ⟨[((1,2),(5,7))],[[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag131Done : flag131.total layout131 := totalFromAll (by decide +kernel)
theorem reduceLayouts (hard : ∀ {g u raw ss out}, hardOrders g u raw=true →
    shape ss raw → fits g ss out → fan u ss out → False) : RejectLayouts := by
  apply verdictLayouts _ hard
  intro z hz
  simp only [issuedLayouts,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,flag4Done⟩
  · exact ⟨_,flag5Done⟩
  · exact ⟨_,flag20Done⟩
  · exact ⟨_,flag21Done⟩
  · exact ⟨_,flag23Done⟩
  · exact ⟨_,flag24Done⟩
  · exact ⟨_,flag25Done⟩
  · exact ⟨_,flag26Done⟩
  · exact ⟨_,flag34Done⟩
  · exact ⟨_,flag35Done⟩
  · exact ⟨_,flag36Done⟩
  · exact ⟨_,flag38Done⟩
  · exact ⟨_,flag39Done⟩
  · exact ⟨_,flag40Done⟩
  · exact ⟨_,flag63Done⟩
  · exact ⟨_,flag64Done⟩
  · exact ⟨_,flag65Done⟩
  · exact ⟨_,flag66Done⟩
  · exact ⟨_,flag67Done⟩
  · exact ⟨_,flag68Done⟩
  · exact ⟨_,flag69Done⟩
  · exact ⟨_,flag70Done⟩
  · exact ⟨_,flag82Done⟩
  · exact ⟨_,flag83Done⟩
  · exact ⟨_,flag84Done⟩
  · exact ⟨_,flag86Done⟩
  · exact ⟨_,flag87Done⟩
  · exact ⟨_,flag88Done⟩
  · exact ⟨_,flag118Done⟩
  · exact ⟨_,flag119Done⟩
  · exact ⟨_,flag120Done⟩
  · exact ⟨_,flag121Done⟩
  · exact ⟨_,flag128Done⟩
  · exact ⟨_,flag129Done⟩
  · exact ⟨_,flag131Done⟩
end Group4.L124536.Anchor

namespace Group4.L124536.Anchor.Click

def grow (candidates : List Nat) (m : Nat) : Nat :=
  candidates.foldl (fun x y=>if x &&& y = x then y else x) m

private theorem growKeeps (cs : List Nat) (m j : Nat) (h:m.testBit j=true) :
    (grow cs m).testBit j=true := by
  induction cs generalizing m with
  | nil=>exact h
  | cons a cs ih=>
    apply ih
    dsimp only
    split
    next e=>
      have h':=(congrArg (fun x : Nat=>x.testBit j) e).symm
      simp [Nat.testBit_and,h] at h'
      exact h'
    next=>exact h

def covers (u : Nat) : List Nat → List Nat
  | [] => [0]
  | a::ss =>
    let good:=pack (ss.map (overlap u a))
    let cs:=(covers u ss).flatMap (fun m=>[Nat.bit false m,Nat.bit true (good &&& m)])
    (cs.map (grow cs)).eraseDups

def marks (ps : List ScriptPort) (v m : Nat) : Prop :=
  ∀ j (hj:j<ps.length),ps[j].1.uses v → m.testBit j=true

theorem coversOK {u : Nat} {ps : List ScriptPort}
    (pw : ps.Pairwise (fun p q=>∀v,p.1.uses v→q.1.uses v→ overlap u p.2 q.2=true)) (v : Nat) :
    ∃ m∈covers u (ps.map Prod.snd), marks ps v m := by
  induction ps with
  | nil => exact ⟨0,by simp [covers],by simp [marks]⟩
  | cons a ps ih =>
    obtain ⟨hd,tl⟩:=List.pairwise_cons.mp pw
    obtain ⟨m,hm,mk⟩:=ih tl
    let good:=pack ((ps.map Prod.snd).map (overlap u a.2))
    let cs:=(covers u (ps.map Prod.snd)).flatMap (fun x=>[Nat.bit false x,Nat.bit true (good &&& x)])
    have lift {x} (hx:x∈cs) (cov:marks (a::ps) v x) :
        ∃ z∈covers u ((a::ps).map Prod.snd),marks (a::ps) v z := by
      refine ⟨grow cs x,?_,fun j hj hu=>growKeeps _ _ _ (cov j hj hu)⟩
      change grow cs x ∈ (cs.map (grow cs)).eraseDups
      simp only [List.mem_eraseDups]
      exact List.mem_map_of_mem hx
    by_cases use:a.1.uses v
    · apply lift (x:=Nat.bit true (good &&& m)) (List.mem_flatMap.mpr ⟨m,hm,by simp⟩)
      intro j hj hu
      cases j with
      | zero => simp
      | succ j =>
        have jl:j<ps.length:=by simpa using hj
        have hu':ps[j].1.uses v:=hu
        have ov:=hd ps[j] (List.getElem_mem jl) v use hu'
        have gb:good.testBit j=true:=by
          simpa [good,packBit,List.getD_eq_getElem?_getD,jl] using ov
        rw [Nat.testBit_bit_succ,Nat.testBit_and,gb,mk j jl hu']; rfl
    · apply lift (x:=Nat.bit false m) (List.mem_flatMap.mpr ⟨m,hm,by simp⟩)
      intro j hj hu
      cases j with
      | zero => exact (use hu).elim
      | succ j => exact (Nat.testBit_bit_succ ..).trans (mk j (by simpa using hj) hu)
end Group4.L124536.Anchor.Click

namespace Group4.L124536.Anchor

def pairGood (g : List Nat) (pq : Site×Site) : Bool :=
  let (p,q):=pq
  decide (p.1<g.length ∧ p.2<g.length ∧ q.1<g.length ∧ q.2<g.length) &&
    (g.getD p.1 0).testBit p.2 && !(g.getD q.1 0).testBit q.2

def liveOrder (h : HardShape) (ls : List (Nat×Nat)) :=
  h.orderCuts.all (fun pq=>sepPair pq.1 pq.2 ls)

def points (h : HardShape) : Pts :=
  if h.graph=graphRows87 then [(0,5),(2,5),(5,8),(3,8)] else h.samples

def menuOK (h : HardShape) :=
  h.orderCuts.all (pairGood h.graph) &&
    (points h).all (fun p=>decide (p.1<h.graph.length ∧ p.2<h.graph.length))

def Oracle := Pts → Nat → Nat → List (Nat×Nat) → Bool
def OracleOK (v : Oracle) := ∀ {pts : Pts} {g u ss out},
    (∀p∈pts,p.1<g.length ∧ p.2<g.length) → fits g ss out → fan u ss out →
    v pts u (targetWord pts g) (ss.map (fun t=>(t.left,t.right)))=true

def sweep (v : Oracle) (h : HardShape) (p : List (Nat×Nat)) :=
  !(liveOrder h p && v (points h) h.u (targetWord (points h) h.graph) p)

theorem sweepNo {h : HardShape} (hm:menuOK h=true) {v : Oracle} (sound:OracleOK v)
    {ss out} (cf : fits h.graph ss out) (ff : fan h.u ss out)
    (no : sweep v h (ss.map (fun t=>(t.left,t.right)))=true) : False := by
  have hc:=Bool.and_eq_true_iff.mp hm
  have ok:liveOrder h (ss.map (fun t=>(t.left,t.right)))=true := by
    apply List.all_eq_true.mpr
    rintro ⟨p,q⟩ mem
    have hpos:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc.1 _ mem)
    have hs:=Bool.and_eq_true_iff.mp hpos.1
    obtain ⟨pa,pb,qa,qb⟩:=of_decide_eq_true hs.1
    exact mustSeparate cf p q ⟨pa,pb⟩ ⟨qa,qb⟩ hs.2 (by simpa using hpos.2)
  have ans:=sound (fun p hp=>of_decide_eq_true (List.all_eq_true.mp hc.2 p hp)) cf ff
  simp [sweep,ok,ans] at no

def sweepFrom (v : Oracle) (h : HardShape) (pre tails : List (Nat×Nat)) : Bool :=
  (arrangements tails.length tails).all (fun tail=>sweep v h (pre++tail))

theorem spread {v : Oracle} {h : HardShape} {pre : List (Nat×Nat)}
    {a : Nat×Nat} {as : List (Nat×Nat)}
    (all : ∀ x∈a::as, sweepFrom v h (pre++[x]) ((a::as).erase x)=true) :
    sweepFrom v h pre (a::as)=true := by
  apply List.all_eq_true.mpr
  intro ys mem
  change ys∈(a::as).flatMap _ at mem
  obtain ⟨x,hx,tv⟩:=List.mem_flatMap.mp mem
  obtain ⟨zs,hz,rfl⟩:=List.mem_map.mp tv
  have eq:((a::as).erase x).length=as.length:=by simp [List.length_erase_of_mem hx]
  have sr:=all x hx
  dsimp only [sweepFrom] at sr
  rw [eq] at sr
  simpa only [List.append_assoc,List.singleton_append] using List.all_eq_true.mp sr zs hz

theorem hardOrdersNoOf {v : Oracle} (sound : OracleOK v)
    (all : ∀ h∈hardBank,menuOK h=true ∧ sweepFrom v h [] h.raw=true)
    {g u raw ss out} (known : hardOrders g u raw=true) (sh : shape ss raw)
    (cf : fits g ss out) (f : fan u ss out) : False := by
  obtain ⟨h,hh,eq⟩:=List.any_eq_true.mp known
  obtain ⟨hg,ht⟩:=Bool.and_eq_true_iff.mp eq
  obtain ⟨hu,he⟩:=Bool.and_eq_true_iff.mp hg
  obtain rfl:=beq_iff_eq.mp he
  obtain rfl:=beq_iff_eq.mp hu
  obtain rfl:=beq_iff_eq.mp ht
  obtain ⟨hm,cl⟩:=all h hh
  have mem := appears sh
  rw [sh.length_eq] at mem
  exact sweepNo hm sound cf f (List.all_eq_true.mp cl _ mem)
end Group4.L124536.Anchor

namespace Group4.L124536.Anchor
namespace Beacon
abbrev Stock := Nat → List Bool

def sup (n A bits : Nat) := if bits.testBit 0 then 2^n-1 else A

theorem supOn {n A bits r : Nat} (hr:r<n) (h:bits.testBit 0=true ∨ A.testBit r=true) :
    (sup n A bits).testBit r=true := by
  unfold sup
  split
  · simp [Nat.testBit_two_pow_sub_one,hr]
  next no=>exact h.resolve_left no

def run (pts : Pts) (u g : Nat) : List (Nat×Nat) → Nat → Nat → Nat → Bool
  | [],_,C,_=>(List.range pts.length).all (fun r=> !g.testBit r || C.testBit r)
  | (a,b)::cs,A,C,t=>
    let l:=armWord pts a
    let r:=armWord pts b
    let tl:=t>>>2
    if (l &&& r).testBit 2 then
      (Click.covers u ((cs.flatMap (fun v=>[v.1,v.2]))++[0])).any fun m=> run pts u g cs A C (tl ||| m)
    else
      let x:=l ||| sup pts.length A t
      let y:=r ||| sup pts.length A (t>>>1)
      let z:=x &&& y
      let d:=(if l.testBit 2 then 0 else (l ||| C) &&& y) |||
        (if r.testBit 2 then 0 else (r ||| C) &&& x)
      (z.testBit 2 && run pts u g cs (A ||| z) C tl) || run pts u g cs (A ||| d) (C ||| d) tl

def possible (pts : Pts) (u g : Nat) (raw : List (Nat×Nat)) :=
  if 2<pts.length ∧ g.testBit 2=false then run pts u g raw 0 0 0 else true

def Tracks (ps : List ScriptPort) (n : Nat) (vs : Stock) (A C t : Nat) : Prop :=
  ∀ j (hj:j<ps.length) k,ps[j].1.uses k → ∀ i<n,(vs i).getD k false=true →
    (t.testBit j=true ∨ A.testBit i=true) ∧ ((vs 2).getD k false=false → C.testBit i=true)

def Value (e : Expr) (vs : Stock) (i : Nat) := e.eval (fun k=>(vs i).getD k false)

theorem tracksExpr {ps n vs A C t} (ok : Tracks ps n vs A C t) (j) (hj:j<ps.length)
    (i) (hi:i<n) (on:Value ps[j].1 vs i=true) :
    (t.testBit j=true ∨ A.testBit i=true) ∧ (Value ps[j].1 vs 2=false → C.testBit i=true) := by
  constructor
  · have zero (e:Expr) : e.eval (fun _=>false)=false := by induction e <;> simp_all [Expr.eval]
    obtain ⟨k,hk,hit,_⟩:=ps[j].1.distinguishes on (zero _)
    exact (ok j hj k hk i hi hit).1
  · intro neg
    obtain ⟨k,hk,hit,off⟩:=ps[j].1.distinguishes on neg
    exact (ok j hj k hk i hi hit).2 off

def Next (pts : Pts) (st : Step) (vs : Stock) (i : Nat) :=
  ((armWord pts st.left).testBit i || Value st.f vs i) &&
    ((armWord pts st.right).testBit i || Value st.g vs i)

def advance (pts : Pts) (st : Step) (vs : Stock) (i : Nat) :=
  vs i ++ [Next pts st vs i]

def real (pts : Pts) (g : List Nat) (ss : List Step) (out : Expr) (vs : Stock) : Prop :=
  ∀ (r : Nat) (hr:r<pts.length),
    out.eval (fun k=>(evalRest ss pts[r].1 pts[r].2 (vs r)).getD k false) = (targetWord pts g).testBit r

theorem nextReal {pts g st ss out vs} (ok : real pts g (st::ss) out vs) :
    real pts g ss out (advance pts st vs) := by
  intro i hi
  simpa only [advance,Next,armBit pts _ i hi,Value,evalRest,List.foldl_cons] using ok i hi

theorem advanceTracks {n ps vs A C t} {st : Step} {pts : Pts} {A' C' t' : Nat}
    (old : Tracks ((st.f,st.left)::(st.g,st.right)::ps) pts.length vs A C t)
    (hall : ∀i,(vs i).length=n)
    (tags : ∀j, t.testBit (j+2)=true → t'.testBit j=true)
    (oldA : ∀i,A.testBit i=true→A'.testBit i=true)
    (oldC : ∀i,C.testBit i=true→C'.testBit i=true)
    (next : ∀ j (hj:j<ps.length),ps[j].1.uses n → ∀i<pts.length,Next pts st vs i=true →
       (t'.testBit j=true ∨ A'.testBit i=true) ∧ (Next pts st vs 2=false → C'.testBit i=true)) :
    Tracks ps pts.length (advance pts st vs) A' C' t' := by
  intro j hj k use i hi hit
  by_cases lt:k<n
  · have now:(vs i).getD k false=true:=by
      simpa [advance,List.getD_eq_getElem?_getD,List.getElem?_append_left (hall i ▸ lt : k<(vs i).length)] using hit
    have prev:=old (j+2) (by simp;omega) k (by simpa using use) i hi now
    exact ⟨prev.1.imp (tags j) (oldA i),fun off=>oldC i (prev.2 (by
      simpa [advance,List.getD_eq_getElem?_getD,List.getElem?_append_left (hall 2 ▸ lt : k<(vs 2).length)] using off))⟩
  · have le:k<n+1:=by
      by_contra! out
      simp [advance,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp [hall];omega : (vs i++[Next pts st vs i]).length≤k)] at hit
    obtain rfl:k=n:=by omega
    have ne:=next j hj use i hi (by simpa [advance,←hall i] using hit)
    exact ⟨ne.1,fun off=>ne.2 (by simpa [advance,←hall 2] using off)⟩

end Beacon
end Group4.L124536.Anchor

namespace Group4.L124536.Anchor.Beacon

theorem armsBound {ps : List ScriptPort} {vs : Stock} {A C t : Nat} {st : Step} {pts : Pts}
    (ok : Tracks ((st.f,st.left)::(st.g,st.right)::ps) pts.length vs A C t) (i) (hi:i<pts.length)
    (on:Next pts st vs i=true) :
    let l:=armWord pts st.left
    let r:=armWord pts st.right
    let x:=l ||| sup pts.length A t
    let y:=r ||| sup pts.length A (t>>>1)
    (x &&& y).testBit i=true ∧ (Next pts st vs 2=false →
      ((if l.testBit 2 then 0 else (l ||| C) &&& y) ||| (if r.testBit 2 then 0 else (r ||| C) &&& x)).testBit i=true) := by
  dsimp only
  let l:=armWord pts st.left
  let r:=armWord pts st.right
  have a:=Bool.and_eq_true_iff.mp on
  have lx:=tracksExpr ok 0 (by simp) i hi
  have rx:=tracksExpr ok 1 (by simp) i hi
  have ul : (l ||| sup pts.length A t).testBit i=true := by
    rw [Nat.testBit_or,Bool.or_eq_true]
    exact (Bool.or_eq_true_iff.mp a.1).imp_right (fun h=>supOn hi (lx h).1)
  have ur : (r ||| sup pts.length A (t>>>1)).testBit i=true := by
    rw [Nat.testBit_or,Bool.or_eq_true]
    exact (Bool.or_eq_true_iff.mp a.2).imp_right (fun h=>supOn hi (by simpa [Nat.testBit_shiftRight] using (rx h).1))
  refine ⟨by rw [Nat.testBit_and]; exact Bool.and_eq_true_iff.mpr ⟨ul,ur⟩,?_⟩
  intro off
  rcases Bool.and_eq_false_iff.mp off with ln|rn
  · obtain ⟨lo,ef⟩:=Bool.or_eq_false_iff.mp ln
    have prot:(l ||| C).testBit i=true := by
      rw [Nat.testBit_or,Bool.or_eq_true]
      exact (Bool.or_eq_true_iff.mp a.1).imp_right (fun h=>(lx h).2 ef)
    rw [Nat.testBit_or,Bool.or_eq_true]
    left
    simp only [lo,Bool.false_eq_true,ite_false,Nat.testBit_and]
    exact Bool.and_eq_true_iff.mpr ⟨prot,ur⟩
  · obtain ⟨ro,ef⟩:=Bool.or_eq_false_iff.mp rn
    have prot:(r ||| C).testBit i=true := by
      rw [Nat.testBit_or,Bool.or_eq_true]
      exact (Bool.or_eq_true_iff.mp a.2).imp_right (fun h=>(rx h).2 ef)
    rw [Nat.testBit_or,Bool.or_eq_true]
    right
    simp only [ro,Bool.false_eq_true,ite_false,Nat.testBit_and]
    exact Bool.and_eq_true_iff.mpr ⟨prot,ul⟩

theorem portLabels (ss : List Step) (out : Expr) :
    (ports ss out).map Prod.snd=((ss.map (fun s=>(s.left,s.right))).flatMap (fun v=>[v.1,v.2]))++[0] := by
  induction ss with
  | nil=>rfl
  | cons a ss ih=>exact congrArg (fun xs=>a.left::a.right::xs) ih

theorem enough {pts : Pts} {u n g ss out A C t} {vs : Stock}
    (qi:2<pts.length) (ng:(targetWord pts g).testBit 2=false) (hlen:∀i,(vs i).length=n)
    (ok:Tracks (ports ss out) pts.length vs A C t)
    (pw:(ports ss out).Pairwise (fun p q=>∀v,p.1.uses v → q.1.uses v → overlap u p.2 q.2=true))
    (go:real pts g ss out vs) :
    run pts u (targetWord pts g) (ss.map (fun s=>(s.left,s.right))) A C t=true := by
  induction ss generalizing vs n A C t with
  | nil =>
    apply List.all_eq_true.mpr
    intro i hi
    obtain hl:=List.mem_range.mp hi
    by_cases on:(targetWord pts g).testBit i=true
    · have yes:Value out vs i=true:=by simpa only [Value,evalRest,List.foldl_nil] using (go i hl).trans on
      have no:Value out vs 2=false:=by simpa only [Value,evalRest,List.foldl_nil] using (go 2 qi).trans ng
      exact Bool.or_eq_true_iff.mpr (Or.inr ((tracksExpr ok 0 (by simp [ports]) i hl yes).2 no))
    · simp [Bool.eq_false_iff.mpr on]
  | cons st ss ih =>
    let l:=armWord pts st.left
    let r:=armWord pts st.right
    let x:=l ||| sup pts.length A t
    let y:=r ||| sup pts.length A (t>>>1)
    let z:=x &&& y
    let d:=(if l.testBit 2 then 0 else (l ||| C) &&& y) ||| (if r.testBit 2 then 0 else (r ||| C) &&& x)
    have child : (ports ss out).Pairwise _ := (List.pairwise_cons.mp pw).2.tail
    have len : ∀i,(advance pts st vs i).length=n+1:=by intro i; simp [advance,hlen]
    have next:=nextReal go
    have bd i (hi:i<pts.length) (on:Next pts st vs i=true) :
        z.testBit i=true ∧ (Next pts st vs 2=false → d.testBit i=true) := armsBound ok i hi on
    have sh j (h:t.testBit (j+2)=true) : (t>>>2).testBit j=true := by simpa [Nat.testBit_shiftRight,Nat.add_comm] using h
    simp only [List.map_cons,run]
    change (if (l &&& r).testBit 2 then _ else _)=true
    split
    next active =>
      obtain ⟨m,mem,mk⟩:=Click.coversOK child n
      rw [portLabels] at mem
      apply List.any_eq_true.mpr
      refine ⟨m,mem,ih len ?_ child next⟩
      apply advanceTracks ok hlen (fun j hj=>by simp [Nat.testBit_or,sh j hj]) (fun _=>id) (fun _=>id)
      intro j hj use i hi on
      have np : Next pts st vs 2=true:=by
        have a:=Bool.and_eq_true_iff.mp (Nat.testBit_and _ _ _ ▸ active)
        simp [Next,l,r,a.1,a.2] at *
      exact ⟨Or.inl (by simp [Nat.testBit_or,mk j hj use]),fun off=>by rw [np] at off; contradiction⟩
    next inactive =>
      by_cases pos : Next pts st vs 2=true
      · apply Bool.or_eq_true_iff.mpr <| Or.inl ?_
        apply Bool.and_eq_true_iff.mpr
        refine ⟨(bd 2 qi pos).1,ih len ?_ child next⟩
        apply advanceTracks ok hlen sh (fun i h=>by simp [Nat.testBit_or,h]) (fun _=>id)
        intro j hj use i hi on
        exact ⟨Or.inr (by rw [Nat.testBit_or];exact Bool.or_eq_true_iff.mpr (Or.inr (bd i hi on).1)),fun off=>by rw [pos] at off; contradiction⟩
      · apply Bool.or_eq_true_iff.mpr <| Or.inr ?_
        apply ih len _ child next
        apply advanceTracks ok hlen sh (fun i h=>by simp [Nat.testBit_or,h]) (fun i h=>by simp [Nat.testBit_or,h])
        intro j hj use i hi on
        have put := (bd i hi on).2 (Bool.eq_false_iff.mpr pos)
        exact ⟨Or.inr (by rw [Nat.testBit_or];exact Bool.or_eq_true_iff.mpr (Or.inr put)),fun _=>by rw [Nat.testBit_or];exact Bool.or_eq_true_iff.mpr (Or.inr put)⟩

theorem sound : OracleOK possible := by
  intro pts g u ss out bo cf f
  unfold possible
  split
  next h=>
    refine enough (n:=0) (vs:=fun _=>[]) h.1 h.2 (fun _=>rfl) ?_ (initial f).2 ?_
    · simp [Tracks]
    · intro i hi
      have tp:=bo _ (List.getElem_mem hi)
      simpa [real,run,evalRest,Anchor.run,targetBit pts g i hi] using cf _ tp.1 _ tp.2
  next => rfl
end Group4.L124536.Anchor.Beacon

namespace Group4.L124536.Anchor
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N0 : sweepFrom Beacon.possible hs0 [] [(2,12),(9,64),(30,257),(46,144)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N1 : sweepFrom Beacon.possible hs1 [] [(0,32),(2,12),(9,64),(30,257),(46,144)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N2 : sweepFrom Beacon.possible hs2 [] [(2,12),(9,64),(46,144),(62,257)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N3 : sweepFrom Beacon.possible hs3 [] [(2,12),(9,64),(30,257),(46,144)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N4 : sweepFrom Beacon.possible hs4 [] [(0,1),(2,12),(9,64),(30,257),(46,144)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N5x0 : sweepFrom Beacon.possible hs5 [(0,1)] [(0,16),(2,12),(9,64),(30,257),(46,144)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N5x1 : sweepFrom Beacon.possible hs5 [(0,16)] [(0,1),(2,12),(9,64),(30,257),(46,144)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N5x2 : sweepFrom Beacon.possible hs5 [(2,12)] [(0,1),(0,16),(9,64),(30,257),(46,144)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N5x3 : sweepFrom Beacon.possible hs5 [(9,64)] [(0,1),(0,16),(2,12),(30,257),(46,144)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N5x4x0 : sweepFrom Beacon.possible hs5 [(30,257),(0,1)] [(0,16),(2,12),(9,64),(46,144)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N5x4x1 : sweepFrom Beacon.possible hs5 [(30,257),(0,16)] [(0,1),(2,12),(9,64),(46,144)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N5x4x2 : sweepFrom Beacon.possible hs5 [(30,257),(2,12)] [(0,1),(0,16),(9,64),(46,144)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N5x4x3 : sweepFrom Beacon.possible hs5 [(30,257),(9,64)] [(0,1),(0,16),(2,12),(46,144)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N5x4x5 : sweepFrom Beacon.possible hs5 [(30,257),(46,144)] [(0,1),(0,16),(2,12),(9,64)]=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N5x4 : sweepFrom Beacon.possible hs5 [(30,257)] [(0,1),(0,16),(2,12),(9,64),(46,144)]=true := by
  apply spread
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact N5x4x0
  · exact N5x4x1
  · exact N5x4x2
  · exact N5x4x3
  · exact N5x4x5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N5x5 : sweepFrom Beacon.possible hs5 [(46,144)] [(0,1),(0,16),(2,12),(9,64),(30,257)]=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N5 : sweepFrom Beacon.possible hs5 [] [(0,1),(0,16),(2,12),(9,64),(30,257),(46,144)]=true := by
  apply spread
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact N5x0
  · exact N5x1
  · exact N5x2
  · exact N5x3
  · exact N5x4
  · exact N5x5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N6 : sweepFrom Beacon.possible hs6 [] [(0,16),(2,12),(9,64),(30,257),(46,144)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N7 : sweepFrom Beacon.possible hs7 [] [(3,64),(4,34),(46,257),(54,136)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N8 : sweepFrom Beacon.possible hs8 [] [(0,16),(3,64),(4,34),(46,257),(54,136)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N9 : sweepFrom Beacon.possible hs9 [] [(3,64),(4,34),(54,136),(62,257)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N10 : sweepFrom Beacon.possible hs10 [] [(3,64),(4,34),(46,257),(54,136)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N11 : sweepFrom Beacon.possible hs11 [] [(0,1),(3,64),(4,34),(46,257),(54,136)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N12x0 : sweepFrom Beacon.possible hs12 [(0,1)] [(0,8),(3,64),(4,34),(46,257),(54,136)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N12x1 : sweepFrom Beacon.possible hs12 [(0,8)] [(0,1),(3,64),(4,34),(46,257),(54,136)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N12x2 : sweepFrom Beacon.possible hs12 [(3,64)] [(0,1),(0,8),(4,34),(46,257),(54,136)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N12x3 : sweepFrom Beacon.possible hs12 [(4,34)] [(0,1),(0,8),(3,64),(46,257),(54,136)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N12x4x0 : sweepFrom Beacon.possible hs12 [(46,257),(0,1)] [(0,8),(3,64),(4,34),(54,136)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N12x4x1 : sweepFrom Beacon.possible hs12 [(46,257),(0,8)] [(0,1),(3,64),(4,34),(54,136)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N12x4x2 : sweepFrom Beacon.possible hs12 [(46,257),(3,64)] [(0,1),(0,8),(4,34),(54,136)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N12x4x3 : sweepFrom Beacon.possible hs12 [(46,257),(4,34)] [(0,1),(0,8),(3,64),(54,136)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N12x4x5 : sweepFrom Beacon.possible hs12 [(46,257),(54,136)] [(0,1),(0,8),(3,64),(4,34)]=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N12x4 : sweepFrom Beacon.possible hs12 [(46,257)] [(0,1),(0,8),(3,64),(4,34),(54,136)]=true := by
  apply spread
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact N12x4x0
  · exact N12x4x1
  · exact N12x4x2
  · exact N12x4x3
  · exact N12x4x5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N12x5 : sweepFrom Beacon.possible hs12 [(54,136)] [(0,1),(0,8),(3,64),(4,34),(46,257)]=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N12 : sweepFrom Beacon.possible hs12 [] [(0,1),(0,8),(3,64),(4,34),(46,257),(54,136)]=true := by
  apply spread
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact N12x0
  · exact N12x1
  · exact N12x2
  · exact N12x3
  · exact N12x4
  · exact N12x5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem N13 : sweepFrom Beacon.possible hs13 [] [(0,8),(3,64),(4,34),(46,257),(54,136)]=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem allHardSweeps : ∀ h∈hardBank,menuOK h=true ∧ sweepFrom Beacon.possible h [] h.raw=true := by
  intro h hh
  simp only [hardBank,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,N0⟩
  · exact ⟨by decide,N1⟩
  · exact ⟨by decide,N2⟩
  · exact ⟨by decide,N3⟩
  · exact ⟨by decide,N4⟩
  · exact ⟨by decide,N5⟩
  · exact ⟨by decide,N6⟩
  · exact ⟨by decide,N7⟩
  · exact ⟨by decide,N8⟩
  · exact ⟨by decide,N9⟩
  · exact ⟨by decide,N10⟩
  · exact ⟨by decide,N11⟩
  · exact ⟨by decide,N12⟩
  · exact ⟨by decide,N13⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem hardOrdersNo {g u raw ss out} (known : hardOrders g u raw=true)
    (sh : shape ss raw) (cf : fits g ss out) (f : fan u ss out) : False :=
  hardOrdersNoOf Beacon.sound allHardSweeps known sh cf f
end Group4.L124536.Anchor

namespace Group4.L124536.Anchor
theorem completedLayouts : RejectLayouts := reduceLayouts hardOrdersNo
end Group4.L124536.Anchor

def foundCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [9, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [12, 17]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 15]⟩, ⟨.or, [7, 20]⟩, ⟨.or, [14, 21]⟩, ⟨.and, [19, 22]⟩, ⟨.or, [1, 20]⟩, ⟨.and, [21, 14]⟩, ⟨.or, [11, 25]⟩, ⟨.and, [24, 26]⟩, ⟨.or, [23, 27]⟩, ⟨.or, [18, 28]⟩],29⟩
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 18 ∧ PEqualNP.Represents.Represents
      (fun (i j : Fin 6) => Nat.testBit 14106991574 (6*i.val+j.val)) C := by
  refine ⟨foundCircuit, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [foundCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_124448__k18

theorem PEqualNP.Outside.V_meta_124448__k18 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14106991574 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14106991574 (6 * i.val + j.val)) C →
  18 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_124448__k18.upper, fun _ mono _ ht =>
    PEqualNP.Outside.V_meta_124448__k18.Group4.L124536.Anchor.physical18 PEqualNP.Outside.V_meta_124448__k18.Group4.L124536.Anchor.completedLayouts mono ht⟩
