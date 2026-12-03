import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124444__k18

namespace Group4.Fanout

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

theorem find_and_exit {x y} (hx : x ∈ D.input) (hb : ¬ S.Branch x)
    (hy : y ∈ D.input) (adj : S.Adj x y) :
    ∃ g, D.AndExit x g := by
  have pos : 0 < D.outdeg (D.endWire x) := by
    by_contra! dead
    have empty : D.users (D.endWire x) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero dead)
    have stable (w : Fin N) : ¬ D.orPath x w → D.value {x,y} w = D.value {y} w := by
      induction w using (measure (fun v : Fin N => v.val)).wf.induction with
      | h w ih =>
        intro off
        by_cases hw : w ∈ D.input
        · have ne : w ≠ x := fun e => off (e ▸ .refl)
          simp [D.inputValue _ _ hw, ne]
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

end Group4.Fanout

namespace Group4.Fanout.OrderedBridge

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

end Group4.Fanout.OrderedBridge

namespace Group4.Sized

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout.OrderedBridge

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

end Group4.Fanout.NoDeadWire

namespace Group4.Fanout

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
    :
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
  have outSum : (∑ v ∈ wires, (uses pred v).card) ≤
      (∑ v ∈ wires, ((uses pred v).card - 1)) + wires.card := by
    rw [card_eq_sum_ones wires, ← sum_add_distrib]
    exact sum_le_sum (fun w _ => by omega)
  have : (leaving pred wires).card = boundary.card := rfl
  have positive : 0 < wires.card := card_pos.mpr ⟨source, hs⟩
  omega

end Group4.Fanout

namespace Group4.Fanout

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
  have hxact : x ∈ S.active x := by
    simp [active, D.inputValue _ _ hx]
  have general := leaving_le D.parents (S.active x)
    (source := x) hxact (S.active_parent hx)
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
    S.find_and_exit (sub (parts u hu).1) (parts u hu).2.1 hvI (S.adj_symm (parts u hu).2.2)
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
  | 0, _, _, chosen => [chosen]
  | rem+1, p, skip, chosen =>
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

end Group4.Finite

namespace Group4.Finite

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

end Group4.Finite

namespace Group4.Finite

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

end Group4.Finite

namespace Group4.Finite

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

end Group4.Finite

namespace Group4.Fanout

open Finset OrderedCircuit
open Group4.Finite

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
  obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  obtain ⟨_,rg⟩ := S.find_and_exit (K.classWire_raw r) hr (K.classWire_raw v) (S.adj_symm hvr)
  apply K.classWire_end_injective
  exact S.unbranch_neighbors_same_end
    (K.classWire_raw v) (K.classWire_raw w) (K.classWire_raw r) hvw hvr vg wg rg

set_option maxHeartbeats 1500000 in
private theorem class_unbranch_cross {v w : K.Class}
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

end Group4.Fanout

namespace Target

open Group4.Fanout
open Group4.Finite (Matching Graph locate arcMasks neighborhoods arcs_testBit
  arc passingFast conflictMasks pays_relax complement)
open Finset

def table : Nat := 14004434669

def bitEdge (r c : Nat) : Bool := table.testBit (6*r+c)

def rowRange : List Nat := List.range 6

def colRange : List Nat := List.range 6

def range12 : List Nat := List.range 12

def matchingExtension (m : Matching) (r c : Nat) : Bool :=
  !bitEdge r c && m.all (fun (p,q) => c != q && (bitEdge p c == bitEdge r q))

def matchingsFrom : Nat → Nat → Matching → List Matching
  | 0, _, m => [m]
  | k+1, r, m =>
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
  decide (forcedGraph row.matching true = row.positive ∧
    forcedGraph row.matching false = row.negative ∧
    conflictMasks row.positive row.negative = row.conflict ∧
    (grow row.positive row.conflict row.positive.length 0 6 0).filter
      (fun u => pays row.positive row.negative u 6) = row.masks)

def ProducerRow18.cases (row : ProducerRow18) : List (Matching × Nat) :=
  row.masks.map fun u => (row.matching, u)

theorem ProducerRow18.mask_mem {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (cap : S.excess ≤ 6) {row : ProducerRow18}
    (same : row.matching = K.matching) (checked : row.check = true) :
    K.numbered.unbranchMask ∈ row.masks := by
  obtain ⟨positive, negative, incompat, payment⟩ :=
    of_decide_eq_true (show decide _ = true from checked)
  rw [same] at positive negative
  have hit := K.forced_passing cap
  unfold passingFast at hit
  rwa [positive, negative, incompat, payment] at hit

private def producerMaskMenu : List (Matching × List Nat) := [([(2,2),(5,1)],[316,300,808]),([(2,2),(5,5)],[554,572,556]),([(2,2),(3,0),(5,1)],[177,49,161,162,172,140,420,164,388,184,56,152,168,432,176,304,400,480,224,416,448]),([(2,2),(3,0),(5,5)],[305,49,289,290,308,52,276,356,292,324,312,56,280,360,296,328,304,480,352,416,448]),([(2,2),(3,0),(4,4),(5,5)],[12,20,40,48]),([(1,2),(5,1)],[801,316]),([(1,2),(3,0),(5,1)],[177,49,417,161,289,385,162,172,140,420,164,388,184,168,176,480,224,416,448]),([(0,1),(2,2)],[278,316,284,820,308,788]),([(0,1),(2,2),(3,0)],[177,145,161,154,26,138,146,148,440,184,312,56,408,152,280,424,168,296,392,432,176,464,208,400,416,448]),([(0,1),(1,2)],[278,786,316,308,816]),([(0,1),(1,2),(5,4)],[42,60,44,292]),([(0,1),(1,2),(4,5)],[262,292,312]),([(0,1),(1,2),(4,5),(5,4)],[12,56]),([(0,1),(1,2),(3,0)],[177,145,161,154,26,138,402,146,274,386,148,184,56,152,168,432,176,304,464,208,400,416,448]),([(0,1),(1,5)],[562,658,572,564,660,568,976,720]),([(0,1),(1,5),(4,2)],[262,268,452,324,312,304]),([(0,1),(1,5),(3,0)],[305,273,289,306,50,338,82,274,290,322,276,312,56,344,88,280,296,328,304,464,336,400]),([(0,4),(1,2),(5,1)],[57])]

private def producerMasks (matching : Matching) : List Nat :=
  (producerMaskMenu.lookup matching).getD []

private def producerRowFromMatching (matching : Matching) : ProducerRow18 :=
  let positive := forcedGraph matching true
  let negative := forcedGraph matching false
  ⟨matching, positive, negative, conflictMasks positive negative, producerMasks matching⟩

private def rows18 : List ProducerRow18 := matchings.map producerRowFromMatching

private theorem roster18 : matchings = rows18.map ProducerRow18.matching := by
  simp [rows18, List.map_map, Function.comp_def, producerRowFromMatching]

private def producerMasksExact (matching : Matching) : Bool :=
  decide (passingFast (forcedGraph matching true) (forcedGraph matching false) 6 =
    producerMasks matching)

private def producerMatchingBlock (start : Nat) : List Matching :=
  (matchings.drop start).take 15

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem producerMasksExact0 : (producerMatchingBlock 0).all producerMasksExact = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem producerMasksExact15 : (producerMatchingBlock 15).all producerMasksExact = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem producerMasksExact30 : (producerMatchingBlock 30).all producerMasksExact = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem producerMasksExact45 : (producerMatchingBlock 45).all producerMasksExact = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem producerMasksExact60 : (producerMatchingBlock 60).all producerMasksExact = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem producerMatchingBlocks : matchings = producerMatchingBlock 0 ++ producerMatchingBlock 15 ++ producerMatchingBlock 30 ++ producerMatchingBlock 45 ++ producerMatchingBlock 60 := by decide +kernel

private theorem producerMaskMenu_exact : matchings.all producerMasksExact = true := by
  rw [producerMatchingBlocks]
  simp only [List.all_append, Bool.and_self,producerMasksExact0,producerMasksExact15,producerMasksExact30,producerMasksExact45,producerMasksExact60]

private theorem rows_checked18 : rows18.all ProducerRow18.check = true := by
  rw [rows18, List.all_map]
  apply List.all_eq_true.mpr
  intro matching member
  have result := List.all_eq_true.mp producerMaskMenu_exact matching member
  simp only [producerMasksExact, decide_eq_true_eq] at result
  simpa [producerRowFromMatching, ProducerRow18.check, passingFast] using result

def producerCases18 : List (Matching × Nat) := rows18.flatMap ProducerRow18.cases

theorem allProducerCases18 {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (cap : S.excess ≤ 6) :
    (K.matching, K.numbered.unbranchMask) ∈ producerCases18 := by
  have listed := K.matching_listed
  rw [roster18] at listed
  obtain ⟨row,member,same⟩ := List.mem_map.mp listed
  have mask := row.mask_mem K cap same (List.all_eq_true.mp rows_checked18 row member)
  apply List.mem_flatMap.mpr
  refine ⟨row, member, List.mem_map.mpr ?_⟩
  exact ⟨_, mask, by rw [same]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem producerCaseCount18 : producerCases18.length = 179 := by decide +kernel

end Target

namespace Group4.Fanout.NoDeadWire

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OrderedBridge Finset

private theorem producer_value_ignore {N : ℕ} (D : OrderedCircuit N) {v : Fin N}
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

private theorem producer_raw_mem {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    (w : Wire 12 C) (small : w.val < 12) : w ∈ (toOrdered 12 C hm hs).input := by
  change w ∈ Finset.univ.filter (fun t : Wire 12 C => t.val < 12)
  simp [small]

private theorem producer_physical_parent {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    {w t : Wire 12 C} (h : w ∈ (toOrdered 12 C hm hs).parents t) :
    w.val ∈ (gateAt C (t.val - 12)).inputs := by
  change w ∈ (if t.val < 12 then ∅
    else Finset.univ.filter (fun v : Wire 12 C => v.val ∈ (gateAt C (t.val - 12)).inputs)) at h
  split at h
  · simp at h
  · simpa using h

private theorem producer_every_input {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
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
      rw [D.inputParents _ (producer_raw_mem t h)] at hit
      simp at hit
    have hit' := producer_physical_parent (hm := hm) (hs := hs) hit
    have lim := t.isLt
    change t.val < 12 + C.gates.length at lim
    exact hn _ (by omega) hit'
  have compare (a b : Wire 12 C) (h1 : v = a) :
      D.value {a,b} o = D.value {b} o := by
    apply producer_value_ignore D no _ o ne
    intro u hu
    have ux : u ≠ a := fun eq => hu (eq.trans h1.symm)
    simp [ux]
  by_cases r : w < 6
  · let i : Fin 6 := ⟨w,r⟩
    obtain ⟨j,yes⟩ := rowOn i
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (colLift C j) (producer_raw_mem _ (by simp [colLift,inputLift]; omega))
    have same := compare (rowLift C i) (colLift C j) (Fin.ext rfl)
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
  · let j : Fin 6 := ⟨w-6,by omega⟩
    obtain ⟨i,yes⟩ := colOn j
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (rowLift C i) (producer_raw_mem _ (by simp [rowLift,inputLift]; omega))
    have e : v = colLift C j := Fin.ext (by simp [v,colLift,inputLift,j]; omega)
    have same := compare (colLift C j) (rowLift C i) e
    have perm : ({colLift C j, rowLift C i} : Finset (Wire 12 C)) =
        {rowLift C i, colLift C j} := by rw [Finset.pair_comm]
    rw [perm] at same
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)

end Group4.Fanout.NoDeadWire

namespace Target

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout OrderedBridge Finset

abbrev TableProducer18 (i j : Fin 6) : Bool := Nat.testBit 14004434669 (6 * i.val + j.val)

private theorem raw_iff {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C}
    {w : Wire 12 C} : w ∈ (toOrdered 12 C mono binary).input ↔ w.val < 12 := by
  change w ∈ univ.filter (fun x : Wire 12 C => x.val < 12) ↔ _
  simp

private theorem lifted_input {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C}
    (v : Fin 12) : inputLift C v ∈ (toOrdered 12 C mono binary).input :=
  raw_iff.mpr v.isLt

private theorem raw_inputs_count {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C} :
    (toOrdered 12 C mono binary).input.card = 12 := by
  have e : (toOrdered 12 C mono binary).input = (univ : Finset (Fin 12)).image (inputLift C) := by
    ext w
    rw [raw_iff, mem_image]
    simp only [mem_univ, true_and]
    exact ⟨fun h => ⟨⟨w.val,h⟩,Fin.ext rfl⟩, fun ⟨v,eq⟩ => eq ▸ v.isLt⟩
  rw [e,card_image_of_injective]
  · simp
  · exact fun _ _ eq => Fin.ext (congrArg (fun w : Wire 12 C => w.val) eq)

private def targetWord : BitVec 36 := 14004434669

private def roots : List (BitVec 36) :=
  [63, 4032, 258048, 16515072, 1056964608, 67645734912,
    1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

private def atSample (p : Fin 36) (i : Fin 12) : Bool :=
  decide (i.val = p.val / 6 ∨ i.val = 6 + p.val % 6)

private def sample (r c : Fin 6) : Fin 36 :=
  ⟨6*r.val+c.val,by omega⟩

private theorem reprBit : ∀ (r c : Fin 6),
    Group4.Sized.readBit (sample r c).val targetWord = TableProducer18 r c := by decide +kernel

private theorem filters_at : ∀ (r c : Fin 6), List.ofFn (atSample (sample r c)) = oneEach r c := by
  decide +kernel

private theorem rootsRead : ∀ p : Fin 36,
    roots.map (Group4.Sized.readBit p.val) = List.ofFn (atSample p) := by decide +kernel

private theorem sampleHits (p : Fin 36) : ∃ (r c : Fin 6), sample r c = p := by
  let r : Fin 6 := ⟨p.val / 6,by omega⟩
  let c : Fin 6 := ⟨p.val % 6,by omega⟩
  refine ⟨r,c,Fin.ext ?_⟩
  change 6*(p.val/6)+p.val % 6 = p.val
  omega

private theorem exactSamples {C : Circuit} :
    Group4.Sized.represents atSample targetWord C ↔ Represents TableProducer18 C := by
  constructor
  · intro good r c
    have value := good (sample r c)
    rwa [filters_at,reprBit] at value
  · intro good p
    obtain ⟨r,c,rfl⟩ := sampleHits p
    rw [filters_at,reprBit]
    exact good r c

private theorem normal {C : Circuit} (h : Monotone2 C) (correct : Represents TableProducer18 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents TableProducer18 D ∧ D.size ≤ C.size ∧
      earlierBinary 12 D ∧ D.output + 1 = 12+D.size ∧
      ∀ E : Circuit, Monotone2 E → Represents TableProducer18 E → D.size ≤ E.size := by
  obtain ⟨D,legal,answer,budget,binary,last,best⟩ :=
    Group4.Sized.normalizeSamples atSample roots (by decide +kernel) rootsRead targetWord
      (by decide +kernel) h (exactSamples.mpr correct)
  exact ⟨D,legal,exactSamples.mp answer,budget,binary,last,
    fun E hm hr => best E hm (exactSamples.mpr hr)⟩

set_option maxHeartbeats 800000 in
theorem physicalProducerLower18
    (reject : ∀ {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
      (K : Realization S), S.excess ≤ 6 →
      (K.matching, K.numbered.unbranchMask) ∈ producerCases18 → False)
    (C : Circuit) (mono : Monotone2 C) (_reads : ReadsBack 12 C)
    (rep : Represents TableProducer18 C) : 18 ≤ C.size := by
  by_contra! small
  obtain ⟨D, legal, answer, size, binary, last, minimal⟩ := normal mono rep
  have used : ∀ w < 12 + D.size, w ≠ D.output →
      ∃ j < D.gates.length, w ∈ (gateAt D j).inputs := by
    refine NoDeadWire.all_used_of_minimal legal binary last (P := Represents TableProducer18) ?_ ?_ ?_
    · exact NoDeadWire.producer_every_input legal binary (by omega) answer
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro E same r c
      exact (same _ (by simp [oneEach])).symm.trans (answer r c)
    · intro E hm _ _ hE
      exact minimal E hm hE
  let S := toSparse legal binary last used answer (by decide +kernel) (by decide +kernel)
  let K : Realization S := {
    wire := inputLift D
    wire_input := fun v => lifted_input v
    table_agreement := by
      intro r c
      change (toOrdered 12 D legal binary).value {rowLift D r,colLift D c}
        ⟨D.output,by omega⟩ = true ↔ bitEdge r.val c.val = true
      rw [output_on_pair legal binary, answer r c]
      rfl
  }
  have count := S.excess_count (by omega : 0 < 12 + D.size)
  rw [raw_inputs_count] at count
  have cap : S.excess ≤ 6 := by omega
  exact reject K cap (allProducerCases18 K cap)

end Target

namespace Group4.Fanout.OrderedCircuit.Sparse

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

end Group4.CutCheck

namespace Group4.CutCheck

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
  simp [rootMask, maskOf_bit]

def rootEdge (graph : Graph) (a b : Nat) : Bool :=
  (neighborhoods graph a).testBit b

def branchPair (graph : Graph) (u : Nat) (a b : Nat) : Bool :=
  decide (a < b) && (!u.testBit a && (!u.testBit b && rootEdge graph a b))

def pairCut (a b : Nat) : Cut := ⟨1 <<< a, 1 <<< b, 0, 0, 0, 0⟩

def knownZero (zeros : Graph) (a b : Nat) : Bool :=
  (a == b) || rootEdge zeros a b

def pinBlocked (n : Nat) (graph zeros : Graph) (u a b : Nat) : Bool :=
  (u.testBit b && decide (b ≠ a)) ||
    (List.range n).any (fun z => rootEdge graph a z && knownZero zeros b z)

def pairedPin (n : Nat) (graph : Graph) (u a : Nat) : Bool :=
  (List.range n).any fun b => u.testBit b && rootEdge graph a b

def pinCut (n : Nat) (graph zeros : Graph) (u a : Nat) : Cut :=
  ⟨1 <<< a, rootMask n (rootEdge graph a), rootMask n (pinBlocked n graph zeros u a),
    if pairedPin n graph u a then rootMask n (knownZero zeros a) else 0, 0, 0⟩

def rootCuts (n : Nat) (graph zeros : Graph) (u : Nat) : List Cut :=
  ((List.range n).flatMap fun a =>
    (List.range n).filterMap fun b =>
      if branchPair graph u a b then some (pairCut a b) else none) ++
    ((List.range n).filterMap fun a =>
      if u.testBit a then some (pinCut n graph zeros u a) else none)

theorem rootCuts_cases {n u : Nat} {graph zeros : Graph} {c : Cut}
    (member : c ∈ rootCuts n graph zeros u) :
    (∃ a b : Fin n, branchPair graph u a.val b.val = true ∧ c = pairCut a.val b.val) ∨
      (∃ a : Fin n, u.testBit a.val = true ∧ c = pinCut n graph zeros u a.val) := by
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
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, S.Adj (rep a) (rep b))
    (graph zeros : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge : ∀ a b : Fin n, rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) (v : Fin n) (gates : Finset (Fin N))
    (counted : ∀ g ∈ gates, ∃ p, S.OnSide g (rep v) p) :
    gates.card ≤ (rootCaps n maxExcess graph zeros u).getD v.val 0 := by
  classical
  rw [rootCaps_get _ _ _ _ v.isLt]
  by_cases noFork : u.testBit v.val = true
  · obtain ⟨w,adj⟩ := neighbors v
    obtain ⟨ex,hex⟩ := S.find_and_exit (input v) ((unbranchSpec v).mp noFork) (input w) adj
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
    let sources := (univ : Finset (Fin n)).filter (fun w => rootEligible n graph zeros u v.val w.val = true)
    have inclusion : S.active (rep v) ∩ branch ⊆ sources.image terminal := by
      intro w hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_inter.mp hw).2
      have sig := S.active_eq.mp (mem_inter.mp hw).1
      have dominates (z : Fin n) (edge : rootEdge graph j.val z.val = true) :
          (!knownZero zeros v.val z.val) = true := by
        cases off : knownZero zeros v.val z.val
        · rfl
        exfalso
        have on := S.support_dominates (input j) sig (rep z) (edgeSpec j z edge)
        rcases Bool.or_eq_true_iff.mp off with same | known
        · have eq : v = z := Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (input z) (eq ▸ on)
        · exact noEdge v z known on
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by
        unfold rootEligible
        rw [Bool.and_eq_true]
        refine ⟨(mem_filter.mp hj).2, List.all_eq_true.mpr ?_⟩
        intro z hz
        let z' : Fin n := ⟨z,List.mem_range.mp hz⟩
        by_cases alt : rootEdge graph j.val z = true
        · exact Bool.or_eq_true_iff.mpr (Or.inr (dominates z' alt))
        · simp [Bool.eq_false_iff.mpr alt]⟩, rfl⟩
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
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, S.Adj (rep a) (rep b))
    (graph zeros : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge : ∀ a b : Fin n, rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) : Model (rootCaps n maxExcess graph zeros u) where
  side := actualSide S rep
  opposite := actualSide_opposite S rep
  capacity := actualSide_capacity S rep _
    (root_capacity S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec excessBound)

private theorem oneBit_hit {a v : Nat} (h : (1 <<< a).testBit v = true) : v = a := by
  rw [one_shift_test] at h
  exact of_decide_eq_true h

theorem rootCuts_feasible (rep : Fin n → Fin N) (input : ∀ v, rep v ∈ D.input)
    (separate : Function.Injective (fun v => D.endWire (rep v)))
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, S.Adj (rep a) (rep b))
    (graph zeros : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge : ∀ a b : Fin n, rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) :
    Feasible (numberedRootModel S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec
      excessBound) (rootCuts n graph zeros u) := by
  intro cut member
  rcases rootCuts_cases member with ⟨a,b,yes,rfl⟩ | ⟨a,unbranched,rfl⟩
  · have on : rootEdge graph a.val b.val = true := by
      simp only [branchPair,Bool.and_eq_true] at yes
      exact yes.2.2.2
    obtain ⟨g,x,y,ne,hx,hy⟩ := S.pair_crosses (input a) (input b) (edgeSpec a b on)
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
  · obtain ⟨w,adj⟩ := neighbors a
    obtain ⟨g,exit⟩ := S.find_and_exit (input a) ((unbranchSpec a).mp unbranched) (input w) adj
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
        (edgeSpec a b neighbor) exit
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
      change (if pairedPin n graph u a.val then rootMask n (knownZero zeros a.val)
        else 0).testBit v = true at absent
      by_cases paired : pairedPin n graph u a.val = true
      · rw [if_pos paired] at absent
        obtain ⟨vlt, off⟩ := rootMask_bit.mp absent
        let c : Fin n := ⟨v,vlt⟩
        obtain ⟨j, mem, hit⟩ := List.any_eq_true.mp paired
        let b : Fin n := ⟨j,List.mem_range.mp mem⟩
        have edge := edgeSpec a b (Bool.and_eq_true_iff.mp hit).2
        obtain ⟨gb, otherExit⟩ := S.find_and_exit (input b)
          ((unbranchSpec b).mp (Bool.and_eq_true_iff.mp hit).1) (input a) (S.adj_symm edge)
        have sameGate := S.matching_exits (input a) (input b) edge exit otherExit
        subst gb
        have ends := S.pos_distinct_ends (input a) (input b) edge
        apply Bool.eq_false_iff.mpr
        intro on
        obtain ⟨p, active, color⟩ := (actualSide_iff S rep g c _).mp on
        have otherParent : p ≠ endParent := by
          intro eq
          rw [eq] at color
          cases val : wireColor D g endParent <;> simp [val] at color
        have memP := active.2.1
        rw [Sparse.parents_pair (D := D) exit otherExit ends, mem_insert, mem_singleton] at memP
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

private def LiveInput (_shape : D.Sparse) (x : Fin N) : Prop :=
  x ∈ D.input

private theorem live_is_input {x : Fin N} (hx : S.LiveInput x) : x ∈ D.input :=
  hx

theorem active_used {x : Fin N} (hx : S.LiveInput x) {w : Fin N}
    (hw : w ∈ S.active x) : 1 ≤ D.outdeg w := by
  have hn : w ≠ S.output := by
    intro eq
    have on := S.active_eq.mp hw
    rw [eq, S.singletonFalse x (S.live_is_input hx)] at on
    contradiction
  exact S.everyWireUsed w hn

private theorem leaving_parent {A : Finset (Fin N)} {g : Fin N}
    (h : g ∈ leaving D.parents A) : g ∉ A ∧ ∃ p ∈ A, p ∈ D.parents g := by
  simpa only [leaving,mem_filter,mem_univ,true_and] using h

theorem tight_parent_count {x g : Fin N} (hx : S.LiveInput x)
    (t : S.TightBoundary x) (hg : g ∈ S.active x) :
    (D.parents g ∩ S.active x).card ≤ 1 := by
  classical
  by_cases eq : g = x
  · subst g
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

theorem active_or_of_tight {x g : Fin N} (hx : S.LiveInput x) (t : S.TightBoundary x)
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
  exact leaving_le D.parents (S.active x) xIn (S.active_parent hx)

set_option maxHeartbeats 1500000 in
theorem saturated_boundary (T allowed : Finset (Fin N)) {cap : Nat}
    (within : S.excess ≤ cap) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w)
    {v : Fin N} (input : v ∈ D.input)
    (limited : S.active v ∩ T ⊆ allowed)
    (enough : 1 + allowed.card + (cap - T.card) ≤ (leaving D.parents (S.active v)).card) :
    S.TightBoundary v ∧ allowed ⊆ S.active v ∧
      ∑ w ∈ S.active v, otherExcess D T w = cap - T.card := by
  have globalSplit := split_excess univ T hT
  rw [univ_inter] at globalSplit
  change S.excess = _ at globalSplit
  have localSplit : S.activeExcess v = (S.active v ∩ T).card +
      ∑ w ∈ S.active v, otherExcess D T w := split_excess (S.active v) T hT
  have fees := sum_le_sum_of_subset (f := otherExcess D T) (subset_univ (S.active v))
  have counts := card_le_card limited
  have boundary := S.boundary_le_active_excess input
  have exactCount : (S.active v ∩ T).card = allowed.card := by omega
  have equal : S.active v ∩ T = allowed := eq_of_subset_of_card_le limited exactCount.ge
  refine ⟨by unfold TightBoundary; omega, ?_, by omega⟩
  intro w hw
  rw [← equal] at hw
  exact (mem_inter.mp hw).1

theorem common_residual_branch (T X : Finset (Fin N)) {cap : Nat} (count : T.card < cap)
    (within : S.excess ≤ cap) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w)
    (nonempty : X.Nonempty)
    (each : ∀ v ∈ X, S.TightBoundary v ∧
      ∑ w ∈ S.active v, otherExcess D T w = cap - T.card) :
    ∃ p, 2 ≤ D.outdeg p ∧ ∀ v ∈ X, p ∈ S.active v ∧ S.TightBoundary v := by
  obtain ⟨a, ha⟩ := nonempty
  have globalSplit := split_excess univ T hT
  rw [univ_inter] at globalSplit
  change S.excess = _ at globalSplit
  have paid : ∃ p ∈ S.active a, 0 < otherExcess D T p := by
    by_contra! none
    have zero : ∑ w ∈ S.active a, otherExcess D T w = 0 :=
      sum_eq_zero fun w hw => Nat.eq_zero_of_le_zero (none w hw)
    have := (each a ha).2
    omega
  obtain ⟨p, _, positive⟩ := paid
  refine ⟨p, by unfold otherExcess at positive; omega, ?_⟩
  intro v hv
  refine ⟨?_, (each v hv).1⟩
  by_contra absent
  have spent := sum_le_sum_of_subset (f := otherExcess D T)
    (subset_univ (insert p (S.active v)))
  rw [sum_insert absent, (each v hv).2] at spent
  omega

end Group4.Fanout.OrderedCircuit.Sparse

namespace Group4.Fanout.OrderedCircuit.Sparse

open Finset
open scoped BigOperators

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

theorem tight_group_boundaries (X : Finset (Fin N)) (p : Fin N)
    (nonempty : X.Nonempty) (input : ∀ x ∈ X, S.LiveInput x)
    (branch : 2 ≤ D.outdeg p)
    (each : ∀ x ∈ X, p ∈ S.active x ∧ S.TightBoundary x) :
    ∃ g h, g ≠ h ∧
      (∃ a, ∀ x ∈ X, S.OnSide g x a) ∧
      (∃ a, ∀ x ∈ X, S.OnSide h x a) := by
  classical
  obtain ⟨seed,seedIn⟩ := nonempty
  let A : Finset (Fin N) := univ.filter fun w => ∀ x ∈ X, w ∈ S.active x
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
  have total := edge_count A (fun w hw => S.active_used (input seed seedIn) (parts hw seed seedIn))
  change (∑ g : Fin N, f g) = _ at total
  have positive : 0 < A.card := card_pos.mpr ⟨p,pIn⟩
  have many : 2 ≤ B.card := by omega
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (B.erase g).card by rw [card_erase_of_mem hg]; omega)
  have onSide (v : Fin N) (hv : v ∈ B) :
      ∃ a, ∀ x ∈ X, S.OnSide v x a := by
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

namespace Target.Producer
open Group4 Group4.Fanout Group4.CutCheck Group4.Finite
abbrev Pair := Nat × Nat

def coalesce (board : List Cut) : List (List Cut) :=
  (selectPairs board).flatMap fun (a,b,tail) =>
    [b,CutCheck.flip b].filterMap (fun v => (merge a v).map fun w => canonical (w :: tail))

def closure : Nat → List Cut → List (List Cut)
  | 0,b => [b]
  | n+1,b => b :: (coalesce b).flatMap (closure n)

def overloaded (cap : List Nat) (b : List Cut) : Option Nat :=
  ((List.range cap.length).filter fun v => excessAt cap b v != 0).foldl (fun best v =>
    match best with
    | none => some v
    | some w => if (CutCheck.next v b).length < (CutCheck.next w b).length then some v else best) none

def firstStep (cap : List Nat) (b : List Cut) : List (List Cut) :=
  match overloaded cap b with
  | none => [b]
  | some v => if excessAt cap b v = 0 then [b] else (CutCheck.next v b).map canonical

def frontier (cap : List Nat) : Nat → List (List Cut) → List (List Cut)
  | 0,bs => bs
  | k+1,bs =>
    let next := (bs.flatMap (firstStep cap)).eraseDups
    if next == bs then bs else frontier cap k next

def seeds (cap : List Nat) (b : List Cut) : List (List Cut) :=
  ((frontier cap b.length [canonical b]).flatMap fun q => closure q.length q).eraseDups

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

def allColumns (rows : List Constraint) : List (Nat × Nat) → List (List (List Nat))
  | [] => [[]]
  | vk::others => (column vk.1 rows vk.2).flatMap fun c =>
    (allColumns rows others).map (c :: ·)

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

abbrev Arcs := List (Nat × Nat)

def inheritMask (n : Nat) (arcs : Arcs) (bits : Nat) : Nat :=
  bits ||| rootMask n (fun v => arcs.any fun vw => vw.1==v && bits.testBit vw.2)

def term (n : Nat) (arcs : Arcs) (c : Cut) : Constraint :=
  ⟨inheritMask n arcs c.posA,inheritMask n arcs c.posB,c.posA,c.posB,c.negA,c.negB⟩

def spare (n u : Nat) := 6 - rootBranchCount n u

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
    vs.isEmpty || decide (∃ i : Fin rows, ∃ j : Fin rows, i ≠ j ∧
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
    vs.isEmpty || decide (∃ i : Fin rows, ∃ a : Bool, ∃ j : Fin rows, ∃ b : Bool,
      (i ≠ j ∨ a ≠ b) ∧ paintsTouch vs cols i.val a = true ∧ paintsTouch vs cols j.val b = true)

def maskStock (n : Nat) := (List.range n).map (fun i => 2^i)

def maskRows (cols : List (List Nat)) := (List.range (cols.head?.getD []).length).map (decodeRow cols)

def maskSeeds (n : Nat) (rows : List (Nat × Nat)) := 0 :: (maskStock n ++ rows.map (fun p => p.1 &&& p.2))

def maskNeeds (n : Nat) (rows : List (Nat × Nat)) :=
  ((rows.flatMap (fun p => [p.1,p.2])).filter (fun w => !(maskSeeds n rows).contains w)).dedup

def twoLive (p : Nat × Nat) : Bool := p.1 != 0 && p.2 != 0 && (p.1 &&& p.2) == 0

def readyUnion (pool : List Nat) (w : Nat) : Bool :=
  pool.any fun a => decide (a < w) && (pool.any fun b => decide (b < w) && (a ||| b) == w)

def submasksAux : Nat → Nat → List Nat
  | 0, _ => [0]
  | k + 1, w =>
    if w == 0 then [0]
    else
      let lo := submasksAux k (w / 2)
      let ev := lo.map (· * 2)
      if w % 2 == 0 then ev else ev ++ lo.map (fun x => x * 2 + 1)

private theorem mem_submasksAux : ∀ k w a, w < 2 ^ k → a ||| w = w → a ∈ submasksAux k w
  | 0, w, a, hlt, haw => by
    have hw : w = 0 := by omega
    subst hw
    have ha : a = 0 := by have := Nat.or_zero a; omega
    simp [submasksAux, ha]
  | k + 1, w, a, hlt, haw => by
    unfold submasksAux
    by_cases h0 : w = 0
    · subst h0
      have ha : a = 0 := by have := Nat.or_zero a; omega
      simp [ha]
    · have h0b : (w == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hdiv_lt : w / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
        omega
      have hdiv : a / 2 ||| w / 2 = w / 2 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_or, Nat.testBit_div_two, Nat.testBit_div_two]
        have := congrArg (fun x => x.testBit (i + 1)) haw
        simpa [Nat.testBit_or] using this
      have hlo : a / 2 ∈ submasksAux k (w / 2) := mem_submasksAux k (w / 2) (a / 2) hdiv_lt hdiv
      have hbit0 : (a.testBit 0 || w.testBit 0) = w.testBit 0 := by
        have := congrArg (fun x => x.testBit 0) haw
        simpa [Nat.testBit_or] using this
      by_cases hw2 : w % 2 = 0
      · have hw_b0 : w.testBit 0 = false := by simp [Nat.testBit_zero, hw2]
        have ha_b0 : a.testBit 0 = false := by simpa [hw_b0] using hbit0
        have ha2 : a % 2 = 0 := by
          simpa [Nat.testBit_zero] using ha_b0
        simp only [hw2, beq_self_eq_true, ↓reduceIte, List.mem_map]
        exact ⟨a / 2, hlo, by omega⟩
      · have hw_ne : (w % 2 == 0) = false := beq_false_of_ne hw2
        simp only [hw_ne, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
        by_cases ha2 : a % 2 = 0
        · left; exact ⟨a / 2, hlo, by omega⟩
        · right; exact ⟨a / 2, hlo, by omega⟩

def smallWords (w : Nat) : List Nat :=
  if w < 4096 then (submasksAux 12 w).filter (· < w)
  else (List.range w).filter (fun a => (a ||| w) == w)

private theorem mem_smallWords {a w : Nat} (hlt : a < w) (haw : a ||| w = w) : a ∈ smallWords w := by
  unfold smallWords
  by_cases h : w < 4096
  · simp only [h, ↓reduceIte, List.mem_filter, decide_eq_true_eq]
    exact ⟨mem_submasksAux 12 w a (by omega) haw, hlt⟩
  · simp only [h, ↓reduceIte, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨hlt, haw⟩

def insertParents (seeds known : List Nat) (a b : Nat) : List Nat :=
  ((a :: b :: known).filter (fun x => !seeds.contains x)).dedup

def pickUnreadyAux (acc : Option (Nat × Nat)) : List Nat → Option Nat
  | [] => acc.map Prod.fst
  | w :: ws =>
    let sz := (smallWords w).length
    let acc' := match acc with
      | none => some (w, sz)
      | some (_, bsz) => if sz < bsz then some (w, sz) else acc
    pickUnreadyAux acc' ws

private theorem pickUnreadyAux_mem : ∀ (ws : List Nat) (acc : Option (Nat × Nat)) (w : Nat),
    pickUnreadyAux acc ws = some w → (∃ s, acc = some (w, s)) ∨ w ∈ ws
  | [], acc, w, h => by
    unfold pickUnreadyAux at h
    cases acc with
    | none => cases h
    | some p =>
      simp only [Option.map_some, Option.some.injEq] at h
      exact Or.inl ⟨p.2, by rw [← h]⟩
  | x :: xs, acc, w, h => by
    unfold pickUnreadyAux at h
    dsimp only at h
    rcases pickUnreadyAux_mem xs _ w h with ⟨s, hs⟩ | hmem
    · cases acc with
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        exact Or.inr (by simp [hs.1])
      | some p =>
        dsimp only at hs
        split at hs
        · simp only [Option.some.injEq, Prod.mk.injEq] at hs
          exact Or.inr (by simp [hs.1])
        · exact Or.inl ⟨s, hs⟩
    · exact Or.inr (List.mem_cons_of_mem x hmem)

def pickUnready (pool known : List Nat) : Option Nat :=
  pickUnreadyAux none (known.filter fun w => !readyUnion pool w)

private theorem pickUnready_spec {pool known : List Nat} {w : Nat}
    (h : pickUnready pool known = some w) : w ∈ known ∧ readyUnion pool w = false := by
  rcases pickUnreadyAux_mem _ none w h with ⟨_, hnone⟩ | hmem
  · cases hnone
  · obtain ⟨hk, hr⟩ := List.mem_filter.mp hmem
    exact ⟨hk, by simpa using hr⟩

def feasibleUnions (seeds : List Nat) (budget : Nat) : Nat → List Nat → Bool
  | 0, known => decide (known.length ≤ budget)
  | fuel + 1, known =>
    decide (known.length ≤ budget) &&
      let pool := seeds ++ known
      match pickUnready pool known with
      | none => true
      | some w =>
        decide (known.length < budget) &&
          let need1 := decide (known.length + 1 == budget)
          let sw := smallWords w
          sw.any fun a => sw.any fun b =>
            decide (b < a) && ((a ||| b) == w) &&
            (!need1 || pool.contains a || pool.contains b) &&
            feasibleUnions seeds budget fuel (insertParents seeds known a b)

def massReplay (cap n : Nat) (cols : List (List Nat)) : Bool :=
  let rows := maskRows cols
  let base := rows.length + rows.countP twoLive
  let known := maskNeeds n rows
  decide (base + known.length ≤ cap+n) &&
    (if cap+n < base + known.length + 4 then
       feasibleUnions (maskSeeds n rows) (cap+n-base) 4 known else true)

def allSupports (m : Finite.Matching) (u : Nat) (arcs : Arcs) (qs : List Cut) : List (List Pair) :=
  let n := (classes m).length
  let tags := qs.map (term n arcs)
  let caps := (List.range n).map (fun v => (v,actualCap n u arcs v))
  if tags.any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
    caps.any (fun (v,c) => demand tags v > c) then []
  else
    let spare := (caps.map (fun (v,c) => c - demand tags v)).sum
    ((completed caps arcs tags spare).filter (fun cols => (sharedColumns n u arcs cols && touchColumns n u arcs cols) && massReplay 6 n cols)).map (physical m)

def certifiedSeeds (m : Finite.Matching) (u : Nat) (arcs : Arcs) : List (List Cut) :=
  let n := (classes m).length
  seeds ((List.range n).map (actualCap n u arcs)) (rootCuts n (forcedGraph m true) (forcedGraph m false) u)

def opportunities (n : Nat) (g z : Finite.Graph) (u : Nat) : Arcs :=
  (List.range n).flatMap fun v => (List.range n).filterMap fun w =>
    if v != w && !u.testBit v && rootEligible n g z u v w then some (v,w) else none

def consistent (arcs : Arcs) : Bool :=
  arcs.all fun (v,w) => !(arcs.contains (w,v)) && arcs.all (fun (x,y) => x != w || arcs.contains (v,y))

def options (m : Finite.Matching) (u : Nat) : List Arcs :=
  (opportunities (classes m).length (forcedGraph m true) (forcedGraph m false) u).sublists.filter consistent

end Target.Producer

namespace ProducerOrder

abbrev Pair := Nat × Nat

inductive Closure (history : List Nat) : Nat → Prop where
  | zero : Closure history 0
  | prev {v} : v ∈ history → Closure history v
  | join {a b} : Closure history a → Closure history b → Closure history (a ||| b)
  | meet {a b} : Closure history a → Closure history b → Closure history (a &&& b)

theorem Closure.zeroAt {ws : List Nat} {w p : Nat} (g : Closure ws w)
    (empty : ∀ a ∈ ws, a.testBit p = false) : w.testBit p = false := by
  induction g with
  | zero => simp
  | prev mem => exact empty _ mem
  | join _ _ x y => simp [Nat.testBit_or,x,y]
  | meet _ _ x y => simp [Nat.testBit_and,x,y]

theorem Closure.monoAt {ws : List Nat} {w p n : Nat} (g : Closure ws w)
    (inc : ∀ a ∈ ws, a.testBit p = true → a.testBit n = true) :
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
    (possible, good && (!possible || keeps))

theorem survey_sound {ss : List Pair} {words : List Nat} (g : Generated ss words) (p n : Nat) :
    ((survey p n ss).1 = false → ∀ w ∈ words, w.testBit p = false) ∧
    ((survey p n ss).2 = true → ∀ w ∈ words, w.testBit p = true → w.testBit n = true) := by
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
    · intro impossible w hw
      have h0 : was = false ∧ (a.testBit p && b.testBit p) = false := by simpa using impossible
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
        · have h0 : was = false ∧ (a.testBit p && b.testBit p) = false := by simpa using can
          intro on
          have off := zero h0.1 h0.2
          change z.testBit p = true at on
          rw [off] at on
          contradiction
      · exact ih.2 good0 _ rest

def tagCheck (rev : List Pair) (tag : Nat) : Bool :=
  let p := tag / 36
  let n := tag % 36
  Nat.testBit 14004434669 p && !Nat.testBit 14004434669 n && (survey p n rev).2

end ProducerOrder

namespace ProducerWire
open Group4.Fanout
open Target ProducerOrder Finset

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
    · have h1 : i < n+1 := by omega
      have h2 : n ≠ i := by omega
      cases f n <;> simp [h,h1,h2]
    · subst i
      cases f n <;> simp
    · have h1 : ¬ i < n+1 := by omega
      have h0 : ¬ i < n := by omega
      have h2 : n ≠ i := by omega
      cases f n <;> simp [h1,h0,h2]

def packed (f : Fin 6 → Fin 6 → Bool) : Nat :=
  bits (fun k => f ⟨k / 6 % 6, Nat.mod_lt _ (by decide)⟩ ⟨k % 6,Nat.mod_lt _ (by decide)⟩) 36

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

theorem output_reading : reading K S.output = 14004434669 := by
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
  · simpa [sides,h] using unoriented_parents (D:=D) hw
  · simpa [sides,h,Finset.pair_comm] using unoriented_parents (D:=D) hw

theorem sides_sorted (w : Fin N) : raw K (sides K w).1 ≤ raw K (sides K w).2 := by
  by_cases h : raw K (unoriented (D:=D) w).1 ≤ raw K (unoriented (D:=D) w).2
  · simpa [sides,h] using h
  · simpa [sides,h] using le_of_not_ge h

noncomputable def pairWord (w : Fin N) : Pair := (raw K (sides K w).1,raw K (sides K w).2)

private theorem op_value {w : Fin N} (hw : w ∉ D.input) (P : Finset (Fin N)) :
    D.value P w = if D.isOr w then D.value P (sides K w).1 || D.value P (sides K w).2
      else D.value P (sides K w).1 && D.value P (sides K w).2 := by
  rw [D.gateValue P w hw, sides_parents K hw]
  cases D.isOr w <;> simp

theorem reading_gate {w : Fin N} (hw : w ∉ D.input) :
    reading K w = if D.isOr w then reading K (sides K w).1 ||| reading K (sides K w).2
      else reading K (sides K w).1 &&& reading K (sides K w).2 := by
  cases form : D.isOr w
  · change reading K w = reading K _ &&& reading K _
    simp only [reading,←packed_and]
    apply congrArg packed
    funext r c
    simpa only [form,Bool.false_eq_true,ite_false] using op_value K hw {K.row r,K.col c}
  · change reading K w = reading K _ ||| reading K _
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

end ProducerWire

namespace ProducerEnd
open Group4.Fanout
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

theorem joinsAndBoundary (T : Finset (Fin N)) {slack : Nat} (spends : S.excess ≤ T.card + slack)
    (branch : ∀ w ∈ T, 2 ≤ D.outdeg w) {x : Fin N} (hx : x ∈ D.input)
    (J : Finset (Fin N)) (joins : ∀ w ∈ J, w ∈ (S.active x).erase x ∧
      2 ≤ (D.parents w ∩ S.active x).card) :
    (leaving D.parents (S.active x)).card + J.card ≤ 1 + (S.active x ∩ T).card + slack := by
  classical
  let A := S.active x
  let L := leaving D.parents A
  have memL (v : Fin N) : v ∈ L ↔ v ∉ A ∧ ∃ q ∈ A, q ∈ D.parents v := by simp [L,leaving]
  have root : x ∈ A := by simp [A, OrderedCircuit.Sparse.active, D.inputValue _ _ hx]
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
  simp only [sum_add_distrib, sum_boole, filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem root] at tally
  rw [← sum_uses D.parents A] at tally
  change _ ≤ ∑ w ∈ A, D.outdeg w at tally
  have globalSplit := split_excess (D := D) univ T branch
  rw [univ_inter] at globalSplit
  change S.excess = _ at globalSplit
  have localSplit := split_excess (D := D) A T branch
  have fees := sum_le_sum_of_subset (f := otherExcess D T) (subset_univ A)
  have total : (∑ w ∈ A, D.outdeg w) ≤ A.card + (A ∩ T).card + slack := by
    have le : (∑ w ∈ A, D.outdeg w) ≤ ∑ w ∈ A, (1 + (D.outdeg w - 1)) := by
      exact sum_le_sum (fun w _ => by omega)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at le
    omega
  have nonempty : 0 < A.card := card_pos.mpr ⟨x,root⟩
  change L.card + J.card ≤ 1 + (A ∩ T).card + slack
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
      rw [← hb', isAnd] at impossible
      contradiction
  · have sup : ({x} : Finset (Fin N)) ⊆ {x,y} := by simp
    have sup' : ({y} : Finset (Fin N)) ⊆ {x,y} := by simp
    have eq : D.value {x,y} (D.endWire x) = D.value {y} (D.endWire x) := by
      rw [D.value_mono sup' _ trigger, trigger]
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
    (b : Nat) (spec : ∀ v : K.Class, b.testBit v.val = D.value {K.numbered.classWire v} w) :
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
def Shape.word (a b : Nat) : Shape → Nat
  | .zero => 0
  | .left => a
  | .right => b
  | .both => a &&& b
  | .either => a ||| b
def combine : Bool → Shape → Shape → Shape
  | false, .zero, .zero => .zero
  | false, .zero, .left => .zero
  | false, .zero, .right => .zero
  | false, .zero, .both => .zero
  | false, .zero, .either => .zero
  | false, .left, .zero => .zero
  | false, .left, .left => .left
  | false, .left, .right => .both
  | false, .left, .both => .both
  | false, .left, .either => .left
  | false, .right, .zero => .zero
  | false, .right, .left => .both
  | false, .right, .right => .right
  | false, .right, .both => .both
  | false, .right, .either => .right
  | false, .both, .zero => .zero
  | false, .both, .left => .both
  | false, .both, .right => .both
  | false, .both, .both => .both
  | false, .both, .either => .both
  | false, .either, .zero => .zero
  | false, .either, .left => .left
  | false, .either, .right => .right
  | false, .either, .both => .both
  | false, .either, .either => .either
  | true, .zero, .zero => .zero
  | true, .zero, .left => .left
  | true, .zero, .right => .right
  | true, .zero, .both => .both
  | true, .zero, .either => .either
  | true, .left, .zero => .left
  | true, .left, .left => .left
  | true, .left, .right => .either
  | true, .left, .both => .left
  | true, .left, .either => .either
  | true, .right, .zero => .right
  | true, .right, .left => .either
  | true, .right, .right => .right
  | true, .right, .both => .right
  | true, .right, .either => .either
  | true, .both, .zero => .both
  | true, .both, .left => .left
  | true, .both, .right => .right
  | true, .both, .both => .both
  | true, .both, .either => .either
  | true, .either, .zero => .either
  | true, .either, .left => .either
  | true, .either, .right => .either
  | true, .either, .both => .either
  | true, .either, .either => .either

theorem combine_word (op : Bool) (a b : Nat) (x y : Shape) :
    (combine op x y).word a b = if op then x.word a b ||| y.word a b
      else x.word a b &&& y.word a b := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases op <;> cases x <;> cases y <;>
    simp only [combine,Shape.word,Nat.testBit_and,Nat.testBit_or,ite_true,ite_false,Bool.false_eq_true,Nat.zero_testBit]
  all_goals cases a.testBit i <;> cases b.testBit i <;> decide

private theorem asShape {ws : List Nat} {a b w : Nat} (raw : ∀ v ∈ ws, v = a ∨ v = b)
    (h : Closure ws w) : ∃ k : Shape, w = k.word a b := by
  induction h with
  | zero => exact ⟨.zero,rfl⟩
  | prev m => rcases raw _ m with rfl | rfl
              · exact ⟨.left,rfl⟩
              · exact ⟨.right,rfl⟩
  | join _ _ u v =>
    obtain ⟨x,rfl⟩ := u
    obtain ⟨y,rfl⟩ := v
    exact ⟨combine true x y,(combine_word true a b x y).symm⟩
  | meet _ _ u v =>
    obtain ⟨x,rfl⟩ := u
    obtain ⟨y,rfl⟩ := v
    exact ⟨combine false x y,(combine_word false a b x y).symm⟩

def small : List Nat → List Nat
  | [] => [0]
  | [a] => [0,a]
  | a::b::_ => [0,a,b,a &&& b,a ||| b]

theorem in_small {ws : List Nat} (len : ws.length ≤ 2) {w : Nat} (h : Closure ws w) :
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

def completions : List Pair → List (List Nat)
  | [] => [[]]
  | (a,b)::older => (completions older).flatMap fun ws =>
      (small ws).flatMap fun u => (small ws).map fun v => (((a ||| u) &&& (b ||| v))::ws)

theorem Generated.length_eq {rs : List Pair} {ws : List Nat} (g : Generated rs ws) :
    ws.length = rs.length := by induction g <;> simp_all

def flatCheck (words : List Nat) (tag : Nat) : Bool :=
  let p := tag / 36
  let n := tag % 36
  Nat.testBit 14004434669 p && !Nat.testBit 14004434669 n &&
    words.all fun w => !w.testBit p || w.testBit n

end ProducerOrder

namespace ProducerOrder

inductive Cert where
  | single : Nat → Cert
  | multiple : List Nat → Cert

def paired {α β : Type} (test : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::as, b::bs => test a b && paired test as bs
  | _, _ => false

theorem paired_sound {α β : Type} {test : α → β → Bool} {xs : List α} {ys : List β}
    (yes : paired test xs ys = true) {a : α} (mem : a ∈ xs) : ∃ b, test a b = true := by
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

def Cert.checkRev (rev : List Pair) : Cert → Bool
  | .single k => tagCheck rev k
  | .multiple tags => decide (rev.length ≤ 3) && paired flatCheck (completions rev) tags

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
  univ.filter fun w => w ∉ D.input ∧ D.isOr w = false ∧
    (raw K (sides K w).1 ≠ 0 ∨ raw K (sides K w).2 ≠ 0)

noncomputable def reverseWires : List (Fin N) := (producers K).sort (· ≥ ·)

noncomputable def chronological : List Pair := ((reverseWires K).map (pairWord K)).reverse

theorem sides_earlier {w : Fin N} (hw : w ∉ D.input) :
    (sides K w).1 < w ∧ (sides K w).2 < w := by
  constructor <;> apply D.earlier <;> rw [sides_parents K hw] <;> simp

theorem enriched (w : Fin N) (history : List (Fin N))
    (covers : ∀ i ∈ producers K, i ≤ w → i ∈ history) :
    ∃ x, Closure (history.map (reading K)) x ∧ reading K w = raw K w ||| x := by
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    by_cases input : w ∈ D.input
    · exact ⟨0,.zero,by simp [raw_input K input]⟩
    by_cases used : w ∈ producers K
    · exact ⟨_,.prev (List.mem_map.mpr ⟨_,covers w used le_rfl,rfl⟩),(raw_reading K w).symm⟩
    let a := (sides K w).1
    let b := (sides K w).2
    have ea : a < w := (sides_earlier K input).1
    have eb : b < w := (sides_earlier K input).2
    obtain ⟨x,cx,ax⟩ := ih a ea (fun i hi hle => covers i hi (hle.trans ea.le))
    obtain ⟨y,cy,byy⟩ := ih b eb (fun i hi hle => covers i hi (hle.trans eb.le))
    cases op : D.isOr w
    · have empty : raw K a = 0 ∧ raw K b = 0 := by
        simpa [producers,input,op,a,b] using used
      have val : reading K w = x &&& y := by
        rw [reading_gate K input]
        simp only [op,Bool.false_eq_true,ite_false]
        change reading K a &&& reading K b = _
        rw [ax,byy,empty.1,empty.2,Nat.zero_or,Nat.zero_or]
      refine ⟨_,.meet cx cy,?_⟩
      rw [←val]
      exact (raw_reading K w).symm
    · refine ⟨_,.join cx cy,?_⟩
      rw [reading_gate K input,raw_or K input op]
      simp only [op,ite_true]
      change reading K a ||| reading K b = (raw K a ||| raw K b) ||| (x ||| y)
      rw [ax,byy]
      ac_rfl

private theorem generated_aux (ws : List (Fin N))
    (all : ∀ w ∈ ws, w ∈ producers K) (sorted : ws.Pairwise (· > ·))
    (initial : ∀ w ∈ ws, ∀ j ∈ producers K, j < w → j ∈ ws) :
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
      · exact (lt.ne eq).elim
      · exact mem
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
  · intro w hw
    simpa [reverseWires] using hw
  · exact (producers K).sortedGT_sort.pairwise
  · intro w hw j hj lt
    simpa [reverseWires] using hj

theorem final_in_closure : Closure ((reverseWires K).map (reading K)) 14004434669 := by
  obtain ⟨x,cx,eq⟩ := enriched K S.output (reverseWires K)
    (fun j hj _ => by simpa [reverseWires] using hj)
  rw [output_raw,output_reading,Nat.zero_or] at eq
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

def Identified {cap : List Nat} (M : Model cap) (board : List Cut) : Prop :=
  ∃ code : Cut → Nat × Bool, (board.map (fun c => (code c).1)).Nodup ∧
    ∀ c ∈ board, Bare c ∧ Paints M c (code c).1 (code c).2

theorem coalesce_or_distinct {cap : List Nat} {M : Model cap} {board : List Cut}
    (possible : Feasible M board) : Identified M board ∨
    ∃ child ∈ coalesce board, child.length < board.length ∧ Feasible M child := by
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
  have rest {v : Cut} (h : v ∈ tail) : v ∈ board := by simp [tail] at h; simp [shape]; tauto
  have common : ∃ z ∈ [b,CutCheck.flip b], Bare z ∧ Paints M z (code a).1 (code a).2 := by
    by_cases eq : (code a).2 = (code b).2
    · exact ⟨b,by simp,(possible b mb).1,same.symm ▸ eq.symm ▸ paint b mb⟩
    · have opp : (!(code b).2) = (code a).2 := by cases A : (code a).2 <;> cases B : (code b).2 <;> simp_all
      exact ⟨CutCheck.flip b,by simp,⟨(possible b mb).1.2,(possible b mb).1.1⟩,
        same.symm ▸ opp ▸ paintedFlip (paint b mb)⟩
  obtain ⟨z,mz,bare,pz⟩ := common
  obtain ⟨w,mer,bw,pw⟩ := paintedMerge (paint a ma) pz (possible a ma).1 bare
  refine ⟨canonical (w::tail),List.mem_flatMap.mpr ⟨(a,b,tail),?_,?_⟩,?_,?_⟩
  · rw [shape]
    exact selectPairs_complete pre mid post a b
  · apply List.mem_filterMap.mpr
    exact ⟨z,mz,by simpa [mer]⟩
  · have ins (x : Cut) (l : List Cut) : (CutCheck.insert x l).length = l.length + 1 := by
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
  · apply feasible_canonical
    intro c mc
    rcases List.mem_cons.mp mc with rfl|h
    · exact ⟨bw,code a,pw⟩
    · exact possible c (rest h)

theorem closure_identified {cap : List Nat} {M : Model cap} {board : List Cut} (p : Feasible M board)
    {fuel : Nat} (room : board.length ≤ fuel) : ∃ b ∈ closure fuel board, Identified M b := by
  induction fuel generalizing board with
  | zero =>
    have z : board = [] := List.length_eq_zero_iff.mp (by omega)
    subst board
    exact ⟨[],by simp [closure],fun c => (0,false),by simp,by simp⟩
  | succ n ih =>
    rcases coalesce_or_distinct p with distinct|⟨child,mc,smaller,g⟩
    · exact ⟨board,List.mem_cons_self,distinct⟩
    · obtain ⟨r,mr,codes⟩ := ih g (by omega)
      exact ⟨r,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,mc,mr⟩),codes⟩

end Target.Producer

namespace Target.Producer
open Group4
open CutCheck

def fits (cap : List Nat) : Nat → List Cut → List (List Cut)
  | 0,b => [b]
  | n+1,b =>
    match overloaded cap b with
    | none => [b]
    | some v =>
      if excessAt cap b v = 0 then [b] else
        (CutCheck.next v b).flatMap (fun c => fits cap n (canonical c))

theorem firstStep_cover {cap : List Nat} (M : Model cap) {b : List Cut} (possible : Feasible M b) :
    ∃ c ∈ firstStep cap b, Feasible M c := by
  unfold firstStep
  split
  · exact ⟨b,by simp,possible⟩
  · split
    · exact ⟨b,by simp,possible⟩
    · rename_i x h
      obtain ⟨c,hc,feas⟩ := stepCovers M possible (Nat.pos_of_ne_zero h)
      exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,feasible_canonical feas⟩

theorem frontier_cover {cap : List Nat} (M : Model cap) (k : Nat) {bs : List (List Cut)}
    (candidate : ∃ b ∈ bs, Feasible M b) : ∃ c ∈ frontier cap k bs, Feasible M c := by
  induction k generalizing bs with
  | zero => exact candidate
  | succ k ih =>
    unfold frontier
    dsimp only
    split
    · exact candidate
    · obtain ⟨b,hb,possible⟩ := candidate
      obtain ⟨c,hc,feas⟩ := firstStep_cover M possible
      exact ih ⟨c,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨b,hb,hc⟩),feas⟩

theorem seeds_cover {cap : List Nat} (M : Model cap) {b : List Cut} (p : Feasible M b) :
    ∃ q ∈ seeds cap b, Identified M q := by
  obtain ⟨fit,first,possible⟩ := frontier_cover M b.length (bs:=[canonical b])
    ⟨canonical b,by simp,feasible_canonical p⟩
  obtain ⟨q,last,codes⟩ := closure_identified possible (le_refl _)
  exact ⟨q,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨fit,first,last⟩),codes⟩

end Target.Producer

namespace Target.Producer
open Finset
open Group4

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

theorem columns_complete {rows : List Constraint} {caps : List (Nat × Nat)} {cs : List (List Nat)}
    (fit : List.Forall₂ (fun vk c => c ∈ column vk.1 rows vk.2) caps cs) :
    cs ∈ allColumns rows caps := by
  induction fit with
  | nil => simp [allColumns]
  | cons ok _ ih =>
    exact List.mem_flatMap.mpr ⟨_,ok,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem completed_cover {caps arcs seed slack extra cs}
    (size : extra ≤ slack)
    (fits : List.Forall₂ (fun vk c => c ∈ column vk.1 (seed ++ List.replicate extra Constraint.empty) vk.2) caps cs)
    (arcsOk : allowedArcs arcs cs = true) (bits : nonemptyRows (seed.length+extra) cs = true) :
    cs ∈ completed caps arcs seed slack := by
  apply List.mem_flatMap.mpr
  refine ⟨extra,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨columns_complete fits,?_⟩⟩
  simpa [arcsOk] using bits

end Target.Producer

namespace Target.Producer
open Group4
open CutCheck
open Target
open ProducerOrder

theorem insertPair_perm (x : Pair) (ps : List Pair) : (insertPair x ps).Perm (x::ps) := by
  induction ps with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold insertPair
    split
    · exact .refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap _ _ _)

theorem sortedFamily_perm (ps : List Pair) : (sortedFamily ps).Perm ps := by
  induction ps with
  | nil => exact .refl _
  | cons x tail ih => exact (insertPair_perm x (sortedFamily tail)).trans (List.Perm.cons x ih)

open Finset

theorem feasible_sound (seeds : List Nat) (U : Finset Nat) (budget : Nat) (bound : U.card ≤ budget)
    (joins : ∀ w ∈ U, ∃ a ∈ seeds.toFinset ∪ U, ∃ b ∈ seeds.toFinset ∪ U, a < w ∧ b < w ∧ a ||| b = w) :
    ∀ fuel known, known.Nodup → known.toFinset ⊆ U → feasibleUnions seeds budget fuel known = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro known nd sub
    apply decide_eq_true
    rw [← List.toFinset_card_of_nodup nd]
    exact (card_le_card sub).trans bound
  | succ fuel ih =>
    intro known nd sub
    unfold feasibleUnions
    have hcard : known.length ≤ U.card := by
      rw [← List.toFinset_card_of_nodup nd]; exact card_le_card sub
    have hle : known.length ≤ budget := hcard.trans bound
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true hle, ?_⟩
    dsimp only
    split
    next => rfl
    next w eq =>
      obtain ⟨hw, hunready⟩ := pickUnready_spec eq
      obtain ⟨a0, ma0, b0, mb0, la0, lb0, val0⟩ := joins w (sub (List.mem_toFinset.mpr hw))
      have hne0 : a0 ≠ b0 := by
        intro heq; subst heq; rw [Nat.or_self] at val0; omega
      have ⟨a, ma, b, mb, la, lb, lba, val⟩ :
          ∃ a, a ∈ seeds.toFinset ∪ U ∧ ∃ b, b ∈ seeds.toFinset ∪ U ∧ a < w ∧ b < w ∧ b < a ∧ a ||| b = w := by
        by_cases hlt : b0 < a0
        · exact ⟨a0, ma0, b0, mb0, la0, lb0, hlt, val0⟩
        · exact ⟨b0, mb0, a0, ma0, lb0, la0, by omega, by rw [Nat.or_comm]; exact val0⟩
      have not_both_pool : ¬ (a ∈ seeds ++ known ∧ b ∈ seeds ++ known) := by
        intro ⟨ha, hb⟩
        have hr : readyUnion (seeds ++ known) w = true := by
          unfold readyUnion
          exact List.any_eq_true.mpr ⟨a, ha, Bool.and_eq_true_iff.mpr
            ⟨decide_eq_true la, List.any_eq_true.mpr ⟨b, hb, Bool.and_eq_true_iff.mpr
              ⟨decide_eq_true lb, beq_iff_eq.mpr val⟩⟩⟩⟩
        rw [hr] at hunready
        cases hunready
      have hlt_bud : known.length < budget := by
        by_contra hge
        have heq_card : known.toFinset.card = U.card := by
          have := List.toFinset_card_of_nodup nd; omega
        have heq_set : known.toFinset = U := Finset.eq_of_subset_of_card_le sub (by omega)
        have ha_p : a ∈ seeds ++ known := by
          rcases mem_union.mp ma with hs | hu
          · exact List.mem_append_left _ (List.mem_toFinset.mp hs)
          · exact List.mem_append_right _ (List.mem_toFinset.mp (heq_set ▸ hu))
        have hb_p : b ∈ seeds ++ known := by
          rcases mem_union.mp mb with hs | hu
          · exact List.mem_append_left _ (List.mem_toFinset.mp hs)
          · exact List.mem_append_right _ (List.mem_toFinset.mp (heq_set ▸ hu))
        exact not_both_pool ⟨ha_p, hb_p⟩
      have hneed1 : (!decide (known.length + 1 == budget) || (seeds ++ known).contains a || (seeds ++ known).contains b) = true := by
        by_cases h1 : known.length + 1 = budget
        · by_cases ha_p : a ∈ seeds ++ known
          · rw [List.contains_iff_mem.mpr ha_p]; simp
          · by_cases hb_p : b ∈ seeds ++ known
            · rw [List.contains_iff_mem.mpr hb_p]; simp
            · exfalso
              have ha_ns : a ∉ seeds.toFinset := fun h => ha_p (List.mem_append_left _ (List.mem_toFinset.mp h))
              have hb_ns : b ∉ seeds.toFinset := fun h => hb_p (List.mem_append_left _ (List.mem_toFinset.mp h))
              have ha_u : a ∈ U := (mem_union.mp ma).resolve_left ha_ns
              have hb_u : b ∈ U := (mem_union.mp mb).resolve_left hb_ns
              have ha_nk : a ∉ known.toFinset := fun h => ha_p (List.mem_append_right _ (List.mem_toFinset.mp h))
              have hb_nk : b ∉ known.toFinset := fun h => hb_p (List.mem_append_right _ (List.mem_toFinset.mp h))
              have hsub2 : insert a (insert b known.toFinset) ⊆ U := by
                intro x hx
                rcases mem_insert.mp hx with rfl | hx1
                · exact ha_u
                · rcases mem_insert.mp hx1 with rfl | hx2
                  · exact hb_u
                  · exact sub hx2
              have hcard2 : (insert a (insert b known.toFinset)).card ≤ U.card := card_le_card hsub2
              have ha_ni : a ∉ insert b known.toFinset := by
                intro h; rcases mem_insert.mp h with heq | hk
                · omega
                · exact ha_nk hk
              rw [card_insert_of_notMem ha_ni, card_insert_of_notMem hb_nk, List.toFinset_card_of_nodup nd] at hcard2
              omega
        · have hf : (known.length + 1 == budget) = false := beq_false_of_ne h1
          simp [hf]
      have aw : a ||| w = w := by rw [← val, ← Nat.or_assoc, Nat.or_self]
      have bw : b ||| w = w := by rw [← val, Nat.or_left_comm b a b, Nat.or_self]
      have sa : a ∈ smallWords w := mem_smallWords la aw
      have sb : b ∈ smallWords w := mem_smallWords lb bw
      apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true hlt_bud, ?_⟩
      apply List.any_eq_true.mpr
      refine ⟨a, sa, List.any_eq_true.mpr ⟨b, sb, ?_⟩⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨⟨lba, val⟩, ?_⟩, ?_⟩
      · simpa using hneed1
      · apply ih _ (List.nodup_dedup _)
        intro x hx
        obtain ⟨mem, off⟩ := List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hx))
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

def RawTouch (x g : Fin N) : Prop :=
  D.isOr g = false ∧ ∃ p ∈ D.parents g, D.value {x} p = true

theorem rawGate {x g : Fin N} (hit : RawTouch (D:=D) x g) : g ∉ D.input := by
  intro inp
  obtain ⟨_,p,mem,_⟩ := hit
  simp [D.inputParents g inp] at mem

theorem countsRaw (T : Finset (Fin N)) {slack : Nat} (sat : S.excess ≤ T.card + slack)
    (forks : ∀ t ∈ T, 2 ≤ D.outdeg t) {x : Fin N} (inp : x ∈ D.input) (gates : Finset (Fin N))
    (hit : ∀ g ∈ gates, RawTouch (D:=D) x g) :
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
    simpa [L,leaving] using (show g ∉ A ∧ ∃ p ∈ A, p ∈ D.parents g from ⟨off,p,S.active_eq.mpr on,mp⟩)
  have less := card_le_card leaves
  have total := Finset.card_sdiff_add_card_inter gates A
  change L.card + (gates ∩ A).card ≤ _ at budget
  omega

theorem unbranchRaw {x g w : Fin N} (inp : x ∈ D.input) (exit : D.AndExit x w)
    (hit : RawTouch (D:=D) x g) : g=w := by
  obtain ⟨op,p,mp,on⟩ := hit
  have path := (D.unbranch_singleton inp exit p).mp on
  rcases D.end_or_follow (D.end_spec x) p path with last|⟨q,mq⟩
  · rw [last] at mp
    exact D.unique_user exit.1 mp
  · have eq := D.unique_user mq.1 mp
    rw [eq,mq.2] at op
    contradiction

theorem countsUnbranch {x w : Fin N} (inp : x ∈ D.input) (exit : D.AndExit x w)
    (gs : Finset (Fin N)) (h : ∀ g ∈ gs, RawTouch (D:=D) x g) : gs.card ≤ 1 := by
  have sub : gs ⊆ {w} := by intro g mem; simpa using unbranchRaw inp exit (h g mem)
  simpa using Finset.card_le_card sub

end Target.Producer

namespace Target.Producer
open Group4
open Fanout Finset ProducerEnd
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

def Trigger (x y : Fin N) : Prop := D.value {x} (D.endWire y)=true

theorem activeAfter {x : Fin N} (inp : x ∈ D.input) (w : Fin N) (on : w ∈ S.active x) :
    D.orPath x w ∨ D.endWire x ≤ w := by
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
    (on : Trigger (D:=D) x y) : D.endWire x ≤ D.endWire y := by
  rcases activeAfter S inp _ (S.active_eq.mpr on) with path|le
  · exact le_of_eq (D.paths_join_at_end path (D.end_spec y).1)
  · exact le

theorem triggerTrans {x y z : Fin N} (xy : Trigger (D:=D) x y) (yz : Trigger (D:=D) y z) :
    Trigger (D:=D) x z := by
  by_cases path : D.orPath y (D.endWire z)
  · have eq := D.paths_join_at_end path (D.end_spec z).1
    simpa [Trigger,←eq] using xy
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
    (v,w) ∈ opportunities n g z u ↔ v<n ∧ w<n ∧ v ≠ w ∧ u.testBit v=false ∧
      rootEligible n g z u v w = true := by
  simp only [opportunities,List.mem_flatMap,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨a,ha,b,hb,entry⟩
    split at entry
    next hit =>
      obtain ⟨rfl,rfl⟩ : a=v ∧ b=w := by simpa using entry
      have good := hit
      simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at good
      exact ⟨ha,hb,good.1.1,good.1.2,good.2⟩
    next => contradiction
  · rintro ⟨ha,hb,ne,un,eligible⟩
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
  · have edge := (K.numbered.graph_bit b t).mp (K.forced_arc_correct (w:=t) on)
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
  · simp [on]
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
  · rintro ⟨⟨_,_,ne,un,el⟩,active⟩
    have notB := (Bool.and_eq_true_iff.mp el).1
    exact ⟨fun eq => ne (congrArg Fin.val eq),(branching K).mp un,(branching K).mp (by simpa using notB),active⟩
  · rintro ⟨ne,ba,bb,act⟩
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
  · exact List.mem_sublists.mpr (List.filter_sublist ..)
  · apply List.all_eq_true.mpr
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
    · simp only [Bool.not_eq_true',Bool.eq_false_iff]

      intro mem
      obtain ⟨_,_,_,other⟩ := (actual_arc K (a:=b) (b:=a)).mp (List.contains_iff_mem.mp mem)
      exact (not_lt_of_ge (slt act ne).le) (slt other ne.symm)
    · apply List.all_eq_true.mpr
      rintro ⟨x,y⟩ elem
      by_cases eq : x=w
      · subst x
        obtain ⟨_,yb⟩ := actual_bounds K elem
        let c : K.Class := ⟨y,yb⟩
        obtain ⟨diff,_,bc,second⟩ := (actual_arc K (a:=b) (b:=c)).mp elem
        have neq : a ≠ c := by
          intro e
          exact (ne_of_lt ((slt act ne).trans (slt second diff))) (congrArg (fun t : K.Class => D.endWire (K.numbered.classWire t)) e)
        have secondHit := (actual_arc K (a:=a) (b:=c)).mpr ⟨neq,ba,bc,triggerTrans act second⟩
        simpa using (List.contains_iff_mem.mpr secondHit)
      · simp [eq]
end Target.Producer

namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

noncomputable def forkClasses : Finset K.Class := by classical exact univ.filter (BranchClass K)
noncomputable def exits : Finset (Fin N) := (forkClasses K).image (D.endWire ∘ K.numbered.classWire)

theorem allExits {t : Fin N} (m : t ∈ exits K) : 2 ≤ D.outdeg t := by
  classical
  obtain ⟨v,vt,rfl⟩ := mem_image.mp m
  exact (mem_filter.mp vt).2

theorem exits_card (bound : S.excess ≤ 6) : 6 ≤ (exits K).card + spare (classes K.matching).length K.numbered.unbranchMask := by
  classical
  let n := (classes K.matching).length
  let p (i : Nat) := !K.numbered.unbranchMask.testBit i
  let marks := (List.range n).filter p
  have eq : marks.toFinset = (forkClasses K).image Fin.val := by
    ext i
    constructor
    · intro h
      have inR := List.mem_filter.mp (List.mem_toFinset.mp h : i ∈ marks)
      let q : K.Class := ⟨i,List.mem_range.mp inR.1⟩
      apply mem_image.mpr
      refine ⟨q,mem_filter.mpr ⟨mem_univ _,(branching K).mp ?_⟩,rfl⟩
      simpa [p,q] using inR.2
    · intro h
      obtain ⟨q,m,rfl⟩ := mem_image.mp h
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr q.isLt,by simp [p,(branching K).mpr (mem_filter.mp m).2]⟩
  have nodup : marks.Nodup := (List.nodup_range (n:=n)).filter _
  have count : 6 ≤ rootBranchCount n K.numbered.unbranchMask + spare n K.numbered.unbranchMask := by
    unfold spare
    omega
  change 6 ≤ (List.range n).countP p + spare (classes K.matching).length K.numbered.unbranchMask at count
  rw [List.countP_eq_length_filter] at count
  change 6 ≤ marks.length + spare (classes K.matching).length K.numbered.unbranchMask at count
  rw [←List.toFinset_card_of_nodup nodup,eq,card_image_of_injective _ Fin.val_injective] at count
  simpa only [exits,card_image_of_injective _ K.numbered.classWire_end_injective] using count

private theorem line_neighbors_row : ∀ r : Fin 6, ∃ c : Fin 6,
    bitEdge r.val c.val = true := by decide +kernel

private theorem line_neighbors_col : ∀ c : Fin 6, ∃ r : Fin 6,
    bitEdge r.val c.val = true := by decide +kernel

private theorem fullNeighbors {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (a : K.Class) : ∃ b : K.Class, K.numbered.classAdj a b := by
  let v := K.classRaw a
  have eq : K.classIndex v = a := K.classIndex_raw a
  by_cases isRow : v.val < 6
  · let r : Fin 6 := ⟨v.val,isRow⟩
    have vr : v = Fin.castAdd 6 r := Fin.ext rfl
    obtain ⟨c,edge⟩ := line_neighbors_row r
    refine ⟨K.classIndex (Fin.natAdd 6 c), ?_⟩
    rw [← eq, vr]
    exact (K.class_adj_on_original _ _).mpr ((K.table_agreement r c).mpr edge)
  · let c : Fin 6 := ⟨v.val-6,by have := v.isLt; omega⟩
    have vc : v = Fin.natAdd 6 c := by
      apply Fin.ext
      simp [c]
      omega
    obtain ⟨r,edge⟩ := line_neighbors_col c
    refine ⟨K.classIndex (Fin.castAdd 6 r), ?_⟩
    rw [← eq, vc]
    exact (K.class_adj_on_original _ _).mpr (S.adj_symm ((K.table_agreement r c).mpr edge))

theorem hasNeighbor (_cap : S.excess ≤ 6) (a : K.Class) : ∃ b : K.Class, K.numbered.classAdj a b :=
  fullNeighbors K a

theorem rowCapacity (cap : S.excess ≤ 6) (a : K.Class) (gates : Finset (Fin N))
    (hit : ∀ g ∈ gates, RawTouch (D:=D) (K.numbered.classWire a) g) :
    gates.card ≤ actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) a.val := by
  classical
  by_cases ba : BranchClass K a
  · let W : Finset K.Class := (forkClasses K).filter fun b => Activate K a b
    have same : S.active (K.numbered.classWire a) ∩ exits K = W.image (D.endWire ∘ K.numbered.classWire) := by
      ext w
      constructor
      · intro m
        obtain ⟨v,mv,rfl⟩ := mem_image.mp (mem_inter.mp m).2
        exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mv,S.active_eq.mp (mem_inter.mp m).1⟩,rfl⟩
      · intro m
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
  · have no : K.numbered.unbranchMask.testBit a.val=true := (K.numbered.unbranch_mask_bit a).mpr ba
    have someNeighbor := hasNeighbor K cap a
    obtain ⟨b,adj⟩ := someNeighbor
    obtain ⟨e,ex⟩ := S.find_and_exit (K.numbered.classWire_raw a) ba (K.numbered.classWire_raw b) adj
    have le := countsUnbranch (K.numbered.classWire_raw a) ex gates hit
    simp [actualCap,no]
    omega

end Target.Producer

namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def capList := (List.range (classes K.matching).length).map (actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K))
theorem capAt (a : K.Class) : (capList K).getD a.val 0 =
    actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) a.val := by
  rw [List.getD_eq_getElem _ _ (by simpa [capList] using a.isLt)]
  simp [capList]
noncomputable def exactModel (bound : S.excess ≤ 6) : Model (capList K) where
  side := actualSide S K.numbered.classWire
  opposite := actualSide_opposite S K.numbered.classWire
  capacity := actualSide_capacity S K.numbered.classWire (capList K) (by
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

theorem physical_eq_known (m : Finite.Matching) (b : Nat) :
    ProducerWire.physical m b = knownRaw m b := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [knownRaw,CutCheck.rootMask_bit]
  simp only [ProducerWire.physical,packed,ProducerWire.bits_test,
    Bool.and_eq_true,decide_eq_true_eq]
  by_cases lt : i < 36
  · have sm : i / 6 < 6 := by omega
    simp [lt,Nat.mod_eq_of_lt sm]
  · simp [lt]

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

theorem raw_known {g p : Fin N} (par : p ∈ D.parents g) (op : D.isOr g = false)
    (b : Nat) (bs : ∀ q : K.Class, b.testBit q.val = D.value {K.numbered.classWire q} p) :
    raw K p = knownRaw K.matching b :=
  (ProducerWire.raw_of_mask K par op b bs).trans (physical_eq_known _ _)

theorem packed_nonzero (f : Fin 6 → Fin 6 → Bool) :
    packed f ≠ 0 ↔ ∃ r c, f r c = true := by
  constructor
  · contrapose!
    intro none
    have eq : f = fun _ _ => false := by funext r c; simpa using none r c
    rw [eq]
    exact ProducerWire.packed_zero
  · rintro ⟨r,c,yes⟩ no
    let k := 6*r.val+c.val
    have bit := congrArg (fun n : Nat => n.testBit k) no
    have bound : k < 36 := by dsimp [k]; omega
    have rr : (⟨k/6 % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = r := by ext; dsimp [k]; omega
    have cc : (⟨k % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = c := by ext; dsimp [k]; omega
    simp only [packed,ProducerWire.bits_test,Nat.zero_testBit,bound,
      decide_true,Bool.true_and,rr,cc,yes] at bit
    contradiction

theorem raw_nonzero {g p : Fin N} (par : p ∈ D.parents g) (op : D.isOr g = false) :
    raw K p ≠ 0 ↔ ∃ q : K.Class, D.value {K.numbered.classWire q} p = true := by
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
      exact ⟨r,0, Bool.or_eq_true_iff.mpr (Or.inl (by simpa [Realization.row,e] using val))⟩
    · let c := (⟨j.val-6,by have := j.isLt; omega⟩ : Fin 6)
      have e : Fin.natAdd 6 c = j := by apply Fin.ext; simp [c]; omega
      refine ⟨0,c,Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
      change D.value {K.wire (Fin.natAdd 6 c)} p = true
      rw [e]
      exact val

theorem producer_iff_touch (g : Fin N) :
    g ∈ ProducerWire.producers K ↔ ∃ q : K.Class, RawTouch (D:=D) (K.numbered.classWire q) g := by
  simp only [ProducerWire.producers,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨gate,op,h⟩
    have pr := sides_parents K gate
    rcases h with h | h
    · have hp : (sides K g).1 ∈ D.parents g := by rw [pr]; simp
      obtain ⟨q,on⟩ := (raw_nonzero K hp op).mp h
      exact ⟨q,op,_,hp,on⟩
    · have hp : (sides K g).2 ∈ D.parents g := by rw [pr]; simp
      obtain ⟨q,on⟩ := (raw_nonzero K hp op).mp h
      exact ⟨q,op,_,hp,on⟩
  · rintro ⟨q,h⟩
    have gate := rawGate h
    obtain ⟨op,p,hp,on⟩ := h
    have nz := (raw_nonzero K hp op).mpr ⟨q,on⟩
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
  · rintro ⟨p,h,code⟩
    have mem := h.2.1
    rw [parents,Finset.mem_insert,Finset.mem_singleton] at mem
    have eq : p=chosen K g o := mem.resolve_right (by intro e; rw [e,cb] at code; cases o <;> contradiction)
    subst p
    exact ⟨h.2.2.1,h.2.2.2 _ pb ne⟩
  · rintro ⟨yes,no⟩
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
  · intro h
    by_cases l : D.value {K.numbered.classWire v} (chosen K g.1 g.2)=true
    · exact ⟨_,Or.inl rfl,l⟩
    · refine ⟨_,Or.inr rfl,?_⟩
      cases r : D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) <;> simp_all [binaryLabel]
  · rintro ⟨p,eq,on⟩
    rcases eq with rfl|rfl <;> simp [binaryLabel,on]
    all_goals split <;> decide

theorem inherited {b : Nat} {v : K.Class} {g : Fin N} {p : Fin N}
    (par : p ∈ D.parents g) (op : D.isOr g=false)
    (base : ∀ a : K.Class, b.testBit a.val = true → D.value {K.numbered.classWire a} p = true)
    (yes : (inheritMask (classes K.matching).length (actualArcs K) b).testBit v.val=true) :
    D.value {K.numbered.classWire v} p = true := by
  rcases Bool.or_eq_true_iff.mp (by simpa only [inheritMask,Nat.testBit_or] using yes) with own|prev
  · exact base v own
  · obtain ⟨_,matchAny⟩ := rootMask_bit.mp prev
    obtain ⟨⟨i,j⟩,arc,hit⟩ := List.any_eq_true.mp matchAny
    obtain ⟨src,hitTarget⟩ := Bool.and_eq_true_iff.mp hit
    have iv : i=v.val := beq_iff_eq.mp src
    subst i
    let w : K.Class := ⟨j,(actual_bounds K arc).2⟩
    have activation := ((actual_arc K (a:=v) (b:=w)).mp arc).2.2.2
    exact ProducerEnd.singletonHeredity activation par op (base w hitTarget)
theorem rowAllows {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false)
    {u : Bool} {bound : S.excess ≤ 6} {c : Cut} (h : Paints (exactModel K bound) c g.val u) (v : K.Class) :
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
end Target.Producer

namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire ProducerOrder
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
    (valid : ∀ g ∈ rs, g.1 ∈ producers K) :
    (Target.Producer.physical K.matching (encode K rs)).Perm (rs.map (fun g => pairWord K g.1)) := by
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
    · have ne : wireColor D g (sides K g).1 ≠ !o := by rw [h]; cases o <;> decide
      simp [canonicalPair,pairWord,chosen,h,ne,min_eq_left ord,max_eq_right ord]
    · have yes : wireColor D g (sides K g).1 = !o := by
        have gen (x y : Bool) : x ≠ y → x = !y := by cases x <;> cases y <;> decide
        exact gen _ _ h
      simp [canonicalPair,pairWord,chosen,h,yes,min_eq_right ord,max_eq_left ord]
  unfold Target.Producer.physical
  rw [encodeHeight]
  apply (sortedFamily_perm _).trans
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

private theorem labelSubset (a b c d : Bool) (ac : a = true → c = true) (bd : b = true → d = true) :
    binaryLabel a b &&& binaryLabel c d = binaryLabel a b := by
  revert a b c d
  decide +kernel

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

theorem matrices_arcs (rs : List (Fin N × Bool)) (valid : ∀ g ∈ rs, g.1 ∈ producers K) :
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

theorem matrices_nonempty (rs : List (Fin N × Bool)) (valid : ∀ g ∈ rs, g.1 ∈ producers K) :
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
  · rw [left] at yes
    have e := (label_bits K gate q).1
    rw [yes,zero] at e
    contradiction
  · rw [right] at yes
    have e := (label_bits K gate q).2.1
    rw [yes,zero] at e
    contradiction

end Target.Producer

namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire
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

theorem columnCap (bound : S.excess ≤ 6) (rs : List (Fin N × Bool))
    (nd : (rs.map Prod.fst).Nodup) (prods : ∀ g ∈ rs, g.1 ∈ producers K) (v : K.Class) :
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
    · have no : requiredAt a v=false := Bool.eq_false_iff.mpr (fun h => claim h empty)
      simp [no,empty,ih]
    · cases w : requiredAt a v <;> simp [empty,w] <;> omega

theorem extraPaid (rs : List (Fin N × Bool)) (prods : ∀ g ∈ rs, g.1 ∈ producers K) :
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
    have cost : (1 : Nat) ≤ ∑ i : K.Class, if label K g i==0 then 0 else 1 := by
      exact le_trans (by simp [nonzero] : 1 ≤ (if label K g v==0 then 0 else 1))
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
  producers : ∀ g ∈ first ++ more, g.1 ∈ ProducerWire.producers K
  painted : ∀ v : K.Class,
    List.Forall₂ (fun c g => allows (term (classes K.matching).length (actualArcs K) c) v.val (label K g v)=true) cuts first

theorem roster {cap : S.excess ≤ 6} {cuts : List Cut} (ids : Identified (exactModel K cap) cuts)
    (inScope : ∀ c∈cuts, ∃ v : K.Class, touches v.val c = true) : Nonempty (Roster K cuts) := by
  classical
  obtain ⟨code,separate,paint⟩ := ids
  have inGate (c : Cut) (mc : c ∈ cuts) :
      ∃ g : Fin N, g.val=(code c).1 ∧ g∈producers K := by
    obtain ⟨v,took⟩ := inScope c mc
    have pa := (paint c mc).2
    have active : ∃ o, actualSide S K.numbered.classWire (code c).1 v.val o = true := by
      rcases Bool.or_eq_true_iff.mp (by simpa only [touches,Nat.testBit_or] using took) with l|r
      · exact ⟨_,pa.left _ l⟩
      · exact ⟨_,pa.right _ r⟩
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
  · intro g m
    have hit := (same.mem_iff).mp (show g.1∈gs++extras by rw [←allgs]; exact List.mem_map.mpr ⟨_,m,rfl⟩)
    simpa [reverseWires] using hit
  · intro v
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
end Target.Producer

namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

theorem noOverlapNat {a b : Nat} (h : ∀ i, a.testBit i=true → b.testBit i=true → False) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.zero_testBit]
  cases l : a.testBit i <;> cases r : b.testBit i <;> first | rfl | exact (h _ l r).elim

theorem price {qs : List Cut} (bound : S.excess ≤ 6) (r : Roster K qs) (v : K.Class) :
    demand (qs.map (term (classes K.matching).length (actualArcs K))) v.val ≤
      actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val := by
  have allowed := r.painted v
  have hp := payment v.val (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr allowed) :
    List.Forall₂ (fun t x => allows t v.val x = true) (qs.map (term _ _)) (r.first.map fun g => label K g v))
  have cap := columnCap K bound _ r.nodups r.producers v
  rw [List.map_append,used_append] at cap
  omega

theorem conflictsClear {cap : S.excess ≤ 6} {qs : List Cut} (ids : Identified (exactModel K cap) qs) :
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
      (base : ∀ i, pos.testBit i=true → actualSide S K.numbered.classWire (code c).1 i o = true)
      (single : ∀ i, pure.testBit i=true → actualSide S K.numbered.classWire (code c).1 i co = true)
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

theorem fullBudgetGuard {qs : List Cut} (bound : S.excess ≤ 6) (r : Roster K qs) :
    (((List.range (classes K.matching).length).map (fun v => (v,actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v))).any
      (fun (v,c) => demand (qs.map (term (classes K.matching).length (actualArcs K))) v > c)) = false := by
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

noncomputable def rowCaps {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) :=
  (List.range (classes K.matching).length).map (fun v => (v,actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v))
noncomputable def rowTerms {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) (qs : List Cut) :=
  qs.map (term (classes K.matching).length (actualArcs K))
def clear {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) (qs : List Cut) :=
  ((rowTerms K qs).any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
   (rowCaps K).any (fun (v,c) => demand (rowTerms K qs) v > c)) = false

private theorem fitsFirst (R : Roster K qs) (v : K.Class) :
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

private theorem fitsMore (v : K.Class) (xs : List (Fin N × Bool)) :
    List.Forall₂ (fun t x => x < 4 ∧ allows t v.val x = true)
      (List.replicate xs.length Constraint.empty) (xs.map (fun g => label K g v)) := by
  induction xs with
  | nil => exact .nil
  | cons g xs ih =>
    simp only [List.length_cons,List.replicate_succ,List.map_cons]
    apply List.Forall₂.cons _ ih
    exact ⟨(label_bits K g v).2.2,by simp [allows,Constraint.empty]⟩

theorem roster_completed (R : Roster K qs) (bound : S.excess ≤ 6) :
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
  · rw [slack_eq,List.sum_ofFn]
    rw [List.sum_ofFn] at extra
    exact extra.trans (Finset.sum_le_sum (fun i _ => spare i))
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simp [encode,rowCaps],?_⟩
    intro i h₁ h₂
    have hi : i < (classes K.matching).length := by simpa [rowCaps] using h₁
    let v : K.Class := ⟨i,hi⟩
    have f := List.rel_append (fitsFirst K R v) (fitsMore K v R.more)
    have cf := column_complete f (k := actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val)
      (by simpa [rs] using cap v)
    simpa [rowCaps,encode,rs,v] using cf
  · exact matrices_arcs K rs R.producers
  · simpa [rowTerms,lengths,rs] using matrices_nonempty K rs R.producers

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
    have side : ∃ o, actualSide S K.numbered.classWire p.1.val v.val o = true := by
      rcases Bool.or_eq_true_iff.mp yes with one | two
      · exact ⟨p.2,lab.1.mpr (beq_iff_eq.mp one)⟩
      · exact ⟨!p.2,lab.2.mpr (beq_iff_eq.mp two)⟩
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
    · intro m
      obtain ⟨i,mi,rfl⟩ := mem_image.mp (mem_inter.mp m).2
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mi,S.active_eq.mp (mem_inter.mp m).1⟩,rfl⟩
    · intro m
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

theorem critical_saturated (R : Roster K qs) (cap : S.excess ≤ 6) (v : K.Class)
    (crit : critical (classes K.matching).length K.numbered.unbranchMask (actualArcs K) (encode K (R.first ++ R.more)) v.val = true) :
    S.TightBoundary (K.numbered.classWire v) ∧
    ∑ w ∈ S.active (K.numbered.classWire v), (D.outdeg w - 1 - (if w ∈ exits K then 1 else 0)) =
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

theorem locate_painted (R : Roster K qs) {vs : List Nat} (scope : ∀ v ∈ vs, v < (classes K.matching).length)
    {g p : Fin N} (nonempty : vs ≠ [])
    (paint : ∀ (v : K.Class), v.val ∈ vs → S.OnSide g (K.numbered.classWire v) p) :
    ∃ i : Fin (R.first ++ R.more).length, ((R.first ++ R.more)[i.val]).1 = g ∧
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
    · simp [c,pl.1.mp (c ▸ pos)]
    · have co : color = !w.2 := (show ∀ a b : Bool, a ≠ b → a = !b by decide) color w.2 c
      simpa only [if_neg c] using pl.2.mp (co ▸ pos)
  unfold paintsGroup
  apply List.any_eq_true.mpr
  refine ⟨if color=w.2 then 1 else 2,by split <;> simp,?_⟩
  exact List.all_eq_true.mpr (fun x hx => beq_iff_eq.mpr (test x hx))

theorem shared_columns_ok (R : Roster K qs) (cap : S.excess ≤ 6) :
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
  · left; change vs.isEmpty = true; simp [empty]
  right
  change decide (∃ i : Fin (cols.head?.getD []).length, ∃ j : Fin (cols.head?.getD []).length, i ≠ j ∧ paintsGroup vs cols i.val = true ∧ paintsGroup vs cols j.val = true) = true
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
  have input : ∀ x ∈ X, x ∈ D.input := by
    intro x h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact K.numbered.classWire_raw a
  have info (a : K.Class) (h : a ∈ indices) :=
    critical_saturated K R cap a (detail _ (mem_filter.mp h).2).2.1
  have origin : ∃ p, 2 ≤ D.outdeg p ∧ ∀ x ∈ X, p ∈ S.active x ∧ S.TightBoundary x := by
    by_cases extra : s = n
    · have sp : 0 < spare n u := by
        simpa [supportedSource,extra] using (detail _ vh).2.2
      apply S.common_residual_branch (exits K) X (cap := (exits K).card + spare n u) (by omega)
        (cap.trans (exits_card K cap)) (fun _ h => allExits K h) nonempty
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact info a ha
    · have sb : s < n := by have := List.mem_range.mp hs; change s < n+1 at this; omega
      let j : K.Class := ⟨s,sb⟩
      have supported (a : K.Class) (h : a.val ∈ vs) :
          BranchClass K j ∧ Activate K a j := by
        have src := (detail _ h).2.2
        simp only [supportedSource,beq_iff_eq,extra,ite_false,Bool.or_eq_true,List.contains_iff_mem] at src
        rcases src with same | arc
        · have e : j = a := Fin.ext same
          subst a
          have ua := Bool.and_eq_true_iff.mp (detail _ h).2.1
          exact ⟨(branching K).mp (by simpa using ua.1),S.own_end (K.numbered.classWire_raw j)⟩
        · have b := (actual_arc K (a:=a) (b:=j)).mp arc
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

theorem residualSum {N : Nat} {D : OrderedCircuit N} (A T : Finset (Fin N)) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w) :
    (∑ w ∈ A, (D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A, residualFee D T w := by
  have split (w : Fin N) : (D.outdeg w - 1) =
      (if w ∈ T then 1 else 0) + residualFee D T w := by
    by_cases hit : w ∈ T
    · have pos := hT w hit
      simp only [residualFee,hit,ite_true]
      omega
    · simp [residualFee,hit]
  simp_rw [split]
  rw [sum_add_distrib]
  simp

theorem countWireEdges {N : Nat} {D : OrderedCircuit N} (A : Finset (Fin N)) (used : ∀ w ∈ A, 1 ≤ D.outdeg w) :
    (∑ g : Fin N, (D.parents g ∩ A).card) =
      (∑ w ∈ A, (D.outdeg w - 1)) + A.card := by
  rw [← sum_uses D.parents A]
  change (∑ w ∈ A, D.outdeg w) = _
  rw [card_eq_sum_ones A, ← sum_add_distrib]
  exact sum_congr rfl fun w hw => (Nat.sub_add_cancel (used w hw)).symm

theorem localJoins {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) {x : Fin N} (hx : x ∈ D.input)
    (J : Finset (Fin N)) (joins : ∀ w ∈ J, w ∈ (S.active x).erase x ∧
      2 ≤ (D.parents w ∩ S.active x).card) :
    (leaving D.parents (S.active x)).card + J.card ≤ 1 + S.activeExcess x := by
  classical
  let A := S.active x
  let L := leaving D.parents A
  have memL (v : Fin N) : v ∈ L ↔ v ∉ A ∧ ∃ q ∈ A, q ∈ D.parents v := by simp [L,leaving]
  have root : x ∈ A := by simp [A, OrderedCircuit.Sparse.active, D.inputValue _ _ hx]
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
  simp only [sum_add_distrib, sum_boole, filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem root] at tally
  rw [← sum_uses D.parents A] at tally
  change _ ≤ ∑ w ∈ A, D.outdeg w at tally
  have total : (∑ w ∈ A, D.outdeg w) ≤ A.card + S.activeExcess x := by
    have le : (∑ w ∈ A, D.outdeg w) ≤ ∑ w ∈ A, (1 + (D.outdeg w - 1)) := by
      exact sum_le_sum (fun w _ => by omega)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at le
    exact le
  have nonempty : 0 < A.card := card_pos.mpr ⟨x,root⟩
  change L.card + J.card ≤ 1 + S.activeExcess x
  omega

theorem touchBudget {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) {x : Fin N}
    (inp : x ∈ D.input) (gates H : Finset (Fin N))
    (hit : ∀ g ∈ gates, RawTouch (D:=D) x g)
    (ors : ∀ g ∈ H, D.isOr g = true ∧ g ∈ (S.active x).erase x ∧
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
    simpa [L,leaving] using (show g ∉ A ∧ ∃ p ∈ A, p ∈ D.parents g from ⟨off,p,S.active_eq.mpr on,mp⟩)
  have less := card_le_card leaves
  have total := Finset.card_sdiff_add_card_inter gates A
  change L.card + ((gates ∩ A).card + H.card) ≤ _ at budget
  omega

theorem touchCommon {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) {P : Fin N → Prop} (T X : Finset (Fin N)) {cap : Nat} (count : T.card < cap)
    (within : S.excess ≤ cap) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w)
    (nonempty : X.Nonempty)
    (each : ∀ v ∈ X, P v ∧
      ∑ w ∈ S.active v, residualFee D T w = cap - T.card) :
    ∃ p, 2 ≤ D.outdeg p ∧ ∀ v ∈ X, p ∈ S.active v ∧ P v := by
  obtain ⟨a, ha⟩ := nonempty
  have globalSplit := residualSum univ T hT
  rw [univ_inter] at globalSplit
  change S.excess = _ at globalSplit
  have paid : ∃ p ∈ S.active a, 0 < residualFee D T p := by
    by_contra! none
    have zero : ∑ w ∈ S.active a, residualFee D T w = 0 :=
      sum_eq_zero fun w hw => Nat.eq_zero_of_le_zero (none w hw)
    have := (each a ha).2
    omega
  obtain ⟨p, _, positive⟩ := paid
  refine ⟨p, by unfold residualFee at positive; omega, ?_⟩
  intro v hv
  refine ⟨?_, (each v hv).1⟩
  by_contra absent
  have spent := sum_le_sum_of_subset (f := residualFee D T)
    (subset_univ (insert p (S.active v)))
  rw [sum_insert absent, (each v hv).2] at spent
  omega

def unmergedOr {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (x : Fin N) : Prop :=
  ∀ g : Fin N, D.isOr g = true → (D.parents g ∩ S.active x).card ≤ 1

theorem saturatedTouch (R : Roster K qs) (cap : S.excess ≤ 6) (v : K.Class)
    (fork : K.numbered.unbranchMask.testBit v.val = false)
    (enough : actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val ≤
      used ((encode K (R.first ++ R.more)).getD v.val [])) :
    unmergedOr S (K.numbered.classWire v) ∧
      ∑ w ∈ S.active (K.numbered.classWire v), residualFee D (exits K) w =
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
  · intro g isOr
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
  · change (∑ w ∈ A, residualFee D T w) = T.card + spare (classes K.matching).length K.numbered.unbranchMask - T.card
    omega

theorem sharedTouches (X : Finset (Fin N)) (p : Fin N) (nonempty : X.Nonempty)
    (inputs : ∀ x ∈ X, x ∈ D.input) (branch : 2 ≤ D.outdeg p)
    (each : ∀ x ∈ X, p ∈ S.active x ∧ unmergedOr S x) :
    ∃ (e f : Fin N × Fin N), e ≠ f ∧
      (D.isOr e.1 = false ∧ e.2 ∈ D.parents e.1 ∧ ∀ x ∈ X, e.2 ∈ S.active x) ∧
      (D.isOr f.1 = false ∧ f.2 ∈ D.parents f.1 ∧ ∀ x ∈ X, f.2 ∈ S.active x) := by
  classical
  obtain ⟨seed,seedIn⟩ := nonempty
  let A : Finset (Fin N) := univ.filter fun w => ∀ x ∈ X, w ∈ S.active x
  have parts {w : Fin N} (hw : w ∈ A) : ∀ x ∈ X, w ∈ S.active x := (mem_filter.mp hw).2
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
      · obtain ⟨w,hw⟩ := card_pos.mp pos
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
      · have : F g = 0 := by omega
        simp [this]
    next => exact Nat.zero_le _
  have orSum := Finset.sum_le_sum (s := (univ : Finset (Fin N))) (fun w _ => ors w)
  simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem firstIn] at orSum
  have expense : 1 ≤ ∑ w ∈ A, (D.outdeg w - 1) := by
    have bound := single_le_sum (s := A) (f := fun v => D.outdeg v - 1)
      (fun _ _ => Nat.zero_le _) pIn
    omega
  have total := countWireEdges (D:=D) A (fun w hw => S.active_used (inputs seed seedIn) (parts hw seed seedIn))
  change (∑ g : Fin N, F g) = _ at total
  have split : (∑ g : Fin N, F g) =
      (∑ g : Fin N, if D.isOr g then F g else 0) +
      (∑ g : Fin N, if D.isOr g then 0 else F g) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro w _
    cases h : D.isOr w <;> simp [h]
  let E := (univ : Finset (Fin N × Fin N)).filter fun e => D.isOr e.1 = false ∧ e.2 ∈ D.parents e.1 ∩ A
  have card : E.card = ∑ g : Fin N, if D.isOr g then 0 else F g := by
    calc
      E.card = ∑ e : Fin N × Fin N, if D.isOr e.1 = false ∧ e.2 ∈ D.parents e.1 ∩ A then 1 else 0 := by simp [E]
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

theorem locateTouch (R : Roster K qs) {vs : List Nat} (scope : ∀ v ∈ vs, v < (classes K.matching).length)
    {g p : Fin N} (nonempty : vs ≠ []) (op : D.isOr g = false) (read : p ∈ D.parents g)
    (paint : ∀ (v : K.Class), v.val ∈ vs → p ∈ S.active (K.numbered.classWire v)) :
    ∃ i : Fin (R.first ++ R.more).length, ∃ bit : Bool,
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
  · refine ⟨i,false,?_,?_⟩
    · change gateAddress K (rs[i.val]) false = _
      rw [hi,←same]
      exact Prod.ext rfl left.symm
    · apply List.all_eq_true.mpr
      intro v hv
      let x : K.Class := ⟨v,scope v hv⟩
      change (((encode K rs).getD x.val []).getD i.val 0).testBit 0 = true
      rw [encodeBit,hi,←same,(label_bits K (g,w.2) x).1,←left]
      exact S.active_eq.mp (paint x hv)
  · refine ⟨i,true,?_,?_⟩
    · change gateAddress K (rs[i.val]) true = _
      rw [hi,←same]
      exact Prod.ext rfl right.symm
    · apply List.all_eq_true.mpr
      intro v hv
      let x : K.Class := ⟨v,scope v hv⟩
      change (((encode K rs).getD x.val []).getD i.val 0).testBit 1 = true
      rw [encodeBit,hi,←same,(label_bits K (g,w.2) x).2.1,←right]
      exact S.active_eq.mp (paint x hv)

theorem touch_columns_ok (R : Roster K qs) (cap : S.excess ≤ 6) :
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
  · left; change vs.isEmpty = true; simp [empty]
  right
  change decide (∃ i : Fin (cols.head?.getD []).length, ∃ a : Bool, ∃ j : Fin (cols.head?.getD []).length, ∃ b : Bool, (i ≠ j ∨ a ≠ b) ∧ paintsTouch vs cols i.val a = true ∧ paintsTouch vs cols j.val b = true) = true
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
  have input : ∀ x ∈ X, x ∈ D.input := by
    intro x h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact K.numbered.classWire_raw a
  have info (a : K.Class) (h : a ∈ indices) :=
    saturatedTouch K R cap a
      (by simpa using (Bool.and_eq_true_iff.mp (detail _ (mem_filter.mp h).2).2.1).1)
      (of_decide_eq_true (Bool.and_eq_true_iff.mp (detail _ (mem_filter.mp h).2).2.1).2)
  have origin : ∃ p, 2 ≤ D.outdeg p ∧ ∀ x ∈ X, p ∈ S.active x ∧ unmergedOr S x := by
    by_cases extra : s = n
    · have sp : 0 < spare n u := by
        simpa [supportedSource,extra] using (detail _ vh).2.2
      apply touchCommon S (exits K) X (cap := (exits K).card + spare n u) (by omega)
        (cap.trans (exits_card K cap)) (fun _ h => allExits K h) nonempty
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact info a ha
    · have sb : s < n := by have := List.mem_range.mp hs; change s < n+1 at this; omega
      let j : K.Class := ⟨s,sb⟩
      have supported (a : K.Class) (h : a.val ∈ vs) :
          BranchClass K j ∧ Activate K a j := by
        have src := (detail _ h).2.2
        simp only [supportedSource,beq_iff_eq,extra,ite_false,Bool.or_eq_true,List.contains_iff_mem] at src
        rcases src with same | arc
        · have e : j = a := Fin.ext same
          subst a
          have ua := Bool.and_eq_true_iff.mp (detail _ h).2.1
          exact ⟨(branching K).mp (by simpa using ua.1),S.own_end (K.numbered.classWire_raw j)⟩
        · have b := (actual_arc K (a:=a) (b:=j)).mp arc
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
    ∃ v : K.Class, D.value {K.numbered.classWire v} w = true := by
  constructor
  · intro non
    by_contra! no
    apply non
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i < (classes K.matching).length
    · let v : K.Class := ⟨i,h⟩
      simpa using (footprint_bit K w v).trans (Bool.eq_false_iff.mpr (no v))
    · simpa using footprint_outside K w h
  · rintro ⟨v,on⟩ zero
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
  · let v : K.Class := ⟨i,inside⟩
    cases op : D.isOr g <;> simp only [op,Bool.false_eq_true,Bool.true_eq,ite_true,ite_false,
      signals,Nat.testBit_or,Nat.testBit_and]
    all_goals
      change (footprint K g).testBit v.val = _
      rw [footprint_bit]
      simp only [show i = v.val from rfl,footprint_bit,D.gateValue _ _ ni,op,pars]
    all_goals cases l : D.value {K.numbered.classWire v} (chosen K g o) <;>
      cases r : D.value {K.numbered.classWire v} (chosen K g (!o)) <;> simp [l,r]
  · cases op : D.isOr g <;> simp [op,signals,footprint_outside K _ inside,Nat.testBit_or,Nat.testBit_and]

theorem input_footprint {w : Fin N} (iw : w ∈ D.input) (raw : footprint K w ≠ 0) :
    ∃ v : K.Class, w = K.numbered.classWire v ∧ footprint K w = 2^v.val := by
  obtain ⟨v,on⟩ := (footprint_ne K w).mp raw
  have e : w = K.numbered.classWire v := by simpa [D.inputValue _ _ iw] using on
  refine ⟨v,e,?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < (classes K.matching).length
  · let j : K.Class := ⟨i,h⟩
    change (footprint K w).testBit j.val = _
    rw [footprint_bit,D.inputValue _ _ iw]
    by_cases same : j = v
    · subst v
      simp [e,Nat.testBit_two_pow,j]
    · have diff : w ≠ K.numbered.classWire j := by
        intro wj
        exact same (K.numbered.classWire_injective (wj.symm.trans e))
      have neq : v.val ≠ i := fun vi => same (Fin.ext vi.symm)
      simp [diff,Nat.testBit_two_pow,neq,Ne.symm neq]
  · have ne : v.val ≠ i := by have := v.isLt; omega
    simp [footprint_outside K w h,Nat.testBit_two_pow,ne,Ne.symm ne]

theorem decode_signals (rs : List (Fin N × Bool)) (j : Fin rs.length) :
    decodeRow (encode K rs) j.val = signals K rs[j.val] := by
  have size : (encode K rs).length = (classes K.matching).length := by simp [encode]
  apply Prod.ext
  all_goals apply Nat.eq_of_testBit_eq; intro i; apply Bool.eq_iff_iff.mpr
  all_goals simp only [decodeRow,signals,rootMask_bit,size]
  · by_cases hi : i < (classes K.matching).length
    · let v : K.Class := ⟨i,hi⟩
      change (_ ∧ (((encode K rs).getD v.val []).getD j.val 0).testBit 0 = true) ↔
        (footprint K _).testBit v.val = true
      rw [encodeBit,footprint_bit,(label_bits K rs[j.val] v).1]
      simp [hi]
    · simp [hi,footprint_outside K _ hi]
  · by_cases hi : i < (classes K.matching).length
    · let v : K.Class := ⟨i,hi⟩
      change (_ ∧ (((encode K rs).getD v.val []).getD j.val 0).testBit 1 = true) ↔
        (footprint K _).testBit v.val = true
      rw [encodeBit,footprint_bit,(label_bits K rs[j.val] v).2.1]
      simp [hi]
    · simp [hi,footprint_outside K _ hi]

theorem roster_masks (rs : List (Fin N × Bool)) : maskRows (encode K rs) = rs.map (signals K) := by
  unfold maskRows
  rw [encodeHeight]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h : i < rs.length := by simpa using h1
    simpa using decode_signals K rs ⟨i,h⟩

theorem gate_membership {w : Fin N} (ni : w ∉ D.input) (o : Bool) :
    w ∈ producers K ↔ D.isOr w = false ∧ ((signals K (w,o)).1 ≠ 0 ∨ (signals K (w,o)).2 ≠ 0) := by
  obtain ⟨l,_,_,ps⟩ := chosen_spec K ni o
  have r : chosen K w (!o) ∈ D.parents w := by simp [ps]
  rw [producer_iff_touch]
  constructor
  · rintro ⟨v,op,p,par,h⟩
    refine ⟨op,?_⟩
    rw [ps,Finset.mem_insert,Finset.mem_singleton] at par
    rcases par with rfl | rfl
    · exact Or.inl ((footprint_ne K _).mpr ⟨v,h⟩)
    · exact Or.inr ((footprint_ne K _).mpr ⟨v,h⟩)
  · rintro ⟨op,h⟩
    rcases h with left | right
    · obtain ⟨v,on⟩ := (footprint_ne K _).mp left
      exact ⟨v,op,_,l,on⟩
    · obtain ⟨v,on⟩ := (footprint_ne K _).mp right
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
    · have off : w ∉ producers K := by intro p; exact (mem_filter.mp p).2.1 iw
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
  have uses : A.card ≤ (∑ w : Fin N, F w) + 1 := by
    have lt := Finset.sum_le_sum (s := A.erase S.output) (f := fun _ => 1) (g := D.outdeg)
      (fun w h => S.everyWireUsed w (ne_of_mem_erase h))
    have subset := sum_le_sum_of_subset (f := D.outdeg) (erase_subset S.output A)
    have count : (∑ w ∈ A, D.outdeg w) = ∑ w : Fin N, F w := sum_uses D.parents A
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
    · rintro ⟨p,h,rfl⟩
      obtain ⟨pr,on⟩ := List.mem_filter.mp h
      exact ⟨R.producers p pr,(orient p) ▸ on⟩
    · rintro ⟨pr,on⟩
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
theorem actual_decomposition (R : Roster K qs) (cap : S.excess ≤ 6) :
    let n := (classes K.matching).length
    let rows := maskRows (encode K (R.first ++ R.more))
    let seeds := (maskSeeds n rows).toFinset
    ∃ U : Finset Nat, (maskNeeds n rows).toFinset ⊆ U ∧
      rows.length + rows.countP twoLive + U.card ≤ 6+n ∧
      ∀ w ∈ U, ∃ a ∈ seeds ∪ U, ∃ b ∈ seeds ∪ U, a<w ∧ b<w ∧ a ||| b = w := by
  classical
  let n := (classes K.matching).length
  let rs := R.first ++ R.more
  let rows := maskRows (encode K rs)
  let seeds := (maskSeeds n rows).toFinset
  let V := (univ : Finset (Fin N)).image (footprint K)
  let U := V \ seeds
  have before (w : Fin N) : footprint K w ∈ seeds ∪ U := by
    by_cases hit : footprint K w ∈ seeds
    · exact mem_union_left _ hit
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ w),hit⟩)
  have prodSeed {g : Fin N} (p : g ∈ producers K) : footprint K g ∈ seeds := by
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
    exact List.mem_map.mpr ⟨_,gw,out.symm⟩
  have generation (w : Nat) (hw : w ∈ U) :
      ∃ g ∈ strictGates K, footprint K g = w ∧
      ∃ a ∈ seeds ∪ U, ∃ b ∈ seeds ∪ U, a<w ∧ b<w ∧ a ||| b=w := by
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
    have nonprod : g ∉ producers K := fun p => off (eq ▸ prodSeed p)
    have a := (chosen_spec K ni false)
    let l := chosen K g false
    let r := chosen K g true
    have left : l ∈ D.parents g := a.1
    have right : r ∈ D.parents g := by simp [a.2.2.2,r]
    have diff {p : Fin N} (read : p ∈ D.parents g) : footprint K p ≠ w := by
      intro h
      have bound := occursAt.min'_le p (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact (not_lt_of_ge bound) (D.earlier read)
    have val := footprint_gate K ni false
    change footprint K g = if D.isOr g then footprint K l ||| footprint K r else footprint K l &&& footprint K r at val
    have op : D.isOr g = true := by
      cases h : D.isOr g
      · have ns := (gate_membership K ni false).not.mp nonprod
        simp only [h,true_and,not_or,ne_eq,not_not] at ns
        change footprint K l = 0 ∧ footprint K r = 0 at ns
        simp [h,ns.1,ns.2,eq,nz] at val
      · rfl
    rw [op,if_pos rfl,eq] at val
    have live : g ∈ strictGates K := mem_filter.mpr ⟨mem_univ _,ni,op,
      (by change footprint K l ≠ footprint K g; rw [eq]; exact diff left),
      (by change footprint K r ≠ footprint K g; rw [eq]; exact diff right)⟩
    refine ⟨g,live,eq,_,before l,_,before r,?_,?_,val.symm⟩
    · rw [val]
      exact lt_of_le_of_ne Nat.left_le_or (fun e => diff left (e.trans val.symm))
    · rw [val]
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
  refine ⟨U,?_,by change rows.length + rows.countP twoLive + U.card ≤ 6+n; dsimp [n]; omega,?_⟩
  · intro w hw
    obtain ⟨mw,hno⟩ := List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hw))
    obtain ⟨p,pr,h⟩ := List.mem_flatMap.mp mw
    obtain ⟨slot,mr,rfl⟩ := List.mem_map.mp (show p ∈ rs.map (signals K) by simpa only [rows,roster_masks] using pr)
    have av : w ∈ V := by
      rcases List.mem_cons.mp h with e|h
      · exact mem_image.mpr ⟨chosen K slot.1 slot.2,mem_univ _,e.symm⟩
      · have e := List.mem_singleton.mp h
        exact mem_image.mpr ⟨chosen K slot.1 (!slot.2),mem_univ _,e.symm⟩
    refine mem_sdiff.mpr ⟨av,?_⟩
    intro hit
    have yes := List.contains_iff_mem.mpr (List.mem_toFinset.mp hit)
    change (!(maskSeeds n rows).contains w) = true at hno
    change (maskSeeds n rows).contains w = true at yes
    rw [yes] at hno
    contradiction
  · intro w hw
    obtain ⟨_,_,_,out⟩ := generation w hw
    exact out

theorem mass_ok (R : Roster K qs) (cap : S.excess ≤ 6) :
    massReplay 6 (classes K.matching).length (encode K (R.first ++ R.more)) = true := by
  classical
  obtain ⟨U,sub,bound,joins⟩ := actual_decomposition K R cap
  let rows := maskRows (encode K (R.first ++ R.more))
  let n := (classes K.matching).length
  let need := maskNeeds n rows
  have nd : need.Nodup := List.nodup_dedup _
  have small := card_le_card sub
  change need.toFinset.card ≤ U.card at small
  rw [List.toFinset_card_of_nodup nd] at small
  change rows.length + rows.countP twoLive + U.card ≤ 6+n at bound
  unfold massReplay
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    change rows.length + rows.countP twoLive + need.length ≤ 6+n
    omega
  · split
    · apply feasible_sound _ U _ _ joins _ need nd sub
      change U.card ≤ 6+n-(rows.length+rows.countP twoLive)
      omega
    · rfl

theorem roster_support (R : Roster K qs) (bound : S.excess ≤ 6) (good : clear K qs) :
    ∃ fam ∈ allSupports K.matching K.numbered.unbranchMask (actualArcs K) qs,
      (chronological K).Perm fam := by
  let rs := R.first ++ R.more
  refine ⟨Target.Producer.physical K.matching (encode K rs),?_,?_⟩
  · unfold clear rowTerms rowCaps at good
    unfold allSupports
    simp only [good,Bool.false_eq_true,ite_false]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨roster_completed K R bound,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨shared_columns_ok K R bound,touch_columns_ok K R bound⟩,mass_ok K R bound⟩⟩,rfl⟩
  · have pr := encodePhysical K rs R.producers
    have pg := R.sameGates.map (pairWord K)
    simp only [List.map_map] at pg
    exact ((List.reverse_perm _).trans pg.symm).trans pr.symm
theorem roster_exhibits {cap : S.excess ≤ 6} (R : Roster K qs) (identified : Identified (exactModel K cap) qs) :
    ∃ fam ∈ allSupports K.matching K.numbered.unbranchMask (actualArcs K) qs,
      (chronological K).Perm fam := by
  apply roster_support K R cap
  unfold clear rowTerms rowCaps
  rw [conflictsClear K identified,fullBudgetGuard K cap R]
  rfl
end Target.Producer

open Group4.Fanout Group4.CutCheck Group4.Finite
open Target ProducerOrder

namespace ProducerOrder

def starts (p : Nat) (a : Pair) := a.1.testBit p && a.2.testBit p

def distinguishes (p n : Nat) (a : Pair) :=
  (a.1.testBit p && !a.1.testBit n) || (a.2.testBit p && !a.2.testBit n)

private theorem appears {rs : List Pair} (p n : Nat) (off : ∀ a ∈ rs, starts p a = false) :
    (survey p n rs).1 = false := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    rw [survey]
    have h := off a (by simp)
    exact Bool.or_eq_false_iff.mpr ⟨ih (fun b hb => off b (by simp [hb])),h⟩

private theorem keeps {rs : List Pair} (p n : Nat) (off : ∀ a ∈ rs, distinguishes p n a = false) :
    (survey p n rs).2 = true := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    rw [survey]
    have h := off a (by simp)
    have old := ih (fun b hb => off b (by simp [hb]))
    simp only [distinguishes,Bool.or_eq_false_iff,Bool.and_eq_false_imp,Bool.not_eq_false'] at h
    have sideA : (!a.1.testBit p || a.1.testBit n) = true := by
      cases e : a.1.testBit p <;> simp [e,h.1]
    have sideB : (!a.2.testBit p || a.2.testBit n) = true := by
      cases e : a.2.testBit p <;> simp [e,h.2]
    simp [sideA,sideB,old]

def potential (rs : List Pair) : Bool :=
  (List.range 36).all fun p => !table.testBit p || (rs.any (starts p) &&
    (List.range 36).all fun n => table.testBit n || rs.any (distinguishes p n))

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
        apply Bool.eq_false_iff.mpr
        intro on
        exact no (List.any_eq_true.mpr ⟨a,physical a ha,on⟩)
      have zero := (survey_sound generated p 0).1 (appears p 0 allOff)
      exact Bool.false_ne_true ((final.zeroAt zero).symm.trans yes)
    · apply List.all_eq_true.mpr
      intro n _
      by_cases nz : table.testBit n = true
      · simp [nz]
      · simp only [Bool.eq_false_iff.mpr nz,Bool.false_or]
        by_contra! no
        have allOff (a : Pair) (ha : a ∈ (ProducerWire.chronological K).reverse) :
            distinguishes p n a = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact no (List.any_eq_true.mpr ⟨a,physical a ha,on⟩)
        exact nz (final.monoAt ((survey_sound generated p n).2 (keeps p n allOff)) yes)
  · simp [Bool.eq_false_iff.mpr yes]

end ProducerOrder

namespace Target.Producer
open Group4 Group4.Finite Group4.CutCheck Group4.Fanout Target
def touched (m : Matching) (qs : List Cut) : Bool :=
  qs.all fun c => (List.range (classes m).length).any fun v => Group4.CutCheck.touches v c

set_option maxHeartbeats 1000000 in
private theorem physical_feasible {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (bound : S.excess ≤ 6) :
    Feasible (exactModel K bound)
      (rootCuts (classes K.matching).length (forcedGraph K.matching true)
        (forcedGraph K.matching false) K.numbered.unbranchMask) := by
  let rep := K.numbered.classWire
  let neighbor (v : K.Class) := hasNeighbor K bound v
  let G := forcedGraph K.matching true
  let Z := forcedGraph K.matching false
  have on (a b : K.Class) (h : rootEdge G a.val b.val = true) : S.Adj (rep a) (rep b) :=
    (K.numbered.graph_bit a b).mp (K.forced_arc_correct (label := true) (v := a) (w := b) h)
  have off (a b : K.Class) (h : rootEdge Z a.val b.val = true) : ¬ S.Adj (rep a) (rep b) := by
    intro e
    have y := (K.numbered.graph_bit a b).mpr e
    rw [K.forced_arc_correct (label := false) (v := a) (w := b) h] at y
    contradiction
  have weak := rootCuts_feasible S rep K.numbered.classWire_raw K.numbered.classWire_end_injective
    neighbor G Z K.numbered.unbranchMask 6 on off K.numbered.unbranch_mask_bit bound
  intro c mem
  obtain ⟨bare,code,p⟩ := weak c mem
  exact ⟨bare,code,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩

private def familyListed (_ : List ProducerOrder.Pair) : Bool := false

end Target.Producer

namespace Target.Producer.BitBox
open Group4 Group4.CutCheck Group4.Finite Target ProducerOrder

abbrev BitBox := List (List Nat)
abbrev Mat := List (List Nat)

def packCol : List Nat → Nat
  | [] => 0
  | x :: xs => (x &&& 3) ||| (packCol xs <<< 2)

def unpackCol (k w : Nat) : List Nat :=
  (List.range k).map fun j => (w >>> (2 * j)) &&& 3

def expandRow (a1 a2 a3 : Bool) (r1 : List Nat) : List Nat :=
  r1.flatMap fun w =>
    let w2 := w <<< 2
    (if a1 then [w2 ||| 1] else []) ++
    (if a2 then [w2 ||| 2] else []) ++
    (if a3 then [w2 ||| 3] else [])

def columnBits (v : Nat) : List Constraint → Nat → List Nat
  | [], _ => [0]
  | c :: more, k =>
    let r0 := if allows c v 0 then (columnBits v more k).map (· <<< 2) else []
    if k == 0 then r0
    else
      let a1 := allows c v 1
      let a2 := allows c v 2
      let a3 := allows c v 3
      if !(a1 || a2 || a3) then r0
      else r0 ++ expandRow a1 a2 a3 (columnBits v more (k - 1))

def choicesBits (rows : List Constraint) (caps : List (Nat × Nat)) : BitBox :=
  caps.map fun vk => columnBits vk.1 rows vk.2

def FitsBits (box : BitBox) (mat : Mat) : Prop :=
  List.Forall₂ (fun dom col => packCol col ∈ dom) box mat

def ValidMat (n k : Nat) (mat : Mat) : Prop :=
  mat.length = n ∧ ∀ col ∈ mat, col.length = k ∧ ∀ x ∈ col, x < 4

def evenMask : Nat → Nat
  | 0 => 0
  | k + 1 => 1 ||| (evenMask k <<< 2)

def domHi (dom : List Nat) : Nat := dom.foldl (· ||| ·) 0

def domLo : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl (· &&& ·) x

def subBits (a b : Nat) : Bool := (a &&& b) == a

def popEv : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => (m &&& 1) + popEv k (m >>> 2)

def pureMask (ev x : Nat) : Nat := (x ^^^ (x >>> 1)) &&& ev

def usedMask (ev x : Nat) : Nat := (x ||| (x >>> 1)) &&& ev

def purePairBits (ev x : Nat) : Nat :=
  let pm := pureMask ev x
  x &&& (pm ||| (pm <<< 1))

def rowVertex (m : Matching) (sample : Nat) := Finite.locate (classes m) (sample / 6)
def colVertex (m : Matching) (sample : Nat) := Finite.locate (classes m) (6 + sample % 6)

def fastTags : List (Nat × Nat) := [(10,8),(12,24)]

def fastPairs (m : Matching) : List (Nat × Nat × Nat × Nat) :=
  fastTags.filterMap fun (p, q) =>
    if decide (p < 36) && decide (q < 36) && table.testBit p && !table.testBit q then
      some (rowVertex m p, colVertex m p, rowVertex m q, colVertex m q)
    else none

structure Scene where
  m : Matching
  u : Nat
  arcs : Arcs
  n : Nat
  k : Nat
  ev : Nat
  fullMask : Nat
  caps : List Nat
  fast : List (Nat × Nat × Nat × Nat)
  groups : List (List Nat)

def clean (box : BitBox) : Bool := box.all fun d => !d.isEmpty

def arcStep (arcs : Arcs) (box : BitBox) : BitBox :=
  let los := box.map domLo
  let his := box.map domHi
  let n := box.length
  (List.range n).map fun v =>
    let dom := box.getD v []
    let hiMask := arcs.foldl (fun acc (a, b) =>
      if decide (a < n) && (b == v) then acc &&& his.getD a acc else acc) (his.getD v 0)
    let loMask := arcs.foldl (fun acc (a, b) =>
      if decide (b < n) && (a == v) then acc ||| los.getD b 0 else acc) 0
    dom.filter fun x => subBits x hiMask && subBits loMask x

def boxLen (box : BitBox) : Nat :=
  box.foldl (fun acc d => acc + d.length) 0

def arcPropagate (arcs : Arcs) : Nat → BitBox → BitBox
  | 0, box => box
  | fuel + 1, box =>
    if arcs.isEmpty || !clean box then box
    else
      let box' := arcStep arcs box
      if boxLen box' == boxLen box then box else arcPropagate arcs fuel box'

def deadRows (ev : Nat) (his : List Nat) : Bool :=
  let allHi := his.foldl (· ||| ·) 0
  (((allHi ||| (allHi >>> 1)) &&& ev) != ev)

def groupSharedFail (s : Scene) (box : BitBox) (g : List Nat) : Bool :=
  let sats := g.filterMap fun v =>
    match box.getD v [] with
    | [x] => if s.caps.getD v 0 ≤ popEv s.k (pureMask s.ev x) then some x else none
    | _ => none
  if sats.isEmpty then false
  else
    let cp := sats.foldl (fun acc x => acc &&& purePairBits s.ev x) s.fullMask
    let rowsOk := (cp ||| (cp >>> 1)) &&& s.ev
    (rowsOk &&& (rowsOk - 1)) == 0

def groupTouchFail (s : Scene) (box : BitBox) (g : List Nat) : Bool :=
  let sats := g.filterMap fun v =>
    match box.getD v [] with
    | [x] => if s.caps.getD v 0 ≤ popEv s.k (usedMask s.ev x) then some x else none
    | _ => none
  if sats.isEmpty then false
  else
    let ct := sats.foldl (fun acc x => acc &&& (x &&& s.fullMask)) s.fullMask
    (ct &&& (ct - 1)) == 0

def deadGroups (s : Scene) (box : BitBox) : Bool :=
  s.groups.any fun g => groupSharedFail s box g || groupTouchFail s box g

def deadSepFast (pairs : List (Nat × Nat × Nat × Nat)) (los his : List Nat) : Bool :=
  pairs.any fun (a, b, x, y) =>
    let avail := (if a != x && a != y then his.getD a 0 else 0) |||
                 (if b != x && b != y then his.getD b 0 else 0)
    let fxy := los.getD x 0 ||| los.getD y 0
    (avail &&& fxy) == avail

def pickSplit (box : BitBox) : Option Nat :=
  let rec go (i : Nat) (best : Option (Nat × Nat)) : BitBox → Option Nat
    | [] => best.map Prod.fst
    | d :: rest =>
      let len := d.length
      let best' :=
        if 1 < len then
          match best with
          | none => some (i, len)
          | some (_, bl) => if len < bl then some (i, len) else best
        else best
      go (i + 1) best' rest
  go 0 none box

def leafCheck (s : Scene) (box : BitBox) : Bool :=
  let mat := box.map fun d => unpackCol s.k (d.headD 0)
  !ProducerOrder.potential (physical s.m mat) || !massReplay 6 s.n mat ||
    familyListed (physical s.m mat)

def test (s : Scene) : Nat → BitBox → Bool
  | 0, _ => false
  | fuel + 1, box =>
    if !clean box then true else
    let box := arcPropagate s.arcs 1 box
    if !clean box then true else
    if deadGroups s box then true else
    let his := box.map domHi
    if deadRows s.ev his then true else
    let los := box.map domLo
    if deadSepFast s.fast los his then true else
    match pickSplit box with
    | none => leafCheck s box
    | some v =>
      (box.getD v []).all fun x => test s fuel (box.set v [x])

def verify (m : Matching) (u : Nat) (arcs : Arcs) (cuts : List Cut) : Bool :=
  let n := (classes m).length
  let tags := cuts.map (term n arcs)
  let caps := (List.range n).map fun v => (v, actualCap n u arcs v)
  if tags.any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
    caps.any (fun (v, c) => demand tags v > c) then true
  else
    let surplus := (caps.map (fun (v, c) => c - demand tags v)).sum
    let capsList := (List.range n).map (actualCap n u arcs)
    let fast := fastPairs m
    let groups := (List.range (n + 1)).map fun s =>
      (List.range n).filter fun v => !u.testBit v && supportedSource n u arcs v s
    (List.range (surplus + 1)).all fun extra =>
      let rs := tags ++ List.replicate extra Constraint.empty
      let k := rs.length
      let ev := evenMask k
      let scene : Scene := ⟨m, u, arcs, n, k, ev, ev ||| (ev <<< 1), capsList, fast, groups⟩
      test scene (n + 1) (choicesBits rs caps)

private theorem testBit_and3_lt2 (x b : Nat) (hb : b < 2) :
    (x &&& 3).testBit b = x.testBit b := by
  rw [Nat.testBit_and]
  have h3 : (3 : Nat).testBit b = true := by
    match b, hb with
    | 0, _ => rfl
    | 1, _ => rfl
  simp [h3]

private theorem testBit_and3_ge2 (x i : Nat) (hi : 2 ≤ i) :
    (x &&& 3).testBit i = false := by
  rw [Nat.testBit_and]
  have h3 : (3 : Nat).testBit i = false := by
    apply Nat.testBit_lt_two_pow
    have h4 : 4 ≤ 2 ^ i := by
      calc (4 : Nat) = 2 ^ 2 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    omega
  simp [h3]

private theorem testBit_shiftLeft2 (y i : Nat) :
    (y <<< 2).testBit i = if i < 2 then false else y.testBit (i - 2) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : i < 2
  · have h' : ¬ (2 ≤ i) := by omega
    simp [h, h']
  · have h' : 2 ≤ i := by omega
    simp [h, h']

private theorem packCol_testBit (col : List Nat) (j b : Nat) (hb : b < 2) :
    (packCol col).testBit (2 * j + b) = (col.getD j 0).testBit b := by
  induction col generalizing j with
  | nil => simp [packCol]
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [packCol, Nat.mul_zero, Nat.zero_add, Nat.testBit_or,
        testBit_and3_lt2 x b hb, testBit_shiftLeft2, hb, ite_true, Bool.or_false,
        List.getD_cons_zero]
    | succ j =>
      have hge : 2 ≤ 2 * (j + 1) + b := by omega
      have hlt : ¬ (2 * (j + 1) + b < 2) := by omega
      have hsub : 2 * (j + 1) + b - 2 = 2 * j + b := by omega
      simp only [packCol, Nat.testBit_or, testBit_and3_ge2 x _ hge,
        testBit_shiftLeft2, hlt, ite_false, hsub, Bool.false_or, List.getD_cons_succ]
      exact ih j

private theorem packCol_testBit_any (col : List Nat) (i : Nat) :
    (packCol col).testBit i = (col.getD (i / 2) 0).testBit (i % 2) := by
  have hdiv : 2 * (i / 2) + i % 2 = i := Nat.div_add_mod i 2
  have hmod : i % 2 < 2 := Nat.mod_lt i (by decide)
  conv_lhs => rw [← hdiv]
  exact packCol_testBit col (i / 2) (i % 2) hmod

private theorem testBit_lt4_eq {x y : Nat} (hx : x < 4) (hy : y < 4)
    (h0 : x.testBit 0 = y.testBit 0) (h1 : x.testBit 1 = y.testBit 1) : x = y := by
  match x, hx, y, hy with
  | 0, _, 0, _ => rfl
  | 1, _, 1, _ => rfl
  | 2, _, 2, _ => rfl
  | 3, _, 3, _ => rfl
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => first | (exfalso; revert h0; decide) | (exfalso; revert h1; decide)

private theorem unpack_entry (col : List Nat) (j : Nat) (hsmall : col.getD j 0 < 4) :
    ((packCol col >>> (2 * j)) &&& 3) = col.getD j 0 := by
  have hlt : ((packCol col >>> (2 * j)) &&& 3) < 4 := by
    have : ((packCol col >>> (2 * j)) &&& 3) ≤ 3 := Nat.and_le_right
    omega
  apply testBit_lt4_eq hlt hsmall
  · rw [testBit_and3_lt2 _ 0 (by decide), Nat.testBit_shiftRight]
    simpa using packCol_testBit col j 0 (by decide)
  · rw [testBit_and3_lt2 _ 1 (by decide), Nat.testBit_shiftRight]
    simpa using packCol_testBit col j 1 (by decide)

private theorem unpackCol_packCol {k : Nat} {col : List Nat}
    (hlen : col.length = k) (hsmall : ∀ x ∈ col, x < 4) :
    unpackCol k (packCol col) = col := by
  apply List.ext_getElem
  · simp [unpackCol, hlen]
  · intro j h1 h2
    simp only [unpackCol, List.getElem_map, List.getElem_range]
    have hget : col.getD j 0 = col[j] := List.getD_eq_getElem col 0 h2
    have hs : col.getD j 0 < 4 := hget ▸ hsmall col[j] (List.getElem_mem h2)
    rw [unpack_entry col j hs, hget]

private theorem column_valid {v : Nat} {rows : List Constraint} {k : Nat} {col : List Nat}
    (h : col ∈ column v rows k) : col.length = rows.length ∧ ∀ x ∈ col, x < 4 := by
  induction rows generalizing k col with
  | nil =>
    simp only [column, List.mem_singleton] at h
    subst h
    exact ⟨rfl, fun _ hm => nomatch hm⟩
  | cons c more ih =>
    simp only [column, List.mem_flatMap] at h
    obtain ⟨x, hx, hrest⟩ := h
    have hx4 : x < 4 := List.mem_range.mp hx
    split at hrest
    · obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp hrest
      obtain ⟨hlen, hsm⟩ := ih hcs
      refine ⟨by simp [hlen], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx4
      · exact hsm y hy'
    · contradiction

private theorem packCol_mem_columnBits {v : Nat} {rows : List Constraint} {k : Nat} {col : List Nat}
    (h : col ∈ column v rows k) : packCol col ∈ columnBits v rows k := by
  induction rows generalizing k col with
  | nil =>
    simp only [column, List.mem_singleton] at h
    subst h
    simp [packCol, columnBits]
  | cons c more ih =>
    simp only [column, List.mem_flatMap] at h
    obtain ⟨x, hx, hrest⟩ := h
    have hx4 : x < 4 := List.mem_range.mp hx
    split at hrest
    · rename_i cond
      obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp hrest
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at cond
      obtain ⟨hallow, hxk⟩ := cond
      have ihc := ih hcs
      unfold columnBits
      match x, hx4 with
      | 0, _ =>
        have hpack : packCol (0 :: cs) = packCol cs <<< 2 := by
          simp [packCol]
        rw [hpack]
        have hm : packCol cs <<< 2 ∈ (columnBits v more k).map (· <<< 2) :=
          List.mem_map.mpr ⟨packCol cs, by simpa using ihc, rfl⟩
        by_cases hk0 : k == 0
        · simp [hallow, hk0, hm]
        · by_cases h123 : allows c v 1 || allows c v 2 || allows c v 3
          · simp [hallow, hk0, h123, hm]
          · simp [hallow, hk0, h123, hm]
      | 1, _ =>
        have hkpos : 0 < k := by rcases hxk with h0 | hpos; exact absurd h0 (by decide); exact hpos
        have hk0 : (k == 0) = false := beq_false_of_ne (by omega)
        have hpack : packCol (1 :: cs) = (packCol cs <<< 2) ||| 1 := by
          simp [packCol, Nat.or_comm]
        rw [hpack]
        have hm : (packCol cs <<< 2) ||| 1 ∈ expandRow true (allows c v 2) (allows c v 3) (columnBits v more (k - 1)) :=
          List.mem_flatMap.mpr ⟨packCol cs, by simpa using ihc, by simp⟩
        simp only [hallow, hk0, Bool.true_or, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_append]
        exact Or.inr hm
      | 2, _ =>
        have hkpos : 0 < k := by rcases hxk with h0 | hpos; exact absurd h0 (by decide); exact hpos
        have hk0 : (k == 0) = false := beq_false_of_ne (by omega)
        have hpack : packCol (2 :: cs) = (packCol cs <<< 2) ||| 2 := by
          simp [packCol, Nat.or_comm]
        rw [hpack]
        have hm : (packCol cs <<< 2) ||| 2 ∈ expandRow (allows c v 1) true (allows c v 3) (columnBits v more (k - 1)) :=
          List.mem_flatMap.mpr ⟨packCol cs, by simpa using ihc, by simp⟩
        simp only [hallow, hk0, Bool.or_true, Bool.true_or, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_append]
        exact Or.inr hm
      | 3, _ =>
        have hkpos : 0 < k := by rcases hxk with h0 | hpos; exact absurd h0 (by decide); exact hpos
        have hk0 : (k == 0) = false := beq_false_of_ne (by omega)
        have hpack : packCol (3 :: cs) = (packCol cs <<< 2) ||| 3 := by
          simp [packCol, Nat.or_comm]
        rw [hpack]
        have hm : (packCol cs <<< 2) ||| 3 ∈ expandRow (allows c v 1) (allows c v 2) true (columnBits v more (k - 1)) :=
          List.mem_flatMap.mpr ⟨packCol cs, by simpa using ihc, by simp⟩
        simp only [hallow, hk0, Bool.or_true, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_append]
        exact Or.inr hm
    · contradiction

private theorem allColumns_valid {rows : List Constraint} {caps : List (Nat × Nat)} {mat : Mat}
    (h : mat ∈ allColumns rows caps) : ValidMat caps.length rows.length mat := by
  induction caps generalizing mat with
  | nil =>
    simp only [allColumns, List.mem_singleton] at h
    subst h
    exact ⟨rfl, fun _ hm => nomatch hm⟩
  | cons vk rest ih =>
    obtain ⟨c, hc, hrest⟩ := List.mem_flatMap.mp h
    obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp hrest
    obtain ⟨hlen, hsm⟩ := ih hcs
    refine ⟨by simp [hlen], fun col hcol => ?_⟩
    rcases List.mem_cons.mp hcol with rfl | hcol'
    · exact column_valid hc
    · exact hsm col hcol'

private theorem fitsChoicesBits {rows : List Constraint} {caps : List (Nat × Nat)} {mat : Mat}
    (h : mat ∈ allColumns rows caps) : FitsBits (choicesBits rows caps) mat := by
  induction caps generalizing mat with
  | nil =>
    simp only [allColumns, List.mem_singleton] at h
    subst h
    exact .nil
  | cons vk rest ih =>
    obtain ⟨c, hc, hrest⟩ := List.mem_flatMap.mp h
    obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp hrest
    exact .cons (packCol_mem_columnBits hc) (ih hcs)

private theorem subBits_iff (a b : Nat) :
    subBits a b = true ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  unfold subBits
  rw [beq_iff_eq]
  constructor
  · intro h i ha
    have := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_and, ha, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases ha : a.testBit i
    · simp
    · simp [h i ha]

private theorem foldl_or_testBit (acc : Nat) (xs : List Nat) (i : Nat) :
    (xs.foldl (· ||| ·) acc).testBit i = (acc.testBit i || xs.any fun x => x.testBit i) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

private theorem foldl_and_testBit (acc : Nat) (xs : List Nat) (i : Nat) :
    (xs.foldl (· &&& ·) acc).testBit i = (acc.testBit i && xs.all fun x => x.testBit i) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_and, List.all_cons, Bool.and_assoc]

private theorem mem_domHi {dom : List Nat} {x i : Nat} (hx : x ∈ dom) (hb : x.testBit i = true) :
    (domHi dom).testBit i = true := by
  unfold domHi
  rw [foldl_or_testBit]
  exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨x, hx, hb⟩))

private theorem mem_domLo {dom : List Nat} {x i : Nat} (hx : x ∈ dom) (hb : (domLo dom).testBit i = true) :
    x.testBit i = true := by
  cases dom with
  | nil => contradiction
  | cons y ys =>
    simp only [domLo, foldl_and_testBit, Bool.and_eq_true, List.all_eq_true] at hb
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hb.1
    · exact hb.2 x hx'

private theorem fits_getD {box : BitBox} {mat : Mat} (fits : FitsBits box mat) (v : Nat)
    (hv : v < box.length) : packCol (mat.getD v []) ∈ box.getD v [] := by
  have hm : v < mat.length := fits.length_eq ▸ hv
  rw [List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ hv]
  exact fits.get hv hm

private theorem fits_hi_bit {box : BitBox} {mat : Mat} (fits : FitsBits box mat) (v i : Nat)
    (hb : (packCol (mat.getD v [])).testBit i = true) :
    ((box.map domHi).getD v 0).testBit i = true := by
  by_cases hv : v < box.length
  · have hm : v < (box.map domHi).length := by simp [hv]
    rw [List.getD_eq_getElem _ _ hm, List.getElem_map]
    have hmem : packCol (mat.getD v []) ∈ box[v] := by
      have := fits_getD fits v hv
      rwa [List.getD_eq_getElem _ _ hv] at this
    exact mem_domHi hmem hb
  · have hm : ¬ v < mat.length := fits.length_eq ▸ hv
    rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hm)] at hb
    simp [packCol] at hb

private theorem fits_lo_bit {box : BitBox} {mat : Mat} (fits : FitsBits box mat) (v i : Nat)
    (hb : ((box.map domLo).getD v 0).testBit i = true) :
    (packCol (mat.getD v [])).testBit i = true := by
  by_cases hv : v < box.length
  · have hm : v < (box.map domLo).length := by simp [hv]
    rw [List.getD_eq_getElem _ _ hm, List.getElem_map] at hb
    have hmem : packCol (mat.getD v []) ∈ box[v] := by
      have := fits_getD fits v hv
      rwa [List.getD_eq_getElem _ _ hv] at this
    exact mem_domLo hmem hb
  · have hm : ¬ v < (box.map domLo).length := by simp [hv]
    rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hm)] at hb
    simp at hb

private theorem clean_of_fits {box : BitBox} {mat : Mat} (fits : FitsBits box mat) :
    clean box = true := by
  induction fits with
  | nil => rfl
  | @cons d c ds cs hmem _ ih =>
    have hne : d.isEmpty = false := by cases d <;> simp_all
    simpa [clean, hne] using ih

private theorem arc_packCol_sub {colA colB : List Nat}
    (hlen : colB.length = colA.length)
    (hArc : (colB.zip colA).all (fun (x, y) => x &&& y == x) = true) :
    subBits (packCol colB) (packCol colA) = true := by
  rw [subBits_iff]
  intro i hb
  rw [packCol_testBit_any] at hb ⊢
  set j := i / 2
  set r := i % 2
  by_cases hj : j < colB.length
  · have hjA : j < colA.length := hlen ▸ hj
    have hz : j < (colB.zip colA).length := by simp [hj, hjA]
    have hpair : (colB[j], colA[j]) ∈ colB.zip colA := by
      have : (colB.zip colA)[j] = (colB[j], colA[j]) := List.getElem_zip
      rw [← this]
      exact List.getElem_mem hz
    have hok := List.all_eq_true.mp hArc (colB[j], colA[j]) hpair
    simp only [beq_iff_eq] at hok
    rw [List.getD_eq_getElem _ _ hj] at hb
    rw [List.getD_eq_getElem _ _ hjA]
    have ht := congrArg (fun n => n.testBit r) hok
    rw [Nat.testBit_and, hb, Bool.true_and] at ht
    exact ht
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hj)] at hb
    simp at hb

private theorem forall₂_of_getElem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length)
    (h : ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), R xs[i] ys[i]) :
    List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      refine .cons (h 0 (by simp) (by simp)) (ih (by simpa using hlen) ?_)
      intro i h1 h2
      exact h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)

private theorem fits_arcStep {n k : Nat} {arcs : Arcs} {box : BitBox} {mat : Mat}
    (hval : ValidMat n k mat) (fits : FitsBits box mat) (ar : allowedArcs arcs mat = true) :
    FitsBits (arcStep arcs box) mat := by
  have hlen : box.length = mat.length := fits.length_eq
  unfold arcStep
  dsimp only
  apply forall₂_of_getElem (by simp [hlen])
  intro v h1 h2
  have hv : v < box.length := hlen.symm ▸ h2
  simp only [List.getElem_map, List.getElem_range, List.mem_filter]
  have hmem : packCol mat[v] ∈ box.getD v [] := by
    have := fits_getD fits v hv
    rwa [List.getD_eq_getElem _ _ h2] at this
  refine ⟨hmem, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
  · rw [subBits_iff]
    intro i hi
    have hinit : ((box.map domHi).getD v 0).testBit i = true := by
      apply fits_hi_bit fits v i
      rwa [List.getD_eq_getElem _ _ h2]
    suffices hfold : ∀ (as : Arcs) (acc : Nat),
        (∀ p ∈ as, p ∈ arcs) → acc.testBit i = true →
        (as.foldl (fun acc (a, b) =>
          if decide (a < box.length) && (b == v) then acc &&& (box.map domHi).getD a acc else acc) acc).testBit i = true by
      exact hfold arcs _ (fun _ hp => hp) hinit
    intro as
    induction as with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hsub hacc
      rcases p with ⟨a, b⟩
      apply ih _ (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
      dsimp only
      split
      · rename_i cond
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cond
        obtain ⟨ha_lt, hbv⟩ := cond
        have ha_m : a < mat.length := hlen ▸ ha_lt
        rw [Nat.testBit_and, hacc, Bool.true_and]
        have hsubAB : subBits (packCol mat[v]) (packCol mat[a]) = true := by
          have har_mem : (a, v) ∈ arcs := hbv ▸ hsub (a, b) (List.mem_cons_self ..)
          have har := List.all_eq_true.mp ar (a, v) har_mem
          dsimp only at har
          rw [List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ ha_m] at har
          have hlv : mat[v].length = k := (hval.2 mat[v] (List.getElem_mem h2)).1
          have hla : mat[a].length = k := (hval.2 mat[a] (List.getElem_mem ha_m)).1
          exact arc_packCol_sub (hlv.trans hla.symm) har
        have hbitA : (packCol mat[a]).testBit i = true := (subBits_iff _ _).mp hsubAB i hi
        have hbitHi := fits_hi_bit fits a i (by rwa [List.getD_eq_getElem _ _ ha_m])
        have ha_hi : a < (box.map domHi).length := by simp [ha_lt]
        rwa [List.getD_eq_getElem _ _ ha_hi, ← List.getD_eq_getElem (box.map domHi) 0 ha_hi]
      · exact hacc
  · rw [subBits_iff]
    intro i hi
    suffices hfold : ∀ (as : Arcs) (acc : Nat),
        (∀ p ∈ as, p ∈ arcs) →
        (acc.testBit i = true → (packCol mat[v]).testBit i = true) →
        ((as.foldl (fun acc (a, b) =>
          if decide (b < box.length) && (a == v) then acc ||| (box.map domLo).getD b 0 else acc) acc).testBit i = true →
          (packCol mat[v]).testBit i = true) by
      exact hfold arcs 0 (fun _ hp => hp) (fun h0 => by simp at h0) hi
    intro as
    induction as with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hsub hacc
      rcases p with ⟨a, b⟩
      apply ih _ (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
      intro hbit
      dsimp only at hbit
      split at hbit
      · rename_i cond
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cond
        obtain ⟨hb_lt, hav⟩ := cond
        have hb_m : b < mat.length := hlen ▸ hb_lt
        rw [Nat.testBit_or, Bool.or_eq_true] at hbit
        rcases hbit with h1 | hlo
        · exact hacc h1
        · have hbitB : (packCol mat[b]).testBit i = true := by
            have := fits_lo_bit fits b i hlo
            rwa [List.getD_eq_getElem _ _ hb_m] at this
          have hsubBA : subBits (packCol mat[b]) (packCol mat[v]) = true := by
            have har_mem : (v, b) ∈ arcs := hav ▸ hsub (a, b) (List.mem_cons_self ..)
            have har := List.all_eq_true.mp ar (v, b) har_mem
            dsimp only at har
            rw [List.getD_eq_getElem _ _ hb_m, List.getD_eq_getElem _ _ h2] at har
            have hlb : mat[b].length = k := (hval.2 mat[b] (List.getElem_mem hb_m)).1
            have hlv : mat[v].length = k := (hval.2 mat[v] (List.getElem_mem h2)).1
            exact arc_packCol_sub (hlb.trans hlv.symm) har
          exact (subBits_iff _ _).mp hsubBA i hbitB
      · exact hacc hbit

private theorem fits_arcPropagate {n k : Nat} {arcs : Arcs} {fuel : Nat} {box : BitBox} {mat : Mat}
    (hval : ValidMat n k mat) (fits : FitsBits box mat) (ar : allowedArcs arcs mat = true) :
    FitsBits (arcPropagate arcs fuel box) mat := by
  induction fuel generalizing box with
  | zero => exact fits
  | succ fuel ih =>
    unfold arcPropagate
    split
    · exact fits
    · dsimp only
      split
      · exact fits
      · exact ih (fits_arcStep hval fits ar)

private theorem evenMask_testBit (k i : Nat) :
    (evenMask k).testBit i = decide (i % 2 = 0 ∧ i / 2 < k) := by
  induction k generalizing i with
  | zero => simp [evenMask]
  | succ k ih =>
    simp only [evenMask, Nat.testBit_or, testBit_shiftLeft2]
    cases i with
    | zero => simp
    | succ i =>
      cases i with
      | zero =>
        have h11 : (1 : Nat).testBit 1 = false := by decide
        simp [h11]
      | succ i =>
        have h1 : (1 : Nat).testBit (i + 2) = false := by
          apply Nat.testBit_lt_two_pow
          have : 2 ≤ 2 ^ (i + 2) := by
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hlt : ¬ (i + 2 < 2) := by omega
        simp only [h1, hlt, ite_false, Bool.false_or, ih]
        have hmod : (i + 2) % 2 = i % 2 := by omega
        have hdiv : (i + 2) / 2 = i / 2 + 1 := by omega
        simp [hmod, hdiv]

private theorem deadRows_sound {n k : Nat} {box : BitBox} {mat : Mat}
    (hval : ValidMat n k mat) (fits : FitsBits box mat)
    (hne : nonemptyRows k mat = true) :
    deadRows (evenMask k) (box.map domHi) = false := by
  unfold deadRows
  rw [bne_eq_false_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, evenMask_testBit]
  by_cases hcond : i % 2 = 0 ∧ i / 2 < k
  · obtain ⟨heven, hj⟩ := hcond
    simp only [heven, hj, and_self, decide_true, Bool.and_true]
    have hrow := List.all_eq_true.mp hne (i / 2) (List.mem_range.mpr hj)
    obtain ⟨col, hcol, hnz⟩ := List.any_eq_true.mp hrow
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hcol
    have hsm : mat[v].getD (i / 2) 0 < 4 := by
      by_cases hj' : i / 2 < mat[v].length
      · rw [List.getD_eq_getElem _ _ hj']
        exact (hval.2 mat[v] (List.getElem_mem hv)).2 _ (List.getElem_mem hj')
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hj')]; decide
    have hne0 : mat[v].getD (i / 2) 0 ≠ 0 := by simpa using hnz
    have hbit01 : (mat[v].getD (i / 2) 0).testBit 0 = true ∨ (mat[v].getD (i / 2) 0).testBit 1 = true := by
      set x := mat[v].getD (i / 2) 0
      match x, hsm, hne0 with
      | 1, _, _ => left; rfl
      | 2, _, _ => right; rfl
      | 3, _, _ => left; rfl
    have hv_hi : v < (box.map domHi).length := by simp [fits.length_eq, hv]
    have hi_eq : 2 * (i / 2) = i := by omega
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
    rcases hbit01 with hb0 | hb1
    · left
      have hp : (packCol (mat.getD v [])).testBit i = true := by
        rw [List.getD_eq_getElem _ _ hv, ← hi_eq]
        simpa using packCol_testBit mat[v] (i / 2) 0 (by decide) |>.trans hb0
      have hhi := fits_hi_bit fits v i hp
      rw [foldl_or_testBit]
      have hmem : (box.map domHi).getD v 0 ∈ box.map domHi := by
        rw [List.getD_eq_getElem _ _ hv_hi]
        exact List.getElem_mem hv_hi
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨_, hmem, hhi⟩))
    · right
      have hp : (packCol (mat.getD v [])).testBit (1 + i) = true := by
        rw [List.getD_eq_getElem _ _ hv, show 1 + i = 2 * (i / 2) + 1 by omega]
        exact (packCol_testBit mat[v] (i / 2) 1 (by decide)).trans hb1
      have hhi := fits_hi_bit fits v (1 + i) hp
      rw [foldl_or_testBit]
      have hmem : (box.map domHi).getD v 0 ∈ box.map domHi := by
        rw [List.getD_eq_getElem _ _ hv_hi]
        exact List.getElem_mem hv_hi
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨_, hmem, hhi⟩))
  · simp [hcond]

private theorem at_most_one_bit {m a b : Nat} (h : m &&& (m - 1) = 0)
    (ha : m.testBit a = true) (hb : m.testBit b = true) : a = b := by
  by_contra hne
  suffices hlt : ∀ x y, x < y → m.testBit x = true → m.testBit y = true → False by
    rcases Nat.lt_or_gt_of_ne hne with h1 | h2
    · exact hlt a b h1 ha hb
    · exact hlt b a h2 hb ha
  intro x y hxy hx hy
  have hmod_pos : 0 < m % 2 ^ y := by
    have hbit_mod : (m % 2 ^ y).testBit x = true := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hxy, Bool.true_and, hx]
    by_contra h0
    have hz : m % 2 ^ y = 0 := by omega
    rw [hz] at hbit_mod
    simp at hbit_mod
  have hdiv_eq : (m - 1) / 2 ^ y = m / 2 ^ y := by
    have hq := Nat.div_add_mod m (2 ^ y)
    have hlt_r : m % 2 ^ y < 2 ^ y := Nat.mod_lt m (Nat.two_pow_pos y)
    have hsub : m - 1 = 2 ^ y * (m / 2 ^ y) + (m % 2 ^ y - 1) := by omega
    have hr_lt : m % 2 ^ y - 1 < 2 ^ y := by omega
    rw [hsub, Nat.mul_add_div (Nat.two_pow_pos y), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
  have hy_sub : (m - 1).testBit y = true := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv_eq]
    simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hy
  have hbot := congrArg (fun n => n.testBit y) h
  rw [Nat.testBit_and, hy, hy_sub] at hbot
  simp at hbot

private theorem packCol_shr2 (x : Nat) (xs : List Nat) :
    packCol (x :: xs) >>> 2 = packCol xs := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, packCol, Nat.testBit_or, testBit_and3_ge2 x (2 + i) (by omega),
    testBit_shiftLeft2]
  have hlt : ¬ (2 + i < 2) := by omega
  simp [hlt]

private theorem and_one_eq_ite_testBit0 (m : Nat) :
    m &&& 1 = if m.testBit 0 then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  have hlt2 := Nat.mod_lt m (by decide : 0 < 2)
  cases h : m % 2 with
  | zero => simp
  | succ r =>
    have hr : r = 0 := by omega
    subst hr
    simp

private theorem popEv_pureMask {k : Nat} {col : List Nat}
    (hlen : col.length = k) (hsm : ∀ x ∈ col, x < 4) :
    popEv k (pureMask (evenMask k) (packCol col)) = pureCount col := by
  induction col generalizing k with
  | nil =>
    cases hlen
    rfl
  | cons x xs ih =>
    cases k with
    | zero => simp at hlen
    | succ k =>
      have hlen' : xs.length = k := by simpa using hlen
      have hx4 : x < 4 := hsm x (List.mem_cons_self ..)
      have hsm' : ∀ y ∈ xs, y < 4 := fun y hy => hsm y (List.mem_cons_of_mem _ hy)
      unfold popEv pureCount
      have hshr : pureMask (evenMask (k + 1)) (packCol (x :: xs)) >>> 2 =
          pureMask (evenMask k) (packCol xs) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_shiftRight, pureMask, pureMask, Nat.testBit_and, Nat.testBit_and,
          Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
        have hev : (evenMask (k + 1)).testBit (2 + i) = (evenMask k).testBit i := by
          rw [evenMask_testBit, evenMask_testBit]
          have hm : (2 + i) % 2 = i % 2 := by omega
          have hd : (2 + i) / 2 = i / 2 + 1 := by omega
          simp [hm, hd]
        have hp1 : (packCol (x :: xs)).testBit (2 + i) = (packCol xs).testBit i := by
          rw [← packCol_shr2 x xs, Nat.testBit_shiftRight]
        have hp2 : (packCol (x :: xs)).testBit (1 + (2 + i)) = (packCol xs).testBit (1 + i) := by
          rw [show 1 + (2 + i) = 2 + (1 + i) by omega, ← packCol_shr2 x xs, Nat.testBit_shiftRight]
        rw [hev, hp1, hp2]
      rw [hshr, ih hlen' hsm']
      have hbit0 : pureMask (evenMask (k + 1)) (packCol (x :: xs)) &&& 1 =
          if (x == 1 || x == 2) then 1 else 0 := by
        rw [and_one_eq_ite_testBit0, pureMask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
          evenMask_testBit]
        have hb0 : (packCol (x :: xs)).testBit 0 = x.testBit 0 := by
          simpa using packCol_testBit (x :: xs) 0 0 (by decide)
        have hb1 : (packCol (x :: xs)).testBit 1 = x.testBit 1 := by
          simpa using packCol_testBit (x :: xs) 0 1 (by decide)
        simp only [Nat.zero_mod, Nat.zero_div, Nat.zero_lt_succ, and_self, decide_true,
          Bool.and_true, Nat.add_zero, hb0, hb1]
        match x, hx4 with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | 3, _ => rfl
      rw [hbit0, List.countP_cons]
      change (if (x == 1 || x == 2) = true then 1 else 0) + pureCount xs =
        pureCount xs + if (x == 1 || x == 2) = true then 1 else 0
      omega

private theorem popEv_usedMask {k : Nat} {col : List Nat}
    (hlen : col.length = k) (hsm : ∀ x ∈ col, x < 4) :
    popEv k (usedMask (evenMask k) (packCol col)) = used col := by
  induction col generalizing k with
  | nil =>
    cases hlen
    rfl
  | cons x xs ih =>
    cases k with
    | zero => simp at hlen
    | succ k =>
      have hlen' : xs.length = k := by simpa using hlen
      have hx4 : x < 4 := hsm x (List.mem_cons_self ..)
      have hsm' : ∀ y ∈ xs, y < 4 := fun y hy => hsm y (List.mem_cons_of_mem _ hy)
      unfold popEv used
      have hshr : usedMask (evenMask (k + 1)) (packCol (x :: xs)) >>> 2 =
          usedMask (evenMask k) (packCol xs) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_shiftRight, usedMask, usedMask, Nat.testBit_and, Nat.testBit_and,
          Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
        have hev : (evenMask (k + 1)).testBit (2 + i) = (evenMask k).testBit i := by
          rw [evenMask_testBit, evenMask_testBit]
          have hm : (2 + i) % 2 = i % 2 := by omega
          have hd : (2 + i) / 2 = i / 2 + 1 := by omega
          simp [hm, hd]
        have hp1 : (packCol (x :: xs)).testBit (2 + i) = (packCol xs).testBit i := by
          rw [← packCol_shr2 x xs, Nat.testBit_shiftRight]
        have hp2 : (packCol (x :: xs)).testBit (1 + (2 + i)) = (packCol xs).testBit (1 + i) := by
          rw [show 1 + (2 + i) = 2 + (1 + i) by omega, ← packCol_shr2 x xs, Nat.testBit_shiftRight]
        rw [hev, hp1, hp2]
      rw [hshr, ih hlen' hsm']
      have hbit0 : usedMask (evenMask (k + 1)) (packCol (x :: xs)) &&& 1 =
          if x == 0 then 0 else 1 := by
        rw [and_one_eq_ite_testBit0, usedMask, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
          evenMask_testBit]
        have hb0 : (packCol (x :: xs)).testBit 0 = x.testBit 0 := by
          simpa using packCol_testBit (x :: xs) 0 0 (by decide)
        have hb1 : (packCol (x :: xs)).testBit 1 = x.testBit 1 := by
          simpa using packCol_testBit (x :: xs) 0 1 (by decide)
        simp only [Nat.zero_mod, Nat.zero_div, Nat.zero_lt_succ, and_self, decide_true,
          Bool.and_true, Nat.add_zero, hb0, hb1]
        match x, hx4 with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | 3, _ => rfl
      rw [hbit0]

private theorem fullMask_testBit (k j b : Nat) (hj : j < k) (hb : b < 2) :
    (evenMask k ||| (evenMask k <<< 1)).testBit (2 * j + b) = true := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, evenMask_testBit]
  match b, hb with
  | 0, _ =>
    simp [hj]
  | 1, _ =>
    rw [evenMask_testBit]
    have hge : 1 ≤ 2 * j + 1 := by omega
    simp [hge, hj]

private theorem purePairBits_testBit_color (k j : Nat) (hj : j < k) (col : List Nat) :
    (col.getD j 0 == 1 → (purePairBits (evenMask k) (packCol col)).testBit (2 * j) = true) ∧
    (col.getD j 0 == 2 → (purePairBits (evenMask k) (packCol col)).testBit (2 * j + 1) = true) := by
  have hb0 : (packCol col).testBit (2 * j) = (col.getD j 0).testBit 0 := by
    simpa using packCol_testBit col j 0 (by decide)
  have hb1 : (packCol col).testBit (2 * j + 1) = (col.getD j 0).testBit 1 :=
    packCol_testBit col j 1 (by decide)
  have hpm : (pureMask (evenMask k) (packCol col)).testBit (2 * j) =
      ((col.getD j 0).testBit 0 ^^ (col.getD j 0).testBit 1) := by
    rw [pureMask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, evenMask_testBit]
    have hm : (2 * j) % 2 = 0 := by omega
    have hd : (2 * j) / 2 = j := by omega
    rw [show 1 + 2 * j = 2 * j + 1 by omega, hb0, hb1]
    simp [hm, hd, hj]
  constructor
  · intro h1
    have heq : col.getD j 0 = 1 := beq_iff_eq.mp h1
    rw [purePairBits, Nat.testBit_and, Nat.testBit_or, hb0, hpm, heq]
    rfl
  · intro h2
    have heq : col.getD j 0 = 2 := beq_iff_eq.mp h2
    rw [purePairBits, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
      show 2 * j + 1 - 1 = 2 * j by omega, hb1, hpm, heq]
    have hge : 1 ≤ 2 * j + 1 := by omega
    have h21 : (2 : Nat).testBit 1 = true := by decide
    have h20 : (2 : Nat).testBit 0 = false := by decide
    simp [hge, h21, h20]

private theorem deadGroups_sound {m : Matching} {u : Nat} {arcs : Arcs} {n k : Nat}
    {box : BitBox} {mat : Mat}
    (hval : ValidMat n k mat) (fits : FitsBits box mat)
    (hsh : sharedColumns n u arcs mat = true)
    (hto : touchColumns n u arcs mat = true) :
    let ev := evenMask k
    let s : Scene := ⟨m, u, arcs, n, k, ev, ev ||| (ev <<< 1),
      (List.range n).map (actualCap n u arcs), fastPairs m,
      (List.range (n + 1)).map fun src =>
        (List.range n).filter fun v => !u.testBit v && supportedSource n u arcs v src⟩
    deadGroups s box = false := by
  intro ev s
  apply Bool.eq_false_iff.mpr
  intro hdead
  unfold deadGroups at hdead
  obtain ⟨g, hg, hfail⟩ := List.any_eq_true.mp hdead
  obtain ⟨src, hsrc, rfl⟩ := List.mem_map.mp hg
  have hbox_len : box.length = n := fits.length_eq.trans hval.1
  have hhead_len : (mat.head?.getD []).length = k ∨ n = 0 := by
    cases hmat : mat with
    | nil =>
      right
      have := hval.1
      simp [hmat] at this
      exact this.symm
    | cons c cs =>
      left
      exact (hval.2 c (by simp [hmat])).1
  rcases Bool.or_eq_true_iff.mp hfail with hsf | htf
  · unfold groupSharedFail at hsf
    dsimp only at hsf
    split at hsf
    · contradiction
    · rename_i hne_sats
      set sats := ((List.range n).filter fun v => !u.testBit v && supportedSource n u arcs v src).filterMap
        (fun v => match box.getD v [] with
          | [x] => if s.caps.getD v 0 ≤ popEv s.k (pureMask s.ev x) then some x else none
          | _ => none)
      have hsats_ne : ∃ x, x ∈ sats := by
        cases hL : sats with
        | nil => exact absurd (by simp [hL] : sats.isEmpty = true) hne_sats
        | cons x xs => exact ⟨x, List.mem_cons_self ..⟩
      have hcrit_mem : ∀ v x,
          v ∈ (List.range n).filter (fun v => !u.testBit v && supportedSource n u arcs v src) →
          box.getD v [] = [x] →
          s.caps.getD v 0 ≤ popEv s.k (pureMask s.ev x) →
          packCol (mat.getD v []) = x ∧ v ∈ criticalGroup n u arcs mat src := by
        intro v x hv_g hsing hcap
        have hv_f := List.mem_filter.mp hv_g
        have hv_lt : v < n := List.mem_range.mp hv_f.1
        have hbv : v < box.length := hbox_len.symm ▸ hv_lt
        have hmv : v < mat.length := hval.1.symm ▸ hv_lt
        have hpack_eq : packCol (mat.getD v []) = x := by
          have hm := fits_getD fits v hbv
          rw [hsing, List.mem_singleton] at hm
          exact hm
        have hcol_v : mat.getD v [] ∈ mat := by
          rw [List.getD_eq_getElem _ _ hmv]
          exact List.getElem_mem hmv
        have hpop : popEv s.k (pureMask s.ev x) = pureCount (mat.getD v []) := by
          rw [← hpack_eq]
          exact popEv_pureMask (hval.2 _ hcol_v).1 (hval.2 _ hcol_v).2
        have hcap_eq : s.caps.getD v 0 = actualCap n u arcs v := by
          have hcl : v < s.caps.length := by simp [s, hv_lt]
          rw [List.getD_eq_getElem _ _ hcl]
          simp [s]
        rw [hpop, hcap_eq] at hcap
        obtain ⟨hu, hsup⟩ := Bool.and_eq_true_iff.mp hv_f.2
        refine ⟨hpack_eq, List.mem_filter.mpr ⟨hv_f.1, ?_⟩⟩
        simp only [critical, hu, hsup, Bool.and_true, Bool.true_and, decide_eq_true_eq]
        exact hcap
      obtain ⟨x0, hx0⟩ := hsats_ne
      obtain ⟨v0, hv0_g, hmatch0⟩ := List.mem_filterMap.mp hx0
      have hcrit_nonempty : (criticalGroup n u arcs mat src).isEmpty = false := by
        cases hd : box.getD v0 [] with
        | nil => rw [hd] at hmatch0; cases hmatch0
        | cons a rest =>
          cases rest with
          | nil =>
            rw [hd] at hmatch0
            dsimp only at hmatch0
            split at hmatch0
            · rename_i hle
              have ⟨_, hmem0⟩ := hcrit_mem v0 a hv0_g hd hle
              cases hcg : criticalGroup n u arcs mat src with
              | nil => rw [hcg] at hmem0; contradiction
              | cons _ _ => rfl
            · cases hmatch0
          | cons _ _ => rw [hd] at hmatch0; cases hmatch0
      have hv0_lt : v0 < n := List.mem_range.mp (List.mem_filter.mp hv0_g).1
      have hrows_eq : (mat.head?.getD []).length = k := by
        rcases hhead_len with h1 | h0
        · exact h1
        · omega
      have hsh_s := List.all_eq_true.mp hsh src hsrc
      simp only [hcrit_nonempty, Bool.false_or, decide_eq_true_eq] at hsh_s
      obtain ⟨i, j, hij, hi_p, hj_p⟩ := hsh_s
      have hrow_bit : ∀ r : Fin (mat.head?.getD []).length,
          paintsGroup (criticalGroup n u arcs mat src) mat r.val = true →
          let cp := sats.foldl (fun acc x => acc &&& purePairBits s.ev x) s.fullMask
          (((cp ||| (cp >>> 1)) &&& s.ev).testBit (2 * r.val)) = true := by
        intro r hr
        have hr_lt : r.val < k := hrows_eq ▸ r.isLt
        unfold paintsGroup at hr
        obtain ⟨color, hcol_mem, hall_c⟩ := List.any_eq_true.mp hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcol_mem
        have hfold_bit : ∀ (bit : Nat), bit < 2 →
            (∀ x ∈ sats, (purePairBits s.ev x).testBit (2 * r.val + bit) = true) →
            (sats.foldl (fun acc x => acc &&& purePairBits s.ev x) s.fullMask).testBit (2 * r.val + bit) = true := by
          intro bit hbit hall
          suffices hgen : ∀ (xs : List Nat) (acc : Nat),
              acc.testBit (2 * r.val + bit) = true →
              (∀ x ∈ xs, (purePairBits s.ev x).testBit (2 * r.val + bit) = true) →
              (xs.foldl (fun acc x => acc &&& purePairBits s.ev x) acc).testBit (2 * r.val + bit) = true by
            exact hgen sats s.fullMask (fullMask_testBit k r.val bit hr_lt hbit) hall
          intro xs
          induction xs with
          | nil => intro acc hacc _; exact hacc
          | cons x xs ih =>
            intro acc hacc hxs
            apply ih
            · rw [Nat.testBit_and, hacc, hxs x (List.mem_cons_self ..)]; rfl
            · exact fun y hy => hxs y (List.mem_cons_of_mem _ hy)
        have hcheck_x : ∀ x ∈ sats,
            (color = 1 → (purePairBits s.ev x).testBit (2 * r.val) = true) ∧
            (color = 2 → (purePairBits s.ev x).testBit (2 * r.val + 1) = true) := by
          intro x hx
          obtain ⟨v, hv_g, hmatch⟩ := List.mem_filterMap.mp hx
          cases hd : box.getD v [] with
          | nil => rw [hd] at hmatch; cases hmatch
          | cons a rest =>
            cases rest with
            | nil =>
              rw [hd] at hmatch
              dsimp only at hmatch
              split at hmatch
              · rename_i hle
                simp only [Option.some.injEq] at hmatch
                subst hmatch
                have ⟨hpack, hmem⟩ := hcrit_mem v a hv_g hd hle
                have hc_ok := List.all_eq_true.mp hall_c v hmem
                rw [← hpack]
                constructor
                · intro hc1; subst hc1; exact (purePairBits_testBit_color k r.val hr_lt _).1 hc_ok
                · intro hc2; subst hc2; exact (purePairBits_testBit_color k r.val hr_lt _).2 hc_ok
              · cases hmatch
            | cons _ _ => rw [hd] at hmatch; cases hmatch
        dsimp only
        rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, evenMask_testBit]
        have hm : (2 * r.val) % 2 = 0 := by omega
        have hd : (2 * r.val) / 2 = r.val := by omega
        simp only [hm, hd, hr_lt, and_self, decide_true, Bool.and_true]
        rcases hcol_mem with hc1 | hc2
        · have hb0 := hfold_bit 0 (by decide) (fun x hx => (hcheck_x x hx).1 hc1)
          rw [Nat.add_zero] at hb0
          simp [hb0]
        · have hb1 := hfold_bit 1 (by decide) (fun x hx => (hcheck_x x hx).2 hc2)
          rw [show 1 + 2 * r.val = 2 * r.val + 1 by omega]
          simp [hb1]
      have hbi := hrow_bit i hi_p
      have hbj := hrow_bit j hj_p
      have hzero : _ = 0 := beq_iff_eq.mp hsf
      have heq := at_most_one_bit hzero hbi hbj
      exact hij (Fin.ext (by omega))
  · unfold groupTouchFail at htf
    dsimp only at htf
    split at htf
    · contradiction
    · rename_i hne_sats
      set sats := ((List.range n).filter fun v => !u.testBit v && supportedSource n u arcs v src).filterMap
        (fun v => match box.getD v [] with
          | [x] => if s.caps.getD v 0 ≤ popEv s.k (usedMask s.ev x) then some x else none
          | _ => none)
      have hsats_ne : ∃ x, x ∈ sats := by
        cases hL : sats with
        | nil => exact absurd (by simp [hL] : sats.isEmpty = true) hne_sats
        | cons x xs => exact ⟨x, List.mem_cons_self ..⟩
      have htouch_mem : ∀ v x,
          v ∈ (List.range n).filter (fun v => !u.testBit v && supportedSource n u arcs v src) →
          box.getD v [] = [x] →
          s.caps.getD v 0 ≤ popEv s.k (usedMask s.ev x) →
          packCol (mat.getD v []) = x ∧ v ∈ touchGroup n u arcs mat src := by
        intro v x hv_g hsing hcap
        have hv_f := List.mem_filter.mp hv_g
        have hv_lt : v < n := List.mem_range.mp hv_f.1
        have hbv : v < box.length := hbox_len.symm ▸ hv_lt
        have hmv : v < mat.length := hval.1.symm ▸ hv_lt
        have hpack_eq : packCol (mat.getD v []) = x := by
          have hm := fits_getD fits v hbv
          rw [hsing, List.mem_singleton] at hm
          exact hm
        have hcol_v : mat.getD v [] ∈ mat := by
          rw [List.getD_eq_getElem _ _ hmv]
          exact List.getElem_mem hmv
        have hpop : popEv s.k (usedMask s.ev x) = used (mat.getD v []) := by
          rw [← hpack_eq]
          exact popEv_usedMask (hval.2 _ hcol_v).1 (hval.2 _ hcol_v).2
        have hcap_eq : s.caps.getD v 0 = actualCap n u arcs v := by
          have hcl : v < s.caps.length := by simp [s, hv_lt]
          rw [List.getD_eq_getElem _ _ hcl]
          simp [s]
        rw [hpop, hcap_eq] at hcap
        obtain ⟨hu, hsup⟩ := Bool.and_eq_true_iff.mp hv_f.2
        refine ⟨hpack_eq, List.mem_filter.mpr ⟨hv_f.1, ?_⟩⟩
        simp only [hu, hsup, Bool.and_true, Bool.true_and, decide_eq_true_eq]
        exact hcap
      obtain ⟨x0, hx0⟩ := hsats_ne
      obtain ⟨v0, hv0_g, hmatch0⟩ := List.mem_filterMap.mp hx0
      have htouch_nonempty : (touchGroup n u arcs mat src).isEmpty = false := by
        cases hd : box.getD v0 [] with
        | nil => rw [hd] at hmatch0; cases hmatch0
        | cons a rest =>
          cases rest with
          | nil =>
            rw [hd] at hmatch0
            dsimp only at hmatch0
            split at hmatch0
            · rename_i hle
              have ⟨_, hmem0⟩ := htouch_mem v0 a hv0_g hd hle
              cases htg : touchGroup n u arcs mat src with
              | nil => rw [htg] at hmem0; contradiction
              | cons _ _ => rfl
            · cases hmatch0
          | cons _ _ => rw [hd] at hmatch0; cases hmatch0
      have hv0_lt : v0 < n := List.mem_range.mp (List.mem_filter.mp hv0_g).1
      have hrows_eq : (mat.head?.getD []).length = k := by
        rcases hhead_len with h1 | h0
        · exact h1
        · omega
      have hto_s := List.all_eq_true.mp hto src hsrc
      simp only [htouch_nonempty, Bool.false_or, decide_eq_true_eq] at hto_s
      obtain ⟨i, a, j, b, hne_ab, hi_p, hj_p⟩ := hto_s
      have htouch_bit : ∀ (r : Fin (mat.head?.getD []).length) (side : Bool),
          paintsTouch (touchGroup n u arcs mat src) mat r.val side = true →
          (sats.foldl (fun acc x => acc &&& (x &&& s.fullMask)) s.fullMask).testBit
            (2 * r.val + if side then 1 else 0) = true := by
        intro r side hr
        have hr_lt : r.val < k := hrows_eq ▸ r.isLt
        have hb_lt : (if side then 1 else 0) < 2 := by cases side <;> decide
        suffices hgen : ∀ (xs : List Nat) (acc : Nat),
            acc.testBit (2 * r.val + if side then 1 else 0) = true →
            (∀ x ∈ xs, (x &&& s.fullMask).testBit (2 * r.val + if side then 1 else 0) = true) →
            (xs.foldl (fun acc x => acc &&& (x &&& s.fullMask)) acc).testBit
              (2 * r.val + if side then 1 else 0) = true by
          apply hgen sats s.fullMask (fullMask_testBit k r.val _ hr_lt hb_lt)
          intro x hx
          obtain ⟨v, hv_g, hmatch⟩ := List.mem_filterMap.mp hx
          cases hd : box.getD v [] with
          | nil => rw [hd] at hmatch; cases hmatch
          | cons y rest =>
            cases rest with
            | nil =>
              rw [hd] at hmatch
              dsimp only at hmatch
              split at hmatch
              · rename_i hle
                simp only [Option.some.injEq] at hmatch
                subst hmatch
                have ⟨hpack, hmem⟩ := htouch_mem v y hv_g hd hle
                have hp := List.all_eq_true.mp hr v hmem
                rw [Nat.testBit_and, fullMask_testBit k r.val _ hr_lt hb_lt, Bool.and_true,
                  ← hpack, packCol_testBit _ r.val _ hb_lt]
                exact hp
              · cases hmatch
            | cons _ _ => rw [hd] at hmatch; cases hmatch
        intro xs
        induction xs with
        | nil => intro acc hacc _; exact hacc
        | cons x xs ih =>
          intro acc hacc hxs
          apply ih
          · rw [Nat.testBit_and, hacc, hxs x (List.mem_cons_self ..)]; rfl
          · exact fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have hbi := htouch_bit i a hi_p
      have hbj := htouch_bit j b hj_p
      have hzero : _ = 0 := beq_iff_eq.mp htf
      have heq := at_most_one_bit hzero hbi hbj
      rcases hne_ab with hij | hab
      · apply hij
        apply Fin.ext
        cases a <;> cases b <;> simp at heq <;> omega
      · cases a <;> cases b <;> simp at heq hab <;> omega

private theorem maskBitAt (mat : Mat) (j side v : Nat) :
    (rootMask mat.length (fun i => ((mat.getD i []).getD j 0).testBit side)).testBit v =
      ((mat.getD v []).getD j 0).testBit side := by
  apply Bool.eq_iff_iff.mpr
  rw [rootMask_bit]
  by_cases h : v < mat.length
  · simp [h]
  · simp [h]

private theorem decodedBits (m : Matching) (mat : Mat) (j s : Nat) (hs : s < 36) :
    (knownRaw m (decodeRow mat j).1).testBit s =
      (((mat.getD (rowVertex m s) []).getD j 0).testBit 0 ||
       ((mat.getD (colVertex m s) []).getD j 0).testBit 0) ∧
    (knownRaw m (decodeRow mat j).2).testBit s =
      (((mat.getD (rowVertex m s) []).getD j 0).testBit 1 ||
       ((mat.getD (colVertex m s) []).getD j 0).testBit 1) := by
  have rawBit (w : Nat) : (knownRaw m w).testBit s =
      (w.testBit (rowVertex m s) || w.testBit (colVertex m s)) := by
    apply Bool.eq_iff_iff.mpr
    rw [knownRaw, rootMask_bit]
    simp [hs, rowVertex, colVertex]
  constructor
  · rw [rawBit]
    exact congrArg₂ (· || ·) (maskBitAt mat j 0 _) (maskBitAt mat j 0 _)
  · rw [rawBit]
    exact congrArg₂ (· || ·) (maskBitAt mat j 1 _) (maskBitAt mat j 1 _)

private theorem canonicalDistinguishes (p n u v : Nat) :
    distinguishes p n (canonicalPair (u, v)) = distinguishes p n (u, v) := by
  by_cases h : u ≤ v
  · simp [canonicalPair, min_eq_left h, max_eq_right h]
  · have h' := Nat.le_of_not_ge h
    simp [canonicalPair, min_eq_right h', max_eq_left h', distinguishes, Bool.or_comm]

private theorem deadSepFast_sound {m : Matching} {box : BitBox} {mat : Mat}
    (fits : FitsBits box mat)
    (pot : ProducerOrder.potential (physical m mat) = true) :
    deadSepFast (fastPairs m) (box.map domLo) (box.map domHi) = false := by
  apply Bool.eq_false_iff.mpr
  intro hdead
  unfold deadSepFast at hdead
  obtain ⟨⟨a, b, x, y⟩, hmem, hsub⟩ := List.any_eq_true.mp hdead
  unfold fastPairs at hmem
  obtain ⟨⟨p, q⟩, _, hfm⟩ := List.mem_filterMap.mp hmem
  dsimp only at hfm
  split at hfm
  · rename_i hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hfm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hfm
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
    obtain ⟨⟨⟨hp_lt, hq_lt⟩, hpos_t⟩, hneg_f⟩ := hcond
    have hp_chk := List.all_eq_true.mp pot p (List.mem_range.mpr hp_lt)
    simp only [hpos_t, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hp_chk
    have hq_chk := List.all_eq_true.mp hp_chk.2 q (List.mem_range.mpr hq_lt)
    simp only [hneg_f, Bool.false_or] at hq_chk
    obtain ⟨pair, hpair_mem, hdist⟩ := List.any_eq_true.mp hq_chk
    unfold physical at hpair_mem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ((sortedFamily_perm _).mem_iff.mp hpair_mem)
    rw [canonicalDistinguishes] at hdist
    simp only [distinguishes,
      (decodedBits m mat j p hp_lt).1, (decodedBits m mat j p hp_lt).2,
      (decodedBits m mat j q hq_lt).1, (decodedBits m mat j q hq_lt).2,
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    have hcontra : ∀ (side : Nat), side < 2 →
        (((mat.getD (rowVertex m p) []).getD j 0).testBit side = true ∨
         ((mat.getD (colVertex m p) []).getD j 0).testBit side = true) →
        (((mat.getD (rowVertex m q) []).getD j 0).testBit side ||
         ((mat.getD (colVertex m q) []).getD j 0).testBit side) = false → False := by
      intro side hside hon hoff
      obtain ⟨hx_off, hy_off⟩ := Bool.or_eq_false_iff.mp hoff
      have havail : (((if rowVertex m p != rowVertex m q && rowVertex m p != colVertex m q
            then (box.map domHi).getD (rowVertex m p) 0 else 0) |||
          (if colVertex m p != rowVertex m q && colVertex m p != colVertex m q
            then (box.map domHi).getD (colVertex m p) 0 else 0)).testBit (2 * j + side)) = true := by
        rw [Nat.testBit_or, Bool.or_eq_true]
        rcases hon with ha_on | hb_on
        · left
          have hax : (rowVertex m p != rowVertex m q) = true := bne_iff_ne.mpr (by
            intro h; rw [h] at ha_on; exact Bool.false_ne_true (hx_off.symm.trans ha_on))
          have hay : (rowVertex m p != colVertex m q) = true := bne_iff_ne.mpr (by
            intro h; rw [h] at ha_on; exact Bool.false_ne_true (hy_off.symm.trans ha_on))
          simp only [hax, hay, Bool.and_true, ite_true]
          apply fits_hi_bit fits (rowVertex m p) (2 * j + side)
          rw [packCol_testBit _ j side hside]
          exact ha_on
        · right
          have hbx : (colVertex m p != rowVertex m q) = true := bne_iff_ne.mpr (by
            intro h; rw [h] at hb_on; exact Bool.false_ne_true (hx_off.symm.trans hb_on))
          have hby : (colVertex m p != colVertex m q) = true := bne_iff_ne.mpr (by
            intro h; rw [h] at hb_on; exact Bool.false_ne_true (hy_off.symm.trans hb_on))
          simp only [hbx, hby, Bool.and_true, ite_true]
          apply fits_hi_bit fits (colVertex m p) (2 * j + side)
          rw [packCol_testBit _ j side hside]
          exact hb_on
      have hsub_eq : _ = _ := beq_iff_eq.mp hsub
      have hforced := congrArg (fun n => n.testBit (2 * j + side)) hsub_eq
      rw [Nat.testBit_and, havail, Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at hforced
      rcases hforced with hlo_x | hlo_y
      · have hpx := fits_lo_bit fits (rowVertex m q) (2 * j + side) hlo_x
        rw [packCol_testBit _ j side hside] at hpx
        exact Bool.false_ne_true (hx_off.symm.trans hpx)
      · have hpy := fits_lo_bit fits (colVertex m q) (2 * j + side) hlo_y
        rw [packCol_testBit _ j side hside] at hpy
        exact Bool.false_ne_true (hy_off.symm.trans hpy)
    rcases hdist with ⟨h0, h0f⟩ | ⟨h1, h1f⟩
    · exact hcontra 0 (by decide) h0 h0f
    · exact hcontra 1 (by decide) h1 h1f
  · contradiction

private theorem pickSplit_none_len {box : BitBox} (h : pickSplit box = none) :
    ∀ d ∈ box, d.length ≤ 1 := by
  unfold pickSplit at h
  suffices hgo : ∀ (i : Nat) (best : Option (Nat × Nat)) (bs : BitBox),
      pickSplit.go i best bs = none → best = none ∧ ∀ d ∈ bs, d.length ≤ 1 by
    exact (hgo 0 none box h).2
  intro i best bs
  induction bs generalizing i best with
  | nil =>
    intro hg
    simp only [pickSplit.go, Option.map_eq_none_iff] at hg
    exact ⟨hg, fun _ hm => nomatch hm⟩
  | cons d rest ih =>
    intro hg
    simp only [pickSplit.go] at hg
    have ⟨hb', hrest⟩ := ih (i + 1) _ hg
    by_cases hd : 1 < d.length
    · simp only [hd, ite_true] at hb'
      cases best with
      | none => simp at hb'
      | some p =>
        simp only at hb'
        split at hb' <;> simp at hb'
    · simp only [hd, ite_false] at hb'
      refine ⟨hb', fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he'
      · omega
      · exact hrest e he'

private theorem unpack_singleton_eq {n k : Nat} {box : BitBox} {mat : Mat}
    (hval : ValidMat n k mat) (fits : FitsBits box mat)
    (hlen1 : ∀ d ∈ box, d.length ≤ 1) :
    box.map (fun d => unpackCol k (d.headD 0)) = mat := by
  induction fits generalizing n with
  | nil => rfl
  | @cons d col ds cs hmem rest ih =>
    have hd1 : d.length ≤ 1 := hlen1 d (List.mem_cons_self ..)
    have hdeq : d = [packCol col] := by
      cases d with
      | nil => contradiction
      | cons x xs =>
        cases xs with
        | nil =>
          simp only [List.mem_singleton] at hmem
          simp [hmem]
        | cons _ _ => simp at hd1
    have hcol_v := hval.2 col (List.mem_cons_self ..)
    have hrest_v : ValidMat cs.length k cs :=
      ⟨rfl, fun c hc => hval.2 c (List.mem_cons_of_mem _ hc)⟩
    simp only [List.map_cons, hdeq, List.headD_cons, unpackCol_packCol hcol_v.1 hcol_v.2]
    congr 1
    exact ih hrest_v (fun e he => hlen1 e (List.mem_cons_of_mem _ he))

private theorem fits_set_singleton {box : BitBox} {mat : Mat} (fits : FitsBits box mat) (v : Nat) :
    FitsBits (box.set v [packCol (mat.getD v [])]) mat := by
  induction fits generalizing v with
  | nil => simp [FitsBits]
  | @cons d col ds cs hmem rest ih =>
    cases v with
    | zero => exact .cons (by simp) rest
    | succ v => exact .cons hmem (ih v)

private theorem test_ok {m : Matching} {u : Nat} {arcs : Arcs} {n k fuel : Nat}
    {box : BitBox} {mat : Mat}
    (hval : ValidMat n k mat) (fits : FitsBits box mat)
    (ar : allowedArcs arcs mat = true)
    (hne : nonemptyRows k mat = true)
    (hsh : sharedColumns n u arcs mat = true)
    (hto : touchColumns n u arcs mat = true)
    (hma : massReplay 6 n mat = true)
    (pot : ProducerOrder.potential (physical m mat) = true) :
    let ev := evenMask k
    let s : Scene := ⟨m, u, arcs, n, k, ev, ev ||| (ev <<< 1),
      (List.range n).map (actualCap n u arcs), fastPairs m,
      (List.range (n + 1)).map fun src =>
        (List.range n).filter fun v => !u.testBit v && supportedSource n u arcs v src⟩
    test s fuel box = true → familyListed (physical m mat) = true := by
  intro ev s
  induction fuel generalizing box with
  | zero => intro h; simp [test] at h
  | succ fuel ih =>
    intro h
    unfold test at h
    have hs_arcs : s.arcs = arcs := rfl
    rw [hs_arcs] at h
    have hc1 := clean_of_fits fits
    simp only [hc1, Bool.not_true, Bool.false_eq_true, ite_false] at h
    have fits' := fits_arcPropagate (fuel := 1) hval fits ar
    have hc2 := clean_of_fits fits'
    simp only [hc2, Bool.not_true, Bool.false_eq_true, ite_false] at h
    have hdg : deadGroups s (arcPropagate arcs 1 box) = false :=
      deadGroups_sound (m := m) (u := u) (arcs := arcs) hval fits' hsh hto
    have hdr : deadRows s.ev ((arcPropagate arcs 1 box).map domHi) = false :=
      deadRows_sound hval fits' hne
    have hds : deadSepFast s.fast ((arcPropagate arcs 1 box).map domLo)
        ((arcPropagate arcs 1 box).map domHi) = false :=
      deadSepFast_sound fits' pot
    simp only [hdg, hdr, hds, Bool.false_eq_true, ite_false] at h
    cases hp : pickSplit (arcPropagate arcs 1 box) with
    | none =>
      simp only [hp, leafCheck] at h
      dsimp only [s] at h
      have hlen1 := pickSplit_none_len hp
      have hunp := unpack_singleton_eq hval fits' hlen1
      rw [hunp] at h
      simpa [hma, pot] using h
    | some v =>
      simp only [hp] at h
      have hv_lt : v < (arcPropagate arcs 1 box).length := by
        by_contra hv_ge
        have hdef : (arcPropagate arcs 1 box).getD v [] = [] :=
          List.getD_eq_default _ _ (Nat.le_of_not_gt hv_ge)
        have : (arcPropagate arcs 1 box).length = n := fits'.length_eq.trans hval.1
        clear h
        unfold pickSplit at hp
        suffices hbound : ∀ (i : Nat) (best : Option (Nat × Nat)) (bs : BitBox) (w : Nat),
            pickSplit.go i best bs = some w →
            (match best with | some (b, _) => w = b | none => False) ∨ (i ≤ w ∧ w < i + bs.length) by
          have hres := hbound 0 none (arcPropagate arcs 1 box) v hp
          simp only [false_or] at hres
          omega
        intro i best bs
        induction bs generalizing i best with
        | nil =>
          intro w hg
          simp only [pickSplit.go] at hg
          cases best with
          | none => simp at hg
          | some p => left; simp at hg; exact hg.symm
        | cons d rest ihr =>
          intro w hg
          simp only [pickSplit.go] at hg
          have hr := ihr (i + 1) _ w hg
          by_cases hd : 1 < d.length
          · simp only [hd, ite_true] at hr
            cases best with
            | none =>
              rcases hr with rfl | ⟨h1, h2⟩
              · right; simp only [List.length_cons]; omega
              · right; simp only [List.length_cons]; omega
            | some p =>
              rcases p with ⟨b, l⟩
              by_cases hlt : d.length < l
              · simp only [hlt, ite_true] at hr
                rcases hr with rfl | ⟨h1, h2⟩
                · right; simp only [List.length_cons]; omega
                · right; simp only [List.length_cons]; omega
              · simp only [hlt, ite_false] at hr
                rcases hr with h | ⟨h1, h2⟩
                · left; exact h
                · right; simp only [List.length_cons]; omega
          · simp only [hd, ite_false] at hr
            rcases hr with hb | ⟨h1, h2⟩
            · left; exact hb
            · right; simp only [List.length_cons]; omega
      have hmem := fits_getD fits' v hv_lt
      have hsub := List.all_eq_true.mp h (packCol (mat.getD v [])) hmem
      exact ih (fits_set_singleton fits' v) hsub

theorem verify_sound {m : Matching} {u : Nat} {arcs : Arcs} {cuts : List Cut}
    (go : verify m u arcs cuts = true) {fam : List Pair}
    (member : fam ∈ allSupports m u arcs cuts)
    (pot : ProducerOrder.potential fam = true) :
    familyListed fam = true := by
  unfold verify at go
  unfold allSupports at member
  dsimp only at go member
  split at member
  · contradiction
  · rename_i condition
    simp only [condition] at go
    obtain ⟨cols, hc, rfl⟩ := List.mem_map.mp member
    obtain ⟨listed, rules⟩ := List.mem_filter.mp hc
    obtain ⟨extra, ex, hit⟩ := List.mem_flatMap.mp listed
    obtain ⟨box_mem, gate⟩ := List.mem_filter.mp hit
    obtain ⟨ar, hne⟩ := Bool.and_eq_true_iff.mp gate
    obtain ⟨sh_to, hma⟩ := Bool.and_eq_true_iff.mp rules
    obtain ⟨hsh, hto⟩ := Bool.and_eq_true_iff.mp sh_to
    have step := List.all_eq_true.mp go extra ex
    have hval := allColumns_valid box_mem
    simp only [List.length_map, List.length_range] at hval
    have hfits := fitsChoicesBits box_mem
    exact test_ok hval hfits ar hne hsh hto hma pot step

end Target.Producer.BitBox

namespace Target.Producer
open Group4 Group4.Finite Group4.CutCheck Group4.Fanout Target
def checkedProducerSeed (m : Matching) (u : Nat) (a : Arcs) (q : List Cut) : Bool :=
  touched m q && BitBox.verify m u a q

private def cmpNat (a b : Nat) : Ordering :=
  if a == b then .eq else if a < b then .lt else .gt

private theorem cmpNat_eq {a b : Nat} (h : cmpNat a b = .eq) : a = b := by
  unfold cmpNat at h
  by_cases he : (a == b) = true
  · exact beq_iff_eq.mp he
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h

private def cutCmp (a b : Cut) : Ordering :=
  match cmpNat a.posA b.posA with
  | .eq => match cmpNat a.posB b.posB with
    | .eq => match cmpNat a.negA b.negA with
      | .eq => match cmpNat a.negB b.negB with
        | .eq => match cmpNat a.pinA b.pinA with
          | .eq => cmpNat a.pinB b.pinB
          | o => o
        | o => o
      | o => o
    | o => o
  | o => o

private theorem cutCmp_eq {a b : Cut} (h : cutCmp a b = .eq) : a = b := by
  rcases a with ⟨pa, pb, na, nb, xa, xb⟩
  rcases b with ⟨pa', pb', na', nb', xa', xb'⟩
  unfold cutCmp at h
  dsimp only at h
  cases h1 : cmpNat pa pa' <;> rw [h1] at h
  · cases h
  · have := cmpNat_eq h1; subst this
    cases h2 : cmpNat pb pb' <;> rw [h2] at h
    · cases h
    · have := cmpNat_eq h2; subst this
      cases h3 : cmpNat na na' <;> rw [h3] at h
      · cases h
      · have := cmpNat_eq h3; subst this
        cases h4 : cmpNat nb nb' <;> rw [h4] at h
        · cases h
        · have := cmpNat_eq h4; subst this
          cases h5 : cmpNat xa xa' <;> rw [h5] at h
          · cases h
          · have := cmpNat_eq h5; subst this
            have := cmpNat_eq h; subst this
            rfl
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

private def boardCmp : List Cut → List Cut → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match cutCmp a b with
    | .eq => boardCmp as bs
    | o => o

private theorem boardCmp_eq : ∀ {xs ys : List Cut}, boardCmp xs ys = .eq → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    unfold boardCmp at h
    cases hc : cutCmp a b <;> rw [hc] at h
    · cases h
    · rw [cutCmp_eq hc, boardCmp_eq h]
    · cases h

private def mergeStep {α : Type} (cmp : α → α → Ordering) (x : α) (rest : List α → List α) :
    List α → List α
  | [] => x :: rest []
  | y :: ys =>
    match cmp x y with
    | .eq => x :: rest ys
    | .lt => x :: rest (y :: ys)
    | .gt => y :: mergeStep cmp x rest ys

private def mergeDedup {α : Type} (cmp : α → α → Ordering) : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => mergeStep cmp x (mergeDedup cmp xs) ys

private theorem mem_mergeStep {α : Type} (cmp : α → α → Ordering)
    (hcmp : ∀ x y, cmp x y = .eq → x = y)
    (x : α) (xs : List α) (rest : List α → List α)
    (hrest : ∀ zs a, a ∈ xs ∨ a ∈ zs → a ∈ rest zs) :
    ∀ ys a, a = x ∨ a ∈ xs ∨ a ∈ ys → a ∈ mergeStep cmp x rest ys := by
  intro ys
  induction ys with
  | nil =>
    intro a ha
    unfold mergeStep
    rcases ha with rfl | hxs | hnil
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem x (hrest [] a (Or.inl hxs))
    · exact absurd hnil List.not_mem_nil
  | cons y ys ih =>
    intro a ha
    unfold mergeStep
    cases hc : cmp x y
    · rcases ha with rfl | hxs | hy
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (hrest (y :: ys) a (Or.inl hxs))
      · exact List.mem_cons_of_mem x (hrest (y :: ys) a (Or.inr hy))
    · have hxeqy : x = y := hcmp x y hc
      rcases ha with rfl | hxs | hy
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (hrest ys a (Or.inl hxs))
      · rcases List.mem_cons.mp hy with rfl | hys
        · rw [← hxeqy]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem x (hrest ys a (Or.inr hys))
    · rcases ha with rfl | hxs | hy
      · exact List.mem_cons_of_mem y (ih a (Or.inl rfl))
      · exact List.mem_cons_of_mem y (ih a (Or.inr (Or.inl hxs)))
      · rcases List.mem_cons.mp hy with rfl | hys
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem y (ih a (Or.inr (Or.inr hys)))

private theorem mem_mergeDedup {α : Type} (cmp : α → α → Ordering)
    (hcmp : ∀ x y, cmp x y = .eq → x = y) :
    ∀ (xs ys : List α) {a : α}, a ∈ xs ∨ a ∈ ys → a ∈ mergeDedup cmp xs ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys a ha
    rcases ha with hnil | hys
    · exact absurd hnil List.not_mem_nil
    · exact hys
  | cons x xs ih =>
    intro ys a ha
    unfold mergeDedup
    refine mem_mergeStep cmp hcmp x xs (mergeDedup cmp xs) (fun zs b hb => ih zs hb) ys a ?_
    rcases ha with hcons | hys
    · rcases List.mem_cons.mp hcons with rfl | hxs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxs)
    · exact Or.inr (Or.inr hys)

private def mergePairs {α : Type} (cmp : α → α → Ordering) : List (List α) → List (List α)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeDedup cmp a b :: mergePairs cmp rest

private theorem mem_mergePairs {α : Type} (cmp : α → α → Ordering)
    (hcmp : ∀ x y, cmp x y = .eq → x = y)
    {ls : List (List α)} {a : α} (h : ∃ l ∈ ls, a ∈ l) :
    ∃ l ∈ mergePairs cmp ls, a ∈ l := by
  match ls with
  | [] =>
    obtain ⟨_, hnil, _⟩ := h
    exact absurd hnil List.not_mem_nil
  | [x] => exact h
  | x :: y :: rest =>
    obtain ⟨l, hl, hal⟩ := h
    rcases List.mem_cons.mp hl with hlx | hl'
    · rw [hlx] at hal
      exact ⟨mergeDedup cmp x y, List.mem_cons_self .., mem_mergeDedup cmp hcmp x y (Or.inl hal)⟩
    · rcases List.mem_cons.mp hl' with hly | hl''
      · rw [hly] at hal
        exact ⟨mergeDedup cmp x y, List.mem_cons_self .., mem_mergeDedup cmp hcmp x y (Or.inr hal)⟩
      · obtain ⟨m, hm, ham⟩ := mem_mergePairs cmp hcmp ⟨l, hl'', hal⟩
        exact ⟨m, List.mem_cons_of_mem _ hm, ham⟩

private def mergeAll {α : Type} (cmp : α → α → Ordering) : Nat → List (List α) → List α
  | _, [] => []
  | _, [a] => a
  | 0, ls => ls.flatten
  | k + 1, ls => mergeAll cmp k (mergePairs cmp ls)

private theorem mem_mergeAll {α : Type} (cmp : α → α → Ordering)
    (hcmp : ∀ x y, cmp x y = .eq → x = y) :
    ∀ k (ls : List (List α)) {a : α}, (∃ l ∈ ls, a ∈ l) → a ∈ mergeAll cmp k ls := by
  intro k
  induction k with
  | zero =>
    intro ls a ⟨l, hl, hal⟩
    cases ls with
    | nil => exact absurd hl List.not_mem_nil
    | cons x rest =>
      cases rest with
      | nil =>
        have : l = x := by simpa using hl
        simpa [mergeAll, this] using hal
      | cons y ys =>
        simp only [mergeAll, List.mem_flatten]
        exact ⟨l, hl, hal⟩
  | succ k ih =>
    intro ls a h
    cases ls with
    | nil =>
      obtain ⟨_, hnil, _⟩ := h
      exact absurd hnil List.not_mem_nil
    | cons x rest =>
      cases rest with
      | nil =>
        obtain ⟨l, hl, hal⟩ := h
        have : l = x := by simpa using hl
        simpa [mergeAll, this] using hal
      | cons y ys =>
        simp only [mergeAll]
        exact ih (mergePairs cmp (x :: y :: ys)) (mem_mergePairs cmp hcmp h)

private def sortDedup {α : Type} (cmp : α → α → Ordering) (xs : List α) : List α :=
  mergeAll cmp 16 (xs.map fun x => [x])

private theorem mem_sortDedup {α : Type} (cmp : α → α → Ordering)
    (hcmp : ∀ x y, cmp x y = .eq → x = y)
    {xs : List α} {a : α} (h : a ∈ xs) : a ∈ sortDedup cmp xs :=
  mem_mergeAll cmp hcmp 16 _ ⟨[a], List.mem_map.mpr ⟨a, h, rfl⟩, List.mem_cons_self ..⟩

private def canonCut (c : Cut) : Cut :=
  let d := CutCheck.flip c
  if CutCheck.noLater c d then c else d

private theorem mem_insert_cut {x w : Cut} {cs : List Cut} (h : x ∈ CutCheck.insert w cs) :
    x = w ∨ x ∈ cs := by
  induction cs with
  | nil =>
    simp only [CutCheck.insert, List.mem_singleton] at h
    exact Or.inl h
  | cons y ys ih =>
    unfold CutCheck.insert at h
    split at h
    · rcases List.mem_cons.mp h with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr hy
    · rcases List.mem_cons.mp h with rfl | hrec
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hrec with rfl | hys
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem y hys)

private def fastNextPair (v : Nat) (a : Cut) (pre mid : List Cut) : List Cut → List (List Cut)
  | [] => []
  | b :: post =>
    let tail := fastNextPair v a pre (b :: mid) post
    if CutCheck.touches v b then
      match CutCheck.merge (CutCheck.aligned v a) (CutCheck.aligned v b) with
      | none => tail
      | some w =>
        CutCheck.insert (canonCut w) (pre.reverseAux (mid.reverseAux post)) :: tail
    else tail

private def fastNextAux (v : Nat) (pre : List Cut) : List Cut → List (List Cut)
  | [] => []
  | a :: rest =>
    let tail := fastNextAux v (a :: pre) rest
    if CutCheck.touches v a then fastNextPair v a pre [] rest ++ tail
    else tail

private def fastNext (v : Nat) (cuts : List Cut) : List (List Cut) :=
  fastNextAux v [] cuts

private theorem fastNextPair_mem (v : Nat) (a b w : Cut) (pre mid mid0 post : List Cut)
    (hb : CutCheck.touches v b = true)
    (hm : CutCheck.merge (CutCheck.aligned v a) (CutCheck.aligned v b) = some w) :
    CutCheck.insert (canonCut w) (pre.reverse ++ (mid.reverse ++ (mid0 ++ post))) ∈
      fastNextPair v a pre mid (mid0 ++ b :: post) := by
  induction mid0 generalizing mid with
  | nil =>
    simp only [List.nil_append, fastNextPair, hb, ↓reduceIte, hm, List.reverseAux_eq, List.append_assoc]
    exact List.mem_cons_self ..
  | cons x xs ih =>
    simp only [List.cons_append, fastNextPair]
    have hrec := ih (x :: mid)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrec
    split
    · split
      · exact hrec
      · exact List.mem_cons_of_mem _ hrec
    · exact hrec

private theorem fastNextAux_mem (v : Nat) (a b w : Cut) (pre pre0 mid0 post : List Cut)
    (ha : CutCheck.touches v a = true)
    (hb : CutCheck.touches v b = true)
    (hm : CutCheck.merge (CutCheck.aligned v a) (CutCheck.aligned v b) = some w) :
    CutCheck.insert (canonCut w) (pre.reverse ++ (pre0 ++ (mid0 ++ post))) ∈
      fastNextAux v pre (pre0 ++ a :: (mid0 ++ b :: post)) := by
  induction pre0 generalizing pre with
  | nil =>
    simp only [List.nil_append, fastNextAux, ha, ↓reduceIte]
    apply List.mem_append_left
    simpa using fastNextPair_mem v a b w pre [] mid0 post hb hm
  | cons x xs ih =>
    simp only [List.cons_append, fastNextAux]
    have hrec := ih (x :: pre)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrec
    split
    · exact List.mem_append_right _ hrec
    · exact hrec

private theorem selectEach_split {α : Type} {xs : List α} {b : α} {others : List α}
    (h : (b, others) ∈ CutCheck.selectEach xs) : ∃ m s, xs = m ++ b :: s := by
  induction xs generalizing others with
  | nil => cases h
  | cons x rest ih =>
    simp only [CutCheck.selectEach, List.mem_cons, List.mem_map] at h
    rcases h with heq | ⟨⟨b', o'⟩, hmem, heq⟩
    · cases heq
      exact ⟨[], rest, rfl⟩
    · cases heq
      obtain ⟨m, s, rfl⟩ := ih hmem
      exact ⟨x :: m, s, rfl⟩

private theorem selectPairs_split {α : Type} {xs : List α} {a b : α} {rest : List α}
    (h : (a, b, rest) ∈ CutCheck.selectPairs xs) : ∃ p m s, xs = p ++ a :: (m ++ b :: s) := by
  induction xs generalizing rest with
  | nil => cases h
  | cons x tail ih =>
    simp only [CutCheck.selectPairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨b', o'⟩, hmem, heq⟩ | ⟨⟨a', b', o'⟩, hmem, heq⟩
    · cases heq
      obtain ⟨m, s, rfl⟩ := selectEach_split hmem
      exact ⟨[], m, s, rfl⟩
    · cases heq
      obtain ⟨p, m, s, rfl⟩ := ih hmem
      exact ⟨x :: p, m, s, rfl⟩

private theorem filter_split {α : Type} (p : α → Bool) :
    ∀ {xs pre suf : List α} {a : α},
    xs.filter p = pre ++ a :: suf →
    ∃ p1 s1, xs = p1 ++ a :: s1 ∧ p a = true ∧ s1.filter p = suf := by
  intro xs
  induction xs with
  | nil =>
    intro pre suf a h
    cases pre <;> simp at h
  | cons x rest ih =>
    intro pre suf a h
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨p1, s1, rfl, hpa, hsuf⟩ := ih h
      exact ⟨x :: p1, s1, rfl, hpa, hsuf⟩
    · simp only [List.filter_cons, hpx, ↓reduceIte] at h
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], rest, rfl, hpx, rfl⟩
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨_, htail⟩ := h
        obtain ⟨p1, s1, rfl, hpa, hsuf⟩ := ih htail
        exact ⟨x :: p1, s1, rfl, hpa, hsuf⟩

private theorem fastNext_cover {cap : List Nat} (M : Model cap) {board : List Cut} {v : Nat}
    (possible : Feasible M board) (over : 0 < excessAt cap board v) :
    ∃ c ∈ fastNext v board, Feasible M c := by
  obtain ⟨child, hmem, hfeas⟩ := stepCovers M possible over
  unfold CutCheck.next at hmem
  obtain ⟨⟨a, b, rest⟩, hpairs, hmap⟩ := List.mem_filterMap.mp hmem
  cases hm : CutCheck.merge (CutCheck.aligned v a) (CutCheck.aligned v b) with
  | none => simp [hm] at hmap
  | some w =>
    simp only [hm, Option.map_some, Option.some.injEq] at hmap
    subst hmap
    obtain ⟨p0, m0, s0, hfilt⟩ := selectPairs_split hpairs
    obtain ⟨p1, rest1, hboard1, ha, hfilt1⟩ := filter_split (CutCheck.touches v) hfilt
    obtain ⟨m1, s1, hrest1, hb, _⟩ := filter_split (CutCheck.touches v) hfilt1
    have hboard : board = p1 ++ a :: (m1 ++ b :: s1) := by rw [hboard1, hrest1]
    have hwin : CutCheck.insert (canonCut w) (p1 ++ (m1 ++ s1)) ∈ fastNext v board := by
      rw [hboard]
      simpa [fastNext] using fastNextAux_mem v a b w [] p1 m1 s1 ha hb hm
    refine ⟨_, hwin, ?_⟩
    intro c hc
    rcases mem_insert_cut hc with rfl | hrem
    · have hw := hfeas w (List.mem_cons_self ..)
      unfold canonCut
      dsimp only
      split
      · exact hw
      · obtain ⟨hb0, ⟨g, o⟩, hp⟩ := hw
        exact ⟨⟨hb0.2, hb0.1⟩, ⟨g, !o⟩, paintedFlip hp⟩
    · apply possible
      rw [hboard]
      rcases List.mem_append.mp hrem with hp1 | hms1
      · exact List.mem_append_left _ hp1
      · apply List.mem_append_right
        apply List.mem_cons_of_mem
        rcases List.mem_append.mp hms1 with hm1 | hs1
        · exact List.mem_append_left _ hm1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hs1)

private def splitActive (ord : List Nat) (cap : List Nat) :
    List (List Cut) → List (List Cut) → List (List Cut) → List (List Cut) × List (List Cut)
  | [], done, next => (done, next)
  | b :: bs, done, next =>
    match ord.find? (fun v => excessAt cap b v != 0) with
    | none => splitActive ord cap bs (b :: done) next
    | some v =>
      if excessAt cap b v = 0 then splitActive ord cap bs (b :: done) next
      else splitActive ord cap bs done (fastNext v b ++ next)

private theorem splitActive_cover (ord : List Nat) {cap : List Nat} (M : Model cap) :
    ∀ active done next,
    ((∃ b ∈ done, Feasible M b) ∨ (∃ b ∈ next, Feasible M b) ∨ (∃ b ∈ active, Feasible M b)) →
    let res := splitActive ord cap active done next
    (∃ b ∈ res.1, Feasible M b) ∨ (∃ b ∈ res.2, Feasible M b) := by
  intro active
  induction active with
  | nil =>
    intro done next h
    rcases h with hd | hn | ⟨_, hnil, _⟩
    · exact Or.inl hd
    · exact Or.inr hn
    · exact absurd hnil List.not_mem_nil
  | cons b bs ih =>
    intro done next h
    unfold splitActive
    have hcase : ∀ (d' n' : List (List Cut)),
        (∀ x ∈ done, x ∈ d') →
        (∀ x ∈ next, x ∈ n') →
        (Feasible M b → (∃ c ∈ d', Feasible M c) ∨ (∃ c ∈ n', Feasible M c)) →
        (∃ c ∈ (splitActive ord cap bs d' n').1, Feasible M c) ∨
        (∃ c ∈ (splitActive ord cap bs d' n').2, Feasible M c) := by
      intro d' n' hdsub hnsub hbcov
      apply ih d' n'
      rcases h with ⟨x, hx, hfx⟩ | ⟨x, hx, hfx⟩ | ⟨x, hx, hfx⟩
      · exact Or.inl ⟨x, hdsub x hx, hfx⟩
      · exact Or.inr (Or.inl ⟨x, hnsub x hx, hfx⟩)
      · rcases List.mem_cons.mp hx with rfl | hbs
        · rcases hbcov hfx with hd | hn
          · exact Or.inl hd
          · exact Or.inr (Or.inl hn)
        · exact Or.inr (Or.inr ⟨x, hbs, hfx⟩)
    cases hf : ord.find? (fun v => excessAt cap b v != 0) with
    | none =>
      simp only [hf]
      exact hcase (b :: done) next (fun x hx => List.mem_cons_of_mem _ hx) (fun _ hx => hx)
        (fun hfb => Or.inl ⟨b, List.mem_cons_self .., hfb⟩)
    | some v =>
      simp only [hf]
      by_cases hz : excessAt cap b v = 0
      · simp only [hz, ↓reduceIte]
        exact hcase (b :: done) next (fun x hx => List.mem_cons_of_mem _ hx) (fun _ hx => hx)
          (fun hfb => Or.inl ⟨b, List.mem_cons_self .., hfb⟩)
      · simp only [hz, ↓reduceIte]
        exact hcase done (fastNext v b ++ next) (fun _ hx => hx)
          (fun x hx => List.mem_append_right _ hx)
          (fun hfb => by
            obtain ⟨c, hc, hfc⟩ := fastNext_cover M hfb (Nat.pos_of_ne_zero hz)
            exact Or.inr ⟨c, List.mem_append_left _ hc, hfc⟩)

private def fastFrontierAux (ord : List Nat) (cap : List Nat) :
    Nat → List (List Cut) → List (List Cut) → List (List Cut)
  | 0, done, active => done ++ active
  | _, done, [] => done
  | k + 1, done, active =>
    let res := splitActive ord cap active done []
    fastFrontierAux ord cap k res.1 (sortDedup boardCmp res.2)

private theorem fastFrontierAux_cover (ord : List Nat) {cap : List Nat} (M : Model cap) :
    ∀ k done active,
    ((∃ b ∈ done, Feasible M b) ∨ (∃ b ∈ active, Feasible M b)) →
    ∃ c ∈ fastFrontierAux ord cap k done active, Feasible M c := by
  intro k
  induction k with
  | zero =>
    intro done active h
    unfold fastFrontierAux
    rcases h with ⟨b, hb, hfb⟩ | ⟨b, hb, hfb⟩
    · exact ⟨b, List.mem_append_left _ hb, hfb⟩
    · exact ⟨b, List.mem_append_right _ hb, hfb⟩
  | succ k ih =>
    intro done active h
    cases active with
    | nil =>
      rcases h with hd | ⟨_, hnil, _⟩
      · exact hd
      · exact absurd hnil List.not_mem_nil
    | cons a as =>
      unfold fastFrontierAux
      dsimp only
      have hres := splitActive_cover ord M (a :: as) done []
        (match h with | Or.inl hd => Or.inl hd | Or.inr ha => Or.inr (Or.inr ha))
      apply ih
      rcases hres with hd | ⟨c, hc, hfc⟩
      · exact Or.inl hd
      · exact Or.inr ⟨c, mem_sortDedup boardCmp (fun _ _ => boardCmp_eq) hc, hfc⟩

private def fastFrontier (ord : List Nat) (cap : List Nat) (b : List Cut) : List (List Cut) :=
  fastFrontierAux ord cap (b.length + 1) [] [canonical b]

private def fastSeeds (ord : List Nat) (cap : List Nat) (b : List Cut) : List (List Cut) :=
  let fr := fastFrontier ord cap b
  if fr.isEmpty then []
  else sortDedup boardCmp (fr.flatMap fun q => closure q.length q)

private theorem fastFrontier_cover (ord : List Nat) {cap : List Nat} (M : Model cap)
    {b : List Cut} (p : Feasible M b) :
    ∃ c ∈ fastFrontier ord cap b, Feasible M c :=
  fastFrontierAux_cover ord M (b.length + 1) [] [canonical b]
    (Or.inr ⟨canonical b, by simp, feasible_canonical p⟩)

private theorem fastSeeds_cover (ord : List Nat) {cap : List Nat} (M : Model cap)
    {b : List Cut} (p : Feasible M b) :
    ∃ q ∈ fastSeeds ord cap b, Identified M q := by
  obtain ⟨fit, first, possible⟩ := fastFrontier_cover ord M p
  unfold fastSeeds
  dsimp only
  have hne : (fastFrontier ord cap b).isEmpty = false := by
    cases h : fastFrontier ord cap b with
    | nil => rw [h] at first; exact absurd first List.not_mem_nil
    | cons _ _ => rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨q, last, codes⟩ := closure_identified possible (le_refl _)
  exact ⟨q, mem_sortDedup boardCmp (fun _ _ => boardCmp_eq) (List.mem_flatMap.mpr ⟨fit, first, last⟩), codes⟩

private theorem countP_le_of_sublist {α : Type} (p : α → Bool) {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : l₁.countP p ≤ l₂.countP p := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [List.countP_cons]
    cases p a <;> omega
  | cons_cons a _ ih =>
    simp only [List.countP_cons]
    cases p a <;> omega

private theorem sublist_filter_of_forall {α : Type} (p : α → Bool) {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) (hp : ∀ x ∈ l₁, p x = true) : l₁.Sublist (l₂.filter p) := by
  induction h with
  | slnil => simp
  | cons a _ ih =>
    simp only [List.filter_cons]
    cases p a
    · exact ih hp
    · exact List.Sublist.cons a (ih hp)
  | cons_cons a _ ih =>
    have ha : p a = true := hp a (List.mem_cons_self ..)
    simp only [List.filter_cons, ha]
    exact List.Sublist.cons_cons a (ih (fun x hx => hp x (List.mem_cons_of_mem a hx)))

private theorem cap_le_of_sublist (n u : Nat) {a₁ a₂ : Arcs} (h : a₁.Sublist a₂) (v : Nat) :
    ((List.range n).map (actualCap n u a₁)).getD v 0 ≤
    ((List.range n).map (actualCap n u a₂)).getD v 0 := by
  by_cases hv : v < n
  · rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getD_eq_getElem _ _ (by simp [hv])]
    simp only [List.getElem_map, List.getElem_range, actualCap]
    have hc := countP_le_of_sublist (fun vw : Nat × Nat => vw.1 == v) h
    omega
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

private def modelWeaken {c₁ c₂ : List Nat} (M : Model c₁)
    (hle : ∀ v, c₁.getD v 0 ≤ c₂.getD v 0) : Model c₂ where
  side := M.side
  opposite := M.opposite
  capacity := fun v gs nd hit => le_trans (M.capacity v gs nd hit) (hle v)

private theorem feasibleWeaken {c₁ c₂ : List Nat} {M : Model c₁}
    (hle : ∀ v, c₁.getD v 0 ≤ c₂.getD v 0) {b : List Cut} (hf : Feasible M b) :
    Feasible (modelWeaken M hle) b := by
  intro c hc
  obtain ⟨hb, code, hp⟩ := hf c hc
  exact ⟨hb, code, ⟨hp.left, hp.right, hp.forbidsLeft, hp.forbidsRight⟩⟩

private def consistentPartial (must avail : Arcs) : Bool :=
  must.all fun (v, w) =>
    !(must.contains (w, v)) &&
    must.all fun (x, y) => x != w || avail.contains (v, y)

private theorem consistentPartial_of_consistent {a must avail : Arcs}
    (hc : consistent a = true)
    (hm : ∀ e ∈ must, e ∈ a)
    (ha : ∀ e ∈ a, e ∈ avail) : consistentPartial must avail = true := by
  unfold consistentPartial
  rw [List.all_eq_true]
  rintro ⟨v, w⟩ hvw
  have hmem := hm (v, w) hvw
  have h1 := List.all_eq_true.mp hc (v, w) hmem
  have ⟨hno, htr⟩ := Bool.and_eq_true_iff.mp h1
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [Bool.not_eq_true', Bool.eq_false_iff] at hno ⊢
    intro hmv
    exact hno (List.contains_iff_mem.mpr (hm (w, v) (List.contains_iff_mem.mp hmv)))
  · rw [List.all_eq_true]
    rintro ⟨x, y⟩ hxy
    have h2 := List.all_eq_true.mp htr (x, y) (hm (x, y) hxy)
    simp only [Bool.or_eq_true, bne_iff_ne] at h2 ⊢
    rcases h2 with hne | hvy
    · exact Or.inl hne
    · exact Or.inr (List.contains_iff_mem.mpr (ha (v, y) (List.contains_iff_mem.mp hvy)))

private def arcBoxCheckWith (m : Matching) (u n : Nat) (ord : List Nat) (rc : List Cut)
    (leafOk : Arcs → List (List Cut) → Bool) : Nat → Arcs → Arcs → Bool
  | 0, _, _ => false
  | _ + 1, must, [] =>
    if !consistentPartial must must then true
    else leafOk must (fastSeeds ord ((List.range n).map (actualCap n u must)) rc)
  | k + 1, must, e :: rest =>
    let avail := must ++ (e :: rest)
    if !consistentPartial must avail then true
    else if (fastFrontier ord ((List.range n).map (actualCap n u avail)) rc).isEmpty then true
    else
      arcBoxCheckWith m u n ord rc leafOk k must rest &&
      arcBoxCheckWith m u n ord rc leafOk k (must ++ [e]) (rest.filter (· != (e.2, e.1)))

private theorem arcBoxCheckWith_sound {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (bound : S.excess ≤ 6) (ord : List Nat) :
    ∀ k (must rest : Arcs),
    (∃ sub, sub.Sublist rest ∧ actualArcs K = must ++ sub) →
    arcBoxCheckWith K.matching K.numbered.unbranchMask (classes K.matching).length ord
      (rootCuts (classes K.matching).length (forcedGraph K.matching true)
        (forcedGraph K.matching false) K.numbered.unbranchMask)
      (fun a ss => ss.all (checkedProducerSeed K.matching K.numbered.unbranchMask a))
      k must rest = true →
    False := by
  intro k
  have hopt := actual_option K
  have hcons : consistent (actualArcs K) = true := (List.mem_filter.mp hopt).2
  induction k with
  | zero =>
    intro must rest _ hok
    exact Bool.false_ne_true hok
  | succ k ih =>
    intro must rest ⟨sub, hsub, heq⟩ hok
    cases rest with
    | nil =>
      cases hsub
      have hmeq : actualArcs K = must := by simpa using heq
      have hcp : consistentPartial must must = true :=
        consistentPartial_of_consistent hcons (fun e he => hmeq ▸ he) (fun e he => hmeq ▸ he)
      simp only [arcBoxCheckWith, hcp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨q, mq, ids⟩ := fastSeeds_cover ord (exactModel K bound) (physical_feasible K bound)
      have mem : q ∈ fastSeeds ord ((List.range (classes K.matching).length).map
          (actualCap (classes K.matching).length K.numbered.unbranchMask must))
          (rootCuts (classes K.matching).length (forcedGraph K.matching true)
            (forcedGraph K.matching false) K.numbered.unbranchMask) := by
        simpa [hmeq, capList] using mq
      have good := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hok q mem)
      obtain ⟨R⟩ := roster K ids (fun cut hc => by
        obtain ⟨v, hv, ht⟩ := List.any_eq_true.mp (List.all_eq_true.mp good.1 cut hc)
        exact ⟨⟨v, List.mem_range.mp hv⟩, ht⟩)
      obtain ⟨fam, included, order⟩ := roster_exhibits K R ids
      have hbox : BitBox.verify K.matching K.numbered.unbranchMask (actualArcs K) q = true := by
        simpa [hmeq] using good.2
      have hit := BitBox.verify_sound hbox included (ProducerOrder.potentialOfRealization K order)
      exact Bool.false_ne_true hit
    | cons e rs =>
      have hm : ∀ x ∈ must, x ∈ actualArcs K := fun x hx => heq ▸ List.mem_append_left _ hx
      have ha : ∀ x ∈ actualArcs K, x ∈ must ++ (e :: rs) := fun x hx => by
        rw [heq] at hx
        rcases List.mem_append.mp hx with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (hsub.subset h)
      have hcp : consistentPartial must (must ++ e :: rs) = true :=
        consistentPartial_of_consistent hcons hm ha
      simp only [arcBoxCheckWith, hcp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hemp : (fastFrontier ord ((List.range (classes K.matching).length).map
          (actualCap (classes K.matching).length K.numbered.unbranchMask (must ++ e :: rs)))
          (rootCuts (classes K.matching).length (forcedGraph K.matching true)
            (forcedGraph K.matching false) K.numbered.unbranchMask)).isEmpty = true
      · have hsubAll : (actualArcs K).Sublist (must ++ e :: rs) := by
          rw [heq]; exact hsub.append_left must
        have hle := cap_le_of_sublist (classes K.matching).length K.numbered.unbranchMask hsubAll
        obtain ⟨fit, mfit, _⟩ := fastFrontier_cover ord (modelWeaken (exactModel K bound) hle)
          (feasibleWeaken hle (physical_feasible K bound))
        rw [List.isEmpty_iff.mp hemp] at mfit
        exact List.not_mem_nil mfit
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
        cases hsub with
        | cons _ hsub' =>
          exact ih must rs ⟨sub, hsub', heq⟩ hok.1
        | @cons_cons sub' _ _ hsub' =>
          rcases e with ⟨v, w⟩
          have heq' : actualArcs K = (must ++ [(v, w)]) ++ sub' := by
            simpa [List.append_assoc] using heq
          have heMem : (v, w) ∈ actualArcs K := by
            rw [heq]; exact List.mem_append_right _ (List.mem_cons_self ..)
          have hnoRev : (w, v) ∉ actualArcs K := by
            have h1 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcons (v, w) heMem)).1
            simp only [Bool.not_eq_true', Bool.eq_false_iff] at h1
            intro hr
            exact h1 (List.contains_iff_mem.mpr hr)
          have hsubF : sub'.Sublist (rs.filter (· != (w, v))) :=
            sublist_filter_of_forall _ hsub' (fun x hx => by
              cases h : (x != (w, v))
              · exfalso
                have hxeq : x = (w, v) := by simpa using h
                rw [hxeq] at hx
                exact hnoRev (by rw [heq']; exact List.mem_append_right _ hx)
              · rfl)
          exact ih (must ++ [(v, w)]) (rs.filter (· != (w, v))) ⟨sub', hsubF, heq'⟩ hok.2

def checkedProducerCaseOrd (p : Matching × Nat × List Nat) : Bool :=
  let m := p.1
  let u := p.2.1
  let n := (classes m).length
  let g := forcedGraph m true
  let z := forcedGraph m false
  let opps := opportunities n g z u
  let ord := p.2.2 ++ List.range n
  arcBoxCheckWith m u n ord (rootCuts n g z u)
    (fun a ss => ss.all (checkedProducerSeed m u a)) (opps.length + 1) [] opps

theorem rejectProducerCaseOrd {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (ord : List Nat) (K : Realization S) (bound : S.excess ≤ 6)
    (h : checkedProducerCaseOrd (K.matching, K.numbered.unbranchMask, ord) = true) : False := by
  have hsub : (actualArcs K).Sublist (opportunities (classes K.matching).length
      (forcedGraph K.matching true) (forcedGraph K.matching false) K.numbered.unbranchMask) :=
    List.mem_sublists.mp (List.mem_filter.mp (actual_option K)).1
  exact arcBoxCheckWith_sound K bound (ord ++ List.range (classes K.matching).length) _ [] _
    ⟨actualArcs K, hsub, rfl⟩ h

private theorem all_of_take_drop {α : Type} (p : α → Bool) (xs : List α) (k : Nat)
    (h1 : (xs.take k).all p = true) (h2 : (xs.drop k).all p = true) : xs.all p = true := by
  rw [← List.take_append_drop k xs, List.all_append, h1, h2]; rfl

private theorem arcBoxCheckWith_and {m u n ord rc} {f1 f2 : Arcs → List (List Cut) → Bool} :
    ∀ k (must rest : Arcs),
    arcBoxCheckWith m u n ord rc f1 k must rest = true →
    arcBoxCheckWith m u n ord rc f2 k must rest = true →
    arcBoxCheckWith m u n ord rc (fun a ss => f1 a ss && f2 a ss) k must rest = true := by
  intro k
  induction k with
  | zero => intro _ _ h1 _; exact h1
  | succ k ih =>
    intro must rest h1 h2
    cases rest with
    | nil =>
      simp only [arcBoxCheckWith] at h1 h2 ⊢
      by_cases hc : (!consistentPartial must must) = true
      · simp [hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
        simp [h1, h2]
    | cons e rs =>
      simp only [arcBoxCheckWith] at h1 h2 ⊢
      by_cases hc : (!consistentPartial must (must ++ e :: rs)) = true
      · simp [hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
        by_cases he : (fastFrontier ord ((List.range n).map (actualCap n u (must ++ e :: rs))) rc).isEmpty = true
        · simp [he]
        · simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1 h2 ⊢
          exact ⟨ih must rs h1.1 h2.1, ih (must ++ [e]) (rs.filter (· != (e.2, e.1))) h1.2 h2.2⟩

private theorem arcBoxCheckWith_imp {m u n ord rc} {f1 f2 : Arcs → List (List Cut) → Bool}
    (himp : ∀ a ss, f1 a ss = true → f2 a ss = true) :
    ∀ k (must rest : Arcs),
    arcBoxCheckWith m u n ord rc f1 k must rest = true →
    arcBoxCheckWith m u n ord rc f2 k must rest = true := by
  intro k
  induction k with
  | zero => intro _ _ h1; exact h1
  | succ k ih =>
    intro must rest h1
    cases rest with
    | nil =>
      simp only [arcBoxCheckWith] at h1 ⊢
      by_cases hc : (!consistentPartial must must) = true
      · simp [hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact himp _ _ h1
    | cons e rs =>
      simp only [arcBoxCheckWith] at h1 ⊢
      by_cases hc : (!consistentPartial must (must ++ e :: rs)) = true
      · simp [hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        by_cases he : (fastFrontier ord ((List.range n).map (actualCap n u (must ++ e :: rs))) rc).isEmpty = true
        · simp [he]
        · simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1 ⊢
          exact ⟨ih must rs h1.1, ih (must ++ [e]) (rs.filter (· != (e.2, e.1))) h1.2⟩

private def arcSeedSliceOk (m : Matching) (u : Nat) (pref : List Nat) (off len : Nat) : Bool :=
  let n := (classes m).length
  let g := forcedGraph m true
  let z := forcedGraph m false
  let opps := opportunities n g z u
  arcBoxCheckWith m u n (pref ++ List.range n) (rootCuts n g z u)
    (fun a ss => ((ss.drop off).take len).all (checkedProducerSeed m u a)) (opps.length + 1) [] opps

private def arcSeedTailOk (m : Matching) (u : Nat) (pref : List Nat) (off : Nat) : Bool :=
  let n := (classes m).length
  let g := forcedGraph m true
  let z := forcedGraph m false
  let opps := opportunities n g z u
  arcBoxCheckWith m u n (pref ++ List.range n) (rootCuts n g z u)
    (fun a ss => (ss.drop off).all (checkedProducerSeed m u a)) (opps.length + 1) [] opps

private theorem arc_from_seed_chunks (m : Matching) (u : Nat) (pref : List Nat) (s n : Nat)
    (hs : ∀ j < n, arcSeedSliceOk m u pref (j * s) s = true)
    (ht : arcSeedTailOk m u pref (n * s) = true) :
    checkedProducerCaseOrd (m, u, pref) = true := by
  unfold checkedProducerCaseOrd
  dsimp only
  suffices h : ∀ k ≤ n, arcSeedTailOk m u pref ((n - k) * s) = true by
    simpa [arcSeedTailOk] using h n le_rfl
  intro k hk
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    have hlt : n - (k + 1) < n := by omega
    have h1 := hs (n - (k + 1)) hlt
    have h2 : arcSeedTailOk m u pref ((n - (k + 1)) * s + s) = true := by
      have heq : (n - (k + 1)) * s + s = (n - k) * s := by
        rw [← Nat.succ_mul]; congr 1; omega
      rw [heq]; exact ih (by omega)
    unfold arcSeedTailOk at h2 ⊢
    unfold arcSeedSliceOk at h1
    dsimp only at h1 h2 ⊢
    refine arcBoxCheckWith_imp (fun a ss hboth => ?_) _ [] _
      (arcBoxCheckWith_and _ [] _ h1 h2)
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hboth
    rw [← List.drop_drop] at hb
    exact all_of_take_drop _ _ s ha hb

private def arcSubOk (m : Matching) (u : Nat) (pref : List Nat) (k : Nat) (must rest : Arcs) : Bool :=
  let n := (classes m).length
  let g := forcedGraph m true
  let z := forcedGraph m false
  arcBoxCheckWith m u n (pref ++ List.range n) (rootCuts n g z u)
    (fun a ss => ss.all (checkedProducerSeed m u a)) k must rest

private theorem arcSubOk_step {m u pref k must e rest}
    (h1 : arcSubOk m u pref k must rest = true)
    (h2 : arcSubOk m u pref k (must ++ [e]) (rest.filter (· != (e.2, e.1))) = true) :
    arcSubOk m u pref (k + 1) must (e :: rest) = true := by
  unfold arcSubOk at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  unfold arcBoxCheckWith
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact Bool.and_eq_true_iff.mpr ⟨h1, h2⟩

private theorem checked_of_arcSubOk {m u pref opps}
    (hopps : opportunities (classes m).length (forcedGraph m true) (forcedGraph m false) u = opps)
    (h : arcSubOk m u pref (opps.length + 1) [] opps = true) :
    checkedProducerCaseOrd (m, u, pref) = true := by
  unfold checkedProducerCaseOrd
  dsimp only
  rw [hopps]
  unfold arcSubOk at h
  exact h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case22u316 : checkedProducerCaseOrd ([(2,2),(5,1)],316,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case22u300 : checkedProducerCaseOrd ([(2,2),(5,1)],300,[6]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case22u808 : checkedProducerCaseOrd ([(2,2),(5,1)],808,[1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case23u554 : checkedProducerCaseOrd ([(2,2),(5,5)],554,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case23u572 : checkedProducerCaseOrd ([(2,2),(5,5)],572,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case23u556 : checkedProducerCaseOrd ([(2,2),(5,5)],556,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u177 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],177,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u49 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],49,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u161 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],161,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u162 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],162,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u172 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],172,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u140 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],140,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u420 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],420,[1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u164 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],164,[0,2,5,4,8,3,6,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u388 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],388,[2,7,8,3,5,0,1,4,6]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u184 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],184,[1,4,7,6,0,2]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u56 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],56,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u152 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],152,[1,4,7,8,6,0,2]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u168 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],168,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u432 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],432,[1,4,7,2,6,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u176 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],176,[1,4,7,8,2,3,6,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u304 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],304,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u400 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],400,[1,2,0,6,3,4,7,5,8]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u480 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],480,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u224 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],224,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u416 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],416,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case27u448 : checkedProducerCaseOrd ([(2,2),(3,0),(5,1)],448,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u305 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],305,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u49 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],49,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u289 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],289,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u290 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],290,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u308 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],308,[7]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u52 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],52,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u276 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],276,[8,7,6,5,4,3,2,1,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u356 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],356,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u292 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],292,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u324 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],324,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u312 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],312,[7]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u56 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],56,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u280 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],280,[7,4,8,2,6,0,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u360 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],360,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u296 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],296,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u328 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],328,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u304 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],304,[7,4,8,6,2,3,0,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u480 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],480,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u352 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],352,[4]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u416 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],416,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case28u448 : checkedProducerCaseOrd ([(2,2),(3,0),(5,5)],448,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case30u12 : checkedProducerCaseOrd ([(2,2),(3,0),(4,4),(5,5)],12,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case30u20 : checkedProducerCaseOrd ([(2,2),(3,0),(4,4),(5,5)],20,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case30u40 : checkedProducerCaseOrd ([(2,2),(3,0),(4,4),(5,5)],40,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case30u48 : checkedProducerCaseOrd ([(2,2),(3,0),(4,4),(5,5)],48,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case34u801 : checkedProducerCaseOrd ([(1,2),(5,1)],801,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case34u316 : checkedProducerCaseOrd ([(1,2),(5,1)],316,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u177 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],177,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u49 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],49,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u417 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],417,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u161 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],161,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u289 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],289,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u385 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],385,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u162 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],162,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u172 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],172,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u140 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],140,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u420 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],420,[1,5,3,4,2,8,6,7,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u164 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],164,[4]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u388_b0 : arcSubOk [(1,2),(3,0),(5,1)] 388 [3,7,1,4,8,6,0,5,2] 4 [] [(1,5),(4,5),(6,5)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u388_b1 : arcSubOk [(1,2),(3,0),(5,1)] 388 [3,7,1,4,8,6,0,5,2] 4 [(0,5)] [(1,5),(4,5),(6,5)] = true := by decide +kernel
private theorem case39u388 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],388,[3,7,1,4,8,6,0,5,2]) = true :=
  checked_of_arcSubOk (opps := [(0,5),(1,5),(4,5),(6,5)]) (by decide +kernel) (arcSubOk_step case39u388_b0 case39u388_b1)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u184 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],184,[1,6,0,2]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u168 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],168,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u176 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],176,[7,8,1,3,4,5,0,6,2]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u480 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],480,[1,4,0,2]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u224 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],224,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u416 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],416,[1,3,4,0,2,6]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case39u448 : checkedProducerCaseOrd ([(1,2),(3,0),(5,1)],448,[8,7,6,5,4,3,2,1,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case55u278 : checkedProducerCaseOrd ([(0,1),(2,2)],278,[6,4,5,8,1,0,7,2,9,3]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case55u316_b0 : arcSubOk [(0,1),(2,2)] 316 [9,2,8,5,0,4,6,3,7,1] 2 [] [(7,9)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case55u316_b1 : arcSubOk [(0,1),(2,2)] 316 [9,2,8,5,0,4,6,3,7,1] 1 [(7,6)] [] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case55u316_b2 : arcSubOk [(0,1),(2,2)] 316 [9,2,8,5,0,4,6,3,7,1] 1 [(7,6),(7,9)] [] = true := by decide +kernel
private theorem case55u316 : checkedProducerCaseOrd ([(0,1),(2,2)],316,[9,2,8,5,0,4,6,3,7,1]) = true :=
  checked_of_arcSubOk (opps := [(7,6),(7,9)]) (by decide +kernel) (arcSubOk_step case55u316_b0 (arcSubOk_step case55u316_b1 case55u316_b2))
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case55u284 : checkedProducerCaseOrd ([(0,1),(2,2)],284,[2,3,4,8,1,5,6,0,9,7]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case55u820_b0 : arcSubOk [(0,1),(2,2)] 820 [9,2,0,4,6,1,7,8,5,3] 2 [] [(7,6)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case55u820_b1 : arcSubOk [(0,1),(2,2)] 820 [9,2,0,4,6,1,7,8,5,3] 2 [(6,3)] [(7,6)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case55u820_b2 : arcSubOk [(0,1),(2,2)] 820 [9,2,0,4,6,1,7,8,5,3] 3 [(3,6)] [(7,6)] = true := by decide +kernel
private theorem case55u820 : checkedProducerCaseOrd ([(0,1),(2,2)],820,[9,2,0,4,6,1,7,8,5,3]) = true :=
  checked_of_arcSubOk (opps := [(3,6),(6,3),(7,6)]) (by decide +kernel) (arcSubOk_step (arcSubOk_step case55u820_b0 case55u820_b1) case55u820_b2)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case55u308_b0 : arcSubOk [(0,1),(2,2)] 308 [1,2,8,6,9,7,3,0] 4 [] [(6,3),(7,6),(7,9)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case55u308_b1 : arcSubOk [(0,1),(2,2)] 308 [1,2,8,6,9,7,3,0] 4 [(3,6)] [(7,6),(7,9)] = true := by decide +kernel
private theorem case55u308 : checkedProducerCaseOrd ([(0,1),(2,2)],308,[1,2,8,6,9,7,3,0]) = true :=
  checked_of_arcSubOk (opps := [(3,6),(6,3),(7,6),(7,9)]) (by decide +kernel) (arcSubOk_step case55u308_b0 case55u308_b1)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case55u788 : checkedProducerCaseOrd ([(0,1),(2,2)],788,[1,2,8,5,6,3,7,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u177 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],177,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u145 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],145,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u161 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],161,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u154 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],154,[5,8,2,4,6,7,3,0,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u26_b0 : arcSubOk [(0,1),(2,2),(3,0)] 26 [2,7,4,5,8,6,3,1,0] 7 [] [(0,7),(2,7),(5,7),(6,7),(6,8),(8,5)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u26_b1 : arcSubOk [(0,1),(2,2),(3,0)] 26 [2,7,4,5,8,6,3,1,0] 7 [(0,5)] [(0,7),(2,7),(5,7),(6,7),(6,8),(8,5)] = true := by decide +kernel
private theorem case56u26 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],26,[2,7,4,5,8,6,3,1,0]) = true :=
  checked_of_arcSubOk (opps := [(0,5),(0,7),(2,7),(5,7),(6,7),(6,8),(8,5)]) (by decide +kernel) (arcSubOk_step case56u26_b0 case56u26_b1)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u138 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],138,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u146 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],146,[5,2,6,0,4,1,3,7,8]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u148 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],148,[5,3,1,6,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u440_s0 : arcSeedSliceOk [(0,1),(2,2),(3,0)] 440 [2,3,7,6,1,0] 0 8 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u440_s1 : arcSeedSliceOk [(0,1),(2,2),(3,0)] 440 [2,3,7,6,1,0] 8 8 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u440_s2 : arcSeedSliceOk [(0,1),(2,2),(3,0)] 440 [2,3,7,6,1,0] 16 8 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u440_s3 : arcSeedSliceOk [(0,1),(2,2),(3,0)] 440 [2,3,7,6,1,0] 24 8 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u440_s4 : arcSeedSliceOk [(0,1),(2,2),(3,0)] 440 [2,3,7,6,1,0] 32 8 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u440_s5 : arcSeedSliceOk [(0,1),(2,2),(3,0)] 440 [2,3,7,6,1,0] 40 8 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u440_s6 : arcSeedSliceOk [(0,1),(2,2),(3,0)] 440 [2,3,7,6,1,0] 48 8 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u440_s7 : arcSeedSliceOk [(0,1),(2,2),(3,0)] 440 [2,3,7,6,1,0] 56 8 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u440_tail : arcSeedTailOk [(0,1),(2,2),(3,0)] 440 [2,3,7,6,1,0] 64 = true := by decide +kernel
private theorem case56u440 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],440,[2,3,7,6,1,0]) = true := by
  refine arc_from_seed_chunks [(0,1),(2,2),(3,0)] 440 [2,3,7,6,1,0] 8 8 ?_ case56u440_tail
  intro j hj
  match j, hj with
  | 0, _ => exact case56u440_s0
  | 1, _ => exact case56u440_s1
  | 2, _ => exact case56u440_s2
  | 3, _ => exact case56u440_s3
  | 4, _ => exact case56u440_s4
  | 5, _ => exact case56u440_s5
  | 6, _ => exact case56u440_s6
  | 7, _ => exact case56u440_s7
  | _ + 8, h => omega
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u184_b0 : arcSubOk [(0,1),(2,2),(3,0)] 184 [7,5,2,4,6,3,0,1,8] 1 [] [] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u184_b1 : arcSubOk [(0,1),(2,2),(3,0)] 184 [7,5,2,4,6,3,0,1,8] 1 [(6,8)] [] = true := by decide +kernel
private theorem case56u184 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],184,[7,5,2,4,6,3,0,1,8]) = true :=
  checked_of_arcSubOk (opps := [(6,8)]) (by decide +kernel) (arcSubOk_step case56u184_b0 case56u184_b1)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u312_b0 : arcSubOk [(0,1),(2,2),(3,0)] 312 [7,2,3,1,4,8,6,0,5] 3 [] [(2,7),(6,7)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u312_b1 : arcSubOk [(0,1),(2,2),(3,0)] 312 [7,2,3,1,4,8,6,0,5] 3 [(0,7)] [(2,7),(6,7)] = true := by decide +kernel
private theorem case56u312 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],312,[7,2,3,1,4,8,6,0,5]) = true :=
  checked_of_arcSubOk (opps := [(0,7),(2,7),(6,7)]) (by decide +kernel) (arcSubOk_step case56u312_b0 case56u312_b1)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u56 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],56,[3,1,8,4,2,7,6,5,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u408 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],408,[7,5,2,4,0,6,3,8,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u152 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],152,[2,3,7,5,6,1,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u280 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],280,[3,4,8,1,7,2,5,6,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u424 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],424,[0,2,4,5,6,7,1,3,8]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u168_b0 : arcSubOk [(0,1),(2,2),(3,0)] 168 [3,0,8,7,5,6,2,1,4] 5 [] [(2,4),(6,4),(6,8),(8,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u168_b1 : arcSubOk [(0,1),(2,2),(3,0)] 168 [3,0,8,7,5,6,2,1,4] 4 [(1,4)] [(6,4),(6,8),(8,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u168_b2 : arcSubOk [(0,1),(2,2),(3,0)] 168 [3,0,8,7,5,6,2,1,4] 3 [(1,4),(2,4)] [(6,8),(8,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u168_b3 : arcSubOk [(0,1),(2,2),(3,0)] 168 [3,0,8,7,5,6,2,1,4] 2 [(1,4),(2,4),(6,4)] [(8,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u168_b4 : arcSubOk [(0,1),(2,2),(3,0)] 168 [3,0,8,7,5,6,2,1,4] 2 [(1,4),(2,4),(6,4),(6,8)] [(8,4)] = true := by decide +kernel
private theorem case56u168 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],168,[3,0,8,7,5,6,2,1,4]) = true :=
  checked_of_arcSubOk (opps := [(1,4),(2,4),(6,4),(6,8),(8,4)]) (by decide +kernel) (arcSubOk_step case56u168_b0 (arcSubOk_step case56u168_b1 (arcSubOk_step case56u168_b2 (arcSubOk_step case56u168_b3 case56u168_b4))))
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u296_b0 : arcSubOk [(0,1),(2,2),(3,0)] 296 [5,4,7,0,2,6,8,3,1] 7 [] [(1,4),(2,4),(2,7),(4,7),(6,4),(6,7)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u296_b1 : arcSubOk [(0,1),(2,2),(3,0)] 296 [5,4,7,0,2,6,8,3,1] 7 [(0,7)] [(1,4),(2,4),(2,7),(4,7),(6,4),(6,7)] = true := by decide +kernel
private theorem case56u296 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],296,[5,4,7,0,2,6,8,3,1]) = true :=
  checked_of_arcSubOk (opps := [(0,7),(1,4),(2,4),(2,7),(4,7),(6,4),(6,7)]) (by decide +kernel) (arcSubOk_step case56u296_b0 case56u296_b1)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u392 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],392,[0,2,1,6,3,5,7,4,8]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u432 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],432,[2,4,8,5,1,7,6,0,3]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u176 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],176,[8,2,1,3,0,4,5,6,7]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u464 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],464,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u208 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],208,[5,3,1,0,2]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u400 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],400,[4,7,8,1,2,3,5,6,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u416_b0 : arcSubOk [(0,1),(2,2),(3,0)] 416 [8,0,5,1,2,4,6,7,3] 4 [] [(2,4),(3,4),(6,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u416_b1 : arcSubOk [(0,1),(2,2),(3,0)] 416 [8,0,5,1,2,4,6,7,3] 3 [(1,4)] [(3,4),(6,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u416_b2 : arcSubOk [(0,1),(2,2),(3,0)] 416 [8,0,5,1,2,4,6,7,3] 2 [(1,4),(2,4)] [(6,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u416_b3 : arcSubOk [(0,1),(2,2),(3,0)] 416 [8,0,5,1,2,4,6,7,3] 2 [(1,4),(2,4),(3,4)] [(6,4)] = true := by decide +kernel
private theorem case56u416 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],416,[8,0,5,1,2,4,6,7,3]) = true :=
  checked_of_arcSubOk (opps := [(1,4),(2,4),(3,4),(6,4)]) (by decide +kernel) (arcSubOk_step case56u416_b0 (arcSubOk_step case56u416_b1 (arcSubOk_step case56u416_b2 case56u416_b3)))
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case56u448 : checkedProducerCaseOrd ([(0,1),(2,2),(3,0)],448,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case57u278 : checkedProducerCaseOrd ([(0,1),(1,2)],278,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case57u786 : checkedProducerCaseOrd ([(0,1),(1,2)],786,[2,1,5,8,3,6,7,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case57u316_b0 : arcSubOk [(0,1),(1,2)] 316 [9,0,8,5,7,4,6,3,2,1] 2 [] [(7,9)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case57u316_b1 : arcSubOk [(0,1),(1,2)] 316 [9,0,8,5,7,4,6,3,2,1] 2 [(7,6)] [(7,9)] = true := by decide +kernel
private theorem case57u316 : checkedProducerCaseOrd ([(0,1),(1,2)],316,[9,0,8,5,7,4,6,3,2,1]) = true :=
  checked_of_arcSubOk (opps := [(7,6),(7,9)]) (by decide +kernel) (arcSubOk_step case57u316_b0 case57u316_b1)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case57u308 : checkedProducerCaseOrd ([(0,1),(1,2)],308,[1,9,6,7,3,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case57u816 : checkedProducerCaseOrd ([(0,1),(1,2)],816,[1,2,3,6,7,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case58u42 : checkedProducerCaseOrd ([(0,1),(1,2),(5,4)],42,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case58u60_b0 : arcSubOk [(0,1),(1,2),(5,4)] 60 [8,0,3,5,4,7,6,2,1] 2 [] [(7,8)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case58u60_b1 : arcSubOk [(0,1),(1,2),(5,4)] 60 [8,0,3,5,4,7,6,2,1] 2 [(7,6)] [(7,8)] = true := by decide +kernel
private theorem case58u60 : checkedProducerCaseOrd ([(0,1),(1,2),(5,4)],60,[8,0,3,5,4,7,6,2,1]) = true :=
  checked_of_arcSubOk (opps := [(7,6),(7,8)]) (by decide +kernel) (arcSubOk_step case58u60_b0 case58u60_b1)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case58u44 : checkedProducerCaseOrd ([(0,1),(1,2),(5,4)],44,[1,8,6,7,4,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case58u292 : checkedProducerCaseOrd ([(0,1),(1,2),(5,4)],292,[1,3,4,6,7,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case59u262 : checkedProducerCaseOrd ([(0,1),(1,2),(4,5)],262,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case59u292 : checkedProducerCaseOrd ([(0,1),(1,2),(4,5)],292,[0,3,4,6,7,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case59u312 : checkedProducerCaseOrd ([(0,1),(1,2),(4,5)],312,[0,6,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case60u12 : checkedProducerCaseOrd ([(0,1),(1,2),(4,5),(5,4)],12,[6,4,5,1,7,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case60u56 : checkedProducerCaseOrd ([(0,1),(1,2),(4,5),(5,4)],56,[0,6,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u177 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],177,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u145 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],145,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u161 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],161,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u154 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],154,[5,8,2,4,6,7,3,0,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u26 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],26,[1,3,4,7,8,2,5,0,6]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u138 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],138,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u402 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],402,[1,4,7,8,2,3,5,6,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u146 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],146,[5,2,6,0,4,1,3,7,8]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u274 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],274,[2,3,6,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u386 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],386,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u148 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],148,[5,8,3,1,6,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u184 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],184,[7,5,2,4,6,3,0,1,8]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u56 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],56,[3,1,8,4,2,7,6,5,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u152 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],152,[2,8,5,6,0,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u168_b0 : arcSubOk [(0,1),(1,2),(3,0)] 168 [8,0,3,5,2,7,4,1,6] 5 [] [(2,4),(6,4),(6,8),(8,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u168_b1 : arcSubOk [(0,1),(1,2),(3,0)] 168 [8,0,3,5,2,7,4,1,6] 4 [(1,4)] [(6,4),(6,8),(8,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u168_b2 : arcSubOk [(0,1),(1,2),(3,0)] 168 [8,0,3,5,2,7,4,1,6] 3 [(1,4),(2,4)] [(6,8),(8,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u168_b3 : arcSubOk [(0,1),(1,2),(3,0)] 168 [8,0,3,5,2,7,4,1,6] 3 [(1,4),(2,4),(6,4)] [(6,8),(8,4)] = true := by decide +kernel
private theorem case61u168 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],168,[8,0,3,5,2,7,4,1,6]) = true :=
  checked_of_arcSubOk (opps := [(1,4),(2,4),(6,4),(6,8),(8,4)]) (by decide +kernel) (arcSubOk_step case61u168_b0 (arcSubOk_step case61u168_b1 (arcSubOk_step case61u168_b2 case61u168_b3)))
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u432 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],432,[2,4,8,6,1,3,5,0,7]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u176 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],176,[2,8,3,1,6,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u304 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],304,[1,2,3,7,6,4,0,5,8]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u464 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],464,[8,7,6,5,4,3,2,1,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u208 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],208,[1,5,3,8,0,2]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u400 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],400,[8,7,2,3,5,4,6,1,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u416_b0 : arcSubOk [(0,1),(1,2),(3,0)] 416 [7,8,0,2,3,5,6,1,4] 3 [] [(3,4),(6,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u416_b1 : arcSubOk [(0,1),(1,2),(3,0)] 416 [7,8,0,2,3,5,6,1,4] 2 [(2,4)] [(6,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u416_b2 : arcSubOk [(0,1),(1,2),(3,0)] 416 [7,8,0,2,3,5,6,1,4] 2 [(2,4),(3,4)] [(6,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u416_b3 : arcSubOk [(0,1),(1,2),(3,0)] 416 [7,8,0,2,3,5,6,1,4] 3 [(1,4)] [(3,4),(6,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u416_b4 : arcSubOk [(0,1),(1,2),(3,0)] 416 [7,8,0,2,3,5,6,1,4] 2 [(1,4),(2,4)] [(6,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u416_b5 : arcSubOk [(0,1),(1,2),(3,0)] 416 [7,8,0,2,3,5,6,1,4] 2 [(1,4),(2,4),(3,4)] [(6,4)] = true := by decide +kernel
private theorem case61u416 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],416,[7,8,0,2,3,5,6,1,4]) = true :=
  checked_of_arcSubOk (opps := [(1,4),(2,4),(3,4),(6,4)]) (by decide +kernel) (arcSubOk_step (arcSubOk_step case61u416_b0 (arcSubOk_step case61u416_b1 case61u416_b2)) (arcSubOk_step case61u416_b3 (arcSubOk_step case61u416_b4 case61u416_b5)))
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case61u448 : checkedProducerCaseOrd ([(0,1),(1,2),(3,0)],448,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case62u562_b0 : arcSubOk [(0,1),(1,5)] 562 [0,6,3,5,2,4,7,8,9,1] 5 [] [(3,6),(6,3),(8,6),(8,7)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case62u562_b1 : arcSubOk [(0,1),(1,5)] 562 [0,6,3,5,2,4,7,8,9,1] 4 [(2,7)] [(6,3),(8,6),(8,7)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case62u562_b2 : arcSubOk [(0,1),(1,5)] 562 [0,6,3,5,2,4,7,8,9,1] 4 [(2,7),(3,6)] [(8,6),(8,7)] = true := by decide +kernel
private theorem case62u562 : checkedProducerCaseOrd ([(0,1),(1,5)],562,[0,6,3,5,2,4,7,8,9,1]) = true :=
  checked_of_arcSubOk (opps := [(2,7),(3,6),(6,3),(8,6),(8,7)]) (by decide +kernel) (arcSubOk_step case62u562_b0 (arcSubOk_step case62u562_b1 case62u562_b2))
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case62u658 : checkedProducerCaseOrd ([(0,1),(1,5)],658,[2,1,9,3,5,6,8,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case62u572 : checkedProducerCaseOrd ([(0,1),(1,5)],572,[0,6,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case62u564 : checkedProducerCaseOrd ([(0,1),(1,5)],564,[1,6,7,8,3,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case62u660 : checkedProducerCaseOrd ([(0,1),(1,5)],660,[1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case62u568 : checkedProducerCaseOrd ([(0,1),(1,5)],568,[1,7,6,8,2,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case62u976 : checkedProducerCaseOrd ([(0,1),(1,5)],976,[9,8,7,6,5,4,3,2,1,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case62u720 : checkedProducerCaseOrd ([(0,1),(1,5)],720,[4,6,7,9,1,2,3,5,8,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case63u262 : checkedProducerCaseOrd ([(0,1),(1,5),(4,2)],262,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case63u268 : checkedProducerCaseOrd ([(0,1),(1,5),(4,2)],268,[6]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case63u452 : checkedProducerCaseOrd ([(0,1),(1,5),(4,2)],452,[3,4,0,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case63u324 : checkedProducerCaseOrd ([(0,1),(1,5),(4,2)],324,[8,3,4,0,6,5,2,7,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case63u312 : checkedProducerCaseOrd ([(0,1),(1,5),(4,2)],312,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case63u304 : checkedProducerCaseOrd ([(0,1),(1,5),(4,2)],304,[1,2,6,7,3,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u305 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],305,[2,0,4,7,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u273 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],273,[]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u289 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],289,[2,7,1]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u306_b0 : arcSubOk [(0,1),(1,5),(3,0)] 306 [2,6,4,1,3,7,5,8,0] 2 [] [(7,6)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u306_b1 : arcSubOk [(0,1),(1,5),(3,0)] 306 [2,6,4,1,3,7,5,8,0] 2 [(3,6)] [(7,6)] = true := by decide +kernel
private theorem case64u306 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],306,[2,6,4,1,3,7,5,8,0]) = true :=
  checked_of_arcSubOk (opps := [(3,6),(7,6)]) (by decide +kernel) (arcSubOk_step case64u306_b0 case64u306_b1)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u50_b0 : arcSubOk [(0,1),(1,5),(3,0)] 50 [2,1,4,3,8,5,7,6,0] 5 [] [(3,6),(3,8),(7,6),(7,8)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u50_b1 : arcSubOk [(0,1),(1,5),(3,0)] 50 [2,1,4,3,8,5,7,6,0] 5 [(2,8)] [(3,6),(3,8),(7,6),(7,8)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u50_b2 : arcSubOk [(0,1),(1,5),(3,0)] 50 [2,1,4,3,8,5,7,6,0] 5 [(0,8)] [(3,6),(3,8),(7,6),(7,8)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u50_b3 : arcSubOk [(0,1),(1,5),(3,0)] 50 [2,1,4,3,8,5,7,6,0] 4 [(0,8),(2,8)] [(3,8),(7,6),(7,8)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u50_b4 : arcSubOk [(0,1),(1,5),(3,0)] 50 [2,1,4,3,8,5,7,6,0] 3 [(0,8),(2,8),(3,6)] [(7,6),(7,8)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u50_b5 : arcSubOk [(0,1),(1,5),(3,0)] 50 [2,1,4,3,8,5,7,6,0] 3 [(0,8),(2,8),(3,6),(3,8)] [(7,6),(7,8)] = true := by decide +kernel
private theorem case64u50 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],50,[2,1,4,3,8,5,7,6,0]) = true :=
  checked_of_arcSubOk (opps := [(0,8),(2,8),(3,6),(3,8),(7,6),(7,8)]) (by decide +kernel) (arcSubOk_step (arcSubOk_step case64u50_b0 case64u50_b1) (arcSubOk_step case64u50_b2 (arcSubOk_step case64u50_b3 (arcSubOk_step case64u50_b4 case64u50_b5))))
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u338 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],338,[1,4,6,8,2,3,5,7,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u82_b0 : arcSubOk [(0,1),(1,5),(3,0)] 82 [2,5,3,7,0] 4 [] [(2,8),(3,8),(7,8)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u82_b1 : arcSubOk [(0,1),(1,5),(3,0)] 82 [2,5,3,7,0] 4 [(0,8)] [(2,8),(3,8),(7,8)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u82_b2 : arcSubOk [(0,1),(1,5),(3,0)] 82 [2,5,3,7,0] 4 [(0,5)] [(2,8),(3,8),(7,8)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u82_b3 : arcSubOk [(0,1),(1,5),(3,0)] 82 [2,5,3,7,0] 4 [(0,5),(0,8)] [(2,8),(3,8),(7,8)] = true := by decide +kernel
private theorem case64u82 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],82,[2,5,3,7,0]) = true :=
  checked_of_arcSubOk (opps := [(0,5),(0,8),(2,8),(3,8),(7,8)]) (by decide +kernel) (arcSubOk_step (arcSubOk_step case64u82_b0 case64u82_b1) (arcSubOk_step case64u82_b2 case64u82_b3))
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u274 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],274,[1,2,3,7,5,6,0,4,8]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u290_b0 : arcSubOk [(0,1),(1,5),(3,0)] 290 [2,5,1,3,8,7,6,4,0] 6 [] [(3,4),(3,6),(6,4),(7,4),(7,6)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u290_b1 : arcSubOk [(0,1),(1,5),(3,0)] 290 [2,5,1,3,8,7,6,4,0] 5 [(2,4)] [(3,6),(6,4),(7,4),(7,6)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u290_b2 : arcSubOk [(0,1),(1,5),(3,0)] 290 [2,5,1,3,8,7,6,4,0] 4 [(2,4),(3,4)] [(6,4),(7,4),(7,6)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u290_b3 : arcSubOk [(0,1),(1,5),(3,0)] 290 [2,5,1,3,8,7,6,4,0] 3 [(2,4),(3,4),(3,6)] [(7,4),(7,6)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u290_b4 : arcSubOk [(0,1),(1,5),(3,0)] 290 [2,5,1,3,8,7,6,4,0] 2 [(2,4),(3,4),(3,6),(6,4)] [(7,6)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u290_b5 : arcSubOk [(0,1),(1,5),(3,0)] 290 [2,5,1,3,8,7,6,4,0] 2 [(2,4),(3,4),(3,6),(6,4),(7,4)] [(7,6)] = true := by decide +kernel
private theorem case64u290 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],290,[2,5,1,3,8,7,6,4,0]) = true :=
  checked_of_arcSubOk (opps := [(2,4),(3,4),(3,6),(6,4),(7,4),(7,6)]) (by decide +kernel) (arcSubOk_step case64u290_b0 (arcSubOk_step case64u290_b1 (arcSubOk_step case64u290_b2 (arcSubOk_step case64u290_b3 (arcSubOk_step case64u290_b4 case64u290_b5)))))
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u322_b0 : arcSubOk [(0,1),(1,5),(3,0)] 322 [2,1,8,5,3,7,0] 4 [] [(2,4),(3,4),(7,4)] = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u322_b1 : arcSubOk [(0,1),(1,5),(3,0)] 322 [2,1,8,5,3,7,0] 4 [(0,5)] [(2,4),(3,4),(7,4)] = true := by decide +kernel
private theorem case64u322 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],322,[2,1,8,5,3,7,0]) = true :=
  checked_of_arcSubOk (opps := [(0,5),(2,4),(3,4),(7,4)]) (by decide +kernel) (arcSubOk_step case64u322_b0 case64u322_b1)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u276 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],276,[1,5,6,3,7,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u312 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],312,[2,7,1,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u56 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],56,[1,6,7,2,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u344 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],344,[2,1,7,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u88 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],88,[1,2,0,7,5,3,4,6,8]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u280 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],280,[3,4,8,1,2,5,6,0,7]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u296 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],296,[0,2,1,7,3,4,5,6,8]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u328 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],328,[0,2,1,7,5,3,4,6,8]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u304 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],304,[8,2,6,5,7,1,3,4,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u464 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],464,[2,3,1,0]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u336 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],336,[2,4,6,1,3,0,7,8,5]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case64u400 : checkedProducerCaseOrd ([(0,1),(1,5),(3,0)],400,[1,5,3,6,0,2]) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem case68u57 : checkedProducerCaseOrd ([(0,4),(1,2),(5,1)],57,[]) = true := by decide +kernel
private def exactMenuOrd : List (Matching × Nat × List Nat) := [([(2,2),(5,1)],316,[]),([(2,2),(5,1)],300,[6]),([(2,2),(5,1)],808,[1]),([(2,2),(5,5)],554,[]),([(2,2),(5,5)],572,[]),([(2,2),(5,5)],556,[]),([(2,2),(3,0),(5,1)],177,[]),([(2,2),(3,0),(5,1)],49,[]),([(2,2),(3,0),(5,1)],161,[]),([(2,2),(3,0),(5,1)],162,[]),([(2,2),(3,0),(5,1)],172,[]),([(2,2),(3,0),(5,1)],140,[]),([(2,2),(3,0),(5,1)],420,[1]),([(2,2),(3,0),(5,1)],164,[0,2,5,4,8,3,6,1]),([(2,2),(3,0),(5,1)],388,[2,7,8,3,5,0,1,4,6]),([(2,2),(3,0),(5,1)],184,[1,4,7,6,0,2]),([(2,2),(3,0),(5,1)],56,[]),([(2,2),(3,0),(5,1)],152,[1,4,7,8,6,0,2]),([(2,2),(3,0),(5,1)],168,[]),([(2,2),(3,0),(5,1)],432,[1,4,7,2,6,0]),([(2,2),(3,0),(5,1)],176,[1,4,7,8,2,3,6,0]),([(2,2),(3,0),(5,1)],304,[]),([(2,2),(3,0),(5,1)],400,[1,2,0,6,3,4,7,5,8]),([(2,2),(3,0),(5,1)],480,[]),([(2,2),(3,0),(5,1)],224,[]),([(2,2),(3,0),(5,1)],416,[]),([(2,2),(3,0),(5,1)],448,[]),([(2,2),(3,0),(5,5)],305,[]),([(2,2),(3,0),(5,5)],49,[]),([(2,2),(3,0),(5,5)],289,[]),([(2,2),(3,0),(5,5)],290,[]),([(2,2),(3,0),(5,5)],308,[7]),([(2,2),(3,0),(5,5)],52,[]),([(2,2),(3,0),(5,5)],276,[8,7,6,5,4,3,2,1,0]),([(2,2),(3,0),(5,5)],356,[]),([(2,2),(3,0),(5,5)],292,[]),([(2,2),(3,0),(5,5)],324,[]),([(2,2),(3,0),(5,5)],312,[7]),([(2,2),(3,0),(5,5)],56,[]),([(2,2),(3,0),(5,5)],280,[7,4,8,2,6,0,1]),([(2,2),(3,0),(5,5)],360,[]),([(2,2),(3,0),(5,5)],296,[]),([(2,2),(3,0),(5,5)],328,[]),([(2,2),(3,0),(5,5)],304,[7,4,8,6,2,3,0,1]),([(2,2),(3,0),(5,5)],480,[]),([(2,2),(3,0),(5,5)],352,[4]),([(2,2),(3,0),(5,5)],416,[]),([(2,2),(3,0),(5,5)],448,[]),([(2,2),(3,0),(4,4),(5,5)],12,[]),([(2,2),(3,0),(4,4),(5,5)],20,[]),([(2,2),(3,0),(4,4),(5,5)],40,[]),([(2,2),(3,0),(4,4),(5,5)],48,[]),([(1,2),(5,1)],801,[]),([(1,2),(5,1)],316,[]),([(1,2),(3,0),(5,1)],177,[]),([(1,2),(3,0),(5,1)],49,[]),([(1,2),(3,0),(5,1)],417,[]),([(1,2),(3,0),(5,1)],161,[]),([(1,2),(3,0),(5,1)],289,[]),([(1,2),(3,0),(5,1)],385,[]),([(1,2),(3,0),(5,1)],162,[]),([(1,2),(3,0),(5,1)],172,[]),([(1,2),(3,0),(5,1)],140,[]),([(1,2),(3,0),(5,1)],420,[1,5,3,4,2,8,6,7,0]),([(1,2),(3,0),(5,1)],164,[4]),([(1,2),(3,0),(5,1)],388,[3,7,1,4,8,6,0,5,2]),([(1,2),(3,0),(5,1)],184,[1,6,0,2]),([(1,2),(3,0),(5,1)],168,[]),([(1,2),(3,0),(5,1)],176,[7,8,1,3,4,5,0,6,2]),([(1,2),(3,0),(5,1)],480,[1,4,0,2]),([(1,2),(3,0),(5,1)],224,[]),([(1,2),(3,0),(5,1)],416,[1,3,4,0,2,6]),([(1,2),(3,0),(5,1)],448,[8,7,6,5,4,3,2,1,0]),([(0,1),(2,2)],278,[6,4,5,8,1,0,7,2,9,3]),([(0,1),(2,2)],316,[9,2,8,5,0,4,6,3,7,1]),([(0,1),(2,2)],284,[2,3,4,8,1,5,6,0,9,7]),([(0,1),(2,2)],820,[9,2,0,4,6,1,7,8,5,3]),([(0,1),(2,2)],308,[1,2,8,6,9,7,3,0]),([(0,1),(2,2)],788,[1,2,8,5,6,3,7,0]),([(0,1),(2,2),(3,0)],177,[]),([(0,1),(2,2),(3,0)],145,[]),([(0,1),(2,2),(3,0)],161,[]),([(0,1),(2,2),(3,0)],154,[5,8,2,4,6,7,3,0,1]),([(0,1),(2,2),(3,0)],26,[2,7,4,5,8,6,3,1,0]),([(0,1),(2,2),(3,0)],138,[]),([(0,1),(2,2),(3,0)],146,[5,2,6,0,4,1,3,7,8]),([(0,1),(2,2),(3,0)],148,[5,3,1,6,0]),([(0,1),(2,2),(3,0)],440,[2,3,7,6,1,0]),([(0,1),(2,2),(3,0)],184,[7,5,2,4,6,3,0,1,8]),([(0,1),(2,2),(3,0)],312,[7,2,3,1,4,8,6,0,5]),([(0,1),(2,2),(3,0)],56,[3,1,8,4,2,7,6,5,0]),([(0,1),(2,2),(3,0)],408,[7,5,2,4,0,6,3,8,1]),([(0,1),(2,2),(3,0)],152,[2,3,7,5,6,1,0]),([(0,1),(2,2),(3,0)],280,[3,4,8,1,7,2,5,6,0]),([(0,1),(2,2),(3,0)],424,[0,2,4,5,6,7,1,3,8]),([(0,1),(2,2),(3,0)],168,[3,0,8,7,5,6,2,1,4]),([(0,1),(2,2),(3,0)],296,[5,4,7,0,2,6,8,3,1]),([(0,1),(2,2),(3,0)],392,[0,2,1,6,3,5,7,4,8]),([(0,1),(2,2),(3,0)],432,[2,4,8,5,1,7,6,0,3]),([(0,1),(2,2),(3,0)],176,[8,2,1,3,0,4,5,6,7]),([(0,1),(2,2),(3,0)],464,[]),([(0,1),(2,2),(3,0)],208,[5,3,1,0,2]),([(0,1),(2,2),(3,0)],400,[4,7,8,1,2,3,5,6,0]),([(0,1),(2,2),(3,0)],416,[8,0,5,1,2,4,6,7,3]),([(0,1),(2,2),(3,0)],448,[]),([(0,1),(1,2)],278,[]),([(0,1),(1,2)],786,[2,1,5,8,3,6,7,0]),([(0,1),(1,2)],316,[9,0,8,5,7,4,6,3,2,1]),([(0,1),(1,2)],308,[1,9,6,7,3,0]),([(0,1),(1,2)],816,[1,2,3,6,7,0]),([(0,1),(1,2),(5,4)],42,[]),([(0,1),(1,2),(5,4)],60,[8,0,3,5,4,7,6,2,1]),([(0,1),(1,2),(5,4)],44,[1,8,6,7,4,0]),([(0,1),(1,2),(5,4)],292,[1,3,4,6,7,0]),([(0,1),(1,2),(4,5)],262,[]),([(0,1),(1,2),(4,5)],292,[0,3,4,6,7,1]),([(0,1),(1,2),(4,5)],312,[0,6,1]),([(0,1),(1,2),(4,5),(5,4)],12,[6,4,5,1,7,0]),([(0,1),(1,2),(4,5),(5,4)],56,[0,6,1]),([(0,1),(1,2),(3,0)],177,[]),([(0,1),(1,2),(3,0)],145,[]),([(0,1),(1,2),(3,0)],161,[]),([(0,1),(1,2),(3,0)],154,[5,8,2,4,6,7,3,0,1]),([(0,1),(1,2),(3,0)],26,[1,3,4,7,8,2,5,0,6]),([(0,1),(1,2),(3,0)],138,[]),([(0,1),(1,2),(3,0)],402,[1,4,7,8,2,3,5,6,0]),([(0,1),(1,2),(3,0)],146,[5,2,6,0,4,1,3,7,8]),([(0,1),(1,2),(3,0)],274,[2,3,6,0]),([(0,1),(1,2),(3,0)],386,[]),([(0,1),(1,2),(3,0)],148,[5,8,3,1,6,0]),([(0,1),(1,2),(3,0)],184,[7,5,2,4,6,3,0,1,8]),([(0,1),(1,2),(3,0)],56,[3,1,8,4,2,7,6,5,0]),([(0,1),(1,2),(3,0)],152,[2,8,5,6,0,1]),([(0,1),(1,2),(3,0)],168,[8,0,3,5,2,7,4,1,6]),([(0,1),(1,2),(3,0)],432,[2,4,8,6,1,3,5,0,7]),([(0,1),(1,2),(3,0)],176,[2,8,3,1,6,0]),([(0,1),(1,2),(3,0)],304,[1,2,3,7,6,4,0,5,8]),([(0,1),(1,2),(3,0)],464,[8,7,6,5,4,3,2,1,0]),([(0,1),(1,2),(3,0)],208,[1,5,3,8,0,2]),([(0,1),(1,2),(3,0)],400,[8,7,2,3,5,4,6,1,0]),([(0,1),(1,2),(3,0)],416,[7,8,0,2,3,5,6,1,4]),([(0,1),(1,2),(3,0)],448,[]),([(0,1),(1,5)],562,[0,6,3,5,2,4,7,8,9,1]),([(0,1),(1,5)],658,[2,1,9,3,5,6,8,0]),([(0,1),(1,5)],572,[0,6,1]),([(0,1),(1,5)],564,[1,6,7,8,3,0]),([(0,1),(1,5)],660,[1]),([(0,1),(1,5)],568,[1,7,6,8,2,0]),([(0,1),(1,5)],976,[9,8,7,6,5,4,3,2,1,0]),([(0,1),(1,5)],720,[4,6,7,9,1,2,3,5,8,0]),([(0,1),(1,5),(4,2)],262,[]),([(0,1),(1,5),(4,2)],268,[6]),([(0,1),(1,5),(4,2)],452,[3,4,0,1]),([(0,1),(1,5),(4,2)],324,[8,3,4,0,6,5,2,7,1]),([(0,1),(1,5),(4,2)],312,[]),([(0,1),(1,5),(4,2)],304,[1,2,6,7,3,0]),([(0,1),(1,5),(3,0)],305,[2,0,4,7,1]),([(0,1),(1,5),(3,0)],273,[]),([(0,1),(1,5),(3,0)],289,[2,7,1]),([(0,1),(1,5),(3,0)],306,[2,6,4,1,3,7,5,8,0]),([(0,1),(1,5),(3,0)],50,[2,1,4,3,8,5,7,6,0]),([(0,1),(1,5),(3,0)],338,[1,4,6,8,2,3,5,7,0]),([(0,1),(1,5),(3,0)],82,[2,5,3,7,0]),([(0,1),(1,5),(3,0)],274,[1,2,3,7,5,6,0,4,8]),([(0,1),(1,5),(3,0)],290,[2,5,1,3,8,7,6,4,0]),([(0,1),(1,5),(3,0)],322,[2,1,8,5,3,7,0]),([(0,1),(1,5),(3,0)],276,[1,5,6,3,7,0]),([(0,1),(1,5),(3,0)],312,[2,7,1,0]),([(0,1),(1,5),(3,0)],56,[1,6,7,2,0]),([(0,1),(1,5),(3,0)],344,[2,1,7,0]),([(0,1),(1,5),(3,0)],88,[1,2,0,7,5,3,4,6,8]),([(0,1),(1,5),(3,0)],280,[3,4,8,1,2,5,6,0,7]),([(0,1),(1,5),(3,0)],296,[0,2,1,7,3,4,5,6,8]),([(0,1),(1,5),(3,0)],328,[0,2,1,7,5,3,4,6,8]),([(0,1),(1,5),(3,0)],304,[8,2,6,5,7,1,3,4,0]),([(0,1),(1,5),(3,0)],464,[2,3,1,0]),([(0,1),(1,5),(3,0)],336,[2,4,6,1,3,0,7,8,5]),([(0,1),(1,5),(3,0)],400,[1,5,3,6,0,2]),([(0,4),(1,2),(5,1)],57,[])]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem exactMenu_eq : producerCases18 = exactMenuOrd.map (fun t => (t.1, t.2.1)) := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem menuChecked : exactMenuOrd.all checkedProducerCaseOrd = true := by
  simp only [exactMenuOrd, List.all_cons, List.all_nil, Bool.and_self,case22u316,case22u300,case22u808,case23u554,case23u572,case23u556,case27u177,case27u49,case27u161,case27u162,case27u172,case27u140,case27u420,case27u164,case27u388,case27u184,case27u56,case27u152,case27u168,case27u432,case27u176,case27u304,case27u400,case27u480,case27u224,case27u416,case27u448,case28u305,case28u49,case28u289,case28u290,case28u308,case28u52,case28u276,case28u356,case28u292,case28u324,case28u312,case28u56,case28u280,case28u360,case28u296,case28u328,case28u304,case28u480,case28u352,case28u416,case28u448,case30u12,case30u20,case30u40,case30u48,case34u801,case34u316,case39u177,case39u49,case39u417,case39u161,case39u289,case39u385,case39u162,case39u172,case39u140,case39u420,case39u164,case39u388,case39u184,case39u168,case39u176,case39u480,case39u224,case39u416,case39u448,case55u278,case55u316,case55u284,case55u820,case55u308,case55u788,case56u177,case56u145,case56u161,case56u154,case56u26,case56u138,case56u146,case56u148,case56u440,case56u184,case56u312,case56u56,case56u408,case56u152,case56u280,case56u424,case56u168,case56u296,case56u392,case56u432,case56u176,case56u464,case56u208,case56u400,case56u416,case56u448,case57u278,case57u786,case57u316,case57u308,case57u816,case58u42,case58u60,case58u44,case58u292,case59u262,case59u292,case59u312,case60u12,case60u56,case61u177,case61u145,case61u161,case61u154,case61u26,case61u138,case61u402,case61u146,case61u274,case61u386,case61u148,case61u184,case61u56,case61u152,case61u168,case61u432,case61u176,case61u304,case61u464,case61u208,case61u400,case61u416,case61u448,case62u562,case62u658,case62u572,case62u564,case62u660,case62u568,case62u976,case62u720,case63u262,case63u268,case63u452,case63u324,case63u312,case63u304,case64u305,case64u273,case64u289,case64u306,case64u50,case64u338,case64u82,case64u274,case64u290,case64u322,case64u276,case64u312,case64u56,case64u344,case64u88,case64u280,case64u296,case64u328,case64u304,case64u464,case64u336,case64u400,case68u57]
theorem noSmall {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
    (bound : S.excess ≤ 6) (hit : (K.matching, K.numbered.unbranchMask) ∈ producerCases18) : False := by
  rw [exactMenu_eq] at hit
  obtain ⟨⟨m, u, ord⟩, ht, heq⟩ := List.mem_map.mp hit
  have hok := List.all_eq_true.mp menuChecked (m, u, ord) ht
  dsimp only at heq
  obtain ⟨hm, hu⟩ := Prod.mk.inj heq
  rw [hm, hu] at hok
  exact rejectProducerCaseOrd ord K bound hok
end Target.Producer

namespace Witness

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def upperCircuit : Circuit := ⟨[⟨.or,[2,8]⟩,⟨.or,[0,7]⟩,⟨.or,[3,6]⟩,⟨.or,[9,14]⟩,⟨.or,[13,15]⟩,⟨.or,[4,15]⟩,⟨.or,[2,10]⟩,⟨.or,[16,18]⟩,⟨.or,[1,11]⟩,⟨.and,[12,16]⟩,⟨.or,[20,21]⟩,⟨.or,[12,17]⟩,⟨.and,[3,9]⟩,⟨.or,[22,24]⟩,⟨.or,[5,13]⟩,⟨.and,[23,26]⟩,⟨.and,[19,25]⟩,⟨.or,[27,28]⟩],29⟩

theorem upper :
    ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 18 ∧
      PEqualNP.Represents.Represents
        (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14004434669 (6 * i.val + j.val)) C := by
  refine ⟨upperCircuit, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [upperCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end Witness
end PEqualNP.Outside.V_meta_124444__k18

theorem PEqualNP.Outside.V_meta_124444__k18 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14004434669 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14004434669 (6 * i.val + j.val)) C →
  18 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_124444__k18.Witness.upper, PEqualNP.Outside.V_meta_124444__k18.Target.physicalProducerLower18 PEqualNP.Outside.V_meta_124444__k18.Target.Producer.noSmall⟩
