import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124345__k17_aux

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

end Group4.Fanout

namespace Target124345

open Group4.Fanout
open Group4.Finite (Matching Graph locate arcMasks neighborhoods arcs_testBit
  arc passingFast conflictMasks pays_relax complement)
open Finset

def certificateCap : Nat := 5

def table : Nat := 10114884778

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

end Target124345

namespace Target124345

open Group4.Fanout OrderedCircuit
open Group4.Finite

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
  obtain ⟨_, vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_, wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  obtain ⟨_, rg⟩ := S.find_and_exit (K.classWire_raw r) hr (K.classWire_raw v) (S.adj_symm hvr)
  apply K.classWire_end_injective
  exact S.unbranch_neighbors_same_end (K.classWire_raw v) (K.classWire_raw w)
    (K.classWire_raw r) hvw hvr vg wg rg

private theorem classExit_cross (K : Numbered S n) {v w a b : Fin n}
    (hv : ¬ S.Branch (K.classWire v)) (hw : ¬ S.Branch (K.classWire w))
    (hvw : K.classAdj v w) (hva : K.classAdj v a) (hwb : K.classAdj w b) :
    K.classAdj a b := by
  obtain ⟨_, vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_, wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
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

end Target124345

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

end Group4.CutCheck

namespace Group4.CutCheck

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

theorem onSide_transfer {v w g p : Fin N} (live : S.LiveInput v)
    (tight : S.TightBoundary v) (support : D.value {v} (D.endWire w) = true)
    (side : S.OnSide g w p) : S.OnSide g v p := by
  apply S.tight_onSide live tight side.1 side.2.1
  apply S.active_eq.mpr
  by_cases path : D.orPath w p
  · rcases D.end_or_follow (D.end_spec w) p path with rfl | ⟨next, step⟩
    · exact support
    · have same := D.unique_user step.1 side.2.1
      exact False.elim (Bool.false_ne_true (side.1.symm.trans (same ▸ step.2)))
  · have on := D.value_mono (P := {w}) (Q := {v,w}) (by simp) p side.2.2.1
    have endOn := D.value_mono (P := {v}) (Q := {v,w}) (by simp) (D.endWire w) support
    have stable := D.stable_off_end (D.end_spec w) (P := {v}) (Q := {v,w})
      (fun x _ ne => by simp [ne]) (support.trans endOn.symm) path
    exact stable.trans on

theorem tight_common_boundary_two {x y z p : Fin N}
    (hx : S.LiveInput x) (hy : S.LiveInput y) (hz : S.LiveInput z)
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

namespace Group4.Fanout.OrderedCircuit
open Finset

theorem value_imp_of_boundary {N : Nat} (D : OrderedCircuit N)
    (A P Q : Finset (Fin N)) (bound : Fin N)
    (inputs : ∀ i ∈ D.input, i ≤ bound → i ∉ A → i ∈ P → i ∈ Q)
    (boundary : ∀ g ∈ leaving D.parents A, g ≤ bound →
      D.value P g = true → D.value Q g = true)
    {w : Fin N} (hw : w ≤ bound) (outside : w ∉ A) :
    D.value P w = true → D.value Q w = true := by
  classical
  have aux : ∀ w : Fin N, w ≤ bound → w ∉ A →
      D.value P w = true → D.value Q w = true := by
    intro w
    induction w using (measure (fun v : Fin N => v.val)).wf.induction with
    | h w ih =>
      intro below out yes
      by_cases input : w ∈ D.input
      · simp only [D.inputValue _ _ input, decide_eq_true_eq] at yes ⊢
        exact inputs w input below out yes
      · by_cases edge : w ∈ leaving D.parents A
        · exact boundary w edge below yes
        · have parentOutside (v : Fin N) (hv : v ∈ D.parents w) : v ∉ A := by
            intro inside
            apply edge
            simp only [leaving, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨out, v, inside, hv⟩
          rw [D.gateValue P w input] at yes
          rw [D.gateValue Q w input]
          cases form : D.isOr w
          · simp [form] at yes ⊢
            intro v hv
            exact ih v (D.earlier hv) ((le_of_lt (D.earlier hv)).trans below)
              (parentOutside v hv) (yes v hv)
          · simp [form] at yes ⊢
            obtain ⟨v, hv, value⟩ := yes
            exact ⟨v, hv, ih v (D.earlier hv) ((le_of_lt (D.earlier hv)).trans below)
              (parentOutside v hv) value⟩
  exact aux w hw outside

end Group4.Fanout.OrderedCircuit



namespace Group4.Fanout.OrderedCircuit.Sparse

open Finset

theorem same_side_two_boundaries_force_edge
    {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
    {x y z a b p byp bzp : Fin N}
    (xi : x ∈ D.input) (ax : S.OnSide a x p) (ay : S.OnSide a y p)
    (bySide : S.OnSide b y byp) (bzSide : S.OnSide b z bzp) (bNe : byp ≠ bzp)
    (leaves : leaving D.parents (S.active x) ⊆ {a, b})
    (xy : S.Adj y x) : S.Adj y z := by
  classical
  let P : Finset (Fin N) := {y, x}
  let Q : Finset (Fin N) := {y, z}
  have gateNotInput {g v : Fin N} (hv : v ∈ D.parents g) : g ∉ D.input := by
    intro hi
    simp [D.inputParents _ hi] at hv
  have bOn : D.value Q b = true := by
    refine D.gate_true (gateNotInput bySide.2.1)
      ⟨_, bySide.2.1, D.value_mono (P := {y}) (by simp [Q]) _ bySide.2.2.1⟩ ?_
    intro _ w hw
    rw [parent_pair_of_card bySide.2.1 bzSide.2.1 bNe] at hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact D.value_mono (P := {y}) (by simp [Q]) _ bySide.2.2.1
    · exact D.value_mono (P := {z}) (by simp [Q]) _ bzSide.2.2.1
  have inputLe (bound : Fin N) : ∀ i ∈ D.input, i ≤ bound → i ∉ S.active x → i ∈ P → i ∈ Q := by
    intro i _ _ outside present
    change i ∈ ({y, x} : Finset (Fin N)) at present
    simp only [mem_insert, mem_singleton] at present
    rcases present with rfl | rfl
    · simp [Q]
    · exact False.elim (outside (S.active_eq.mpr (by simp [D.inputValue _ _ xi])))
  have crossA (aOn : D.value P a = true) : D.value Q a = true := by
    have parentsOn : ∀ w ∈ D.parents a, D.value P w = true := by
      rw [D.gateValue P a (gateNotInput ax.2.1), if_neg (by simp [ax.1]), decide_eq_true_eq] at aOn
      exact aOn
    have crosses (w : Fin N) (hw : w ∈ D.parents a) : D.value Q w = true := by
      by_cases same : w = p
      · subst w
        exact D.value_mono (P := {y}) (by simp [Q]) _ ay.2.2.1
      · have outside : w ∉ S.active x := by
          intro hit
          exact Bool.false_ne_true ((ax.2.2.2 w hw same).symm.trans (S.active_eq.mp hit))
        apply D.value_imp_of_boundary (S.active x) P Q w (inputLe _) ?_ le_rfl outside (parentsOn w hw)
        intro g hit lower _
        have boundary := leaves hit
        simp only [mem_insert, mem_singleton] at boundary
        rcases boundary with rfl | rfl
        · exact False.elim (not_le_of_gt (D.earlier hw) lower)
        · exact bOn
    exact D.gate_true (gateNotInput ax.2.1) ⟨p, ax.2.1, crosses p ax.2.1⟩
      (fun _ => crosses)
  have outside : S.output ∉ S.active x := by
    intro hit
    exact Bool.false_ne_true ((S.singletonFalse x xi).symm.trans (S.active_eq.mp hit))
  apply D.value_imp_of_boundary (S.active x) P Q S.output (inputLe _) ?_ le_rfl outside xy
  intro g hit _ yes
  have boundary := leaves hit
  simp only [mem_insert, mem_singleton] at boundary
  rcases boundary with rfl | rfl
  · exact crossA yes
  · exact bOn

end Group4.Fanout.OrderedCircuit.Sparse


namespace Target124345

open Group4.Fanout
open Group4.Finite Group4.CutCheck
open OrderedCircuit Finset
open scoped BigOperators

def capOverride (n : Nat) (caps : List Nat) (v replacement : Nat) : List Nat :=
  (List.range n).map fun i => if i = v then replacement else caps.getD i 0

theorem getCapOverride {n i : Nat} (caps : List Nat) (v replacement : Nat) (inside : i < n) :
    (capOverride n caps v replacement).getD i 0 =
      if i = v then replacement else caps.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa [capOverride] using inside)]
  simp [capOverride]

private noncomputable def actualModel {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) :=
  numberedRootModel S K.classWire K.classWire_raw K.classWire_end_injective neighbors
    g z K.unbranchMask certificateCap fit.on fit.off K.unbranch_mask_bit within

private theorem actualFeasible {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) :
    Feasible (actualModel fit neighbors within) (rootCuts n g z K.unbranchMask) :=
  rootCuts_feasible S K.classWire K.classWire_raw K.classWire_end_injective neighbors
    g z K.unbranchMask certificateCap fit.on fit.off K.unbranch_mask_bit within

private theorem demand_from_cut {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b) (within : S.excess ≤ certificateCap) (v : Fin n) (trace : List Nat)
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
      · have same : w = v := Fin.ext equal
        subst w
        rw [if_pos rfl]
        have sub : gates ⊆ leaving D.parents (S.active (K.classWire v)) := by
          intro g hg
          obtain ⟨a, on⟩ := counted g hg
          exact S.onSide_boundary on
        have small' : (leaving D.parents (S.active (K.classWire v))).card < caps.getD v.val 0 := small
        exact (card_le_card sub).trans (by omega)
      · rw [if_neg equal]
        exact root_capacity S K.classWire K.classWire_raw
          K.classWire_end_injective neighbors g z K.unbranchMask
          certificateCap fit.on fit.off K.unbranch_mask_bit within w gates counted)
  }
  have possible : Feasible model (rootCuts n g z K.unbranchMask) := by
    intro cut member
    obtain ⟨bare, witness, paint⟩ := actualFeasible fit neighbors within cut member
    exact ⟨bare,witness,⟨paint.left,paint.right,paint.forbidsLeft,paint.forbidsRight⟩⟩
  exact model_excluded replay model (feasible_canonical possible)

private theorem tagged_caps {cap : List Nat} (i : Nat) :
    cap.getD i 0 ≤ (cap ++ [1]).getD i 0 := by
  by_cases h : i < cap.length
  · rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _
      (by simp; omega : i < (cap ++ [1]).length)]
    rw [List.getElem_append_left h]
  · rw [List.getD_eq_default _ _ (by omega : cap.length ≤ i)]
    exact Nat.zero_le _

private theorem tagged_cap {cap : List Nat} :
    (cap ++ [1]).getD cap.length 0 = 1 := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp [List.getElem_append_right]

private def taggedModel {cap : List Nat} (M : Model cap) (gate : Nat) (color : Bool) :
    Model (cap ++ [1]) where
  side := fun g v b => if v = cap.length then decide (g = gate ∧ b = color) else M.side g v b
  opposite := by
    intro g v on
    by_cases h : v = cap.length
    · simp [h] at on ⊢
      simp [on.2.symm]
    · simpa [h] using M.opposite g v (by simpa [h] using on)
  capacity := by
    intro v gates unique hit
    by_cases last : v = cap.length
    · rw [last,tagged_cap]
      have subset : gates.toFinset ⊆ {gate} := by
        intro g hg
        obtain ⟨b,on⟩ := hit g (List.mem_toFinset.mp hg)
        simp [last] at on
        simpa using on.1
      simpa [List.toFinset_card_of_nodup unique] using card_le_card subset
    · exact (M.capacity v gates unique (by simpa [last] using hit)).trans (tagged_caps v)

private theorem rootCutInRange {n : Nat} {graph zeros : Graph} {u : Nat} {c : Cut}
    (h : c ∈ rootCuts n graph zeros u) (v : Nat) (out : n ≤ v) :
    c.posA.testBit v = false ∧ c.posB.testBit v = false ∧
      c.negA.testBit v = false ∧ c.negB.testBit v = false := by
  rcases rootCuts_cases h with ⟨a,b,_,rfl⟩ | ⟨a,_,rfl⟩
  · have neA : v ≠ a.val := by have := a.isLt; omega
    have neB : v ≠ b.val := by have := b.isLt; omega
    have hA : (1 <<< a.val).testBit v = false := Bool.eq_false_iff.mpr (neA ∘ oneBit_hit)
    have hB : (1 <<< b.val).testBit v = false := Bool.eq_false_iff.mpr (neB ∘ oneBit_hit)
    exact ⟨hA,hB,Nat.zero_testBit v,Nat.zero_testBit v⟩
  · have neA : v ≠ a.val := by have := a.isLt; omega
    have masks (p : Nat → Bool) : (rootMask n p).testBit v = false :=
      Bool.eq_false_iff.mpr (fun yes => (not_lt_of_ge out) (rootMask_bit.mp yes).1)
    have hA : (1 <<< a.val).testBit v = false := Bool.eq_false_iff.mpr (neA ∘ oneBit_hit)
    refine ⟨hA, masks _, masks _, ?_⟩
    by_cases paired : pairedPin n graph u a.val = true <;> simp [pinCut, paired, masks]

private theorem taggedFeasible {n : Nat} {graph zeros : Graph} {u : Nat} {caps : List Nat}
    (M : Model caps) (size : caps.length = n) (gate : Nat) (color : Bool)
    (positive : Feasible M (rootCuts n graph zeros u)) :
    Feasible (taggedModel M gate color) (rootCuts n graph zeros u) := by
  intro c hc
  obtain ⟨bare, witness, paint⟩ := positive c hc
  have noTag := rootCutInRange hc caps.length (by omega)
  refine ⟨bare,witness,⟨?_,?_,?_,?_⟩⟩
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.1.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.left v h
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.1.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.right v h
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.2.1.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.forbidsLeft v h
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.2.2.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.forbidsRight v h

def positiveTag (n mask : Nat) : Cut := ⟨mask ||| (1 <<< n),0,0,0,0,0⟩
def negativeTag (n mask : Nat) : Cut := ⟨mask,0,1 <<< n,0,0,0⟩

private theorem sharedCuts_feasible {n mask : Nat} {graph zeros : Graph} {u : Nat} {caps : List Nat}
    (M : Model caps) (size : caps.length = n)
    (scope : ∀ v, mask.testBit v = true → v < n)
    (positive : Feasible M (rootCuts n graph zeros u)) {g h : Nat} (different : g ≠ h)
    {colorG colorH : Bool}
    (sharedG : ∀ v, mask.testBit v = true → M.side g v colorG = true)
    (sharedH : ∀ v, mask.testBit v = true → M.side h v colorH = true) :
    Feasible (taggedModel M g colorG)
      (positiveTag n mask :: negativeTag n mask :: rootCuts n graph zeros u) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | tail
  · refine ⟨⟨rfl,rfl⟩,⟨g,colorG⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v bit
      rw [positiveTag,Nat.testBit_or,Bool.or_eq_true] at bit
      rcases bit with original | tag
      · have ne : v ≠ caps.length := by have := scope v original; omega
        simpa [taggedModel,ne] using sharedG v original
      · have equal : v = n := oneBit_hit tag
        simp [taggedModel,equal,size]
    · simp [positiveTag]
    · simp [positiveTag]
    · simp [positiveTag]
  · rcases List.mem_cons.mp tail with rfl | rest
    · refine ⟨⟨rfl,rfl⟩,⟨h,colorH⟩,⟨?_,?_,?_,?_⟩⟩
      · intro v bit
        have ne : v ≠ caps.length := by have := scope v bit; omega
        simpa [taggedModel,ne] using sharedH v bit
      · simp [negativeTag]
      · intro v bit
        have equal : v = n := oneBit_hit bit
        simp [taggedModel,equal,size,Ne.symm different]
      · simp [negativeTag]
    · exact taggedFeasible M size g colorG positive c rest

structure DemandTrace where
  vertex : Nat
  trace : List Nat

structure SharedCore where
  source : Nat
  demands : List DemandTrace
  trace : List Nat

def SharedCore.mask (c : SharedCore) : Nat := maskOf (c.demands.map DemandTrace.vertex)

private def transferMask (n : Nat) (g z : Graph) (u : Nat)
    (demands : List DemandTrace) (original : Nat) : Nat :=
  original ||| maskOf ((demands.filter fun e =>
    (List.range n).any fun j => original.testBit j && rootEligible n g z u e.vertex j).map
      DemandTrace.vertex)

private def transferCut (n : Nat) (g z : Graph) (u : Nat)
    (demands : List DemandTrace) (cut : Cut) : Cut :=
  ⟨transferMask n g z u demands cut.posA, transferMask n g z u demands cut.posB,
    cut.negA, cut.negB, cut.pinA, cut.pinB⟩

private theorem transferFeasible {n : Nat} {g z : Graph} {u : Nat} {caps : List Nat}
    {M : Model caps} {board : List Cut} {demands : List DemandTrace}
    (positive : Feasible M board)
    (move : ∀ e ∈ demands, ∀ j < n, rootEligible n g z u e.vertex j = true →
      ∀ gate side, M.side gate j side = true → M.side gate e.vertex side = true) :
    Feasible M (board.map (transferCut n g z u demands)) := by
  intro c hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  obtain ⟨bare, key, paint⟩ := positive b hb
  have extra {mask gate : Nat} {side : Bool}
      (base : ∀ v, mask.testBit v = true → M.side gate v side = true)
      (v : Nat) (on : (transferMask n g z u demands mask).testBit v = true) :
      M.side gate v side = true := by
    rw [transferMask, Nat.testBit_or, Bool.or_eq_true] at on
    rcases on with hit | hit
    · exact base v hit
    · rw [maskOf_bit, decide_eq_true_eq] at hit
      obtain ⟨e, he, eq⟩ := List.mem_map.mp hit
      subst v
      obtain ⟨j, hj, ok⟩ := List.any_eq_true.mp (List.mem_filter.mp he).2
      exact move e (List.mem_filter.mp he).1 j (List.mem_range.mp hj)
        (Bool.and_eq_true_iff.mp ok).2 gate side (base j (Bool.and_eq_true_iff.mp ok).1)
  exact ⟨bare, key, ⟨extra paint.left, extra paint.right, paint.forbidsLeft, paint.forbidsRight⟩⟩

private def consistent (cut : Cut) : Bool :=
  (cut.posA &&& cut.posB == 0) && (cut.posA &&& cut.negA == 0) &&
    (cut.posB &&& cut.negB == 0)

private theorem all_consistent {caps : List Nat} {M : Model caps} {board : List Cut}
    (feasible : Feasible M board) : board.all consistent = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨_, ⟨g,side⟩, paint⟩ := feasible c hc
  simp only [consistent, Bool.and_eq_true, beq_iff_eq]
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
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap)
    (good : c.check G Z K.unbranchMask = true) : False := by
  classical
  have width := fit.1
  subst n
  cases c with
  | mk source demands trace =>
    dsimp only [SharedCore.check] at good
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at good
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
      refine ⟨a, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      unfold eligible rootEligible
      apply Bool.and_eq_true_iff.mpr
      refine ⟨(mem_filter.mp ha).2,List.all_eq_true.mpr ?_⟩
      intro j hj
      let y : Fin G.length := ⟨j,List.mem_range.mp hj⟩
      by_cases edge : rootEdge G a.val y.val = true
      · apply Bool.or_eq_true_iff.mpr
        right
        cases off : knownZero Z x.val y.val
        · rfl
        exfalso
        have hit := S.support_dominates (K.classWire_raw a) on _ (fit.on a y edge)
        rcases Bool.or_eq_true_iff.mp off with same | known
        · have eq : x = y := Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (K.classWire_raw y) (eq ▸ hit)
        · exact fit.off x y known hit
      · simp [show rootEdge G a.val j = false from Bool.eq_false_iff.mpr edge]
    have demandInfo (e : DemandTrace) (he : e ∈ demands) :
        e.vertex < G.length ∧ K.unbranchMask.testBit e.vertex = false ∧
        (G.length ≤ source ∨ rootEligible G.length G Z K.unbranchMask e.vertex source = true) ∧
        let board := canonical (rootCuts G.length G Z K.unbranchMask)
        let caps := rootCaps G.length certificateCap G Z K.unbranchMask
        Group4.CutCheck.check (capOverride G.length caps e.vertex (caps.getD e.vertex 0 - 1))
          (board.length+1) board e.trace = some [] := by
      have he' := List.all_eq_true.mp tests e he
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
        Bool.or_eq_true] at he'
      rcases he' with ⟨⟨⟨inside,forked⟩,origin⟩,replay⟩
      exact ⟨inside,forked,origin,replay⟩
    have toDemand (v : Nat) (h : mask.testBit v = true) :
        ∃ e ∈ demands, e.vertex = v := by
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
        ∃ e ∈ demands, e.vertex = a.val := toDemand _ (mem_filter.mp ha).2
    have input : ∀ x ∈ X, S.LiveInput x := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact K.classWire_raw a

    have saturated (a : Fin G.length) (ha : a ∈ indices) :
        S.TightBoundary (K.classWire a) ∧
        (choices a).image terminal ⊆ S.active (K.classWire a) ∧
        ∑ w ∈ S.active (K.classWire a), Sparse.otherExcess D T w = certificateCap - T.card := by
      obtain ⟨e,he,equal⟩ := hasDemand a ha
      obtain ⟨_, forked, _, replay⟩ := demandInfo e he
      have enough := demand_from_cut fit neighbors within a e.trace (equal ▸ replay)
      rw [rootCaps_get _ _ _ _ a.isLt] at enough
      have forkedAt : K.unbranchMask.testBit a.val = false := equal ▸ forked
      simp only [rootCap, forkedAt, Bool.false_eq_true, if_false] at enough
      have size : ((choices a).image terminal).card =
          (List.range G.length).countP (eligible a) := by
        rw [card_image_of_injective _ inj]
        exact (count_range_mask G.length (eligible a)).symm
      apply S.saturated_boundary T _ within branch (K.classWire_raw a) (limited a)
      rw [size, cardT]
      simpa only [eligible, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using enough
    by_cases transfer : source = G.length + 1
    · rw [if_pos transfer] at done
      let M := actualModel fit neighbors within
      have moved := feasible_canonical (transferFeasible (actualFeasible fit neighbors within)
        (demands := demands) (fun e he j hj permitted gate side on => by
          let a : Fin G.length := ⟨e.vertex, (demandInfo e he).1⟩
          let b : Fin G.length := ⟨j,hj⟩
          have aIn : a ∈ indices := by
            apply mem_filter.mpr
            refine ⟨mem_univ _, ?_⟩
            simp only [mask, maskOf_bit, decide_eq_true_eq]
            exact List.mem_map_of_mem he
          have supported := (saturated a aIn).2.1
            (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, permitted⟩ : b ∈ choices a))
          have gOk := (actualSide_bounds S K.classWire on).1
          let g' : Fin N := ⟨gate,gOk⟩
          obtain ⟨p, paints, color⟩ := (actualSide_iff S K.classWire g' b side).mp on
          have live := input _ (mem_image_of_mem _ aIn)
          have shifted := S.onSide_transfer live (saturated a aIn).1 (S.active_eq.mp supported) paints
          exact (actualSide_iff S K.classWire g' a side).mpr ⟨p,shifted,color⟩))
      rcases Bool.or_eq_true_iff.mp done with impossible | checked
      · simp [all_consistent moved] at impossible
      · exact model_excluded (beq_iff_eq.mp checked) M moved
    rw [if_neg transfer] at done
    have origin : ∃ p, 2 ≤ D.outdeg p ∧ ∀ x ∈ X, p ∈ S.active x ∧ S.TightBoundary x := by
      by_cases extra : source = G.length
      · have count : T.card < certificateCap := by
          rw [cardT]
          simpa [extra] using sourceOk
        apply S.common_residual_branch T X count within branch nonemptyX
        intro x hx
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        exact ⟨(saturated a ha).1,(saturated a ha).2.2⟩
      · have sourceValid : source < G.length ∨ source = G.length + 1 := by
          simpa [extra] using sourceOk
        have inside := sourceValid.resolve_right transfer
        let j : Fin G.length := ⟨source, inside⟩
        have select (a : Fin G.length) (ha : a ∈ indices) : j ∈ choices a := by
          obtain ⟨e,he,equal⟩ := hasDemand a ha
          have hit := ((demandInfo e he).2.2.1).resolve_left (by omega)
          rw [equal] at hit
          exact mem_filter.mpr ⟨mem_univ _, hit⟩
        obtain ⟨x,hx⟩ := nonemptyX
        obtain ⟨a,ha,_⟩ := mem_image.mp hx
        have jB : j ∈ B := mem_filter.mpr ⟨mem_univ _, (Bool.and_eq_true_iff.mp (mem_filter.mp (select a ha)).2).1⟩
        refine ⟨terminal j, branch _ (mem_image_of_mem _ jB), ?_⟩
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
    exact model_excluded (by simpa only [beq_iff_eq, SharedCore.mask, mask] using done)
      _ (feasible_canonical positive)

end Target124345

namespace Target124345

open Group4.Fanout Group4.Finite Group4.CutCheck

private theorem line_neighbors_row : ∀ r : Fin 6, ∃ c : Fin 6,
    bitEdge r.val c.val = true := by decide +kernel

private theorem line_neighbors_col : ∀ c : Fin 6, ∃ r : Fin 6,
    bitEdge r.val c.val = true := by decide +kernel

private theorem Realization.neighbors {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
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

structure CutCore where
  cuts : List Cut
  trace : List Nat

def CutCore.check (g z : Graph) (u : Nat) (c : CutCore) : Bool :=
  c.cuts.all (fun cut => (canonical (rootCuts g.length g z u)).contains cut) &&
    (Group4.CutCheck.check (rootCaps g.length certificateCap g z u)
      (c.cuts.length + 1) c.cuts c.trace == some [])

theorem CutCore.excludes {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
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


open Finset

private def BoardHas (board : List Cut) (c : Cut) : Prop := c ∈ board ∨ flip c ∈ board

private instance (board : List Cut) (c : Cut) : Decidable (BoardHas board c) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem paint_of_board {caps : List Nat} {M : Model caps} {board : List Cut}
    {c : Cut} (possible : Feasible M board) (has : BoardHas board c) : ∃ g col, Paints M c g col := by
  rcases has with direct | reversed
  · obtain ⟨_, ⟨g, col⟩, p⟩ := possible _ direct
    exact ⟨g, col, p⟩
  · obtain ⟨_, ⟨g, col⟩, p⟩ := possible _ reversed
    have flipped := paintedFlip p
    have twice : Group4.CutCheck.flip (Group4.CutCheck.flip c) = c := by cases c; rfl
    rw [twice] at flipped
    exact ⟨g, !col, flipped⟩

private def SideHit (c : Cut) (left : Bool) (v : Nat) : Prop :=
  (if left then c.posA else c.posB).testBit v = true

private instance (c : Cut) (left : Bool) (v : Nat) : Decidable (SideHit c left v) :=
  inferInstanceAs (Decidable (_ = _))

private theorem paintsSideHit {cap : List Nat} {M : Model cap} {cut : Cut} {g v : Nat}
    {col left : Bool} (paint : Paints M cut g col) (hit : SideHit cut left v) :
    M.side g v (if left then col else !col) = true := by
  cases left
  · exact paint.right _ hit
  · exact paint.left _ hit

private def clash (A B : Cut) (v : Nat) : Prop :=
  (A.posA.testBit v = true ∧ B.posB.testBit v = true) ∨
  (A.posA.testBit v = true ∧ B.negA.testBit v = true) ∨
  (A.posB.testBit v = true ∧ B.negB.testBit v = true)

private instance (A B : Cut) (v : Nat) : Decidable (clash A B v) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem no_paint_both {cap : List Nat} {M : Model cap} {g v : Nat} {col : Bool}
    (yes : M.side g v col = true) (no : M.side g v (!col) = true) : False := by
  cases col
  · exact Bool.false_ne_true ((M.opposite g v yes).symm.trans no)
  · exact Bool.false_ne_true ((M.opposite g v no).symm.trans yes)

private theorem clash_forces_distinct {cap : List Nat} {M : Model cap} {A B : Cut}
    {g h x v : Nat} {ac bc : Bool} (ap : Paints M A g ac) (bp : Paints M B h bc)
    (xa : A.posA.testBit x = true) (xb : B.posA.testBit x = true)
    (bad : clash A B v) : g ≠ h := by
  intro same
  subst h
  have col : ac = bc := by
    cases ac <;> cases bc
    · rfl
    · exact (no_paint_both (ap.left _ xa) (bp.left _ xb)).elim
    · exact (no_paint_both (bp.left _ xb) (ap.left _ xa)).elim
    · rfl
  subst bc
  rcases bad with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact no_paint_both (ap.left _ a) (bp.right _ b)
  · exact Bool.false_ne_true ((bp.forbidsLeft _ b).symm.trans (ap.left _ a))
  · exact Bool.false_ne_true ((bp.forbidsRight _ b).symm.trans (ap.right _ a))

private structure TerminalWitness (n : Nat) where
  x : Fin n
  y : Fin n
  z : Fin n
  conflict : Fin n
  A : Cut
  B : Cut
  byLeft : Bool

private def TerminalWitness.Valid {n : Nat} (t : TerminalWitness n) (G Z : Graph) (u : Nat)
    (board : List Cut) : Prop :=
  BoardHas board t.A ∧ BoardHas board t.B ∧
  t.A.posA.testBit t.x.val = true ∧ t.B.posA.testBit t.x.val = true ∧
  t.A.posA.testBit t.y.val = true ∧ SideHit t.B t.byLeft t.y.val ∧
  SideHit t.B (!t.byLeft) t.z.val ∧ clash t.A t.B t.conflict.val ∧
  u.testBit t.x.val = false ∧ rootCap n certificateCap G Z u t.x.val ≤ 2 ∧
  rootEdge G t.y.val t.x.val = true ∧ rootEdge Z t.y.val t.z.val = true

private instance {n : Nat} (t : TerminalWitness n) (G Z : Graph) (u : Nat) (board : List Cut) :
    Decidable (t.Valid G Z u board) := inferInstanceAs (Decidable (_ ∧ _))

private theorem TerminalWitness.excludes {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Numbered S n) {G Z : Graph} {u : Nat} {cap : List Nat} {M : Model cap}
    (fit : Extends K G Z) (real : ∀ g v color, v < n → M.side g v color = actualSide S K.classWire g v color)
    (bounds : ∀ v : Fin n, u.testBit v.val = false →
      (leaving D.parents (S.active (K.classWire v))).card ≤ rootCap n certificateCap G Z u v.val)
    (t : TerminalWitness n) {board : List Cut} (yes : t.Valid G Z u board)
    (possible : Feasible M board) : False := by
  classical
  obtain ⟨boardA, boardB, ax, bx, ay, bySide, bzSide, bad, branch, limit, positive, negative⟩ := yes
  obtain ⟨ag, ac, ap⟩ := paint_of_board possible boardA
  obtain ⟨bg, bc, bp⟩ := paint_of_board possible boardB
  have gateNe := clash_forces_distinct ap bp ax bx bad
  have onAx : actualSide S K.classWire ag t.x.val ac = true := by
    rw [← real _ _ _ t.x.isLt]; exact ap.left _ ax
  have onAy : actualSide S K.classWire ag t.y.val ac = true := by
    rw [← real _ _ _ t.y.isLt]; exact ap.left _ ay
  have onBx : actualSide S K.classWire bg t.x.val bc = true := by
    rw [← real _ _ _ t.x.isLt]; exact bp.left _ bx
  have onBy : actualSide S K.classWire bg t.y.val (if t.byLeft then bc else !bc) = true := by
    rw [← real _ _ _ t.y.isLt]; exact paintsSideHit bp bySide
  have onBz : actualSide S K.classWire bg t.z.val (if !t.byLeft then bc else !bc) = true := by
    rw [← real _ _ _ t.z.isLt]; exact paintsSideHit bp bzSide
  let a : Fin N := ⟨ag, (actualSide_bounds S K.classWire onAx).1⟩
  let b : Fin N := ⟨bg, (actualSide_bounds S K.classWire onBx).1⟩
  have ab : a ≠ b := fun eq => gateNe (congrArg Fin.val eq)
  obtain ⟨p, pax, pcol⟩ := (actualSide_iff S K.classWire a t.x ac).mp onAx
  obtain ⟨q, pay, qcol⟩ := (actualSide_iff S K.classWire a t.y ac).mp onAy
  have pq : p = q := by
    by_contra ne
    have opposite := wireColor_other pax.2.1 pay.2.1 ne
    rw [pcol, qcol] at opposite
    cases ac <;> contradiction
  subst q
  obtain ⟨_, pbx, _⟩ := (actualSide_iff S K.classWire b t.x bc).mp onBx
  obtain ⟨py, pby, ycol⟩ := (actualSide_iff S K.classWire b t.y _).mp onBy
  obtain ⟨pz, pbz, zcol⟩ := (actualSide_iff S K.classWire b t.z _).mp onBz
  have diff : py ≠ pz := by
    intro same
    subst pz
    rw [ycol] at zcol
    cases left : t.byLeft <;> cases bc <;> simp [left] at zcol
  have sub : ({a,b} : Finset (Fin N)) ⊆ leaving D.parents (S.active (K.classWire t.x)) := by
    intro g hit
    simp only [mem_insert, mem_singleton] at hit
    rcases hit with rfl | rfl
    · exact S.onSide_boundary pax
    · exact S.onSide_boundary pbx
  have two : ({a,b} : Finset (Fin N)).card = 2 := by simp [ab]
  have leaves := (eq_of_subset_of_card_le sub (two ▸ (bounds t.x branch).trans limit)).symm.le
  exact fit.off t.y t.z negative (S.same_side_two_boundaries_force_edge (K.classWire_raw t.x)
    pax pay pby pbz diff leaves (fit.on t.y t.x positive))

private inductive SemanticStep (n : Nat) where
  | merge (v : Nat)
  | terminal (witness : TerminalWitness n)

private def semanticStep {n : Nat} (G Z : Graph) (u : Nat) (cap : List Nat)
    (earlier : List (List Cut)) (board : List Cut) : SemanticStep n → Bool
  | .merge v => decide (0 < excessAt cap board v) && (next v board).all (fun child => earlier.contains (canonical child))
  | .terminal witness => decide (witness.Valid G Z u board)

private def semanticCheck {n : Nat} (G Z : Graph) (u : Nat) (cap : List Nat)
    (target : List Cut) (earlier : List (List Cut)) : List (List Cut × SemanticStep n) → Bool
  | [] => earlier.contains target
  | (board, tag) :: rest => semanticStep G Z u cap earlier board tag &&
      semanticCheck G Z u cap target (board :: earlier) rest

private theorem semanticCheck_sound {n : Nat} {G Z : Graph} {u : Nat} {cap : List Nat} (M : Model cap)
    (terminalBad : ∀ {board : List Cut} (witness : TerminalWitness n), witness.Valid G Z u board → ¬ Feasible M board)
    {target : List Cut} {earlier : List (List Cut)} {dag : List (List Cut × SemanticStep n)}
    (prior : ∀ board ∈ earlier, ¬ Feasible M board)
    (checked : semanticCheck G Z u cap target earlier dag = true) : ¬ Feasible M target := by
  induction dag generalizing earlier with
  | nil => exact prior _ (List.contains_iff_mem.mp checked)
  | cons row rest ih =>
    obtain ⟨board, tag⟩ := row
    have parts := Bool.and_eq_true_iff.mp checked
    have bad : ¬ Feasible M board := by
      cases tag with
      | terminal witness => exact terminalBad witness (of_decide_eq_true parts.1)
      | merge v =>
        intro good
        have tests := Bool.and_eq_true_iff.mp parts.1
        obtain ⟨child, listed, feasible⟩ := stepCovers M good (of_decide_eq_true tests.1)
        have earlierHit := List.contains_iff_mem.mp (List.all_eq_true.mp tests.2 child listed)
        exact prior _ earlierHit (feasible_canonical feasible)
    apply ih ?_ parts.2
    intro b hb
    rcases List.mem_cons.mp hb with rfl | old
    · exact bad
    · exact prior _ old

private def residueDemandChecked (n : Nat) (G Z : Graph) (u : Nat) (e : DemandTrace) : Bool :=
  decide (e.vertex < n ∧ u.testBit e.vertex = false) &&
  let base := canonical (rootCuts n G Z u)
  let caps := rootCaps n certificateCap G Z u
  Group4.CutCheck.check (capOverride n caps e.vertex ((caps.getD e.vertex 0) - 1))
    (base.length + 1) base e.trace == some []

set_option maxHeartbeats 2500000 in
private theorem residueTransferExcluded {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {G Z : Graph} {u : Nat} {demands : List DemandTrace}
    (fit : Extends K G Z) (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) (mask : K.unbranchMask = u)
    (five : rootBranchCount n u = 5)
    (tested : demands.all (residueDemandChecked n G Z u) = true)
    {dag : List (List Cut × SemanticStep n)}
    (dagGood : semanticCheck G Z u (rootCaps n certificateCap G Z u)
      (canonical ((rootCuts n G Z u).map (transferCut n G Z u demands))) [] dag = true) : False := by
  classical
  have noFork (a : Fin n) : u.testBit a.val = true ↔ ¬S.Branch (K.classWire a) := by
    simpa only [mask] using K.unbranch_mask_bit a
  let branchClass : Finset (Fin n) := univ.filter fun a => !u.testBit a.val = true
  let endpoint (a : Fin n) := D.endWire (K.classWire a)
  let T := branchClass.image endpoint
  have injective : Function.Injective endpoint := fun a b eq => K.classWire_end_injective eq
  have cardT : T.card = 5 := by
    rw [card_image_of_injective branchClass injective, ← five]
    exact (count_range_mask n (fun a => !u.testBit a)).symm
  have branch (w : Fin N) (hw : w ∈ T) : 2 ≤ D.outdeg w := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
    have off : !u.testBit a.val = true := (mem_filter.mp ha).2
    by_contra! lo
    have nonbranch : ¬ S.Branch (K.classWire a) := not_le_of_gt lo
    rw [(noFork a).mpr nonbranch] at off
    contradiction
  let eligible (v : Fin n) := (univ : Finset (Fin n)).filter fun w => rootEligible n G Z u v.val w.val = true
  have limited (v : Fin n) : S.active (K.classWire v) ∩ T ⊆ (eligible v).image endpoint := by
    intro w hw
    obtain ⟨active, hit⟩ := mem_inter.mp hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hit
    have on := S.active_eq.mp active
    apply mem_image.mpr
    refine ⟨a, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    unfold rootEligible
    refine Bool.and_eq_true_iff.mpr ⟨(mem_filter.mp ha).2, List.all_eq_true.mpr ?_⟩
    intro j hj
    let y : Fin n := ⟨j, List.mem_range.mp hj⟩
    by_cases edge : rootEdge G a.val y.val = true
    · apply Bool.or_eq_true_iff.mpr
      right
      cases off : knownZero Z v.val y.val
      · rfl
      exfalso
      have reach := S.support_dominates (K.classWire_raw a) on _ (fit.on a y edge)
      rcases Bool.or_eq_true_iff.mp off with same | known
      · have eq : v = y := Fin.ext (beq_iff_eq.mp same)
        exact S.not_loop (K.classWire_raw y) (eq ▸ reach)
      · exact fit.off v y known reach
    · simp [show rootEdge G a.val j = false from Bool.eq_false_iff.mpr edge]
  have bounds (v : Fin n) (forked : u.testBit v.val = false) :
      (leaving D.parents (S.active (K.classWire v))).card ≤ rootCap n certificateCap G Z u v.val := by
    have hc := S.boundary_le_branch_excess (K.classWire_raw v) T branch
    have hl := card_le_card (limited v)
    rw [card_image_of_injective _ injective, ← count_range_mask n] at hl
    have hw : S.excess ≤ 5 := within
    rw [cardT] at hc
    simp only [rootCap, forked, Bool.false_eq_true, if_false, certificateCap, five, Nat.sub_self, Nat.add_zero]
    omega
  let M := numberedRootModel S K.classWire K.classWire_raw K.classWire_end_injective
    neighbors G Z u certificateCap fit.on fit.off noFork within
  have feasible : Feasible M (rootCuts n G Z u) :=
    rootCuts_feasible S K.classWire K.classWire_raw K.classWire_end_injective
      neighbors G Z u certificateCap fit.on fit.off noFork within
  have positive := feasible_canonical (transferFeasible feasible (demands := demands)
    (fun e he j hj allowed gate side on => by
    have info := List.all_eq_true.mp tested e he
    unfold residueDemandChecked at info
    have tests := Bool.and_eq_true_iff.mp info
    obtain ⟨ins, fork⟩ := of_decide_eq_true tests.1
    let v : Fin n := ⟨e.vertex, ins⟩
    let w : Fin n := ⟨j, hj⟩
    have check := beq_iff_eq.mp tests.2
    have enough := demand_from_cut fit neighbors within v e.trace (by simpa only [mask] using check)
    rw [rootCaps_get _ _ _ _ v.isLt, mask] at enough
    simp only [rootCap, show u.testBit v.val = false from fork, Bool.false_eq_true, if_false] at enough
    have size : ((eligible v).image endpoint).card = (List.range n).countP (rootEligible n G Z u v.val) := by
      rw [card_image_of_injective _ injective]
      exact (count_range_mask n _).symm
    have sat := S.saturated_boundary T _ within branch (K.classWire_raw v) (limited v)
      (by rw [size, cardT]; simpa [certificateCap, five] using enough)
    have eW : w ∈ eligible v := mem_filter.mpr ⟨mem_univ _, allowed⟩
    have supported : endpoint w ∈ S.active (K.classWire v) := sat.2.1 (mem_image_of_mem _ eW)
    change actualSide S K.classWire gate j side = true at on
    change actualSide S K.classWire gate e.vertex side = true
    let actual : Fin N := ⟨gate, (actualSide_bounds S K.classWire on).1⟩
    obtain ⟨p, paints, color⟩ := (actualSide_iff S K.classWire actual w side).mp on
    have shifted := S.onSide_transfer (K.classWire_raw v) sat.1 (S.active_eq.mp supported) paints
    exact (actualSide_iff S K.classWire actual v side).mpr ⟨p, shifted, color⟩))
  apply semanticCheck_sound M ?_ (by simp) dagGood positive
  intro board witness valid possible
  exact witness.excludes K fit (fun _ _ _ _ => rfl) bounds valid possible

namespace Residue0

private def graph : Graph := [156, 228, 155, 133, 5, 130, 2, 47]

private def zeros : Graph := [99, 27, 100, 122, 234, 93, 189, 80]

private def d1 : DemandTrace := ⟨1, [1, 2, 1, 2, 7, 1, 1, 1, 7, 1, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 2, 1, 2, 7, 1, 1, 1, 7, 1, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 2, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 1, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 7, 1, 1, 1, 7, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 1, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d1Checked : residueDemandChecked 8 graph zeros 97 d1 = true := by decide +kernel

private def d2 : DemandTrace := ⟨2, [2, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 2, 1, 2, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 2, 1, 2, 2, 7, 1, 2, 2, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 2, 1, 2, 2, 7, 1, 2, 2, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 2, 1, 2, 2, 7, 1, 2, 2]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d2Checked : residueDemandChecked 8 graph zeros 97 d2 = true := by decide +kernel

private def d3 : DemandTrace := ⟨3, [2, 1, 2, 7, 1, 2, 1, 2, 2, 3, 1, 2, 2, 1, 2, 3, 7, 1, 2, 3, 2, 3, 7, 1, 2, 2, 3, 1, 2, 2, 1, 2, 3, 2, 7, 1, 1, 2, 1, 2, 1, 2, 7, 1, 1, 2, 1, 2, 1, 2, 7, 1, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 1, 2, 1, 2, 2, 7, 1, 1, 2, 3, 1, 2, 1, 3, 7, 1, 2, 1, 2, 3, 1, 2, 1, 3, 1, 2, 3, 1, 2, 7, 1, 2, 1, 2, 2, 3, 1, 2, 2, 1, 2, 3, 7, 1, 2, 2, 3, 1, 2, 3, 7, 1, 2, 3, 1, 2, 3, 2, 7, 1, 1, 2, 1, 2, 7, 1, 1, 2, 1, 2, 1, 2, 7, 1, 2, 7, 1, 2, 1, 2, 7, 1, 2, 1, 2, 1, 2, 2, 7, 1, 1, 2, 3, 1, 3, 7, 1, 2, 1, 2, 3, 1, 2, 1, 3, 1, 2, 3, 1, 2, 7, 1, 2, 3, 1, 2, 3, 7, 1, 2, 3, 2, 3, 7, 1, 2, 3, 1, 2, 3, 2, 7, 1, 7, 1, 7, 1, 2, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 7, 1, 1, 2, 1, 2, 1, 2, 7, 1, 7, 1, 1, 2, 1, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 1, 2, 2, 7, 1, 1, 2, 3, 1, 3, 7, 1, 2, 1, 2, 3, 1, 2, 1, 3, 1, 2, 3, 2, 7, 1, 2, 1, 2, 2, 3, 1, 2, 2, 1, 2, 3, 7, 1, 2, 3, 1, 2, 3, 7, 1, 2, 2, 3, 1, 2, 3, 1, 2, 7, 1, 1, 2, 1, 2, 7, 1, 7, 1, 1, 2, 1, 2, 2, 7, 1, 2, 1, 2, 7, 1, 2, 1, 2, 2, 7, 1, 1, 2, 3, 1, 3, 7, 1, 1, 2, 3, 1, 3, 1, 2, 3, 2, 7, 1, 2, 2, 3, 1, 2, 3, 7, 1, 2, 3, 2, 3, 7, 1, 2, 2, 3, 1, 2, 3, 1, 2, 7, 1, 1, 2, 1, 2, 1, 2, 7, 1, 7, 1, 1, 2, 1, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 1, 2, 2, 7, 1, 1, 2, 3, 1, 3, 7, 1, 1, 2, 3, 1, 2, 1, 3, 1, 2, 3, 2, 7, 1, 2, 2, 3, 1, 2, 2, 1, 2, 3, 7, 1, 2, 3, 1, 2, 3, 7, 1, 2, 2, 3, 1, 2, 3]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d3Checked : residueDemandChecked 8 graph zeros 97 d3 = true := by decide +kernel

private def d4 : DemandTrace := ⟨4, [2, 1, 2, 7, 1, 2, 1, 2, 2, 4, 1, 2, 2, 1, 2, 4, 7, 1, 2, 4, 2, 4, 7, 1, 2, 2, 4, 1, 2, 2, 1, 2, 4, 2, 7, 1, 1, 2, 1, 2, 1, 2, 7, 1, 1, 2, 1, 2, 1, 2, 7, 1, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 1, 2, 1, 2, 2, 7, 1, 1, 2, 4, 1, 2, 1, 4, 7, 1, 2, 1, 2, 4, 1, 2, 1, 4, 1, 2, 4, 1, 2, 7, 1, 2, 1, 2, 2, 4, 1, 2, 2, 1, 2, 4, 7, 1, 2, 2, 4, 1, 2, 4, 7, 1, 2, 4, 1, 2, 4, 2, 7, 1, 1, 2, 1, 2, 7, 1, 1, 2, 1, 2, 1, 2, 7, 1, 2, 7, 1, 2, 1, 2, 7, 1, 2, 1, 2, 1, 2, 2, 7, 1, 1, 2, 4, 1, 4, 7, 1, 2, 1, 2, 4, 1, 2, 1, 4, 1, 2, 4, 1, 2, 7, 1, 2, 4, 1, 2, 4, 7, 1, 2, 4, 2, 4, 7, 1, 2, 4, 1, 2, 4, 2, 7, 1, 7, 1, 7, 1, 2, 1, 2, 4, 1, 2, 4, 1, 2, 4, 1, 2, 7, 1, 1, 2, 1, 2, 1, 2, 7, 1, 7, 1, 1, 2, 1, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 1, 2, 2, 7, 1, 1, 2, 4, 1, 4, 7, 1, 2, 1, 2, 4, 1, 2, 1, 4, 1, 2, 4, 2, 7, 1, 2, 1, 2, 2, 4, 1, 2, 2, 1, 2, 4, 7, 1, 2, 4, 1, 2, 4, 7, 1, 2, 2, 4, 1, 2, 4, 1, 2, 7, 1, 1, 2, 1, 2, 7, 1, 7, 1, 1, 2, 1, 2, 2, 7, 1, 2, 1, 2, 7, 1, 2, 1, 2, 2, 7, 1, 1, 2, 4, 1, 4, 7, 1, 1, 2, 4, 1, 4, 1, 2, 4, 2, 7, 1, 2, 2, 4, 1, 2, 4, 7, 1, 2, 4, 2, 4, 7, 1, 2, 2, 4, 1, 2, 4, 1, 2, 7, 1, 1, 2, 1, 2, 1, 2, 7, 1, 7, 1, 1, 2, 1, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 1, 2, 2, 7, 1, 1, 2, 4, 1, 4, 7, 1, 1, 2, 4, 1, 2, 1, 4, 1, 2, 4, 2, 7, 1, 2, 2, 4, 1, 2, 2, 1, 2, 4, 7, 1, 2, 4, 1, 2, 4, 7, 1, 2, 2, 4, 1, 2, 4]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d4Checked : residueDemandChecked 8 graph zeros 97 d4 = true := by decide +kernel

private def d7 : DemandTrace := ⟨7, [2, 7, 1, 2, 7, 1, 7, 1, 2, 7, 1, 2, 2, 7, 1, 7, 1, 2, 1, 2, 7, 1, 1, 2, 7, 1, 1, 2, 7, 2, 7, 1, 2, 1, 2, 7, 7, 2, 7, 7, 1, 2, 7, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 1, 7, 7, 1, 2, 1, 7, 1, 2, 7, 1, 2, 7, 1, 2, 7, 2, 7, 1, 7, 1, 2, 7, 7, 2, 7, 1, 7, 1, 2, 1, 2, 7, 1, 2, 7, 7, 2, 7, 7, 1, 2, 7, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 7, 7, 1, 2, 7, 7, 1, 2, 7, 1, 2, 2, 7, 7, 1, 2, 1, 2, 7, 1, 2, 7, 1, 1, 2, 7, 2, 7, 1, 2, 1, 2, 7, 7, 1, 2, 7, 7, 2, 7, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 7, 7, 1, 2, 1, 7, 1, 2, 7, 1, 2, 7, 1, 2, 7, 2, 7, 1, 2, 7, 2, 7, 1, 2, 1, 2, 7, 1, 2, 7, 7, 1, 2, 7, 7, 2, 7, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 7, 7, 1, 2, 7, 7, 7, 2, 7, 2, 7, 7, 2, 7, 7, 2, 7, 2, 1, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 7, 7, 2, 7, 1, 2, 7, 7, 1, 2, 7, 7, 1, 2, 7, 7, 1, 2, 7, 1, 7, 2, 7, 7, 1, 2, 2, 7, 1, 2, 1, 2, 7, 1, 1, 2, 7, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 7, 7, 1, 2, 1, 7, 1, 2, 7, 2, 7, 1, 2, 1, 2, 7, 7, 2, 7, 7, 1, 2, 7, 1, 2, 7, 1, 2, 7, 2, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 7, 2, 7, 1, 2, 7, 7, 2, 7, 7, 1, 2, 7, 7, 1, 2, 7, 7, 2, 7, 7, 1, 2, 7, 1, 2, 7, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 7, 7, 1, 7, 1, 2, 7, 2, 7, 1, 2, 7, 7, 2, 7, 7, 1, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 7, 2, 7, 1, 2, 7, 7, 2, 7, 7, 1, 2, 7, 7, 1, 2, 7, 1, 7, 2, 7, 7, 1, 1, 2, 7, 1, 1, 2, 7, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 7, 7, 1, 1, 7, 1, 2, 7, 2, 7, 1, 2, 7, 7, 2, 7, 7, 1, 2, 7, 1, 2, 7, 1, 2, 7, 2, 7, 1, 2, 7, 7, 1, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 7, 2, 7, 1, 2, 7, 7, 2, 7, 7, 1, 2, 7]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d7Checked : residueDemandChecked 8 graph zeros 97 d7 = true := by decide +kernel

private def demands : List DemandTrace := [d1, d2, d3, d4, d7]

private def records : List (List Cut × SemanticStep 8) := [
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 68, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨68, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨6, 192, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨14, 192, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 0, ⟨156, 1, 0, 254, 0, 0⟩, ⟨14, 192, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨6, 192, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨6, 192, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 68, 0, 59, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨68, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 138, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 138, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 196, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨196, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 68, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨68, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 68, 0, 59, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨68, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 68, 0, 59, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨68, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩, ⟨68, 130, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨130, 32, 0, 219, 0, 0⟩, ⟨130, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩, ⟨68, 154, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨130, 32, 0, 219, 0, 0⟩, ⟨154, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 130, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 7, ⟨156, 1, 0, 254, 0, 0⟩, ⟨12, 130, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩, ⟨68, 154, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨130, 32, 0, 219, 0, 0⟩, ⟨154, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨6, 192, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩, ⟨68, 154, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨130, 32, 0, 219, 0, 0⟩, ⟨154, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩, ⟨68, 154, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨130, 32, 0, 219, 0, 0⟩, ⟨154, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩, ⟨68, 154, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨130, 36, 0, 219, 0, 0⟩, ⟨154, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨6, 136, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 136, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩, ⟨68, 138, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨130, 32, 0, 219, 0, 0⟩, ⟨138, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩, ⟨68, 154, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨130, 32, 0, 219, 0, 0⟩, ⟨154, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 132, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 132, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 138, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩, ⟨68, 154, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨130, 32, 0, 219, 0, 0⟩, ⟨154, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨6, 192, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩, ⟨68, 130, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨130, 32, 0, 219, 0, 0⟩, ⟨130, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩, ⟨68, 154, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨130, 32, 0, 219, 0, 0⟩, ⟨154, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩, ⟨68, 154, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨130, 32, 0, 219, 0, 0⟩, ⟨154, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 132, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 130, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 7, ⟨156, 1, 0, 254, 0, 0⟩, ⟨12, 130, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩, ⟨68, 154, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨130, 36, 0, 219, 0, 0⟩, ⟨154, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 132, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 132, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], .merge 2)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem dagGood : semanticCheck graph zeros 97 (rootCaps 8 certificateCap graph zeros 97)
    (canonical ((rootCuts 8 graph zeros 97).map (transferCut 8 graph zeros 97 demands))) [] records = true := by
  decide +kernel

private theorem demandsGood : demands.all (residueDemandChecked 8 graph zeros 97) = true := by
  simp only [demands, List.all_cons, List.all_nil, d1Checked, d2Checked, d3Checked, d4Checked, d7Checked, Bool.and_self]

private theorem excluded {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} (fit : Extends K graph zeros)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) (mask : K.unbranchMask = 97) : False := by
  have width : n = 8 := fit.1.symm
  subst n
  exact residueTransferExcluded fit neighbors within mask (by decide) demandsGood dagGood

end Residue0
namespace Residue1

private def graph : Graph := [156, 228, 155, 133, 37, 146, 2, 47]

private def zeros : Graph := [99, 27, 100, 122, 202, 77, 189, 80]

private def d1 : DemandTrace := ⟨1, [1, 2, 1, 2, 7, 1, 1, 1, 7, 1, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 2, 1, 2, 7, 1, 1, 1, 7, 1, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 2, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 1, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 7, 1, 1, 1, 7, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 1, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 1, 1, 2, 7, 1, 1, 7, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1, 2, 7, 1, 1, 1, 7, 1, 1, 2, 7, 1, 1, 7, 1, 1, 1, 1]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d1Checked : residueDemandChecked 8 graph zeros 97 d1 = true := by decide +kernel

private def d2 : DemandTrace := ⟨2, [2, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 2, 1, 2, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 2, 1, 2, 2, 7, 1, 2, 2, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 2, 1, 2, 2, 7, 1, 2, 2, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 2, 1, 2, 1, 2, 7, 1, 2, 2, 2, 7, 1, 2, 1, 2, 1, 2, 7, 1, 2, 2, 1, 2, 2, 7, 1, 2, 2]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d2Checked : residueDemandChecked 8 graph zeros 97 d2 = true := by decide +kernel

private def d3 : DemandTrace := ⟨3, [2, 1, 2, 3, 7, 1, 2, 1, 2, 3, 3, 7, 2, 1, 2, 2, 3, 7, 1, 2, 1, 2, 3, 7, 1, 2, 1, 2, 3, 2, 3, 1, 2, 3, 1, 2, 2, 3, 3, 3, 1, 2, 3, 7, 1, 2, 1, 2, 3, 3, 7, 1, 2, 2, 2, 3, 3, 7, 1, 2, 1, 2, 3, 7, 1, 2, 3, 3, 1, 2, 2, 3, 3, 3, 1, 2, 1, 2, 3, 7, 1, 2, 2, 3, 3, 7, 1, 2, 2, 2, 3, 7, 1, 3, 3, 7, 1, 2, 3, 1, 2, 3, 3, 1, 2, 1, 2, 3, 7, 1, 2, 1, 2, 3, 7, 1, 3, 2, 3, 1, 2, 3, 2, 3, 3, 3, 1, 2, 2, 3, 7, 1, 2, 1, 2, 3, 7, 1, 2, 2, 3, 1, 2, 3, 3, 3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3, 1, 2, 3, 7, 1, 2, 1, 2, 3, 7, 1, 3, 2, 3, 1, 2, 3, 2, 3, 3, 3, 1, 2, 2, 3, 7, 2, 1, 2, 3, 7, 1, 2, 2, 3]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d3Checked : residueDemandChecked 8 graph zeros 97 d3 = true := by decide +kernel

private def d4 : DemandTrace := ⟨4, [2, 1, 2, 4, 7, 2, 2, 3, 2, 3, 4, 7, 1, 3, 3, 4, 1, 2, 3, 2, 4, 1, 2, 4, 4, 7, 1, 2, 4, 1, 2, 4, 2, 4, 1, 3, 7, 1, 2, 1, 2, 3, 1, 2, 1, 3, 4, 1, 3, 1, 2, 4, 7, 2, 2, 3, 2, 3, 4, 7, 2, 3, 3, 4, 2, 3, 2, 4, 4, 4, 2, 4, 4, 2, 7, 1, 1, 2, 3, 1, 3, 7, 1, 2, 1, 2, 3, 1, 2, 1, 3, 1, 2, 3, 1, 2, 4, 7, 1, 3, 1, 3, 4, 7, 1, 3, 3, 4, 2, 3, 2, 4, 7, 1, 4, 7, 1, 4, 2, 4, 1, 3, 4, 1, 3, 1, 2, 3, 1, 2, 4, 4, 7, 1, 4, 1, 2, 2, 4, 4, 1, 2, 2, 4, 1, 3, 7, 1, 2, 1, 2, 3, 1, 2, 1, 3, 4, 1, 3, 2, 4, 7, 2, 2, 3, 2, 3, 4, 7, 1, 3, 1, 3, 4, 1, 2, 3, 1, 2, 4, 4, 7, 1, 4, 1, 2, 2, 4, 4, 1, 2, 2, 4, 1, 3, 7, 1, 1, 2, 3, 1, 3, 4, 1, 3, 2, 4, 7, 2, 3, 3, 4, 7, 1, 3, 3, 4, 1, 2, 3, 1, 2, 4, 1, 2, 4, 4, 1, 2, 2, 4, 1, 2, 4, 1, 2, 2, 4, 1, 3, 4, 1, 3, 1, 2, 3, 2, 4, 1, 2, 3, 4, 2, 3, 4, 1, 2, 3]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d4Checked : residueDemandChecked 8 graph zeros 97 d4 = true := by decide +kernel

private def d7 : DemandTrace := ⟨7, [2, 7, 1, 2, 7, 1, 7, 1, 2, 7, 1, 2, 2, 7, 1, 7, 1, 2, 1, 2, 7, 1, 1, 2, 7, 1, 1, 2, 7, 2, 7, 1, 2, 1, 2, 3, 7, 2, 3, 7, 1, 2, 3, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 1, 3, 7, 1, 2, 1, 3, 1, 2, 3, 1, 2, 7, 1, 2, 7, 2, 7, 1, 7, 1, 2, 7, 7, 2, 7, 1, 7, 1, 2, 1, 2, 7, 1, 2, 3, 7, 2, 3, 7, 1, 2, 3, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 3, 7, 1, 2, 7, 7, 1, 2, 7, 1, 2, 2, 7, 7, 1, 2, 1, 2, 7, 1, 2, 7, 1, 1, 2, 7, 2, 7, 1, 2, 1, 2, 3, 7, 1, 2, 3, 7, 2, 3, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 3, 7, 1, 2, 1, 3, 1, 2, 3, 1, 2, 7, 1, 2, 7, 2, 7, 1, 2, 7, 2, 7, 1, 2, 1, 2, 7, 1, 2, 3, 7, 1, 2, 3, 7, 2, 3, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 3, 7, 1, 2, 7, 7, 7, 2, 7, 2, 3, 7, 2, 3, 7, 2, 3, 2, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 7, 7, 2, 7, 1, 2, 3, 7, 1, 2, 3, 7, 1, 2, 3, 7, 1, 2, 7, 1, 7, 2, 7, 7, 1, 2, 2, 7, 1, 2, 1, 2, 7, 1, 1, 2, 7, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 3, 7, 1, 2, 1, 3, 1, 2, 3, 2, 7, 1, 2, 1, 2, 3, 7, 2, 3, 7, 1, 2, 3, 1, 2, 7, 1, 2, 7, 2, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 3, 2, 7, 1, 2, 3, 7, 2, 3, 7, 1, 2, 3, 7, 1, 2, 7, 7, 2, 7, 7, 1, 2, 7, 1, 2, 7, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 3, 7, 1, 3, 1, 2, 3, 2, 7, 1, 2, 3, 7, 2, 3, 7, 1, 2, 3, 1, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 3, 2, 7, 1, 2, 3, 7, 2, 3, 7, 1, 2, 3, 7, 1, 2, 7, 1, 7, 2, 7, 7, 1, 1, 2, 7, 1, 1, 2, 7, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 3, 7, 1, 1, 3, 1, 2, 3, 2, 7, 1, 2, 3, 7, 2, 3, 7, 1, 2, 3, 1, 2, 7, 1, 2, 7, 2, 7, 1, 2, 7, 7, 1, 2, 7, 1, 2, 7, 1, 2, 2, 7, 1, 2, 7, 1, 2, 7, 1, 2, 3, 2, 7, 1, 2, 3, 7, 2, 3, 7, 1, 2, 3]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d7Checked : residueDemandChecked 8 graph zeros 97 d7 = true := by decide +kernel

private def demands : List DemandTrace := [d1, d2, d3, d4, d7]

private def records : List (List Cut × SemanticStep 8) := [
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 68, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨68, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨6, 192, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨14, 192, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 0, ⟨156, 1, 0, 254, 0, 0⟩, ⟨14, 192, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨6, 192, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨6, 192, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨6, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 4, 1, 4, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 144, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 68, 0, 59, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨68, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 138, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 138, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 196, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨196, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨12, 144, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 4, ⟨156, 1, 0, 254, 0, 0⟩, ⟨12, 144, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 196, 0, 59, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨196, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 68, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨68, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨12, 144, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 4, ⟨156, 1, 0, 254, 0, 0⟩, ⟨12, 144, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 68, 0, 59, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨68, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 154, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 68, 0, 59, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨68, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨12, 144, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 4, ⟨156, 1, 0, 254, 0, 0⟩, ⟨12, 144, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 138, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 68, 0, 59, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨68, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨6, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 4, 1, 4, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 144, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩, ⟨68, 130, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 32, 0, 219, 0, 0⟩, ⟨130, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 4, ⟨156, 1, 0, 254, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩, ⟨68, 146, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 32, 0, 219, 0, 0⟩, ⟨146, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨12, 130, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 7, ⟨156, 1, 0, 254, 0, 0⟩, ⟨12, 130, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨12, 144, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 4, ⟨156, 1, 0, 254, 0, 0⟩, ⟨12, 144, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩, ⟨68, 130, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 36, 0, 219, 0, 0⟩, ⟨130, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 130, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩, ⟨68, 146, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 32, 0, 219, 0, 0⟩, ⟨146, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨6, 192, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨6, 136, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 136, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩, ⟨68, 146, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 32, 0, 219, 0, 0⟩, ⟨146, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩, ⟨68, 146, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 32, 0, 219, 0, 0⟩, ⟨146, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩, ⟨68, 146, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 36, 0, 219, 0, 0⟩, ⟨146, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 4, ⟨156, 1, 0, 254, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 146, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨6, 136, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 136, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨6, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 4, 1, 4, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 144, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩, ⟨68, 138, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 32, 0, 219, 0, 0⟩, ⟨138, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩, ⟨68, 146, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 32, 0, 219, 0, 0⟩, ⟨146, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 196, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 6, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨196, 10, 59, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 132, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 132, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨12, 144, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 4, ⟨156, 1, 0, 254, 0, 0⟩, ⟨12, 144, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩, ⟨68, 138, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 36, 0, 219, 0, 0⟩, ⟨138, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 132, 0, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩, ⟨68, 154, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 32, 0, 219, 0, 0⟩, ⟨154, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨6, 192, 0, 59, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨6, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨6, 152, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩, ⟨68, 130, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 32, 0, 219, 0, 0⟩, ⟨130, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩, ⟨68, 154, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 32, 0, 219, 0, 0⟩, ⟨154, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 132, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 192, 0, 59, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨10, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩, ⟨68, 154, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 32, 0, 219, 0, 0⟩, ⟨154, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 132, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 130, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 7, ⟨156, 1, 0, 254, 0, 0⟩, ⟨12, 130, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩, ⟨68, 154, 59, 0, 0, 0⟩], .terminal ⟨1, 7, 6, 5, ⟨146, 36, 0, 219, 0, 0⟩, ⟨154, 68, 0, 59, 0, 0⟩, true⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 132, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩], .terminal ⟨2, 3, 5, 3, ⟨156, 1, 0, 254, 0, 0⟩, ⟨36, 154, 219, 0, 0, 0⟩, false⟩),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 152, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 7),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 68, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 132, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 192, 0, 59, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 1),
  ([⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨4, 144, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 146, 219, 0, 0, 0⟩], .merge 2)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem dagGood : semanticCheck graph zeros 97 (rootCaps 8 certificateCap graph zeros 97)
    (canonical ((rootCuts 8 graph zeros 97).map (transferCut 8 graph zeros 97 demands))) [] records = true := by
  decide +kernel

private theorem demandsGood : demands.all (residueDemandChecked 8 graph zeros 97) = true := by
  simp only [demands, List.all_cons, List.all_nil, d1Checked, d2Checked, d3Checked, d4Checked, d7Checked, Bool.and_self]

private theorem excluded {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} (fit : Extends K graph zeros)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) (mask : K.unbranchMask = 97) : False := by
  have width : n = 8 := fit.1.symm
  subst n
  exact residueTransferExcluded fit neighbors within mask (by decide) demandsGood dagGood

end Residue1
namespace Residue2

private def graph : Graph := [108, 84, 107, 69, 66, 5, 31]

private def zeros : Graph := [19, 43, 20, 58, 61, 90, 32]

private def d1 : DemandTrace := ⟨1, [2, 1, 2, 6, 1, 1, 1, 6, 1, 1, 1, 2, 6, 1, 1, 1, 1, 6, 1, 1, 1, 1, 1, 1, 2, 6, 1, 1, 6, 1, 1, 1, 2, 6, 1, 1, 1, 6, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 6, 1, 1, 1, 6, 1, 1, 2, 6, 1, 1, 1, 6, 1, 1, 1, 1, 1, 1, 2, 6, 1, 1, 6, 1, 1, 2, 6, 1, 1, 1, 6, 1, 1, 1, 1, 1, 2, 6, 1, 1, 1, 6, 1, 1, 2, 6, 1, 1, 1, 6, 1, 1, 1, 1, 1]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d1Checked : residueDemandChecked 7 graph zeros 17 d1 = true := by decide +kernel

private def d2 : DemandTrace := ⟨2, [2, 2, 2, 6, 1, 2, 2, 2, 6, 1, 2, 2, 2, 6, 1, 2, 2, 2, 2, 6, 1, 2, 2, 2, 6, 1, 2, 2, 2, 6, 1, 2, 2, 2, 2, 6, 1, 2, 2, 2, 6, 1, 2, 2, 2, 6, 1, 2, 2, 2, 2, 6, 1, 2, 2, 2, 6, 1, 2, 2, 2, 6, 1, 2, 2, 2, 2, 6, 1, 2, 2, 2, 6, 1, 2, 2, 2, 6, 1, 2, 2, 2, 2, 6, 1, 2, 2, 2, 6, 1, 2, 2, 2, 6, 1, 2, 2]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d2Checked : residueDemandChecked 7 graph zeros 17 d2 = true := by decide +kernel

private def d3 : DemandTrace := ⟨3, [2, 2, 6, 1, 2, 1, 2, 2, 3, 1, 2, 2, 1, 2, 3, 6, 1, 2, 3, 2, 3, 6, 1, 2, 1, 2, 2, 3, 1, 2, 2, 1, 2, 3, 2, 6, 1, 2, 1, 2, 2, 3, 1, 2, 2, 1, 2, 3, 6, 1, 2, 1, 2, 2, 3, 1, 2, 3, 6, 1, 2, 3, 1, 2, 3, 2, 6, 1, 2, 3, 1, 2, 3, 6, 1, 2, 3, 2, 3, 6, 1, 2, 3, 1, 2, 3, 2, 6, 1, 2, 1, 2, 2, 3, 1, 2, 2, 1, 2, 3, 6, 1, 2, 3, 1, 2, 3, 6, 1, 2, 1, 2, 2, 3, 1, 2, 3, 2, 6, 1, 2, 1, 2, 2, 3, 1, 2, 3, 6, 1, 2, 3, 2, 3, 6, 1, 2, 1, 2, 2, 3, 1, 2, 3, 2, 6, 1, 2, 1, 2, 2, 3, 1, 2, 2, 1, 2, 3, 6, 1, 2, 3, 1, 2, 3, 6, 1, 2, 1, 2, 2, 3, 1, 2, 3]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d3Checked : residueDemandChecked 7 graph zeros 17 d3 = true := by decide +kernel

private def d5 : DemandTrace := ⟨5, [2, 2, 6, 1, 2, 1, 2, 2, 5, 1, 2, 2, 1, 2, 5, 6, 1, 2, 5, 2, 5, 6, 1, 2, 1, 2, 2, 5, 1, 2, 2, 1, 2, 5, 2, 6, 1, 2, 1, 2, 2, 5, 1, 2, 2, 1, 2, 5, 6, 1, 2, 1, 2, 2, 5, 1, 2, 5, 6, 1, 2, 5, 1, 2, 5, 2, 6, 1, 2, 5, 1, 2, 5, 6, 1, 2, 5, 2, 5, 6, 1, 2, 5, 1, 2, 5, 2, 6, 1, 2, 1, 2, 2, 5, 1, 2, 2, 1, 2, 5, 6, 1, 2, 5, 1, 2, 5, 6, 1, 2, 1, 2, 2, 5, 1, 2, 5, 2, 6, 1, 2, 1, 2, 2, 5, 1, 2, 5, 6, 1, 2, 5, 2, 5, 6, 1, 2, 1, 2, 2, 5, 1, 2, 5, 2, 6, 1, 2, 1, 2, 2, 5, 1, 2, 2, 1, 2, 5, 6, 1, 2, 5, 1, 2, 5, 6, 1, 2, 1, 2, 2, 5, 1, 2, 5]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d5Checked : residueDemandChecked 7 graph zeros 17 d5 = true := by decide +kernel

private def d6 : DemandTrace := ⟨6, [2, 6, 2, 6, 1, 2, 6, 1, 2, 2, 6, 1, 2, 1, 2, 6, 6, 2, 6, 6, 1, 2, 1, 2, 6, 2, 6, 1, 2, 6, 1, 2, 2, 6, 1, 2, 6, 6, 2, 6, 6, 1, 2, 6, 6, 2, 6, 1, 2, 6, 2, 6, 1, 2, 1, 2, 6, 6, 1, 2, 6, 6, 2, 6, 2, 6, 1, 2, 6, 2, 6, 1, 2, 6, 6, 1, 2, 6, 6, 2, 6, 6, 2, 6, 2, 6, 6, 2, 6, 6, 2, 6, 2, 6, 6, 2, 6, 2, 6, 6, 2, 6, 6, 2, 6, 6, 2, 6, 1, 2, 6, 2, 6, 1, 2, 1, 2, 6, 6, 2, 6, 6, 1, 2, 6, 2, 6, 1, 2, 6, 2, 6, 1, 2, 6, 6, 2, 6, 6, 1, 2, 6, 6, 2, 6, 6, 2, 6, 1, 2, 6, 6, 2, 6, 6, 1, 2, 6, 2, 6, 1, 2, 6, 6, 2, 6, 6, 1, 2, 6, 6, 2, 6, 1, 2, 6, 2, 6, 1, 2, 1, 2, 6, 6, 2, 6, 6, 1, 2, 6, 2, 6, 1, 2, 6, 2, 6, 1, 2, 6, 6, 2, 6, 6, 1, 2, 6]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d6Checked : residueDemandChecked 7 graph zeros 17 d6 = true := by decide +kernel

private def demands : List DemandTrace := [d1, d2, d3, d5, d6]

private def records : List (List Cut × SemanticStep 7) := [
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨6, 64, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨14, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨14, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 1),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨6, 64, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨6, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨6, 104, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨6, 64, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨6, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨6, 104, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 1),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨20, 74, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 74, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 74, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 74, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨20, 66, 107, 0, 0, 0⟩], .merge 1),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨10, 68, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 1),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨12, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨12, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨12, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 74, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 74, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 10, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 66, 0, 0, 0, 0⟩, ⟨6, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨6, 104, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨20, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 66, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 66, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 1),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 66, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨12, 66, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 6, ⟨108, 1, 0, 126, 0, 0⟩, ⟨12, 66, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨6, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 66, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨6, 104, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 66, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 66, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨6, 72, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨6, 72, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨6, 64, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨20, 74, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 74, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 72, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 72, 0, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨12, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 74, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 74, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨4, 106, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨6, 72, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨6, 72, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 72, 0, 0, 0, 0⟩, ⟨6, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨6, 104, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 1),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 72, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨6, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨6, 104, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 74, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 74, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 72, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 72, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨6, 64, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨6, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨6, 104, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨10, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨12, 66, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 1, 6, ⟨108, 1, 0, 126, 0, 0⟩, ⟨12, 66, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨12, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩], .terminal ⟨2, 3, 4, 3, ⟨108, 1, 0, 126, 0, 0⟩, ⟨20, 106, 107, 0, 0, 0⟩, false⟩),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 6),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 2),
  ([⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨4, 104, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], .merge 2)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem dagGood : semanticCheck graph zeros 17 (rootCaps 7 certificateCap graph zeros 17)
    (canonical ((rootCuts 7 graph zeros 17).map (transferCut 7 graph zeros 17 demands))) [] records = true := by
  decide +kernel

private theorem demandsGood : demands.all (residueDemandChecked 7 graph zeros 17) = true := by
  simp only [demands, List.all_cons, List.all_nil, d1Checked, d2Checked, d3Checked, d5Checked, d6Checked, Bool.and_self]

private theorem excluded {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} (fit : Extends K graph zeros)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) (mask : K.unbranchMask = 17) : False := by
  have width : n = 7 := fit.1.symm
  subst n
  exact residueTransferExcluded fit neighbors within mask (by decide) demandsGood dagGood

end Residue2
namespace Residue3

private def graph : Graph := [154, 9, 232, 151, 137, 132, 4, 61]

private def zeros : Graph := [101, 246, 23, 104, 102, 91, 187, 66]

private def d1 : DemandTrace := ⟨1, [3, 2, 3, 7, 1, 1, 1, 1, 7, 1, 1, 1, 7, 1, 1, 3, 7, 1, 1, 1, 1, 7, 1, 7, 1, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 1, 1, 1, 2, 3, 7, 1, 1, 1, 1, 7, 1, 7, 1, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 1, 1, 1, 3, 7, 1, 1, 1, 1, 7, 1, 1, 1, 7, 1, 1, 2, 3, 7, 1, 1, 1, 1, 7, 1, 7, 1, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 1, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 1, 7, 1, 1, 2, 3, 7, 1, 1, 1, 1, 7, 1, 1, 1, 7, 1, 1, 3, 7, 1, 1, 1, 1, 7, 1, 1, 1, 1, 7, 1, 3, 7, 1, 1, 1, 7, 1, 1, 1, 3, 7, 1, 1, 1, 1, 7, 1, 1, 1, 1, 1, 2, 3, 7, 1, 1, 1, 7, 1, 1, 1, 7, 1, 1, 3, 7, 1, 7, 1, 7, 1, 3, 1, 1, 1, 2, 3, 7, 1, 1, 1, 7, 1, 1, 1, 7, 1, 3, 7, 1, 1, 7, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 1, 1, 3, 7, 1, 1, 7, 1, 1, 7, 1, 1]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d1Checked : residueDemandChecked 8 graph zeros 97 d1 = true := by decide +kernel

private def d2 : DemandTrace := ⟨2, [2, 3, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 2, 2, 3, 7, 2, 2, 7, 2, 2, 3, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 2, 3, 7, 2, 2, 7, 2, 2, 3, 2, 3, 7, 2, 2, 7, 2, 2, 2, 2, 2, 2, 3, 7, 2, 2, 7, 2, 2, 2, 2, 2, 3, 7, 2, 2, 7, 2, 2, 2, 2, 2, 2, 3, 7, 2, 2, 7, 2, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 3, 2, 3, 7, 2, 2, 2, 7, 2, 2, 3, 7, 2, 2, 7, 2, 2, 2, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 3, 7, 2, 2, 7, 2, 2, 2, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 3, 7, 2, 2, 7, 2, 2, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 3, 7, 2, 2, 7, 2, 2, 3, 7, 2, 2, 7, 2, 2, 2]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d2Checked : residueDemandChecked 8 graph zeros 97 d2 = true := by decide +kernel

private def d3 : DemandTrace := ⟨3, [3, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 3, 2, 3, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3, 2, 3, 7, 2, 3, 3, 2, 3, 3, 7, 2, 3, 3, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3, 2, 3, 7, 2, 3, 3, 2, 3, 3, 7, 2, 3, 3, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 3, 2, 3, 2, 3, 7, 2, 3, 3, 2, 3, 3, 7, 2, 3, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d3Checked : residueDemandChecked 8 graph zeros 97 d3 = true := by decide +kernel

private def d4 : DemandTrace := ⟨4, [3, 2, 3, 7, 2, 3, 2, 3, 3, 4, 2, 3, 3, 2, 3, 4, 7, 2, 3, 4, 2, 3, 4, 7, 2, 3, 3, 4, 2, 3, 4, 3, 7, 2, 2, 3, 2, 3, 2, 3, 7, 2, 7, 2, 2, 3, 2, 3, 3, 7, 2, 3, 2, 3, 2, 3, 7, 2, 3, 2, 3, 3, 7, 2, 2, 3, 4, 2, 4, 7, 2, 3, 2, 3, 4, 2, 3, 2, 4, 2, 3, 4, 2, 3, 7, 2, 2, 3, 2, 3, 2, 3, 7, 2, 7, 2, 2, 3, 2, 3, 3, 7, 2, 3, 2, 3, 2, 3, 7, 2, 3, 2, 3, 3, 7, 2, 2, 3, 4, 2, 4, 7, 2, 3, 2, 3, 4, 2, 3, 2, 4, 2, 3, 4, 3, 7, 2, 3, 2, 3, 3, 4, 2, 3, 3, 2, 3, 4, 7, 2, 3, 4, 2, 3, 4, 7, 2, 3, 3, 4, 2, 3, 4, 2, 3, 7, 2, 2, 3, 2, 3, 2, 3, 7, 2, 7, 2, 2, 3, 2, 3, 3, 7, 2, 3, 2, 3, 2, 3, 7, 2, 3, 2, 3, 3, 7, 2, 2, 3, 4, 2, 4, 7, 2, 2, 3, 4, 2, 3, 2, 4, 2, 3, 4, 3, 7, 2, 3, 3, 4, 2, 3, 3, 2, 3, 4, 7, 2, 3, 4, 2, 3, 4, 7, 2, 3, 3, 4, 2, 3, 4, 2, 3, 7, 2, 3, 2, 3, 3, 4, 2, 3, 3, 2, 3, 4, 7, 2, 3, 3, 4, 2, 3, 3, 2, 3, 4, 7, 2, 3, 4, 3, 4, 3, 7, 2, 2, 3, 2, 3, 2, 3, 7, 2, 2, 3, 2, 3, 2, 3, 7, 2, 3, 7, 2, 3, 2, 3, 2, 3, 7, 2, 3, 2, 3, 2, 3, 3, 7, 2, 2, 3, 4, 2, 3, 2, 4, 7, 2, 3, 2, 3, 4, 2, 3, 2, 4, 2, 3, 4, 2, 3, 7, 2, 3, 4, 2, 3, 4, 7, 2, 3, 4, 2, 3, 4, 7, 2, 3, 4, 3, 4, 3, 7, 2, 7, 2, 7, 2, 3, 2, 3, 4, 2, 3, 4, 2, 3, 4, 2, 3, 7, 2, 2, 3, 2, 3, 7, 2, 2, 3, 2, 3, 7, 2, 3, 7, 2, 3, 2, 3, 7, 2, 3, 2, 3, 3, 7, 2, 2, 3, 4, 2, 4, 7, 2, 2, 3, 4, 2, 4, 2, 3, 4, 3, 7, 2, 3, 3, 4, 2, 3, 4, 7, 2, 3, 3, 4, 2, 3, 4, 7, 2, 3, 4, 3, 4]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d4Checked : residueDemandChecked 8 graph zeros 97 d4 = true := by decide +kernel

private def d7 : DemandTrace := ⟨7, [3, 7, 2, 3, 7, 2, 7, 3, 7, 2, 3, 3, 7, 7, 2, 3, 2, 3, 7, 2, 2, 3, 7, 7, 2, 3, 3, 7, 2, 3, 2, 3, 7, 7, 3, 7, 7, 2, 3, 7, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 7, 7, 2, 3, 2, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 3, 7, 3, 7, 2, 3, 2, 3, 7, 2, 3, 7, 7, 3, 7, 7, 2, 3, 7, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 7, 2, 3, 7, 2, 7, 3, 7, 7, 2, 3, 3, 7, 2, 3, 2, 3, 7, 2, 2, 3, 7, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 7, 7, 2, 3, 2, 7, 2, 3, 7, 3, 7, 2, 3, 2, 3, 7, 7, 3, 7, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 3, 7, 7, 3, 7, 7, 2, 3, 7, 7, 2, 3, 7, 2, 7, 3, 7, 7, 2, 2, 3, 7, 2, 2, 3, 7, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 7, 7, 2, 2, 7, 2, 3, 7, 3, 7, 2, 3, 7, 7, 3, 7, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 3, 7, 7, 2, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 3, 7, 7, 3, 7, 7, 2, 3, 7, 7, 2, 3, 7, 2, 7, 2, 3, 7, 2, 3, 3, 7, 2, 7, 2, 3, 2, 3, 7, 2, 2, 3, 7, 2, 2, 3, 7, 3, 7, 2, 3, 2, 3, 7, 7, 2, 3, 7, 7, 3, 7, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 2, 7, 7, 2, 3, 2, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 7, 2, 3, 7, 7, 3, 7, 2, 7, 2, 3, 2, 3, 7, 2, 3, 7, 7, 2, 3, 7, 7, 3, 7, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 7, 2, 3, 7, 7, 7, 3, 7, 3, 7, 7, 3, 7, 7, 3, 7, 3, 2, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 7, 3, 7, 2, 3, 7, 7, 2, 3, 7, 7, 2, 3, 7, 7, 2, 3, 7, 7, 3, 7, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 7, 7, 2, 7, 2, 3, 7, 3, 7, 2, 3, 7, 7, 2, 3, 7, 7, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 3, 7, 7, 2, 3, 7, 7, 3, 7]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d7Checked : residueDemandChecked 8 graph zeros 97 d7 = true := by decide +kernel

private def demands : List DemandTrace := [d1, d2, d3, d4, d7]

private def records : List (List Cut × SemanticStep 8) := [
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨20, 72, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨72, 20, 55, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨12, 192, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨28, 192, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 0, ⟨154, 1, 0, 254, 0, 0⟩, ⟨28, 192, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨12, 192, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 192, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 72, 0, 55, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨72, 20, 55, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 148, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨8, 148, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 200, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨200, 20, 55, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨20, 72, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨72, 20, 55, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 72, 0, 55, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨72, 20, 55, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨20, 72, 0, 55, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨72, 20, 55, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 132, 0, 0, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩, ⟨72, 132, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨132, 32, 0, 215, 0, 0⟩, ⟨132, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 132, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 132, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 132, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 132, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨132, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 132, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 2, 7, ⟨154, 1, 0, 254, 0, 0⟩, ⟨24, 132, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 132, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 132, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨132, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨12, 192, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨132, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨132, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨132, 40, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 144, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 2, 4, ⟨154, 1, 0, 254, 0, 0⟩, ⟨12, 144, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩, ⟨72, 148, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨132, 32, 0, 215, 0, 0⟩, ⟨148, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨132, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨132, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 192, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩, ⟨72, 132, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨132, 32, 0, 215, 0, 0⟩, ⟨132, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨132, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨132, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 132, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 2, 7, ⟨154, 1, 0, 254, 0, 0⟩, ⟨24, 132, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨132, 40, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], .merge 3)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem dagGood : semanticCheck graph zeros 97 (rootCaps 8 certificateCap graph zeros 97)
    (canonical ((rootCuts 8 graph zeros 97).map (transferCut 8 graph zeros 97 demands))) [] records = true := by
  decide +kernel

private theorem demandsGood : demands.all (residueDemandChecked 8 graph zeros 97) = true := by
  simp only [demands, List.all_cons, List.all_nil, d1Checked, d2Checked, d3Checked, d4Checked, d7Checked, Bool.and_self]

private theorem excluded {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} (fit : Extends K graph zeros)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) (mask : K.unbranchMask = 97) : False := by
  have width : n = 8 := fit.1.symm
  subst n
  exact residueTransferExcluded fit neighbors within mask (by decide) demandsGood dagGood

end Residue3
namespace Residue4

private def graph : Graph := [154, 9, 232, 151, 169, 148, 4, 61]

private def zeros : Graph := [101, 246, 23, 104, 70, 75, 187, 66]

private def d1 : DemandTrace := ⟨1, [3, 2, 3, 7, 1, 1, 1, 1, 7, 1, 1, 1, 7, 1, 1, 3, 7, 1, 1, 1, 1, 7, 1, 7, 1, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 1, 1, 1, 2, 3, 7, 1, 1, 1, 1, 7, 1, 7, 1, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 1, 1, 1, 3, 7, 1, 1, 1, 1, 7, 1, 1, 1, 7, 1, 1, 2, 3, 7, 1, 1, 1, 1, 7, 1, 7, 1, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 1, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 1, 7, 1, 1, 2, 3, 7, 1, 1, 1, 1, 7, 1, 1, 1, 7, 1, 1, 3, 7, 1, 1, 1, 1, 7, 1, 1, 1, 1, 7, 1, 3, 7, 1, 1, 1, 7, 1, 1, 1, 3, 7, 1, 1, 1, 1, 7, 1, 1, 1, 1, 1, 2, 3, 7, 1, 1, 1, 7, 1, 1, 1, 7, 1, 1, 3, 7, 1, 7, 1, 7, 1, 3, 1, 1, 1, 2, 3, 7, 1, 1, 1, 7, 1, 1, 1, 7, 1, 3, 7, 1, 1, 7, 1, 1, 3, 7, 1, 1, 1, 7, 1, 1, 1, 1, 3, 7, 1, 1, 7, 1, 1, 7, 1, 1]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d1Checked : residueDemandChecked 8 graph zeros 97 d1 = true := by decide +kernel

private def d2 : DemandTrace := ⟨2, [2, 3, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 2, 2, 3, 7, 2, 2, 7, 2, 2, 3, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 2, 3, 7, 2, 2, 7, 2, 2, 3, 2, 3, 7, 2, 2, 7, 2, 2, 2, 2, 2, 2, 3, 7, 2, 2, 7, 2, 2, 2, 2, 2, 3, 7, 2, 2, 7, 2, 2, 2, 2, 2, 2, 3, 7, 2, 2, 7, 2, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 3, 2, 3, 7, 2, 2, 2, 7, 2, 2, 3, 7, 2, 2, 7, 2, 2, 2, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 3, 7, 2, 2, 7, 2, 2, 2, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 3, 7, 2, 2, 7, 2, 2, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 3, 7, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 3, 7, 2, 2, 7, 2, 2, 3, 7, 2, 2, 7, 2, 2, 2]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d2Checked : residueDemandChecked 8 graph zeros 97 d2 = true := by decide +kernel

private def d3 : DemandTrace := ⟨3, [3, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 3, 2, 3, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3, 2, 3, 7, 2, 3, 3, 2, 3, 3, 7, 2, 3, 3, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3, 2, 3, 7, 2, 3, 3, 2, 3, 3, 7, 2, 3, 3, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 3, 2, 3, 2, 3, 7, 2, 3, 3, 2, 3, 3, 7, 2, 3, 3, 2, 3, 7, 2, 3, 3, 3, 7, 2, 3, 2, 3]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d3Checked : residueDemandChecked 8 graph zeros 97 d3 = true := by decide +kernel

private def d4 : DemandTrace := ⟨4, [3, 2, 3, 4, 7, 2, 3, 2, 3, 7, 3, 3, 4, 3, 4, 4, 7, 2, 3, 3, 7, 2, 4, 2, 4, 4, 2, 3, 4, 3, 4, 7, 2, 3, 2, 3, 4, 7, 2, 7, 2, 4, 2, 3, 3, 4, 2, 3, 4, 2, 3, 3, 4, 2, 4, 7, 2, 3, 2, 3, 4, 2, 3, 2, 4, 4, 2, 3, 2, 4, 2, 3, 4, 7, 2, 3, 2, 3, 4, 7, 2, 7, 2, 4, 2, 3, 3, 4, 2, 3, 4, 2, 3, 3, 4, 2, 4, 7, 2, 3, 2, 3, 4, 2, 3, 2, 4, 4, 2, 3, 2, 4, 3, 4, 7, 2, 3, 2, 3, 7, 3, 3, 4, 3, 4, 4, 7, 2, 3, 3, 7, 2, 4, 2, 4, 4, 2, 3, 4, 2, 3, 4, 7, 2, 3, 2, 3, 4, 7, 2, 7, 2, 4, 2, 3, 3, 4, 2, 3, 4, 2, 3, 3, 4, 2, 4, 7, 2, 2, 3, 4, 2, 3, 2, 4, 4, 2, 3, 2, 4, 3, 4, 7, 3, 2, 3, 7, 3, 4, 3, 4, 4, 7, 2, 3, 3, 7, 2, 4, 2, 4, 4, 2, 3, 4, 2, 3, 4, 7, 2, 3, 2, 3, 7, 3, 3, 4, 3, 4, 4, 7, 3, 2, 3, 7, 3, 4, 3, 4, 4, 3, 4, 3, 4, 7, 2, 3, 2, 3, 4, 7, 2, 3, 2, 3, 4, 3, 4, 2, 3, 4, 2, 3, 3, 7, 2, 2, 3, 4, 2, 3, 2, 4, 7, 2, 3, 2, 3, 4, 2, 3, 2, 4, 2, 3, 4, 2, 3, 4, 7, 2, 3, 3, 7, 2, 4, 2, 4, 4, 7, 2, 3, 3, 7, 2, 4, 2, 4, 4, 3, 4, 3, 4, 7, 2, 7, 2, 4, 7, 2, 7, 2, 4, 3, 4, 2, 3, 2, 4, 4, 2, 3, 2, 4, 2, 3, 4, 2, 3, 4, 2, 3, 4, 2, 3, 4, 3, 4, 2, 3, 4, 2, 3, 3, 4, 2, 4, 4, 2, 4, 2, 3, 4, 3, 4, 2, 3, 4, 4, 2, 3, 4, 4, 3, 4]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d4Checked : residueDemandChecked 8 graph zeros 97 d4 = true := by decide +kernel

private def d7 : DemandTrace := ⟨7, [3, 7, 2, 3, 7, 2, 7, 3, 7, 2, 3, 3, 7, 7, 2, 3, 2, 3, 7, 2, 2, 3, 7, 7, 2, 3, 3, 7, 2, 3, 2, 3, 7, 7, 3, 7, 7, 2, 3, 7, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 7, 7, 2, 3, 2, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 3, 7, 3, 7, 2, 3, 2, 3, 7, 2, 3, 7, 7, 3, 7, 7, 2, 3, 7, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 7, 2, 3, 7, 2, 7, 3, 7, 7, 2, 3, 3, 7, 2, 3, 2, 3, 7, 2, 2, 3, 7, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 7, 7, 2, 3, 2, 7, 2, 3, 7, 3, 7, 2, 3, 2, 3, 7, 7, 3, 7, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 3, 7, 7, 3, 7, 7, 2, 3, 7, 7, 2, 3, 7, 2, 7, 3, 7, 7, 2, 2, 3, 7, 2, 2, 3, 7, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 7, 7, 2, 2, 7, 2, 3, 7, 3, 7, 2, 3, 7, 7, 3, 7, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 3, 7, 7, 2, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 3, 7, 7, 3, 7, 7, 2, 3, 7, 7, 2, 3, 7, 2, 7, 2, 3, 7, 2, 3, 3, 7, 2, 7, 2, 3, 2, 3, 7, 2, 2, 3, 7, 2, 2, 3, 7, 3, 7, 2, 3, 2, 3, 7, 7, 2, 3, 7, 7, 3, 7, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 2, 7, 7, 2, 3, 2, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 7, 2, 3, 7, 7, 3, 7, 2, 7, 2, 3, 2, 3, 7, 2, 3, 7, 7, 2, 3, 7, 7, 3, 7, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 7, 2, 3, 7, 7, 7, 3, 7, 3, 7, 7, 3, 7, 7, 3, 7, 3, 2, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 7, 3, 7, 2, 3, 7, 7, 2, 3, 7, 7, 2, 3, 7, 7, 2, 3, 7, 7, 3, 7, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 7, 7, 2, 7, 2, 3, 7, 3, 7, 2, 3, 7, 7, 2, 3, 7, 7, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 3, 7, 2, 3, 7, 2, 3, 7, 2, 3, 7, 3, 7, 2, 3, 7, 7, 2, 3, 7, 7, 3, 7]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d7Checked : residueDemandChecked 8 graph zeros 97 d7 = true := by decide +kernel

private def demands : List DemandTrace := [d1, d2, d3, d4, d7]

private def records : List (List Cut × SemanticStep 8) := [
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨20, 72, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨72, 20, 55, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨12, 192, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨28, 192, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 0, ⟨154, 1, 0, 254, 0, 0⟩, ⟨28, 192, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨12, 192, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 192, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 72, 0, 55, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨72, 20, 55, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 148, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨8, 148, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 4),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 200, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨200, 20, 55, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 4),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 4),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨20, 72, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨72, 20, 55, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 4),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 72, 0, 55, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨72, 20, 55, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨20, 72, 0, 55, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨72, 20, 55, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 20, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 132, 0, 0, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩, ⟨72, 132, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨148, 32, 0, 215, 0, 0⟩, ⟨132, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 132, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 132, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 200, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 6, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨200, 20, 55, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 4),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 132, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 132, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨16, 136, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 136, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 4),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨148, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 132, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 2, 7, ⟨154, 1, 0, 254, 0, 0⟩, ⟨24, 132, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 132, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 132, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨148, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨12, 192, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨148, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 4),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨148, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨148, 40, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 150, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 144, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 2, 4, ⟨154, 1, 0, 254, 0, 0⟩, ⟨12, 144, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩, ⟨72, 148, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨148, 32, 0, 215, 0, 0⟩, ⟨148, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨148, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 136, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨148, 40, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 144, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨148, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 192, 0, 55, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨12, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨12, 146, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩, ⟨72, 132, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨148, 32, 0, 215, 0, 0⟩, ⟨132, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨148, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 192, 0, 55, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨20, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩, ⟨72, 150, 55, 0, 0, 0⟩], .terminal ⟨2, 7, 6, 5, ⟨148, 32, 0, 215, 0, 0⟩, ⟨150, 72, 0, 55, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 132, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .terminal ⟨3, 4, 2, 7, ⟨154, 1, 0, 254, 0, 0⟩, ⟨24, 132, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨24, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩], .terminal ⟨3, 1, 5, 1, ⟨154, 1, 0, 254, 0, 0⟩, ⟨40, 150, 215, 0, 0, 0⟩, false⟩),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 7),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 72, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 136, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 192, 0, 55, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 2),
  ([⟨1, 154, 254, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨8, 146, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 148, 215, 0, 0, 0⟩], .merge 3)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem dagGood : semanticCheck graph zeros 97 (rootCaps 8 certificateCap graph zeros 97)
    (canonical ((rootCuts 8 graph zeros 97).map (transferCut 8 graph zeros 97 demands))) [] records = true := by
  decide +kernel

private theorem demandsGood : demands.all (residueDemandChecked 8 graph zeros 97) = true := by
  simp only [demands, List.all_cons, List.all_nil, d1Checked, d2Checked, d3Checked, d4Checked, d7Checked, Bool.and_self]

private theorem excluded {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} (fit : Extends K graph zeros)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) (mask : K.unbranchMask = 97) : False := by
  have width : n = 8 := fit.1.symm
  subst n
  exact residueTransferExcluded fit neighbors within mask (by decide) demandsGood dagGood

end Residue4
namespace Residue5

private def graph : Graph := [106, 9, 88, 103, 68, 73, 61]

private def zeros : Graph := [21, 118, 39, 24, 59, 22, 2]

private def d1 : DemandTrace := ⟨1, [3, 3, 6, 1, 1, 1, 1, 6, 1, 1, 1, 6, 1, 1, 1, 3, 6, 1, 1, 1, 1, 6, 1, 1, 1, 6, 1, 1, 1, 3, 6, 1, 1, 1, 1, 6, 1, 1, 1, 6, 1, 1, 1, 3, 6, 1, 1, 1, 1, 6, 1, 1, 1, 1, 6, 1, 1, 3, 6, 1, 1, 1, 6, 1, 1, 1, 6, 1, 1, 3, 6, 1, 1, 1, 6, 1, 1, 1, 6, 1, 1]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d1Checked : residueDemandChecked 7 graph zeros 17 d1 = true := by decide +kernel

private def d2 : DemandTrace := ⟨2, [3, 2, 3, 6, 2, 2, 2, 6, 2, 2, 3, 6, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 3, 6, 2, 2, 2, 6, 2, 2, 3, 6, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 3, 6, 2, 2, 2, 6, 2, 2, 3, 6, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 3, 6, 2, 2, 2, 6, 2, 2, 2, 3, 6, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 3, 6, 2, 2, 6, 2, 2, 3, 6, 2, 2, 2, 6, 2, 2, 2, 2]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d2Checked : residueDemandChecked 7 graph zeros 17 d2 = true := by decide +kernel

private def d3 : DemandTrace := ⟨3, [3, 3, 3, 6, 2, 3, 3, 3, 6, 2, 3, 3, 3, 6, 2, 3, 3, 3, 3, 6, 2, 3, 3, 3, 6, 2, 3, 3, 3, 6, 2, 3, 3, 3, 3, 6, 2, 3, 3, 3, 6, 2, 3, 3, 3, 6, 2, 3, 3, 3, 3, 6, 2, 3, 3, 3, 6, 2, 3, 3, 3, 6, 2, 3, 3, 3, 3, 6, 2, 3, 3, 3, 6, 2, 3, 3, 3, 6, 2, 3, 3, 3, 3, 6, 2, 3, 3, 3, 6, 2, 3, 3, 3, 6, 2, 3, 3]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d3Checked : residueDemandChecked 7 graph zeros 17 d3 = true := by decide +kernel

private def d5 : DemandTrace := ⟨5, [3, 3, 6, 2, 3, 2, 3, 5, 3, 2, 3, 5, 2, 3, 3, 6, 2, 3, 5, 3, 5, 2, 6, 2, 3, 2, 3, 5, 3, 2, 3, 5, 3, 6, 2, 3, 2, 3, 5, 3, 2, 3, 5, 2, 3, 3, 6, 2, 3, 5, 3, 5, 2, 6, 2, 3, 2, 3, 5, 3, 2, 3, 5, 3, 6, 2, 3, 2, 3, 5, 3, 2, 3, 5, 2, 3, 3, 6, 2, 3, 5, 3, 5, 2, 6, 2, 3, 2, 3, 5, 3, 2, 3, 5, 3, 6, 2, 3, 2, 3, 5, 3, 2, 3, 5, 2, 3, 3, 6, 2, 3, 2, 3, 5, 3, 2, 3, 5, 2, 3, 3, 6, 2, 3, 5, 3, 5, 3, 6, 2, 3, 5, 3, 5, 2, 6, 2, 3, 5, 3, 5, 2, 6, 2, 3, 5, 3, 5, 3, 6, 2, 3, 2, 3, 5, 3, 2, 3, 5, 6, 2, 3, 2, 3, 5, 3, 2, 3, 5, 6, 2, 3, 5, 3, 5]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d5Checked : residueDemandChecked 7 graph zeros 17 d5 = true := by decide +kernel

private def d6 : DemandTrace := ⟨6, [3, 6, 3, 6, 2, 3, 6, 3, 6, 2, 6, 3, 2, 3, 6, 3, 6, 6, 2, 6, 3, 3, 6, 2, 6, 3, 6, 3, 6, 6, 2, 6, 3, 3, 6, 2, 3, 6, 6, 3, 6, 2, 3, 6, 3, 6, 2, 6, 3, 2, 3, 6, 3, 6, 6, 2, 6, 3, 3, 6, 2, 6, 3, 6, 3, 6, 6, 2, 6, 3, 3, 6, 2, 3, 6, 6, 3, 6, 2, 3, 6, 3, 6, 2, 6, 3, 2, 3, 6, 3, 6, 6, 2, 6, 3, 3, 6, 2, 6, 3, 6, 3, 6, 6, 2, 6, 3, 3, 6, 2, 3, 6, 6, 3, 6, 2, 3, 6, 2, 3, 3, 6, 2, 6, 3, 2, 3, 6, 2, 6, 3, 2, 3, 6, 3, 6, 3, 6, 2, 6, 3, 6, 2, 6, 3, 6, 3, 6, 3, 6, 2, 3, 6, 2, 3, 6, 3, 6, 3, 6, 6, 3, 6, 6, 3, 6, 3, 6, 3, 6, 6, 3, 6, 6, 3, 6, 3, 6, 6, 6, 3, 6, 6, 3, 6, 2, 6, 3, 6, 2, 6, 3, 6, 3, 6, 3, 6, 2, 6, 3, 6, 2, 6, 3, 6, 3, 6]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem d6Checked : residueDemandChecked 7 graph zeros 17 d6 = true := by decide +kernel

private def demands : List DemandTrace := [d1, d2, d3, d5, d6]

private def records : List (List Cut × SemanticStep 7) := [
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨12, 64, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨44, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨44, 64, 0, 0, 0, 0⟩], .merge 2),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨12, 64, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 36, 0, 0, 0, 0⟩, ⟨12, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨12, 98, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 36, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨12, 64, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 36, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨12, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨12, 98, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 2),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 100, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨24, 100, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 5, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 100, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨8, 100, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨24, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 2),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨36, 72, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 36, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 2),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 36, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 36, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 36, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨24, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨24, 100, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 5, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 100, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 36, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨24, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨40, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨40, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 36, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨40, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 36, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 36, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 68, 0, 0, 0, 0⟩, ⟨12, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨12, 98, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨24, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 68, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 68, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 2),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 68, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨12, 98, 0, 0, 0, 0⟩, ⟨24, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨12, 98, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨24, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨24, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨40, 68, 0, 0, 0, 0⟩], .terminal ⟨3, 5, 2, 6, ⟨106, 1, 0, 126, 0, 0⟩, ⟨40, 68, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 68, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 68, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨12, 96, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 5, 2, 5, ⟨106, 1, 0, 126, 0, 0⟩, ⟨12, 96, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨12, 64, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨24, 100, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 5, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 100, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 96, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 96, 0, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨24, 100, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 5, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 100, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨24, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨40, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨8, 102, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨12, 96, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 5, 2, 5, ⟨106, 1, 0, 126, 0, 0⟩, ⟨12, 96, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 96, 0, 0, 0, 0⟩, ⟨12, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨12, 98, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 2),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 96, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨12, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨12, 98, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨24, 100, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 5, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 100, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 96, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 96, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨12, 64, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨12, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 2, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨12, 98, 0, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨36, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨24, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨40, 68, 0, 0, 0, 0⟩], .terminal ⟨3, 5, 2, 6, ⟨106, 1, 0, 126, 0, 0⟩, ⟨40, 68, 0, 0, 0, 0⟩, true⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨40, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .terminal ⟨3, 1, 4, 1, ⟨106, 1, 0, 126, 0, 0⟩, ⟨24, 102, 103, 0, 0, 0⟩, false⟩),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 6),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 3),
  ([⟨1, 106, 126, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨8, 98, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], .merge 3)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem dagGood : semanticCheck graph zeros 17 (rootCaps 7 certificateCap graph zeros 17)
    (canonical ((rootCuts 7 graph zeros 17).map (transferCut 7 graph zeros 17 demands))) [] records = true := by
  decide +kernel

private theorem demandsGood : demands.all (residueDemandChecked 7 graph zeros 17) = true := by
  simp only [demands, List.all_cons, List.all_nil, d1Checked, d2Checked, d3Checked, d5Checked, d6Checked, Bool.and_self]

private theorem excluded {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} (fit : Extends K graph zeros)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) (mask : K.unbranchMask = 17) : False := by
  have width : n = 7 := fit.1.symm
  subst n
  exact residueTransferExcluded fit neighbors within mask (by decide) demandsGood dagGood

end Residue5

inductive Coverage where
  | blocked
  | cut (core : CutCore)
  | shared (core : SharedCore)
  | residue0
  | residue1
  | residue2
  | residue3
  | residue4
  | residue5
  | split (a b : Nat) (negative positive : Coverage)

def Coverage.check (g z : Graph) (u : Nat) : Coverage → Bool
  | .blocked => !(singleSpill g z u && pays g z u certificateCap)
  | .cut core => core.check g z u
  | .shared core => core.check g z u
  | .residue0 => decide (g = Residue0.graph ∧ z = Residue0.zeros ∧ u = 97)
  | .residue1 => decide (g = Residue1.graph ∧ z = Residue1.zeros ∧ u = 97)
  | .residue2 => decide (g = Residue2.graph ∧ z = Residue2.zeros ∧ u = 17)
  | .residue3 => decide (g = Residue3.graph ∧ z = Residue3.zeros ∧ u = 97)
  | .residue4 => decide (g = Residue4.graph ∧ z = Residue4.zeros ∧ u = 97)
  | .residue5 => decide (g = Residue5.graph ∧ z = Residue5.zeros ∧ u = 17)
  | .split a b no yes =>
    decide (a < g.length ∧ b < g.length) &&
      (no.check g (addEdge z a b) u && yes.check (addEdge g a b) z u)

theorem Coverage.excludes {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} (bound : S.excess ≤ certificateCap)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (tree : Coverage) {g z : Graph} (fit : Extends K g z)
    (checked : tree.check g z K.unbranchMask = true) : False := by
  induction tree generalizing g z with
  | blocked => simp [Coverage.check,fit.spill,fit.payment bound] at checked
  | cut core => exact CutCore.excludes fit neighbors bound checked
  | shared core => exact core.excluded fit neighbors bound checked
  | residue0 =>
    have equal : g = Residue0.graph ∧ z = Residue0.zeros ∧ K.unbranchMask = 97 := of_decide_eq_true checked
    rw [equal.1, equal.2.1] at fit
    exact Residue0.excluded fit neighbors bound equal.2.2
  | residue1 =>
    have equal : g = Residue1.graph ∧ z = Residue1.zeros ∧ K.unbranchMask = 97 := of_decide_eq_true checked
    rw [equal.1, equal.2.1] at fit
    exact Residue1.excluded fit neighbors bound equal.2.2
  | residue2 =>
    have equal : g = Residue2.graph ∧ z = Residue2.zeros ∧ K.unbranchMask = 17 := of_decide_eq_true checked
    rw [equal.1, equal.2.1] at fit
    exact Residue2.excluded fit neighbors bound equal.2.2
  | residue3 =>
    have equal : g = Residue3.graph ∧ z = Residue3.zeros ∧ K.unbranchMask = 97 := of_decide_eq_true checked
    rw [equal.1, equal.2.1] at fit
    exact Residue3.excluded fit neighbors bound equal.2.2
  | residue4 =>
    have equal : g = Residue4.graph ∧ z = Residue4.zeros ∧ K.unbranchMask = 97 := of_decide_eq_true checked
    rw [equal.1, equal.2.1] at fit
    exact Residue4.excluded fit neighbors bound equal.2.2
  | residue5 =>
    have equal : g = Residue5.graph ∧ z = Residue5.zeros ∧ K.unbranchMask = 17 := of_decide_eq_true checked
    rw [equal.1, equal.2.1] at fit
    exact Residue5.excluded fit neighbors bound equal.2.2
  | split a b no yes noSound yesSound =>
    simp only [Coverage.check,Bool.and_eq_true,decide_eq_true_eq] at checked
    rcases fit.split checked.1.1 checked.1.2 with left | right
    · exact noSound left checked.2.1
    · exact yesSound right checked.2.2

structure ScreenRow where
  matching : Matching
  positive : Graph
  negative : Graph
  conflict : Graph
  trees : List (Nat × Coverage)

def ScreenRow.check (r : ScreenRow) : Bool :=
  decide (forcedGraph r.matching true = r.positive ∧
    forcedGraph r.matching false = r.negative ∧
    conflictMasks r.positive r.negative = r.conflict ∧
    (grow r.positive r.conflict r.positive.length 0 certificateCap 0).filter
      (fun u => pays r.positive r.negative u certificateCap) = r.trees.map Prod.fst) &&
    r.trees.all (fun (u, tree) => tree.check r.positive r.negative u)

theorem ScreenRow.excludes {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (bound : S.excess ≤ certificateCap) {r : ScreenRow}
    (same : r.matching = K.matching) (checked : r.check = true) : False := by
  have both := Bool.and_eq_true_iff.mp checked
  obtain ⟨positive, negative, incompatible, remaining⟩ :=
    of_decide_eq_true (show decide _ = true from both.1)
  rw [same] at positive negative
  have hit := K.forced_passing bound
  unfold passingFast at hit
  rw [positive, negative, incompatible, remaining] at hit
  obtain ⟨pair, member, label⟩ := List.mem_map.mp hit
  have fit := K.extends_forced
  rw [positive, negative] at fit
  have cert := List.all_eq_true.mp both.2 pair member
  change pair.2.check r.positive r.negative pair.1 = true at cert
  rw [label] at cert
  exact pair.2.excludes bound K.neighbors fit cert


private def batch0 : List ScreenRow := [
  ⟨[], [2688, 1152, 896, 3648, 1664, 576, 40, 23, 4, 61, 26, 9], [1344, 2880, 3136, 384, 2368, 3456, 23, 40, 59, 2, 37, 54], [2688, 1152, 640, 3648, 1664, 512, 8, 23, 0, 61, 26, 9], []⟩,
  ⟨[(5, 1)], [366, 1281, 513, 385, 1856, 769, 17, 8, 59, 52, 18], [1681, 704, 1472, 1600, 129, 1216, 46, 55, 4, 11, 45], [302, 1281, 513, 257, 1856, 769, 16, 0, 59, 52, 18], []⟩,
  ⟨[(5, 2)], [328, 1408, 640, 385, 1856, 896, 17, 46, 59, 52, 18], [1719, 577, 1345, 1600, 129, 1089, 46, 17, 4, 11, 45], [264, 1408, 640, 385, 1856, 896, 16, 46, 59, 52, 18], []⟩,
  ⟨[(5, 4)], [628, 1664, 129, 896, 1601, 641, 17, 46, 8, 59, 18], [1419, 321, 1856, 1089, 384, 1344, 46, 17, 55, 4, 45], [628, 1664, 129, 640, 1601, 641, 17, 46, 0, 59, 18], []⟩,
  ⟨[(5, 5)], [594, 641, 1152, 896, 1601, 1664, 17, 46, 8, 59, 52], [1453, 1344, 833, 1089, 384, 321, 46, 17, 55, 4, 11], [594, 641, 1152, 640, 1601, 1664, 17, 46, 0, 59, 52], []⟩,
  ⟨[(4, 0)], [880, 1344, 576, 448, 1793, 257, 15, 8, 59, 21, 18], [1167, 641, 1409, 1537, 192, 1728, 48, 55, 4, 42, 45], [880, 1344, 576, 320, 1793, 257, 15, 0, 59, 21, 18], []⟩,
  ⟨[(4, 0), (5, 1)], [418, 157, 642, 258, 194, 897, 16, 55, 41, 36], [605, 866, 321, 705, 769, 66, 47, 8, 22, 27], [418, 157, 642, 258, 130, 897, 0, 55, 41, 36], []⟩,
  ⟨[(4, 0), (5, 4)], [354, 297, 832, 66, 448, 771, 29, 16, 55, 36], [669, 726, 131, 897, 515, 192, 34, 47, 8, 27], [354, 297, 832, 66, 320, 771, 29, 0, 55, 36], []⟩,
  ⟨[(4, 2)], [904, 1408, 640, 385, 1856, 320, 48, 15, 59, 21, 18], [1143, 577, 1345, 1600, 129, 1665, 15, 48, 4, 42, 45], [904, 1408, 640, 385, 1856, 256, 16, 15, 59, 21, 18], []⟩,
  ⟨[(4, 2), (5, 5)], [912, 356, 386, 640, 385, 834, 34, 29, 55, 41], [111, 667, 577, 323, 578, 129, 29, 34, 8, 22], [912, 356, 386, 640, 385, 834, 34, 29, 55, 41], []⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem batch0_checked : batch0.all ScreenRow.check = true := by decide +kernel
private def batch1 : List ScreenRow := [
  ⟨[(4, 5)], [1682, 641, 1152, 896, 1601, 576, 48, 15, 8, 59, 21], [365, 1344, 833, 1089, 384, 1409, 15, 48, 55, 4, 42], [1682, 641, 1152, 640, 1601, 512, 16, 15, 0, 59, 21], []⟩,
  ⟨[(4, 5), (5, 2)], [932, 336, 385, 640, 386, 833, 34, 29, 55, 41], [91, 687, 578, 323, 577, 130, 29, 34, 8, 22], [932, 272, 385, 640, 386, 833, 32, 29, 55, 41], []⟩,
  ⟨[(3, 1)], [1886, 1281, 513, 385, 769, 320, 33, 8, 59, 21, 3], [161, 704, 1472, 1600, 1216, 1665, 30, 55, 4, 42, 60], [1886, 1281, 513, 257, 769, 256, 1, 0, 59, 21, 3], []⟩,
  ⟨[(3, 1), (5, 2)], [1020, 208, 641, 257, 131, 385, 3, 55, 41, 5], [3, 815, 322, 706, 832, 578, 60, 8, 22, 58], [1020, 144, 641, 257, 131, 385, 1, 55, 41, 5], []⟩,
  ⟨[(3, 1), (4, 0)], [926, 417, 641, 257, 193, 130, 16, 55, 11, 5], [97, 606, 322, 706, 770, 833, 47, 8, 52, 58], [926, 417, 641, 257, 129, 130, 0, 55, 11, 5], []⟩,
  ⟨[(3, 1), (4, 5)], [862, 773, 259, 513, 385, 320, 33, 16, 55, 11], [161, 250, 704, 450, 578, 643, 30, 47, 8, 52], [862, 773, 259, 513, 257, 256, 1, 0, 55, 11], []⟩,
  ⟨[(3, 1), (4, 5), (5, 2)], [506, 393, 224, 131, 257, 133, 5, 47, 19], [5, 118, 287, 324, 198, 322, 58, 16, 44], [506, 393, 160, 131, 257, 133, 1, 47, 19], []⟩,
  ⟨[(3, 2)], [1864, 1408, 640, 385, 896, 320, 33, 30, 59, 21, 3], [183, 577, 1345, 1600, 1089, 1665, 30, 33, 4, 42, 60], [1864, 1408, 640, 385, 896, 256, 1, 30, 59, 21, 3], []⟩,
  ⟨[(3, 2), (5, 1)], [976, 252, 642, 258, 131, 386, 3, 55, 41, 5], [47, 771, 321, 705, 832, 577, 60, 8, 22, 58], [976, 252, 642, 258, 131, 386, 3, 55, 41, 5], []⟩,
  ⟨[(2, 0)], [488, 1344, 576, 1793, 832, 257, 23, 1, 59, 28, 10], [1559, 641, 1409, 192, 1153, 1728, 40, 62, 4, 35, 53], [360, 1344, 576, 1793, 832, 257, 23, 0, 59, 28, 10], []⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem batch1_checked : batch1.all ScreenRow.check = true := by decide +kernel
private def batch2 : List ScreenRow := [
  ⟨[(2, 0), (5, 1)], [210, 173, 642, 258, 897, 386, 1, 55, 56, 20], [813, 850, 321, 705, 66, 577, 62, 8, 7, 43], [146, 173, 642, 258, 897, 386, 0, 55, 56, 20], []⟩,
  ⟨[(2, 0), (5, 2)], [210, 129, 704, 320, 897, 448, 45, 55, 56, 20], [813, 894, 259, 643, 66, 515, 18, 8, 7, 43], [210, 129, 704, 320, 897, 448, 45, 55, 56, 20], []⟩,
  ⟨[(2, 0), (4, 5)], [496, 852, 322, 576, 771, 257, 15, 1, 55, 26], [527, 171, 641, 387, 192, 706, 48, 62, 8, 37], [368, 852, 322, 576, 771, 257, 15, 0, 55, 26], []⟩,
  ⟨[(2, 0), (4, 5), (5, 2)], [228, 488, 129, 194, 320, 387, 27, 47, 50], [283, 23, 382, 261, 135, 68, 36, 16, 13], [228, 488, 129, 194, 320, 387, 27, 47, 50], []⟩,
  ⟨[(2, 0), (3, 1)], [226, 925, 642, 258, 386, 129, 1, 55, 26, 6], [797, 98, 321, 705, 577, 834, 62, 8, 37, 57], [162, 925, 642, 258, 386, 129, 0, 55, 26, 6], []⟩,
  ⟨[(2, 0), (3, 1), (5, 2)], [70, 505, 65, 322, 130, 194, 47, 50, 10], [441, 6, 446, 133, 325, 261, 16, 13, 53], [70, 505, 65, 322, 130, 194, 47, 50, 10], []⟩,
  ⟨[(2, 0), (3, 1), (4, 5)], [226, 413, 394, 134, 258, 129, 1, 47, 22], [285, 98, 117, 321, 197, 326, 62, 16, 41], [162, 413, 394, 134, 258, 129, 0, 47, 22], []⟩,
  ⟨[(2, 0), (3, 1), (4, 5), (5, 2)], [74, 245, 210, 65, 70, 130, 31, 38], [181, 10, 45, 190, 137, 77, 32, 25], [74, 245, 210, 65, 70, 130, 31, 38], []⟩,
  ⟨[(2, 0), (3, 2)], [226, 897, 704, 320, 448, 129, 29, 55, 26, 6], [797, 126, 259, 643, 515, 834, 34, 8, 37, 57], [226, 897, 704, 320, 448, 129, 29, 55, 26, 6], []⟩,
  ⟨[(2, 0), (3, 2), (5, 1)], [70, 449, 121, 324, 132, 196, 47, 50, 10], [441, 62, 390, 131, 323, 259, 16, 13, 53], [70, 449, 121, 324, 132, 196, 47, 50, 10], []⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem batch2_checked : batch2.all ScreenRow.check = true := by decide +kernel
private def batch3 : List ScreenRow := [
  ⟨[(2, 4)], [924, 1664, 129, 1601, 641, 576, 40, 23, 1, 59, 10], [1123, 321, 1856, 384, 1344, 1409, 23, 40, 62, 4, 53], [668, 1664, 129, 1601, 641, 512, 8, 23, 0, 59, 10], []⟩,
  ⟨[(2, 4), (5, 5)], [952, 596, 642, 129, 579, 641, 18, 45, 1, 55], [71, 427, 321, 834, 384, 322, 45, 18, 62, 8], [696, 596, 642, 129, 579, 641, 18, 45, 0, 55], []⟩,
  ⟨[(2, 4), (4, 2)], [410, 385, 896, 129, 833, 320, 48, 15, 55, 20], [613, 638, 67, 834, 130, 643, 15, 48, 8, 43], [410, 385, 896, 129, 833, 256, 16, 15, 55, 20], []⟩,
  ⟨[(2, 4), (4, 2), (5, 5)], [434, 385, 360, 388, 129, 325, 36, 27, 47], [77, 126, 151, 67, 326, 130, 27, 36, 16], [434, 385, 360, 388, 129, 325, 36, 27, 47], []⟩,
  ⟨[(2, 4), (3, 1)], [410, 861, 770, 3, 259, 320, 34, 1, 55, 6], [613, 162, 193, 960, 704, 643, 29, 62, 8, 57], [282, 861, 770, 3, 259, 256, 2, 0, 55, 6], []⟩,
  ⟨[(2, 4), (3, 2)], [410, 833, 896, 129, 385, 320, 34, 29, 55, 6], [613, 190, 67, 834, 578, 643, 29, 34, 8, 57], [410, 833, 896, 129, 385, 256, 2, 29, 55, 6], []⟩,
  ⟨[(2, 5)], [906, 641, 1152, 1601, 1664, 576, 40, 23, 1, 59, 28], [1141, 1344, 833, 384, 321, 1409, 23, 40, 62, 4, 35], [650, 641, 1152, 1601, 1664, 512, 8, 23, 0, 59, 28], []⟩,
  ⟨[(2, 5), (5, 4)], [916, 632, 641, 130, 579, 642, 18, 45, 1, 55], [107, 391, 322, 833, 384, 321, 45, 18, 62, 8], [660, 632, 641, 130, 579, 642, 18, 45, 0, 55], []⟩,
  ⟨[(2, 5), (4, 0)], [468, 880, 321, 576, 771, 258, 15, 1, 55, 26], [555, 143, 642, 387, 192, 705, 48, 62, 8, 37], [340, 880, 321, 576, 771, 258, 15, 0, 55, 26], []⟩,
  ⟨[(2, 5), (4, 0), (5, 4)], [488, 356, 306, 321, 68, 263, 27, 1, 47], [23, 155, 205, 134, 387, 192, 36, 62, 16], [360, 356, 306, 321, 68, 263, 27, 0, 47], []⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem batch3_checked : batch3.all ScreenRow.check = true := by decide +kernel
private def batch4 : List ScreenRow := [
  ⟨[(2, 5), (3, 1)], [390, 861, 259, 514, 770, 320, 34, 1, 55, 26], [633, 162, 704, 449, 193, 643, 29, 62, 8, 37], [262, 861, 259, 514, 770, 256, 2, 0, 55, 26], []⟩,
  ⟨[(2, 5), (3, 1), (4, 0)], [202, 413, 418, 131, 258, 132, 1, 47, 22], [309, 98, 93, 324, 197, 323, 62, 16, 41], [138, 413, 418, 131, 258, 132, 0, 47, 22], []⟩,
  ⟨[(2, 5), (3, 2)], [390, 833, 385, 640, 896, 320, 34, 29, 55, 26], [633, 190, 578, 323, 67, 643, 29, 34, 8, 37], [390, 833, 385, 640, 896, 256, 2, 29, 55, 26], []⟩,
  ⟨[(1, 0)], [616, 1344, 448, 1793, 832, 257, 23, 4, 62, 25, 10], [1431, 641, 1537, 192, 1153, 1728, 40, 59, 1, 38, 53], [584, 1344, 320, 1793, 832, 256, 23, 0, 62, 25, 10], []⟩,
  ⟨[(1, 0), (5, 1)], [274, 173, 642, 194, 897, 386, 8, 62, 49, 20], [749, 850, 321, 769, 66, 577, 55, 1, 14, 43], [274, 173, 642, 130, 897, 386, 0, 62, 49, 20], []⟩,
  ⟨[(1, 0), (5, 4)], [82, 305, 832, 448, 771, 322, 45, 8, 62, 20], [941, 718, 131, 515, 192, 641, 18, 55, 1, 43], [82, 305, 832, 320, 771, 322, 45, 0, 62, 20], []⟩,
  ⟨[(1, 0), (4, 2)], [368, 456, 704, 194, 897, 129, 15, 62, 19, 20], [655, 567, 259, 769, 66, 834, 48, 1, 44, 43], [336, 456, 704, 194, 897, 128, 15, 62, 19, 20], []⟩,
  ⟨[(1, 0), (4, 5)], [624, 852, 322, 448, 771, 257, 15, 8, 62, 19], [399, 171, 641, 515, 192, 706, 48, 55, 1, 44], [592, 852, 322, 320, 771, 256, 15, 0, 62, 19], []⟩,
  ⟨[(1, 0), (3, 1)], [290, 925, 642, 194, 386, 129, 8, 62, 19, 6], [733, 98, 321, 769, 577, 834, 55, 1, 44, 57], [258, 925, 642, 130, 386, 128, 0, 62, 19, 6], []⟩,
  ⟨[(1, 0), (3, 1), (4, 5)], [290, 413, 394, 134, 194, 129, 16, 62, 7], [221, 98, 117, 321, 261, 326, 47, 1, 56], [258, 413, 394, 134, 130, 128, 0, 62, 7], []⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem batch4_checked : batch4.all ScreenRow.check = true := by decide +kernel
private def batch5 : List ScreenRow := [
  ⟨[(1, 0), (2, 5)], [616, 460, 322, 771, 832, 257, 23, 2, 62, 25], [407, 563, 641, 192, 131, 706, 40, 61, 1, 38], [584, 332, 322, 771, 832, 256, 23, 0, 62, 25], []⟩,
  ⟨[(1, 0), (2, 5), (5, 4)], [84, 472, 305, 322, 263, 324, 43, 2, 62], [427, 39, 206, 133, 192, 131, 20, 61, 1], [84, 344, 305, 322, 263, 324, 43, 0, 62], []⟩,
  ⟨[(1, 0), (2, 5), (3, 1)], [292, 204, 411, 134, 388, 129, 2, 62, 21], [219, 307, 100, 321, 67, 326, 61, 1, 42], [260, 140, 411, 134, 388, 128, 0, 62, 21], []⟩,
  ⟨[(1, 2)], [644, 1408, 385, 1856, 896, 320, 40, 23, 62, 25, 10], [1403, 577, 1600, 129, 1089, 1665, 23, 40, 1, 38, 53], [644, 1408, 385, 1856, 896, 256, 8, 23, 62, 25, 10], []⟩,
  ⟨[(1, 2), (5, 5)], [648, 340, 386, 385, 834, 896, 18, 45, 62, 49], [375, 683, 577, 578, 129, 67, 45, 18, 1, 14], [648, 340, 386, 385, 834, 896, 18, 45, 62, 49], []⟩,
  ⟨[(1, 2), (4, 0)], [328, 496, 704, 193, 898, 130, 15, 62, 19, 20], [695, 527, 259, 770, 65, 833, 48, 1, 44, 43], [328, 496, 704, 193, 898, 130, 15, 62, 19, 20], []⟩,
  ⟨[(1, 2), (4, 5)], [648, 916, 386, 385, 834, 320, 48, 15, 62, 19], [375, 107, 577, 578, 129, 643, 15, 48, 1, 44], [648, 916, 386, 385, 834, 256, 16, 15, 62, 19], []⟩,
  ⟨[(1, 2), (2, 4)], [130, 409, 896, 834, 386, 320, 40, 23, 62, 12], [893, 614, 67, 129, 577, 643, 23, 40, 1, 51], [130, 409, 896, 834, 386, 256, 8, 23, 62, 12], []⟩,
  ⟨[(1, 2), (2, 4), (5, 5)], [130, 433, 344, 388, 326, 386, 20, 43, 62], [381, 78, 167, 67, 129, 69, 43, 20, 1], [130, 433, 344, 388, 326, 386, 20, 43, 62], []⟩,
  ⟨[(1, 3)], [702, 1153, 385, 1601, 641, 65, 40, 23, 4, 25, 10], [1345, 832, 1600, 384, 1344, 1920, 23, 40, 59, 38, 53], [702, 1153, 129, 1601, 641, 1, 8, 23, 0, 25, 10], []⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem batch5_checked : batch5.all ScreenRow.check = true := by decide +kernel
private def batch6 : List ScreenRow := [
  ⟨[(1, 3), (5, 1)], [318, 109, 515, 131, 833, 259, 18, 8, 49, 20], [705, 914, 448, 832, 130, 704, 45, 55, 14, 43], [318, 45, 515, 3, 833, 259, 16, 0, 49, 20], []⟩,
  ⟨[(1, 3), (5, 4)], [190, 113, 641, 385, 579, 131, 18, 45, 8, 20], [833, 910, 322, 578, 384, 832, 45, 18, 55, 43], [190, 113, 641, 129, 579, 131, 18, 45, 0, 20], []⟩,
  ⟨[(1, 3), (3, 1)], [318, 861, 515, 131, 259, 65, 34, 8, 19, 6], [705, 162, 448, 832, 704, 898, 29, 55, 44, 57], [318, 861, 515, 3, 259, 1, 2, 0, 19, 6], []⟩,
  ⟨[(1, 3), (2, 4)], [190, 409, 641, 579, 131, 65, 40, 23, 2, 12], [833, 614, 322, 384, 832, 898, 23, 40, 61, 51], [190, 153, 641, 579, 131, 1, 8, 23, 0, 12], []⟩,
  ⟨[(1, 3), (2, 4), (3, 1)], [62, 149, 347, 261, 7, 65, 36, 2, 12], [449, 362, 164, 194, 448, 390, 27, 61, 51], [62, 21, 347, 261, 7, 1, 4, 0, 12], [(482, .shared ⟨9, [⟨0, [1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨2, [1, 5, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩, ⟨4, [1, 4, 5, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2]⟩], [1, 5, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩), (354, .shared ⟨7, [⟨0, [5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨2, [5, 3, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩, ⟨4, [4, 5, 3, 0, 0, 2, 0, 2, 0, 0, 0]⟩], [5, 3, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0]⟩), (450, .cut ⟨[⟨1, 4, 0, 0, 0, 0⟩, ⟨1, 8, 0, 0, 0, 0⟩, ⟨1, 16, 0, 0, 0, 0⟩, ⟨1, 32, 0, 0, 0, 0⟩, ⟨2, 128, 189, 362, 0, 0⟩, ⟨2, 149, 509, 362, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 16, 0, 0, 0, 0⟩, ⟨12, 256, 0, 238, 0, 0⟩, ⟨36, 64, 0, 422, 0, 0⟩], [1, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩)]⟩,
  ⟨[(1, 5)], [1162, 641, 896, 1601, 1664, 576, 40, 23, 4, 62, 25], [885, 1344, 1089, 384, 321, 1409, 23, 40, 59, 1, 38], [1162, 641, 640, 1601, 1664, 512, 8, 23, 0, 62, 25], []⟩,
  ⟨[(1, 5), (5, 2)], [660, 328, 385, 386, 833, 896, 18, 45, 62, 49], [363, 695, 578, 577, 130, 67, 45, 18, 1, 14], [660, 264, 385, 386, 833, 896, 16, 45, 62, 49], []⟩,
  ⟨[(1, 5), (4, 0)], [596, 880, 321, 448, 771, 258, 15, 8, 62, 19], [427, 143, 642, 515, 192, 705, 48, 55, 1, 44], [596, 880, 321, 320, 771, 258, 15, 0, 62, 19], []⟩,
  ⟨[(1, 5), (4, 2)], [660, 904, 385, 386, 833, 320, 48, 15, 62, 19], [363, 119, 578, 577, 130, 643, 15, 48, 1, 44], [660, 904, 385, 386, 833, 256, 16, 15, 62, 19], []⟩,
  ⟨[(1, 5), (3, 1)], [518, 861, 259, 386, 770, 320, 34, 8, 62, 19], [505, 162, 704, 577, 193, 643, 29, 55, 1, 44], [518, 861, 259, 258, 770, 256, 2, 0, 62, 19], []⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem batch6_checked : batch6.all ScreenRow.check = true := by decide +kernel
private def batch7 : List ScreenRow := [
  ⟨[(1, 5), (3, 1), (5, 2)], [266, 505, 208, 131, 134, 386, 6, 62, 35], [245, 6, 303, 324, 321, 69, 57, 1, 28], [266, 505, 144, 131, 134, 386, 2, 62, 35], []⟩,
  ⟨[(1, 5), (3, 1), (4, 0)], [266, 413, 418, 131, 194, 132, 16, 62, 7], [245, 98, 93, 324, 261, 323, 47, 1, 56], [266, 413, 418, 131, 130, 132, 0, 62, 7], []⟩,
  ⟨[(1, 5), (2, 0)], [588, 488, 321, 771, 832, 258, 23, 2, 62, 25], [435, 535, 642, 192, 131, 705, 40, 61, 1, 38], [588, 360, 321, 771, 832, 258, 23, 0, 62, 25], []⟩,
  ⟨[(1, 5), (2, 0), (5, 2)], [344, 212, 130, 193, 387, 448, 43, 62, 49], [167, 299, 381, 262, 68, 7, 20, 1, 14], [344, 212, 130, 193, 387, 448, 43, 62, 49], []⟩,
  ⟨[(1, 5), (2, 0), (3, 1)], [268, 228, 411, 133, 388, 130, 2, 62, 21], [243, 283, 100, 322, 67, 325, 61, 1, 42], [268, 164, 411, 133, 388, 130, 0, 62, 21], []⟩,
  ⟨[(1, 5), (2, 0), (3, 1), (5, 2)], [148, 76, 243, 66, 69, 196, 62, 37], [107, 179, 12, 189, 138, 11, 1, 26], [148, 76, 243, 66, 69, 196, 62, 37], []⟩,
  ⟨[(0, 0)], [1384, 576, 448, 1793, 832, 257, 23, 4, 61, 26, 9], [663, 1409, 1537, 192, 1153, 1728, 40, 59, 2, 37, 54], [1384, 576, 320, 1793, 832, 257, 23, 0, 61, 26, 9], []⟩,
  ⟨[(0, 0), (5, 1)], [658, 173, 258, 194, 897, 386, 8, 59, 52, 17], [365, 850, 705, 769, 66, 577, 55, 4, 11, 46], [658, 173, 258, 130, 897, 386, 0, 59, 52, 17], []⟩,
  ⟨[(0, 0), (5, 5)], [338, 273, 576, 448, 771, 832, 45, 8, 59, 52], [685, 750, 387, 515, 192, 131, 18, 55, 4, 11], [338, 273, 576, 320, 771, 832, 45, 0, 59, 52], []⟩,
  ⟨[(0, 0), (4, 2)], [752, 456, 320, 194, 897, 129, 15, 59, 22, 17], [271, 567, 643, 769, 66, 834, 48, 4, 41, 46], [752, 456, 320, 194, 897, 129, 15, 59, 22, 17], []⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem batch7_checked : batch7.all ScreenRow.check = true := by decide +kernel
private def batch8 : List ScreenRow := [
  ⟨[(0, 0), (4, 2), (5, 5)], [228, 464, 161, 320, 194, 389, 27, 55, 42], [283, 47, 350, 135, 261, 66, 36, 8, 21], [228, 464, 161, 320, 194, 389, 27, 55, 42], []⟩,
  ⟨[(0, 0), (3, 1)], [674, 925, 258, 194, 386, 129, 8, 59, 22, 3], [349, 98, 705, 769, 577, 834, 55, 4, 41, 60], [674, 925, 258, 130, 386, 129, 0, 59, 22, 3], []⟩,
  ⟨[(0, 0), (2, 4)], [872, 476, 66, 771, 322, 257, 23, 2, 59, 9], [151, 547, 897, 192, 641, 706, 40, 61, 4, 54], [872, 348, 66, 771, 322, 257, 23, 0, 59, 9], []⟩,
  ⟨[(0, 0), (2, 4), (5, 5)], [340, 504, 273, 66, 263, 322, 43, 2, 55], [171, 7, 238, 389, 192, 133, 20, 61, 8], [340, 376, 273, 66, 263, 322, 43, 0, 55], []⟩,
  ⟨[(0, 0), (2, 4), (4, 2)], [496, 220, 194, 66, 387, 129, 15, 55, 17], [15, 291, 317, 389, 68, 326, 48, 8, 46], [496, 220, 194, 66, 387, 129, 15, 55, 17], []⟩,
  ⟨[(0, 0), (2, 4), (4, 2), (5, 5)], [232, 244, 194, 161, 66, 139, 23, 47], [23, 11, 61, 94, 141, 68, 40, 16], [232, 244, 194, 161, 66, 139, 23, 47], []⟩,
  ⟨[(0, 0), (2, 4), (3, 1)], [420, 220, 411, 6, 134, 129, 2, 55, 5], [91, 291, 100, 449, 321, 326, 61, 8, 58], [420, 156, 411, 6, 134, 129, 0, 55, 5], []⟩,
  ⟨[(0, 0), (1, 2)], [744, 324, 194, 897, 448, 129, 23, 61, 26, 9], [279, 699, 769, 66, 515, 834, 40, 2, 37, 54], [744, 324, 194, 897, 448, 129, 23, 61, 26, 9], []⟩,
  ⟨[(0, 0), (1, 2), (5, 5)], [212, 328, 145, 194, 389, 448, 43, 61, 50], [299, 183, 366, 261, 66, 7, 20, 2, 13], [212, 328, 145, 194, 389, 448, 43, 61, 50], []⟩,
  ⟨[(0, 0), (1, 2), (2, 4)], [488, 68, 218, 389, 196, 129, 23, 61, 9], [23, 443, 293, 66, 259, 326, 40, 2, 54], [488, 68, 218, 389, 196, 129, 23, 61, 9], []⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem batch8_checked : batch8.all ScreenRow.check = true := by decide +kernel
private def batch9 : List ScreenRow := [
  ⟨[(0, 0), (1, 2), (2, 4), (5, 5)], [216, 68, 242, 145, 141, 196, 39, 61], [39, 187, 13, 110, 66, 11, 24, 2], [216, 68, 242, 145, 141, 196, 39, 61], []⟩,
  ⟨[(0, 2)], [1412, 640, 385, 1856, 896, 320, 40, 23, 61, 26, 9], [635, 1345, 1600, 129, 1089, 1665, 23, 40, 2, 37, 54], [1412, 640, 385, 1856, 896, 256, 8, 23, 61, 26, 9], []⟩,
  ⟨[(0, 2), (5, 4)], [904, 372, 130, 385, 834, 386, 18, 45, 59, 17], [119, 651, 833, 578, 129, 577, 45, 18, 4, 46], [904, 372, 130, 385, 834, 386, 18, 45, 59, 17], []⟩,
  ⟨[(0, 2), (4, 0)], [712, 496, 320, 193, 898, 130, 15, 59, 22, 17], [311, 527, 643, 770, 65, 833, 48, 4, 41, 46], [712, 496, 320, 193, 898, 130, 15, 59, 22, 17], []⟩,
  ⟨[(0, 2), (4, 0), (5, 4)], [464, 228, 170, 68, 193, 390, 27, 55, 33], [47, 283, 341, 387, 262, 65, 36, 8, 30], [464, 228, 170, 68, 193, 390, 27, 55, 33], []⟩,
  ⟨[(0, 2), (2, 5)], [386, 393, 640, 834, 896, 320, 40, 23, 59, 28], [637, 630, 323, 129, 67, 643, 23, 40, 4, 35], [386, 393, 640, 834, 896, 256, 8, 23, 59, 28], []⟩,
  ⟨[(0, 2), (2, 5), (5, 4)], [386, 401, 376, 132, 326, 388, 20, 43, 55], [125, 110, 135, 323, 129, 67, 43, 20, 8], [386, 401, 376, 132, 326, 388, 20, 43, 55], []⟩,
  ⟨[(0, 2), (2, 5), (4, 0)], [194, 209, 496, 320, 390, 132, 15, 55, 28], [317, 302, 15, 135, 65, 323, 48, 8, 35], [194, 209, 496, 320, 390, 132, 15, 55, 28], []⟩,
  ⟨[(0, 2), (2, 5), (4, 0), (5, 4)], [194, 225, 232, 180, 72, 142, 23, 47], [61, 30, 23, 75, 135, 65, 40, 16], [194, 225, 232, 180, 72, 142, 23, 47], []⟩,
  ⟨[(0, 2), (1, 0)], [708, 360, 193, 898, 448, 130, 23, 61, 26, 9], [315, 663, 770, 65, 515, 833, 40, 2, 37, 54], [708, 328, 193, 898, 448, 128, 23, 61, 26, 9], []⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem batch9_checked : batch9.all ScreenRow.check = true := by decide +kernel
private def batch10 : List ScreenRow := [
  ⟨[(0, 2), (1, 0), (5, 4)], [456, 84, 178, 193, 390, 196, 43, 61, 17], [55, 427, 333, 262, 65, 259, 20, 2, 46], [456, 84, 178, 193, 390, 196, 43, 61, 17], []⟩,
  ⟨[(0, 2), (1, 0), (2, 5)], [196, 360, 201, 390, 448, 130, 23, 61, 26], [315, 151, 310, 65, 7, 325, 40, 2, 37], [196, 328, 201, 390, 448, 128, 23, 61, 26], []⟩,
  ⟨[(0, 2), (1, 0), (2, 5), (5, 4)], [196, 88, 209, 178, 142, 200, 39, 61], [59, 167, 46, 77, 65, 7, 24, 2], [196, 88, 209, 178, 142, 200, 39, 61], []⟩,
  ⟨[(0, 4)], [1690, 129, 896, 1601, 641, 576, 40, 23, 4, 61, 9], [357, 1856, 1089, 384, 1344, 1409, 23, 40, 59, 2, 54], [1690, 129, 640, 1601, 641, 512, 8, 23, 0, 61, 9], []⟩,
  ⟨[(0, 4), (5, 2)], [948, 328, 129, 386, 833, 385, 18, 45, 59, 17], [75, 695, 834, 577, 130, 578, 45, 18, 4, 46], [948, 264, 129, 386, 833, 385, 16, 45, 59, 17], []⟩,
  ⟨[(0, 4), (4, 5)], [662, 657, 129, 896, 579, 576, 48, 15, 8, 59], [361, 366, 834, 67, 384, 387, 15, 48, 55, 4], [662, 657, 129, 640, 579, 512, 16, 15, 0, 59], []⟩,
  ⟨[(0, 4), (4, 5), (5, 2)], [426, 417, 336, 129, 388, 323, 36, 27, 55], [85, 94, 175, 326, 67, 132, 27, 36, 8], [426, 417, 272, 129, 388, 323, 32, 27, 55], []⟩,
  ⟨[(0, 4), (3, 1)], [790, 861, 3, 386, 259, 320, 34, 8, 59, 3], [233, 162, 960, 577, 704, 643, 29, 55, 4, 60], [790, 861, 3, 258, 259, 256, 2, 0, 59, 3], []⟩,
  ⟨[(0, 4), (3, 1), (5, 2)], [426, 505, 208, 3, 134, 131, 6, 55, 3], [85, 6, 303, 452, 321, 324, 57, 8, 60], [426, 505, 144, 3, 134, 131, 2, 55, 3], []⟩,
  ⟨[(0, 4), (3, 1), (4, 5)], [270, 349, 259, 3, 386, 320, 34, 16, 55], [241, 162, 252, 452, 69, 135, 29, 47, 8], [270, 349, 259, 3, 258, 256, 2, 0, 55], []⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem batch10_checked : batch10.all ScreenRow.check = true := by decide +kernel
private def batch11 : List ScreenRow := [
  ⟨[(0, 4), (3, 1), (4, 5), (5, 2)], [150, 245, 131, 224, 3, 138, 10, 47], [105, 10, 124, 31, 204, 69, 53, 16], [150, 245, 131, 160, 3, 138, 2, 47], []⟩,
  ⟨[(0, 4), (2, 0)], [860, 488, 65, 771, 321, 258, 23, 2, 59, 9], [163, 535, 898, 192, 642, 705, 40, 61, 4, 54], [860, 360, 65, 771, 321, 258, 23, 0, 59, 9], []⟩,
  ⟨[(0, 4), (2, 0), (5, 2)], [504, 212, 130, 65, 387, 193, 43, 55, 17], [7, 299, 381, 390, 68, 262, 20, 8, 46], [504, 212, 130, 65, 387, 193, 43, 55, 17], []⟩,
  ⟨[(0, 4), (2, 0), (4, 5)], [348, 496, 337, 65, 263, 258, 15, 2, 55], [163, 15, 174, 390, 192, 197, 48, 61, 8], [348, 368, 337, 65, 263, 258, 15, 0, 55], []⟩,
  ⟨[(0, 4), (2, 0), (4, 5), (5, 2)], [244, 232, 225, 130, 65, 135, 23, 47], [11, 23, 30, 125, 142, 72, 40, 16], [244, 232, 225, 130, 65, 135, 23, 47], []⟩,
  ⟨[(0, 4), (2, 0), (3, 1)], [412, 228, 411, 5, 133, 130, 2, 55, 5], [99, 283, 100, 450, 322, 325, 61, 8, 58], [412, 164, 411, 5, 133, 130, 0, 55, 5], []⟩,
  ⟨[(0, 4), (2, 0), (3, 1), (5, 2)], [244, 76, 243, 66, 5, 69, 47, 5], [11, 179, 12, 189, 202, 138, 16, 58], [244, 76, 243, 66, 5, 69, 47, 5], []⟩,
  ⟨[(0, 4), (2, 0), (3, 1), (4, 5)], [156, 228, 155, 133, 5, 130, 2, 47], [99, 27, 100, 122, 202, 77, 61, 16], [156, 164, 155, 133, 5, 130, 0, 47], [(67, .cut ⟨[⟨1, 156, 254, 0, 0, 0⟩, ⟨2, 64, 125, 27, 0, 0⟩, ⟨2, 228, 253, 27, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 16, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 128, 0, 0, 0, 0⟩], [1, 2, 2, 7, 7, 7, 2, 7, 7, 7, 2, 7, 7, 7]⟩), (97, .split 4 5 (.split 6 7 (.residue0) (.blocked)) (.split 6 7 (.residue1) (.blocked))), (90, .shared ⟨8, [⟨0, [1, 0, 0, 0]⟩, ⟨2, [1, 0, 2, 2, 2, 2, 2]⟩, ⟨7, [1, 0, 2, 7, 7, 7, 2, 7, 7, 7, 7, 7]⟩], [1, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0]⟩), (74, .cut ⟨[⟨1, 4, 0, 0, 0, 0⟩, ⟨1, 16, 0, 0, 0, 0⟩, ⟨1, 128, 0, 0, 0, 0⟩, ⟨2, 64, 125, 27, 0, 0⟩, ⟨2, 228, 253, 27, 0, 0⟩, ⟨4, 16, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 133, 247, 0, 0, 0⟩, ⟨32, 128, 0, 0, 0, 0⟩], [1, 0, 0, 2, 2, 0, 2, 2, 0, 2, 2]⟩), (82, .cut ⟨[⟨1, 4, 0, 0, 0, 0⟩, ⟨1, 8, 0, 0, 0, 0⟩, ⟨1, 128, 0, 0, 0, 0⟩, ⟨2, 64, 125, 27, 0, 0⟩, ⟨2, 228, 253, 27, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨5, 16, 0, 103, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 128, 0, 0, 0, 0⟩], [1, 3, 0, 0, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 7, 7, 7, 0, 2, 2, 7, 7, 7, 2, 7, 7, 7, 7, 7, 7, 2, 7, 7, 7, 2, 7, 7, 7, 0, 2, 2, 7, 7, 7, 2, 7, 7, 7, 7, 7, 7, 2, 7, 7, 7, 2, 7, 7, 7, 0, 7, 7, 7, 2, 2, 7, 7, 7, 2, 0, 0, 7, 7, 7, 0, 7, 7, 7, 7, 7, 7, 0, 7, 7, 7, 0, 7, 7, 7, 2, 0, 0, 7, 7, 7, 0, 7, 7, 7, 7, 7, 7, 0, 7, 7, 7, 0, 7, 7, 7, 2, 7, 7, 7]⟩), (120, .shared ⟨8, [⟨0, [0, 0, 0]⟩, ⟨1, [0, 2, 2, 7, 7, 7, 2, 2, 7, 7, 7, 1, 1, 7, 7, 7, 1, 7, 7, 7, 1, 7, 7, 7, 7, 1, 7, 7, 7, 7, 7, 7, 7]⟩, ⟨2, [0, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 7, 7]⟩, ⟨7, [0, 2, 2, 7, 7, 7, 2, 2, 7, 7, 7, 1, 2, 2, 7, 7, 7, 7, 2, 7, 7, 2, 7, 7, 2, 7, 7, 7, 7, 7, 2, 2, 7, 7, 2, 7, 7, 7, 7, 2, 7, 7, 2, 7, 7, 7, 7, 7, 7]⟩], [0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0]⟩), (104, .cut ⟨[⟨1, 4, 0, 0, 0, 0⟩, ⟨1, 16, 0, 0, 0, 0⟩, ⟨1, 128, 0, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 16, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 133, 247, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], [0, 0, 7, 7, 1, 1, 1, 1, 7, 7, 1, 1, 1, 1, 0, 7, 7, 1, 1, 1, 1, 7, 7, 1, 1, 1, 1, 0, 7, 7, 1, 1, 1, 1, 7, 7, 1, 1, 1, 1]⟩), (112, .cut ⟨[⟨1, 4, 0, 0, 0, 0⟩, ⟨1, 8, 0, 0, 0, 0⟩, ⟨1, 128, 0, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 59, 0, 0⟩, ⟨2, 128, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨5, 16, 0, 103, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨32, 130, 219, 0, 0, 0⟩], [3, 0, 0, 2, 2, 1, 1, 7, 7, 1, 7, 7, 1, 7, 7, 2, 2, 1, 1, 7, 7, 1, 7, 7, 1, 7, 7, 0, 1, 1, 2, 2, 7, 7, 2, 2, 7, 7, 1, 2, 2, 7, 7, 2, 2, 7, 7, 1, 2, 2, 7, 7, 2, 7, 7, 7, 7, 2, 7, 7, 2, 7, 7, 1, 2, 2, 7, 7, 2, 2, 7, 7, 2, 2, 7, 7, 2, 7, 7, 7, 7, 2, 7, 7, 2, 7, 7, 0, 1, 1, 2, 2, 7, 7, 2, 2, 7, 7, 1, 2, 2, 7, 7, 2, 2, 7, 7, 1, 2, 2, 7, 7, 2, 7, 7, 7, 7, 2, 7, 7, 2, 7, 7, 1, 2, 2, 7, 7, 2, 2, 7, 7, 2, 2, 7, 7, 2, 7, 7, 7, 7, 2, 7, 7, 2, 7, 7, 0, 2, 2, 1, 1, 7, 7, 1, 7, 7, 1, 7, 7, 2, 2, 1, 1, 7, 7, 1, 7, 7, 1, 7, 7, 1, 1, 2, 2, 7, 7, 2, 2, 7, 7, 1, 2, 2, 7, 7, 2, 2, 7, 7, 1, 2, 2, 7, 7, 2, 7, 7, 7, 7, 2, 7, 7, 2, 7, 7, 1, 2, 2, 7, 7, 2, 2, 7, 7, 2, 2, 7, 7, 2, 7, 7, 7, 7, 2, 7, 7, 2, 7, 7, 0, 0, 7, 7, 7, 7, 7, 7, 0, 1, 1, 7, 7, 7, 7, 1, 7, 7, 7, 7, 1, 7, 7, 7, 7, 7, 1, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 1, 1, 7, 7, 7, 7, 1, 7, 7, 7, 7, 1, 7, 7, 7, 7, 7, 1, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 7, 7, 7, 7, 7, 7, 1, 1, 0, 0, 7, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 7, 2, 2, 7, 2, 7, 7, 2, 7, 7, 2, 2, 2, 7, 2, 7, 2, 2, 7, 2, 7, 7, 7, 2, 2, 2, 2, 2, 0, 7, 2, 2, 7, 2, 7, 7, 7, 7, 7, 7, 7, 7, 0, 7, 7, 2, 7, 7, 2, 2, 2, 7, 2, 7, 2, 2, 7, 2, 7, 7, 7, 2, 2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 0, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 1, 0, 0, 7, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 7, 2, 2, 7, 2, 7, 7, 2, 7, 7, 2, 2, 2, 7, 2, 7, 2, 2, 7, 2, 7, 7, 7, 2, 2, 2, 2, 2, 0, 7, 2, 2, 7, 2, 7, 7, 7, 7, 7, 7, 7, 7, 0, 7, 7, 2, 7, 7, 2, 2, 2, 7, 2, 7, 2, 2, 7, 2, 7, 7, 7, 2, 2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 0, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 1, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 1, 0, 0, 7, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 7, 2, 2, 7, 2, 7, 7, 2, 7, 7, 2, 2, 2, 7, 2, 7, 2, 2, 7, 2, 7, 7, 7, 2, 2, 2, 2, 2, 0, 7, 2, 2, 7, 2, 7, 7, 7, 7, 7, 7, 7, 7, 0, 7, 7, 2, 7, 7, 2, 2, 2, 7, 2, 7, 2, 2, 7, 2, 7, 7, 7, 2, 2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 0, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7]⟩)]⟩,
  ⟨[(0, 4), (2, 0), (3, 1), (4, 5), (5, 2)], [108, 84, 107, 69, 66, 5, 31], [19, 43, 20, 58, 61, 90, 32], [108, 84, 107, 69, 66, 5, 31], [(3, .cut ⟨[⟨1, 108, 126, 0, 0, 0⟩, ⟨2, 84, 125, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 32, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 64, 0, 0, 0, 0⟩], [2, 2, 6, 6, 6, 2, 6, 6, 6, 2, 6, 6, 6]⟩), (17, .residue2), (42, .shared ⟨7, [⟨0, [0, 0, 0]⟩, ⟨2, [0, 2, 2, 2, 2, 2]⟩, ⟨6, [0, 2, 6, 6, 6, 2, 6, 6, 6, 6, 6]⟩], [0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0]⟩), (10, .cut ⟨[⟨1, 4, 0, 0, 0, 0⟩, ⟨1, 32, 0, 0, 0, 0⟩, ⟨1, 64, 0, 0, 0, 0⟩, ⟨2, 84, 125, 0, 0, 0⟩, ⟨4, 32, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 69, 119, 0, 0, 0⟩, ⟨16, 64, 0, 0, 0, 0⟩], [0, 0, 2, 2, 0, 2, 2, 0, 2, 2]⟩), (34, .cut ⟨[⟨1, 4, 0, 0, 0, 0⟩, ⟨1, 8, 0, 0, 0, 0⟩, ⟨1, 64, 0, 0, 0, 0⟩, ⟨2, 84, 125, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨5, 32, 0, 23, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 64, 0, 0, 0, 0⟩], [3, 0, 0, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 0, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 0, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 0, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 0, 0, 6, 6, 6, 0, 2, 2, 6, 6, 6, 2, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 2, 6, 6, 6, 0, 2, 2, 6, 6, 6, 2, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 2, 6, 6, 6, 0, 6, 6, 6, 2, 2, 6, 6, 6, 2, 0, 0, 6, 6, 6, 0, 6, 6, 6, 6, 6, 6, 0, 6, 6, 6, 0, 6, 6, 6, 2, 0, 0, 6, 6, 6, 0, 6, 6, 6, 6, 6, 6, 0, 6, 6, 6, 0, 6, 6, 6, 2, 6, 6, 6]⟩), (56, .shared ⟨7, [⟨0, [0, 0, 0]⟩, ⟨2, [0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩, ⟨6, [0, 2, 2, 6, 6, 6, 2, 2, 6, 6, 6, 2, 2, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 6, 2, 6, 6]⟩], [0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0]⟩), (24, .cut ⟨[⟨1, 4, 0, 0, 0, 0⟩, ⟨1, 32, 0, 0, 0, 0⟩, ⟨1, 64, 0, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 32, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 69, 119, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], [1, 0, 0, 6, 2, 2, 6, 2, 2, 0, 6, 2, 2, 6, 2, 2, 0, 6, 2, 2, 6, 2, 2, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2]⟩), (48, .cut ⟨[⟨1, 4, 0, 0, 0, 0⟩, ⟨1, 8, 0, 0, 0, 0⟩, ⟨1, 64, 0, 0, 0, 0⟩, ⟨2, 4, 0, 0, 0, 0⟩, ⟨2, 64, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨5, 32, 0, 23, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 66, 107, 0, 0, 0⟩], [1, 3, 0, 0, 2, 2, 6, 6, 2, 6, 6, 0, 2, 2, 6, 6, 2, 2, 6, 6, 0, 2, 2, 6, 6, 2, 2, 6, 6, 0, 2, 2, 6, 6, 2, 6, 6, 2, 2, 6, 6, 2, 2, 6, 6, 0, 0, 6, 6, 6, 6, 6, 0, 6, 6, 6, 6, 0, 6, 6, 6, 6, 0, 6, 6, 6, 6, 6, 0, 0, 6, 6, 6, 2, 2, 6, 6, 2, 6, 2, 2, 2, 6, 2, 6, 2, 0, 6, 6, 6, 2, 2, 6, 6, 2, 6, 6, 2, 6, 6, 2, 2, 2, 6, 2, 6, 2, 2, 6, 2, 6, 6, 6, 2, 2, 2, 2, 2, 0, 6, 6, 6, 2, 2, 6, 6, 2, 6, 6, 6, 6, 6, 6, 6, 6, 0, 6, 6, 2, 6, 6, 2, 2, 2, 6, 2, 6, 2, 2, 6, 2, 6, 6, 6, 2, 2, 2, 2, 2, 6, 6, 6, 6, 6, 6, 6, 6, 0, 6, 2, 2, 2, 6, 2, 6, 2, 6, 6, 6, 6, 6, 6, 6, 6, 3, 0, 0, 2, 2, 2, 0, 2, 2, 6, 6, 6, 2, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 2, 6, 6, 6, 0, 2, 2, 6, 6, 6, 2, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 2, 6, 6, 6, 0, 2, 2, 2, 2, 2, 6, 6, 6, 2, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 2, 6, 6, 6, 0, 0, 6, 6, 6, 6, 6, 6, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 6, 6, 6, 6, 6, 6, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩)]⟩,
  ⟨[(0, 4), (1, 3)], [666, 189, 386, 579, 131, 66, 40, 23, 4, 9], [357, 834, 577, 384, 832, 897, 23, 40, 59, 54], [666, 189, 130, 579, 131, 2, 8, 23, 0, 9], []⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem batch11_checked : batch11.all ScreenRow.check = true := by decide +kernel
private def batch12 : List ScreenRow := [
  ⟨[(0, 4), (1, 3), (3, 1)], [278, 61, 347, 134, 7, 66, 36, 8, 5], [233, 450, 164, 321, 448, 389, 27, 55, 58], [278, 61, 347, 6, 7, 2, 4, 0, 5], []⟩,
  ⟨[(0, 4), (1, 5)], [666, 137, 896, 579, 641, 576, 40, 23, 4, 61], [357, 886, 67, 384, 322, 387, 23, 40, 59, 2], [666, 137, 640, 579, 641, 512, 8, 23, 0, 61], []⟩,
  ⟨[(0, 4), (1, 5), (5, 2)], [434, 145, 328, 388, 323, 385, 20, 43, 61], [77, 366, 183, 67, 132, 70, 43, 20, 2], [434, 145, 264, 388, 323, 385, 16, 43, 61], []⟩,
  ⟨[(0, 4), (1, 5), (3, 1)], [278, 5, 347, 388, 261, 320, 36, 8, 61], [233, 506, 164, 67, 194, 135, 27, 55, 2], [278, 5, 347, 260, 261, 256, 4, 0, 61], []⟩,
  ⟨[(0, 4), (1, 5), (3, 1), (5, 2)], [166, 5, 243, 208, 140, 133, 12, 61], [89, 250, 12, 47, 67, 74, 51, 2], [166, 5, 243, 144, 140, 133, 4, 61], []⟩,
  ⟨[(0, 4), (1, 5), (2, 0)], [346, 73, 488, 263, 321, 260, 23, 4, 61], [165, 438, 23, 192, 134, 195, 40, 59, 2], [346, 73, 360, 263, 321, 260, 23, 0, 61], []⟩,
  ⟨[(0, 4), (1, 5), (2, 0), (5, 2)], [242, 81, 216, 132, 135, 193, 39, 61], [13, 174, 39, 123, 72, 14, 24, 2], [242, 81, 216, 132, 135, 193, 39, 61], []⟩,
  ⟨[(0, 4), (1, 5), (2, 0), (3, 1)], [154, 9, 232, 151, 137, 132, 4, 61], [101, 246, 23, 104, 70, 75, 59, 2], [154, 9, 168, 151, 137, 132, 0, 61], [(69, .cut ⟨[⟨1, 154, 254, 0, 0, 0⟩, ⟨2, 8, 0, 0, 0, 0⟩, ⟨4, 64, 123, 23, 0, 0⟩, ⟨4, 232, 251, 23, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 128, 0, 0, 0, 0⟩], [2, 3, 3, 7, 7, 7, 3, 7, 7, 7, 3, 7, 7, 7]⟩), (97, .split 4 5 (.split 6 7 (.residue3) (.blocked)) (.split 6 7 (.residue4) (.blocked))), (86, .shared ⟨8, [⟨0, [2, 0, 0, 0]⟩, ⟨3, [2, 0, 3, 3, 3, 3, 3]⟩, ⟨7, [2, 0, 3, 7, 7, 7, 3, 7, 7, 7, 7, 7]⟩], [2, 0, 0, 0, 3, 0, 3, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 3, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 0, 0]⟩), (70, .cut ⟨[⟨1, 8, 0, 0, 0, 0⟩, ⟨1, 16, 0, 0, 0, 0⟩, ⟨1, 128, 0, 0, 0, 0⟩, ⟨2, 9, 109, 0, 0, 0⟩, ⟨4, 64, 123, 23, 0, 0⟩, ⟨4, 232, 251, 23, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 128, 0, 0, 0, 0⟩], [2, 4, 0, 0, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 7, 7, 7, 0, 3, 3, 7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 3, 7, 7, 7, 3, 7, 7, 7, 0, 3, 3, 7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 3, 7, 7, 7, 3, 7, 7, 7, 0, 7, 7, 7, 3, 3, 7, 7, 7, 3, 0, 0, 7, 7, 7, 0, 7, 7, 7, 7, 7, 7, 0, 7, 7, 7, 0, 7, 7, 7, 3, 0, 0, 7, 7, 7, 0, 7, 7, 7, 7, 7, 7, 0, 7, 7, 7, 0, 7, 7, 7, 3, 7, 7, 7]⟩), (114, .shared ⟨8, [⟨0, [0, 0, 0]⟩, ⟨2, [0, 3, 3, 7, 7, 7, 3, 7, 7, 7, 3, 2, 2, 7, 7, 7, 2, 7, 7, 7, 2, 7, 7, 7, 7, 2, 7, 7, 7, 7, 7, 7, 7]⟩, ⟨3, [0, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7]⟩, ⟨7, [0, 3, 3, 7, 7, 7, 3, 7, 7, 7, 3, 2, 3, 3, 7, 7, 7, 7, 3, 7, 7, 3, 7, 7, 3, 7, 7, 7, 7, 7, 3, 3, 7, 7, 3, 7, 7, 7, 7, 3, 7, 7, 3, 7, 7, 7, 7, 7, 7]⟩], [0, 0, 0, 3, 3, 3, 0, 3, 3, 3, 0, 0, 3, 3, 3, 0, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0, 3, 3, 3, 0, 0, 3, 3, 3, 0, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 0, 0]⟩), (98, .cut ⟨[⟨1, 8, 0, 0, 0, 0⟩, ⟨1, 16, 0, 0, 0, 0⟩, ⟨1, 128, 0, 0, 0, 0⟩, ⟨2, 9, 109, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 16, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨16, 128, 0, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], [4, 0, 0, 3, 3, 2, 2, 7, 7, 2, 7, 7, 2, 7, 7, 3, 3, 2, 2, 7, 7, 2, 7, 7, 2, 7, 7, 0, 2, 2, 3, 3, 7, 7, 3, 3, 7, 7, 2, 3, 3, 7, 7, 3, 3, 7, 7, 2, 3, 3, 7, 7, 3, 7, 7, 7, 7, 3, 7, 7, 3, 7, 7, 2, 3, 3, 7, 7, 3, 3, 7, 7, 3, 3, 7, 7, 3, 7, 7, 7, 7, 3, 7, 7, 3, 7, 7, 0, 2, 2, 3, 3, 7, 7, 3, 3, 7, 7, 2, 3, 3, 7, 7, 3, 3, 7, 7, 2, 3, 3, 7, 7, 3, 7, 7, 7, 7, 3, 7, 7, 3, 7, 7, 2, 3, 3, 7, 7, 3, 3, 7, 7, 3, 3, 7, 7, 3, 7, 7, 7, 7, 3, 7, 7, 3, 7, 7, 0, 3, 3, 2, 2, 7, 7, 2, 7, 7, 2, 7, 7, 3, 3, 2, 2, 7, 7, 2, 7, 7, 2, 7, 7, 2, 2, 3, 3, 7, 7, 3, 3, 7, 7, 2, 3, 3, 7, 7, 3, 3, 7, 7, 2, 3, 3, 7, 7, 3, 7, 7, 7, 7, 3, 7, 7, 3, 7, 7, 2, 3, 3, 7, 7, 3, 3, 7, 7, 3, 3, 7, 7, 3, 7, 7, 7, 7, 3, 7, 7, 3, 7, 7, 0, 0, 7, 7, 7, 7, 7, 7, 0, 2, 2, 7, 7, 7, 7, 2, 7, 7, 7, 7, 2, 7, 7, 7, 7, 7, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 2, 2, 7, 7, 7, 7, 2, 7, 7, 7, 7, 2, 7, 7, 7, 7, 7, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 7, 7, 7, 7, 7, 7, 2, 2, 0, 0, 7, 3, 3, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 7, 3, 3, 7, 3, 7, 7, 3, 7, 7, 3, 3, 3, 7, 3, 7, 3, 3, 7, 3, 7, 7, 7, 3, 3, 3, 3, 3, 0, 7, 3, 3, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 0, 7, 7, 3, 7, 7, 3, 3, 3, 7, 3, 7, 3, 3, 7, 3, 7, 7, 7, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 0, 3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 2, 0, 0, 7, 3, 3, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 7, 3, 3, 7, 3, 7, 7, 3, 7, 7, 3, 3, 3, 7, 3, 7, 3, 3, 7, 3, 7, 7, 7, 3, 3, 3, 3, 3, 0, 7, 3, 3, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 0, 7, 7, 3, 7, 7, 3, 3, 3, 7, 3, 7, 3, 3, 7, 3, 7, 7, 7, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 0, 3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 2, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 2, 0, 0, 7, 3, 3, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 7, 3, 3, 7, 3, 7, 7, 3, 7, 7, 3, 3, 3, 7, 3, 7, 3, 3, 7, 3, 7, 7, 7, 3, 3, 3, 3, 3, 0, 7, 3, 3, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 0, 7, 7, 3, 7, 7, 3, 3, 3, 7, 3, 7, 3, 3, 7, 3, 7, 7, 7, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 0, 3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7]⟩), (84, .cut ⟨[⟨1, 2, 0, 0, 0, 0⟩, ⟨1, 8, 0, 0, 0, 0⟩, ⟨1, 128, 0, 0, 0, 0⟩, ⟨2, 8, 0, 0, 0, 0⟩, ⟨4, 64, 123, 23, 0, 0⟩, ⟨4, 232, 251, 23, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨16, 137, 239, 0, 0, 0⟩, ⟨32, 128, 0, 0, 0, 0⟩], [2, 0, 0, 3, 3, 0, 3, 3, 0, 3, 3]⟩), (112, .cut ⟨[⟨1, 2, 0, 0, 0, 0⟩, ⟨1, 8, 0, 0, 0, 0⟩, ⟨1, 128, 0, 0, 0, 0⟩, ⟨2, 8, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 55, 0, 0⟩, ⟨4, 128, 0, 0, 0, 0⟩, ⟨8, 128, 0, 0, 0, 0⟩, ⟨16, 137, 239, 0, 0, 0⟩, ⟨32, 132, 215, 0, 0, 0⟩], [0, 0, 7, 7, 2, 2, 2, 2, 7, 7, 2, 2, 2, 2, 0, 7, 7, 2, 2, 2, 2, 7, 7, 2, 2, 2, 2, 0, 7, 7, 2, 2, 2, 2, 7, 7, 2, 2, 2, 2]⟩)]⟩,
  ⟨[(0, 4), (1, 5), (2, 0), (3, 1), (5, 2)], [106, 9, 88, 103, 68, 73, 61], [21, 118, 39, 24, 59, 22, 2], [106, 9, 88, 103, 68, 73, 61], [(5, .cut ⟨[⟨1, 106, 126, 0, 0, 0⟩, ⟨2, 8, 0, 0, 0, 0⟩, ⟨4, 88, 123, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 64, 0, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], [3, 3, 6, 6, 6, 3, 6, 6, 6, 3, 6, 6, 6]⟩), (17, .residue5), (38, .shared ⟨7, [⟨0, [0, 0, 0]⟩, ⟨3, [0, 3, 3, 3, 3, 3]⟩, ⟨6, [0, 3, 6, 6, 6, 3, 6, 6, 6, 6, 6]⟩], [0, 0, 0, 3, 0, 3, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 3, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 0, 0]⟩), (6, .cut ⟨[⟨1, 8, 0, 0, 0, 0⟩, ⟨1, 32, 0, 0, 0, 0⟩, ⟨1, 64, 0, 0, 0, 0⟩, ⟨2, 9, 29, 0, 0, 0⟩, ⟨4, 88, 123, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 64, 0, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], [5, 0, 0, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 0, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 0, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 0, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 0, 0, 6, 6, 6, 0, 3, 3, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 3, 6, 6, 6, 3, 6, 6, 6, 0, 3, 3, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 3, 6, 6, 6, 3, 6, 6, 6, 0, 6, 6, 6, 3, 3, 6, 6, 6, 3, 0, 0, 6, 6, 6, 0, 6, 6, 6, 6, 6, 6, 0, 6, 6, 6, 0, 6, 6, 6, 3, 0, 0, 6, 6, 6, 0, 6, 6, 6, 6, 6, 6, 0, 6, 6, 6, 0, 6, 6, 6, 3, 6, 6, 6]⟩), (50, .shared ⟨7, [⟨0, [0, 0, 0]⟩, ⟨3, [0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩, ⟨6, [0, 3, 3, 6, 6, 6, 3, 6, 6, 6, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 3, 6, 6, 6, 6, 6, 3, 6, 6, 6, 6, 6, 3, 6, 6]⟩], [0, 0, 0, 3, 3, 3, 0, 3, 3, 3, 0, 0, 3, 3, 3, 0, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0, 3, 3, 3, 0, 0, 3, 3, 3, 0, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 0, 0]⟩), (18, .cut ⟨[⟨1, 8, 0, 0, 0, 0⟩, ⟨1, 32, 0, 0, 0, 0⟩, ⟨1, 64, 0, 0, 0, 0⟩, ⟨2, 9, 29, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 32, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 64, 0, 0, 0, 0⟩], [2, 5, 0, 0, 3, 3, 6, 6, 3, 6, 6, 0, 3, 3, 6, 6, 3, 3, 6, 6, 0, 3, 3, 6, 6, 3, 3, 6, 6, 0, 3, 3, 6, 6, 3, 6, 6, 3, 3, 6, 6, 3, 3, 6, 6, 0, 0, 6, 6, 6, 6, 6, 0, 6, 6, 6, 6, 0, 6, 6, 6, 6, 0, 6, 6, 6, 6, 6, 0, 0, 6, 6, 6, 3, 3, 6, 6, 3, 6, 3, 3, 3, 6, 3, 6, 3, 0, 6, 6, 6, 3, 3, 6, 6, 3, 6, 6, 3, 6, 6, 3, 3, 3, 6, 3, 6, 3, 3, 6, 3, 6, 6, 6, 3, 3, 3, 3, 3, 0, 6, 6, 6, 3, 3, 6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 0, 6, 6, 3, 6, 6, 3, 3, 3, 6, 3, 6, 3, 3, 6, 3, 6, 6, 6, 3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 0, 6, 3, 3, 3, 6, 3, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 5, 0, 0, 3, 3, 3, 0, 3, 3, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 3, 6, 6, 6, 3, 6, 6, 6, 0, 3, 3, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 3, 6, 6, 6, 3, 6, 6, 6, 0, 3, 3, 3, 3, 3, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 3, 6, 6, 6, 3, 6, 6, 6, 0, 0, 6, 6, 6, 6, 6, 6, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 6, 6, 6, 6, 6, 6, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩), (36, .cut ⟨[⟨1, 2, 0, 0, 0, 0⟩, ⟨1, 8, 0, 0, 0, 0⟩, ⟨1, 64, 0, 0, 0, 0⟩, ⟨2, 8, 0, 0, 0, 0⟩, ⟨4, 88, 123, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 64, 0, 0, 0, 0⟩, ⟨32, 73, 95, 0, 0, 0⟩], [0, 0, 3, 3, 0, 3, 3, 0, 3, 3]⟩), (48, .cut ⟨[⟨1, 2, 0, 0, 0, 0⟩, ⟨1, 8, 0, 0, 0, 0⟩, ⟨1, 64, 0, 0, 0, 0⟩, ⟨2, 8, 0, 0, 0, 0⟩, ⟨4, 8, 0, 0, 0, 0⟩, ⟨4, 64, 0, 0, 0, 0⟩, ⟨8, 64, 0, 0, 0, 0⟩, ⟨16, 68, 103, 0, 0, 0⟩, ⟨32, 73, 95, 0, 0, 0⟩], [2, 0, 0, 6, 3, 3, 6, 3, 3, 0, 6, 3, 3, 6, 3, 3, 0, 6, 3, 3, 6, 3, 3, 0, 0, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3]⟩)]⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem batch12_checked : batch12.all ScreenRow.check = true := by decide +kernel
private def rows : List ScreenRow :=
  batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem matching_certificate : matchings = rows.map ScreenRow.matching := by
  decide +kernel




private theorem rows_checked : rows.all ScreenRow.check = true := by
  simp only [rows, List.all_append, Bool.and_self, batch0_checked, batch1_checked, batch2_checked, batch3_checked, batch4_checked, batch5_checked, batch6_checked, batch7_checked, batch8_checked, batch9_checked, batch10_checked, batch11_checked, batch12_checked]
theorem Realization.excess_gt_cap {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) : certificateCap < S.excess := by
  by_contra! bound
  have hit := K.matching_listed
  rw [matching_certificate] at hit
  obtain ⟨row, member, same⟩ := List.mem_map.mp hit
  exact row.excludes K bound same (List.all_eq_true.mp rows_checked row member)

end Target124345

namespace Target124345

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout OrderedBridge Finset

abbrev Table (i j : Fin 6) : Bool := Nat.testBit 10114884778 (6 * i.val + j.val)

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

private def targetWord : BitVec 36 := 10114884778

private def roots : List (BitVec 36) :=
  [63, 4032, 258048, 16515072, 1056964608, 67645734912,
    1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

private def atSample (p : Fin 36) (i : Fin 12) : Bool :=
  decide (i.val = p.val / 6 ∨ i.val = 6 + p.val % 6)

private def sample (r c : Fin 6) : Fin 36 :=
  ⟨6*r.val+c.val,by omega⟩

private theorem reprBit : ∀ (r c : Fin 6),
    Group4.Sized.readBit (sample r c).val targetWord = Table r c := by decide +kernel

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
    Group4.Sized.represents atSample targetWord C ↔ Represents Table C := by
  constructor
  · intro good r c
    have value := good (sample r c)
    rwa [filters_at,reprBit] at value
  · intro good p
    obtain ⟨r,c,rfl⟩ := sampleHits p
    rw [filters_at,reprBit]
    exact good r c

private theorem normal {C : Circuit} (h : Monotone2 C) (correct : Represents Table C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents Table D ∧ D.size ≤ C.size ∧
      earlierBinary 12 D ∧ D.output + 1 = 12+D.size ∧
      ∀ E : Circuit, Monotone2 E → Represents Table E → D.size ≤ E.size := by
  obtain ⟨D,legal,answer,budget,binary,last,best⟩ :=
    Group4.Sized.normalizeSamples atSample roots (by decide +kernel) rootsRead targetWord
      (by decide +kernel) h (exactSamples.mpr correct)
  exact ⟨D,legal,exactSamples.mp answer,budget,binary,last,
    fun E hm hr => best E hm (exactSamples.mpr hr)⟩

private def rowMap (i : Fin 6) : Fin 6 := ([0, 1, 2, 3, 4, 5] : List (Fin 6)).getD i.val 0

private def colMap (i : Fin 6) : Fin 6 := ([0, 1, 2, 3, 4, 5] : List (Fin 6)).getD i.val 0

private def projected (v : Fin 12) : Fin 12 :=
  if h : v.val < 6 then Fin.castAdd 6 (rowMap ⟨v.val,h⟩)
  else Fin.natAdd 6 (colMap ⟨v.val - 6,by have := v.isLt; omega⟩)

private theorem projected_row (r : Fin 6) :
    projected (Fin.castAdd 6 r) = Fin.castAdd 6 (rowMap r) := by
  simp [projected, r.isLt]

private theorem projected_col (c : Fin 6) :
    projected (Fin.natAdd 6 c) = Fin.natAdd 6 (colMap c) := by
  simp [projected]

private theorem projection_agrees : ∀ (r : Fin 6) (c : Fin 6),
    Table (rowMap r) (colMap c) = bitEdge r.val c.val := by decide +kernel

set_option maxHeartbeats 800000 in
theorem lower {C : Circuit} (mono : Monotone2 C) (rep : Represents Table C) : 17 ≤ C.size := by
  obtain ⟨D, legal, answer, size, binary, last, minimal⟩ := normal mono rep
  have used : ∀ w < 12 + D.size, w ≠ D.output →
      ∃ j < D.gates.length, w ∈ (gateAt D j).inputs := by
    refine NoDeadWire.all_used_of_minimal legal binary last (P := Represents Table) ?_ ?_ ?_
    · exact NoDeadWire.every_input legal binary (by omega) answer
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro E same r c
      exact (same _ (by simp [oneEach])).symm.trans (answer r c)
    · intro E hm _ _ hE
      exact minimal E hm hE
  let S := toSparse legal binary last used answer (by decide +kernel) (by decide +kernel)
  let K : Realization S := {
    wire := fun v => inputLift D (projected v)
    wire_input := fun v => lifted_input (projected v)
    table_agreement := by
      intro r c
      simp only [projected_row, projected_col]
      change (toOrdered 12 D legal binary).value {rowLift D (rowMap r),colLift D (colMap c)}
        ⟨D.output,by omega⟩ = true ↔ bitEdge r.val c.val = true
      rw [output_on_pair legal binary, answer (rowMap r) (colMap c), projection_agrees]
  }
  have bound := K.excess_gt_cap
  have count := S.excess_count (by omega : 0 < 12 + D.size)
  rw [raw_inputs_count] at count
  unfold certificateCap at bound
  omega




def witness : Circuit := ⟨[⟨.or, [0, 3]⟩,
  ⟨.or, [0, 4]⟩,
  ⟨.or, [1, 9]⟩,
  ⟨.or, [2, 10]⟩,
  ⟨.or, [3, 7]⟩,
  ⟨.or, [4, 8]⟩,
  ⟨.and, [12, 11]⟩,
  ⟨.or, [18, 14]⟩,
  ⟨.or, [6, 19]⟩,
  ⟨.or, [13, 15]⟩,
  ⟨.or, [16, 5]⟩,
  ⟨.and, [20, 22]⟩,
  ⟨.or, [16, 19]⟩,
  ⟨.and, [24, 21]⟩,
  ⟨.and, [17, 15]⟩,
  ⟨.or, [25, 26]⟩,
  ⟨.or, [27, 23]⟩], 28⟩

set_option maxRecDepth 10000 in
theorem upper : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 17 ∧
    Represents Table C := by
  refine ⟨witness, ?_, by decide +kernel, by decide, by decide +kernel⟩
  simp [Monotone2, witness]

end Target124345

end PEqualNP.Outside.V_meta_124345__k17_aux




theorem PEqualNP.Outside.V_meta_124345__k17 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10114884778 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10114884778 (6 * i.val + j.val)) C →
  17 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_124345__k17_aux.Target124345.upper, fun _ mono _ rep => PEqualNP.Outside.V_meta_124345__k17_aux.Target124345.lower mono rep⟩
