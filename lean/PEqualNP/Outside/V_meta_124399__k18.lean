import PEqualNP.Defs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP V_meta_124399__k18, V_meta_124331__k18, V_meta_124141__k17, and V_meta_124354__k18
(Group4.Fanout OrderedCircuit, 11-input all-ones-row 5x6 reduction, Producer Coverage, fastWalk bitmask pruning,
DAG seed replay, and 31-bucket bitmask BFS saturation, building on PRs #140470, #140423, #140343), Apache-2.0;
constructive 18-gate monotone witness for L-meta-124399 verified on all 36 inputs.
-/
namespace PEqualNP.Outside.V_meta_124399__k18
namespace Group4.Fanout
open Finset
open Relation
open scoped BigOperators
structure OrderedCircuit (N: Nat) where
  input: Finset (Fin N)
  parents: Fin N → Finset (Fin N)
  isOr: Fin N → Bool
  inputParents: ∀ w ∈ input, parents w = ∅
  parentsCard: ∀ w ∉ input, (parents w).card = 2
  earlier: ∀ {w v},v ∈ parents w → v < w
  value: Finset (Fin N) → Fin N → Bool
  inputValue: ∀ P w,w ∈ input → value P w = decide (w ∈ P)
  gateValue: ∀ P w,w ∉ input → value P w =
    if isOr w then decide (∃ v ∈ parents w,value P v = true)
    else decide (∀ v ∈ parents w,value P v = true)
namespace OrderedCircuit
variable {N: Nat} (D: OrderedCircuit N)
def users (x: Fin N): Finset (Fin N) :=
  univ.filter fun w => x ∈ D.parents w
def outdeg (x: Fin N): Nat:= (D.users x).card
theorem mem_users {v w: Fin N}: w ∈ D.users v ↔ v ∈ D.parents w:= by
  simp [users]
def orStep (v w: Fin N): Prop :=
  D.users v = {w} ∧ D.isOr w = true
abbrev orPath:= ReflTransGen D.orStep
def OrEnd (v w: Fin N): Prop :=
  D.orPath v w ∧ ¬ ∃ z,D.orStep w z
theorem unique_user {v w z: Fin N} (hx: D.users v = {w}) (hz: v ∈ D.parents z) :
    z = w:= by
  have h:= (D.mem_users).mpr hz
  rwa [hx,mem_singleton] at h
theorem successor_parent {v w: Fin N} (h: D.orStep v w): v ∈ D.parents w :=
  (D.mem_users).mp (by rw [h.1]; exact mem_singleton_self _)
theorem successor_lt {v w: Fin N} (h: D.orStep v w): v < w :=
  D.earlier (D.successor_parent h)
theorem successor_eq {v w z: Fin N} (hw: D.orStep v w) (hz: D.orStep v z): z = w :=
  D.unique_user hw.1 (D.successor_parent hz)
theorem find_end (v: Fin N): ∃ w,D.OrEnd v w:= by
  induction v using (measure (fun w: Fin N => N - w.val)).wf.induction with
  | h v ih =>
    by_cases next: ∃ z,D.orStep v z
    · obtain ⟨z,hz⟩:= next
      have lt:= D.successor_lt hz
      have hlt: N - z.val < N - v.val:= by
        have hzN:= z.isLt
        change v.val < z.val at lt
        omega
      obtain ⟨w,hp,hf⟩:= ih z hlt
      exact ⟨w,hp.head hz,hf⟩
    · exact ⟨v,.refl,next⟩
theorem end_or_follow {v w: Fin N} (h: D.OrEnd v w) :
    ∀ a,D.orPath v a → a = w ∨ ∃ b,D.orStep a b:= by
  obtain ⟨p,stop⟩:= h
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
theorem suffix_to_end {v w: Fin N} (h: D.OrEnd v w) :
    ∀ a,D.orPath v a → D.orPath a w:= by
  obtain ⟨p,stop⟩:= h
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
theorem gate_congr {P Q: Finset (Fin N)} {w: Fin N} (hw: w ∉ D.input)
    (h: ∀ v ∈ D.parents w,D.value P v = D.value Q v) :
    D.value P w = D.value Q w:= by
  rw [D.gateValue P w hw,D.gateValue Q w hw]
  split_ifs
  · congr 1
    apply propext
    exact exists_congr (fun x => and_congr_right fun hx => by rw [h x hx])
  · congr 1
    apply propext
    exact forall_congr' (fun x => imp_congr_right fun hx => by rw [h x hx])
theorem gate_true {P: Finset (Fin N)} {w: Fin N} (hw: w ∉ D.input)
    (ha: ∃ v ∈ D.parents w,D.value P v = true)
    (hall: D.isOr w = false → ∀ v ∈ D.parents w,D.value P v = true) :
    D.value P w = true:= by
  rw [D.gateValue P w hw]
  cases hwop: D.isOr w
  · simpa [hwop] using hall hwop
  · simpa [hwop] using ha
theorem value_mono {P Q: Finset (Fin N)} (h: P ⊆ Q) (w: Fin N) :
    D.value P w = true → D.value Q w = true:= by
  induction w using (measure (fun v: Fin N => v.val)).wf.induction with
  | h w ih =>
    intro yes
    by_cases hw: w ∈ D.input
    · simp only [D.inputValue _ _ hw,decide_eq_true_eq] at yes ⊢
      exact h yes
    · rw [D.gateValue P w hw] at yes
      rw [D.gateValue Q w hw]
      cases form: D.isOr w
      · simp [form] at yes ⊢
        exact fun v hv => ih v (D.earlier hv) (yes v hv)
      · simp [form] at yes ⊢
        obtain ⟨v,hv,hv'⟩:= yes
        exact ⟨v,hv,ih v (D.earlier hv) hv'⟩
theorem value_zero (w: Fin N): D.value ∅ w = false:= by
  induction w using (measure (fun v: Fin N => v.val)).wf.induction with
  | h w ih =>
    by_cases hw: w ∈ D.input
    · simp [D.inputValue _ _ hw]
    · rw [D.gateValue ∅ w hw]
      obtain ⟨a,ah⟩:= card_pos.mp (by rw [D.parentsCard w hw]; decide: 0 < (D.parents w).card)
      cases form: D.isOr w
      · simp only [Bool.false_eq_true,ite_false,decide_eq_false_iff_not]
        exact fun h => Bool.false_ne_true ((ih _ (D.earlier ah)).symm.trans (h _ ah))
      · simp only [ite_true,decide_eq_false_iff_not]
        exact fun ⟨v,hv,ht⟩ => Bool.false_ne_true ((ih _ (D.earlier hv)).symm.trans ht)
theorem good_or_path {P: Finset (Fin N)} {v w: Fin N}
    (h: D.orPath v w) (yes: D.value P v = true): D.value P w = true:= by
  induction h with
  | refl => exact yes
  | @tail j k hp hs ih =>
    have hm:= D.successor_parent hs
    have nw: k ∉ D.input:= fun hmem => by simp [D.inputParents _ hmem] at hm
    rw [D.gateValue P _ nw,if_pos hs.2]
    exact decide_eq_true ⟨_,hm,ih⟩
theorem stable_outside {P Q: Finset (Fin N)} {x e: Fin N} (h: D.OrEnd x e)
    (differ: ∀ z ∈ D.input,z ≠ x → (z ∈ P ↔ z ∈ Q))
    (stop: D.value P e = D.value Q e) :
    ∀ w,¬ D.orPath x w → D.value P w = D.value Q w:= by
  intro w
  induction w using (measure (fun v: Fin N => v.val)).wf.induction with
  | h w ih =>
    intro hw
    by_cases source: w ∈ D.input
    · rw [D.inputValue P _ source,D.inputValue Q _ source,
        decide_eq_decide]
      refine differ w source ?_
      rintro rfl
      exact hw .refl
    · apply D.gate_congr source
      intro a ha
      by_cases reach: D.orPath x a
      · rcases D.end_or_follow h a reach with rfl | ⟨b,hab⟩
        · exact stop
        · have hb:= D.unique_user hab.1 ha
          exact False.elim (hw (reach.tail (hb ▸ hab)))
      · exact ih a (D.earlier ha) reach
theorem stable_off_end {P Q: Finset (Fin N)} {x e w: Fin N} (h: D.OrEnd x e)
    (differ: ∀ z ∈ D.input,z ≠ x → (z ∈ P ↔ z ∈ Q))
    (stop: D.value P e = D.value Q e) (hw: ¬ D.orPath x w) :
    D.value P w = D.value Q w:= D.stable_outside h differ stop w hw
end OrderedCircuit
namespace OrderedCircuit
variable {N: Nat} (D: OrderedCircuit N)
noncomputable def endWire (x: Fin N): Fin N :=
  Classical.choose (D.find_end x)
theorem end_spec (x: Fin N): D.OrEnd x (D.endWire x) :=
  Classical.choose_spec (D.find_end x)
theorem paths_join_at_end {x y w: Fin N}
    (hx: D.orPath x w) (hy: D.orPath y w) :
    D.endWire x = D.endWire y:= by
  have hyToX:= hy.trans (D.suffix_to_end (D.end_spec x) w hx)
  rcases D.end_or_follow (D.end_spec y) _ hyToX with endEq | next
  · exact endEq
  · exact False.elim ((D.end_spec x).2 next)
structure Sparse where
  output: Fin N
  outputNoUsers: D.users output = ∅
  everyWireUsed: ∀ w,w ≠ output → 0 < D.outdeg w
  singletonFalse: ∀ x ∈ D.input,D.value {x} output = false
namespace Sparse
variable {D} (S: D.Sparse)
def Adj (x y: Fin N): Prop:= D.value {x,y} S.output = true
theorem adj_symm {x y} (h: S.Adj x y): S.Adj y x:= by
  simpa [Adj,Finset.pair_comm] using h
theorem not_loop {x} (hx: x ∈ D.input): ¬ S.Adj x x:= by
  simp [Adj,S.singletonFalse _ hx]
theorem own_end (_S: D.Sparse) {x} (hx: x ∈ D.input): D.value {x} (D.endWire x) = true :=
  D.good_or_path (D.end_spec x).1 (by rw [D.inputValue _ _ hx]; simp)
theorem no_output_path {x} (hx: x ∈ D.input): ¬ D.orPath x S.output:= by
  intro ht
  have yes:= D.good_or_path (P:= {x}) ht (by rw [D.inputValue _ _ hx]; simp)
  rw [S.singletonFalse _ hx] at yes
  contradiction
theorem support_dominates {x y} (hx: x ∈ D.input)
    (signal: D.value {y} (D.endWire x) = true) :
    ∀ z,S.Adj x z → S.Adj y z:= by
  intro z h
  let P: Finset (Fin N):= {y,z}
  let Q: Finset (Fin N):= insert x P
  have hboth: D.value P (D.endWire x) = D.value Q (D.endWire x) :=
    (D.value_mono (P:= {y}) (Q:= P) (by simp [P]) _ signal).trans
      (D.value_mono (P:= {y}) (Q:= Q) (by simp [P,Q]) _ signal).symm
  have e:= D.stable_off_end (D.end_spec x)
    (P:= P) (Q:= Q) (fun v _ hv => by simp [P,Q,hv]) hboth (S.no_output_path hx)
  have positive: D.value Q S.output = true :=
    D.value_mono (P:= {x,z}) (Q:= Q) (by simp [P,Q,insert_subset_iff]) _ h
  exact e.trans positive
theorem support_not_adj {x y} (hx: x ∈ D.input) (hy: y ∈ D.input)
    (signal: D.value {y} (D.endWire x) = true): ¬ S.Adj x y :=
  fun edge => S.not_loop hy (S.support_dominates hx signal _ edge)
theorem same_end_twins {x y} (hx: x ∈ D.input) (hy: y ∈ D.input)
    (eq: D.endWire x = D.endWire y): ∀ z,S.Adj x z ↔ S.Adj y z:= by
  intro z
  constructor
  · apply S.support_dominates hx
    rw [eq]
    exact S.own_end hy
  · apply S.support_dominates hy
    rw [← eq]
    exact S.own_end hx
theorem pos_distinct_ends {x y} (hx: x ∈ D.input) (hy: y ∈ D.input) (h: S.Adj x y) :
    D.endWire x ≠ D.endWire y :=
  fun eq => S.not_loop hy ((S.same_end_twins hx hy eq y).mp h)
def Branch (_S: D.Sparse) (x: Fin N): Prop:= 2 ≤ D.outdeg (D.endWire x)
end Sparse
def AndExit (x g: Fin N): Prop :=
  D.users (D.endWire x) = {g} ∧ D.isOr g = false
theorem exit_parent {x g} (h: D.AndExit x g): D.endWire x ∈ D.parents g :=
  (D.mem_users).mp (by rw [h.1]; exact mem_singleton_self _)
theorem exit_not_input {x g} (h: D.AndExit x g): g ∉ D.input:= by
  intro hn
  have hp:= D.exit_parent h
  simp [D.inputParents _ hn] at hp
theorem other_parent {x g} (h: D.AndExit x g) :
    ∃ z ∈ D.parents g,z ≠ D.endWire x:= by
  have H:= card_erase_of_mem (D.exit_parent h)
  rw [D.parentsCard _ (D.exit_not_input h)] at H
  obtain ⟨z,hz⟩:= card_pos.mp (by omega: 0 < ((D.parents g).erase (D.endWire x)).card)
  exact ⟨z,mem_of_mem_erase hz,ne_of_mem_erase hz⟩
theorem no_path_to_partner {x g z} (h: D.AndExit x g)
    (hz: z ∈ D.parents g) (hne: z ≠ D.endWire x): ¬ D.orPath x z:= by
  intro path
  rcases D.end_or_follow (D.end_spec x) z path with he | ⟨w,hw⟩
  · exact hne he
  · have hg:= D.unique_user hw.1 hz
    have eq: D.isOr g = true:= hg.symm ▸ hw.2
    rw [h.2] at eq
    contradiction
theorem stable_at_and {x g: Fin N} (h: D.AndExit x g)
    {P Q: Finset (Fin N)} (diff: ∀ a ∈ D.input,a ≠ x → (a ∈ P ↔ a ∈ Q))
    (region: Fin N → Prop)
    (earlierRegion: ∀ {w v},region w → v ∈ D.parents w → region v)
    (gateEqual: region g → D.value P g = D.value Q g) :
    ∀ w,region w → ¬ D.orPath x w → D.value P w = D.value Q w:= by
  intro w
  induction w using (measure (fun v: Fin N => v.val)).wf.induction with
  | h w ih =>
    intro hw hpath
    by_cases wi: w ∈ D.input
    · rw [D.inputValue P _ wi,D.inputValue Q _ wi,decide_eq_decide]
      exact diff w wi (fun e => hpath (e ▸ .refl))
    · by_cases he: w = g
      · subst w
        exact gateEqual hw
      · apply D.gate_congr wi
        intro a ha
        by_cases reach: D.orPath x a
        · rcases D.end_or_follow (D.end_spec x) a reach with e | ⟨b,hb⟩
          · subst a
            exact False.elim (he (D.unique_user h.1 ha))
          · have eb:= D.unique_user hb.1 ha
            exact False.elim (hpath (reach.tail (eb ▸ hb)))
        · exact ih a (D.earlier ha) (earlierRegion hw ha) reach
theorem stable_before_and {x g z} (h: D.AndExit x g)
    {P Q: Finset (Fin N)} (diff: ∀ a ∈ D.input,a ≠ x → (a ∈ P ↔ a ∈ Q))
    (earlier: z < g) (hpath: ¬ D.orPath x z) :
    D.value P z = D.value Q z :=
  D.stable_at_and h diff (· < g) (fun hr hp => (D.earlier hp).trans hr)
    (fun impossible => (lt_irrefl g impossible).elim) z earlier hpath
theorem unbranch_singleton {x g} (hx: x ∈ D.input) (h: D.AndExit x g) (w: Fin N) :
    D.value {x} w = true ↔ D.orPath x w:= by
  constructor
  · intro ht
    by_contra hn
    obtain ⟨z,hz,hne⟩:= D.other_parent h
    have diff: ∀ a ∈ D.input,a ≠ x → (a ∈ ({x}: Finset (Fin N)) ↔
        a ∈ (∅: Finset (Fin N))):= by
      intro a _ ha
      simp [ha]
    have hzoff: D.value {x} z = false:= (D.stable_before_and h diff (D.earlier hz)
      (D.no_path_to_partner h hz hne)).trans (D.value_zero z)
    have hgoff: D.value {x} g = false:= by
      rw [D.gateValue {x} g (D.exit_not_input h),if_neg (by simp [h.2])]
      exact decide_eq_false_iff_not.mpr (fun yes => Bool.false_ne_true (hzoff.symm.trans (yes z hz)))
    have hsame: D.value {x} w = D.value ∅ w :=
      D.stable_at_and h diff (fun _ => True) (fun _ _ => trivial)
        (fun _ => hgoff.trans (D.value_zero g).symm) w trivial hn
    rw [D.value_zero,ht] at hsame
    contradiction
  · intro path
    exact D.good_or_path path (by rw [D.inputValue _ _ hx]; simp)
namespace Sparse
variable {D} (S: D.Sparse)
theorem find_and_exit {x y} (hx: x ∈ D.input) (hb: ¬ S.Branch x)
    (hy: y ∈ D.input) (adj: S.Adj x y) :
    ∃ g,D.AndExit x g:= by
  have pos: 0 < D.outdeg (D.endWire x):= by
    by_contra! dead
    have empty: D.users (D.endWire x) = ∅:= Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero dead)
    have stable (w: Fin N): ¬ D.orPath x w → D.value {x,y} w = D.value {y} w:= by
      induction w using (measure (fun v: Fin N => v.val)).wf.induction with
      | h w ih =>
        intro off
        by_cases hw: w ∈ D.input
        · have ne: w ≠ x:= fun e => off (e ▸ .refl)
          simp [D.inputValue _ _ hw,ne]
        · apply D.gate_congr hw
          intro a ha
          apply ih a (D.earlier ha)
          intro path
          rcases D.end_or_follow (D.end_spec x) a path with eq | ⟨b,step⟩
          · have mem:= D.mem_users.mpr ha
            rw [eq,empty] at mem
            exact Finset.notMem_empty _ mem
          · exact off (path.tail ((D.unique_user step.1 ha) ▸ step))
    exact Bool.false_ne_true (((S.singletonFalse _ hy).symm.trans (stable _ (S.no_output_path hx)).symm).trans adj)
  have one: (D.users (D.endWire x)).card = 1:= by
    unfold Branch outdeg at hb
    unfold outdeg at pos
    omega
  obtain ⟨g,hg⟩:= card_eq_one.mp one
  have hop: D.isOr g = false:= by
    cases e: D.isOr g
    · rfl
    · exact False.elim ((D.end_spec x).2 ⟨g,hg,e⟩)
  exact ⟨g,hg,hop⟩
theorem exit_guard {x y g z} (hx: x ∈ D.input) (hy: y ∈ D.input)
    (adj: S.Adj x y) (he: D.AndExit x g) (hz: z ∈ D.parents g) (hne: z ≠ D.endWire x) :
    D.value {y} z = true:= by
  by_contra! no
  let P: Finset (Fin N):= {y}
  let Q: Finset (Fin N):= {x,y}
  have diff: ∀ a ∈ D.input,a ≠ x → (a ∈ P ↔ a ∈ Q):= by
    intro a _ ha
    simp [P,Q,ha]
  have hzP: D.value P z = false:= Bool.eq_false_iff.mpr no
  have hzQ: D.value Q z = false :=
    (D.stable_before_and he diff (D.earlier hz) (D.no_path_to_partner he hz hne)).symm.trans hzP
  have off (R: Finset (Fin N)) (bad: D.value R z = false): D.value R g = false:= by
    rw [D.gateValue R g (D.exit_not_input he),if_neg (by simp [he.2])]
    exact decide_eq_false_iff_not.mpr (fun yes => Bool.false_ne_true (bad.symm.trans (yes z hz)))
  have e:= D.stable_at_and he diff (fun _ => True) (fun _ _ => trivial)
      (fun _ => (off P hzP).trans (off Q hzQ).symm) S.output trivial (S.no_output_path hx)
  change D.value {y} S.output = D.value {x,y} S.output at e
  rw [S.singletonFalse _ hy,adj] at e
  contradiction
theorem matching_exits {x y g h} (hx: x ∈ D.input) (hy: y ∈ D.input)
    (adj: S.Adj x y) (ex: D.AndExit x g) (ey: D.AndExit y h): g = h:= by
  obtain ⟨z,hz,hne⟩:= D.other_parent ex
  have ht:= S.exit_guard hx hy adj ex hz hne
  have walk:= (D.unbranch_singleton hy ey z).mp ht
  rcases D.end_or_follow (D.end_spec y) z walk with same | ⟨b,step⟩
  · subst z
    exact D.unique_user ey.1 hz
  · have same:= D.unique_user step.1 hz
    have e: D.isOr g = true:= same ▸ step.2
    rw [ex.2] at e
    contradiction
theorem parents_pair {x y g: Fin N} (ex: D.AndExit x g) (ey: D.AndExit y g)
    (diff: D.endWire x ≠ D.endWire y) :
    D.parents g = {D.endWire x,D.endWire y}:= by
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
    (hx: x ∈ D.input) (hy: y ∈ D.input) (hz: z ∈ D.input)
    (hxy: S.Adj x y) (hxz: S.Adj x z)
    (xx: D.AndExit x gx) (yy: D.AndExit y gy) (zz: D.AndExit z gz) :
    D.endWire y = D.endWire z:= by
  have gxy:= S.matching_exits hx hy hxy xx yy
  have gxz:= S.matching_exits hx hz hxz xx zz
  subst gy
  subst gz
  have p:= parents_pair (D:= D) xx zz (S.pos_distinct_ends hx hz hxz)
  have em:= D.exit_parent yy
  rw [p,mem_insert,mem_singleton] at em
  exact em.resolve_left (S.pos_distinct_ends hx hy hxy).symm
theorem unbranch_neighbors_cross {x y gx gy: Fin N}
    (hx: x ∈ D.input) (hy: y ∈ D.input)
    (hxy: S.Adj x y) (xx: D.AndExit x gx) (yy: D.AndExit y gy) :
    ∀ {a b},a ∈ D.input → b ∈ D.input → S.Adj x a → S.Adj y b → S.Adj a b:= by
  intro a b ha _ hxa hyb
  have same:= S.matching_exits hx hy hxy xx yy
  subst gy
  have hyPartner:= D.exit_parent yy
  have yes:= S.exit_guard hx ha hxa xx hyPartner (S.pos_distinct_ends hx hy hxy).symm
  exact S.support_dominates hy yes b hyb
theorem single_exit_boundary {x y g} (hx: x ∈ D.input) (hy: y ∈ D.input)
    (adj: S.Adj x y) (ex: D.AndExit x g) :
    D.value {y} g = false ∧ ∃ z ∈ D.parents g,D.value {y} z = true:= by
  obtain ⟨z,hz,hd⟩:= D.other_parent ex
  have no: D.value {y} (D.endWire x) = false:= by
    cases e: D.value {y} (D.endWire x)
    · rfl
    · exact False.elim (S.support_not_adj hx hy e adj)
  refine ⟨?_,z,hz,S.exit_guard hx hy adj ex hz hd⟩
  rw [D.gateValue _ _ (D.exit_not_input ex),if_neg (by simp [ex.2])]
  exact decide_eq_false_iff_not.mpr (fun yes =>
    Bool.false_ne_true (no.symm.trans (yes _ (D.exit_parent ex))))
theorem single_exit_injective {a x y g} (ha: a ∈ D.input) (hx: x ∈ D.input)
    (hy: y ∈ D.input) (hax: S.Adj a x) (hay: S.Adj a y)
    (ex: D.AndExit x g) (ey: D.AndExit y g): D.endWire x = D.endWire y:= by
  by_contra distinct
  have px:= D.exit_parent ex
  have py:= D.exit_parent ey
  have yes:= S.exit_guard hx ha (S.adj_symm hax) ex py (fun eq => distinct eq.symm)
  exact S.support_not_adj hy ha yes (S.adj_symm hay)
theorem first_meet {x y: Fin N} (hx: x ∈ D.input) (hy: y ∈ D.input)
    (h: S.Adj x y) :
    ∃ g,D.isOr g = false ∧ D.value {x} g = false ∧ D.value {y} g = false ∧
      ∃ a ∈ D.parents g,∃ b ∈ D.parents g,a ≠ b ∧
        D.value {x} a = true ∧ D.value {y} a = false ∧
        D.value {x} b = false ∧ D.value {y} b = true:= by
  classical
  let interesting:= univ.filter fun w =>
    D.value {x,y} w = true ∧ D.value {x} w = false ∧ D.value {y} w = false
  have hmem: ∀ (w: Fin N),w ∈ interesting ↔
      D.value {x,y} w = true ∧ D.value {x} w = false ∧ D.value {y} w = false:= by
    simp [interesting]
  have nonempty: interesting.Nonempty :=
    ⟨S.output,(hmem _).mpr ⟨h,S.singletonFalse _ hx,S.singletonFalse _ hy⟩⟩
  let g:= interesting.min' nonempty
  obtain ⟨gxy,gx,gy⟩:= (hmem g).mp (Finset.min'_mem _ nonempty)
  have input: g ∉ D.input:= by
    intro hg
    rw [D.inputValue _ _ hg,decide_eq_true_eq,mem_insert,mem_singleton] at gxy
    rcases gxy with ex | ey
    · rw [ex,D.inputValue _ _ hx] at gx
      simp at gx
    · rw [ey,D.inputValue _ _ hy] at gy
      simp at gy
  have parent_on: ∀ a ∈ D.parents g,D.value {x,y} a = true →
      D.value {x} a = true ∨ D.value {y} a = true:= by
    intro a ha hpair
    by_contra! hn
    have amem:= (hmem a).mpr ⟨hpair,Bool.eq_false_iff.mpr hn.1,Bool.eq_false_iff.mpr hn.2⟩
    exact (not_lt_of_ge (Finset.min'_le interesting a amem)) (D.earlier ha)
  have andGate: D.isOr g = false:= by
    cases f: D.isOr g
    · rfl
    · change D.value {x,y} g = true at gxy
      rw [D.gateValue _ _ input,if_pos f,decide_eq_true_eq] at gxy
      obtain ⟨a,ha,hp⟩:= gxy
      rcases parent_on a ha hp with tx | ty
      · rw [D.gateValue _ _ input,if_pos f,decide_eq_false_iff_not] at gx
        exact False.elim (gx ⟨a,ha,tx⟩)
      · rw [D.gateValue _ _ input,if_pos f,decide_eq_false_iff_not] at gy
        exact False.elim (gy ⟨a,ha,ty⟩)
  have aop: ¬ D.isOr g = true:= by simp [andGate]
  rw [D.gateValue _ _ input,if_neg aop,decide_eq_true_eq] at gxy
  have some_fails (P: Finset (Fin N)) (hfalse: D.value P g = false) :
      ∃ a ∈ D.parents g,D.value P a = false:= by
    rw [D.gateValue _ _ input,if_neg aop,decide_eq_false_iff_not] at hfalse
    by_contra! no
    exact hfalse (fun v hv => by
      by_contra! hn
      exact no v hv (Bool.eq_false_iff.mpr hn))
  obtain ⟨a,ah,ay⟩:= some_fails {y} gy
  obtain ⟨b,bh,bx⟩:= some_fails {x} gx
  have atx:= (parent_on a ah (gxy a ah)).resolve_right (by simp [ay])
  have bty:= (parent_on b bh (gxy b bh)).resolve_left (by simp [bx])
  have ab: a ≠ b:= by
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
def run (gs: List Gate) (x: List Bool): List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
theorem run_snoc (gs: List Gate) (g: Gate) (x: List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.op.eval (g.inputs.map fun i => (run gs x).getD i false)]:= by
  simp [run,List.foldl_append]
theorem run_length (gs: List Gate) (x: List Bool): (run gs x).length = x.length + gs.length:= by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega
theorem getD_lt (l: List Bool) (b: Bool) (t: ℕ) (h: t < l.length) :
    (l ++ [b]).getD t false = l.getD t false:= by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
theorem getD_at (l: List Bool) (b: Bool): (l ++ [b]).getD l.length false = b:= by
  simp [List.getD_eq_getElem?_getD]
theorem getD_ltz {α: Type} (z: α) (l: List α) (b: α) (t: ℕ) (h: t < l.length) :
    (l ++ [b]).getD t z = l.getD t z:= by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
theorem getD_at' {α: Type} (z: α) (l: List α) (b: α): (l ++ [b]).getD l.length z = b:= by
  simp [List.getD_eq_getElem?_getD]
theorem run_init (gs hs: List Gate) (x: List Bool) (i: ℕ) (hi: i < x.length + gs.length) :
    (run (gs ++ hs) x).getD i false = (run gs x).getD i false:= by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc,run_snoc,getD_ltz false _ _ _ (by
      rw [run_length,List.length_append]; omega),ih]
theorem run_input (gs: List Gate) (x: List Bool) (i: ℕ) (hi: i < x.length) :
    (run gs x).getD i false = x.getD i false:= by
  have:= run_init [] gs x i (by simpa using hi)
  simpa [run] using this
theorem run_gate (gs: List Gate) (x: List Bool): ∀ (j: ℕ) (hj: j < gs.length),
    (run gs x).getD (x.length + j) false = gs[j].op.eval (gs[j].inputs.map fun i =>
      if i < x.length + j then (run gs x).getD i false else false):= by
  induction gs using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton gs g ih =>
    intro j hj
    have hlen: (run gs x).length = x.length + gs.length:= run_length gs x
    have same: ∀ (k: ℕ),k ≤ gs.length → ∀ l: List ℕ,
        (l.map fun i => if i < x.length + k then (run (gs ++ [g]) x).getD i false else false) =
        l.map fun i => if i < x.length + k then (run gs x).getD i false else false:= by
      intro k hk l
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · exact run_init gs [g] x i (by omega)
      · rfl
    rcases Nat.lt_or_ge j gs.length with h | h
    · rw [List.getElem_append_left h,same j (by omega),run_init gs [g] x _ (by omega)]
      exact ih j h
    · have hjj: j = gs.length:= by simp at hj; omega
      subst hjj
      have hg: (gs ++ [g])[gs.length] = g:= by simp
      rw [hg,same _ le_rfl,run_snoc,← hlen,getD_at']
      congr 1
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · rfl
      · exact List.getD_eq_default _ _ (by omega)
abbrev Wire (n: Nat) (C: Circuit):= Fin (n + C.size)
abbrev earlierBinary (n: Nat) (C: Circuit) :=
  ∀ j < C.gates.length,∃ a b,(gateAt C j).inputs = [a,b] ∧
    a < n + j ∧ b < n + j ∧ a ≠ b
def raw (n: Nat) (C: Circuit): Finset (Wire n C) :=
  univ.filter fun w => w.val < n
def actualGate (n: Nat) (C: Circuit) (w: Wire n C): Gate :=
  gateAt C (w.val - n)
def parents (n: Nat) (C: Circuit) (w: Wire n C): Finset (Wire n C) :=
  if w.val < n then ∅ else
    univ.filter fun v => v.val ∈ (actualGate n C w).inputs
def isOr (n: Nat) (C: Circuit) (w: Wire n C): Bool :=
  match (actualGate n C w).op with
  | .or => true
  | _ => false
def fromInputs (n: Nat) (C: Circuit) (P: Finset (Wire n C)): List Bool :=
  List.ofFn fun i: Fin n => decide (Fin.castAdd C.size i ∈ P)
def circuitValue (n: Nat) (C: Circuit) (P: Finset (Wire n C)) (w: Wire n C) :
    Bool :=
  (C.wires (fromInputs n C P)).getD w.val false
theorem raw_iff {n C} {w: Wire n C}: w ∈ raw n C ↔ w.val < n:= by
  simp [raw]
theorem gate_index {n C} (w: Wire n C) (hw': n ≤ w.val) :
    w.val - n < C.gates.length:= by
  have hw: w.val < n + C.gates.length:= w.isLt
  omega
theorem two_parents {n C} (sh: earlierBinary n C) {w: Wire n C} (hw: n ≤ w.val) :
    ∃ a b: Wire n C,(actualGate n C w).inputs = [a.val,b.val] ∧
      a < w ∧ b < w ∧ a ≠ b ∧ parents n C w = {a,b}:= by
  obtain ⟨x,y,hxy,hx,hy,hne⟩:= sh (w.val-n) (gate_index w hw)
  have hxw: x < w.val:= by omega
  have hyw: y < w.val:= by omega
  let a: Wire n C:= ⟨x,hxw.trans w.isLt⟩
  let b: Wire n C:= ⟨y,hyw.trans w.isLt⟩
  refine ⟨a,b,hxy,hxw,hyw,(fun e => hne (congrArg Fin.val e)),?_⟩
  ext v
  simp [parents,actualGate,Nat.not_lt_of_ge hw,hxy,a,b,Fin.ext_iff]
theorem value_of_input {n C} (P: Finset (Wire n C)) (w: Wire n C)
    (hw: w ∈ raw n C): circuitValue n C P w = decide (w ∈ P):= by
  have small:= raw_iff.mp hw
  have xlen: (fromInputs n C P).length = n:= by simp [fromInputs]
  unfold circuitValue
  change (run C.gates (fromInputs n C P)).getD w.val false = _
  rw [run_input _ _ _ (by simpa [xlen] using small)]
  rw [List.getD_eq_getElem _ _ (by simpa [xlen] using small)]
  simp only [fromInputs,List.getElem_ofFn]
  change decide (Fin.castAdd C.size ⟨w.val,small⟩ ∈ P) = _
  have eq: Fin.castAdd C.size ⟨w.val,small⟩ = w:= Fin.ext rfl
  rw [eq]
theorem value_of_gate {n C} (P: Finset (Wire n C)) {w a b: Wire n C}
    (hw: n ≤ w.val) (ha: a < w) (hb: b < w) (inp: (actualGate n C w).inputs = [a.val,b.val]) :
    circuitValue n C P w =
      (actualGate n C w).op.eval [circuitValue n C P a,circuitValue n C P b]:= by
  let j:= w.val - n
  have hj: j < C.gates.length:= gate_index w hw
  have hwj: w.val = n + j:= by dsimp [j]; omega
  have hlen: (fromInputs n C P).length = n:= by simp [fromInputs]
  have hg: C.gates[j]'hj = actualGate n C w:= by
    unfold actualGate gateAt
    exact (List.getD_eq_getElem _ _ hj).symm
  unfold circuitValue
  change (run C.gates (fromInputs n C P)).getD w.val false =
    (actualGate n C w).op.eval
      [(run C.gates (fromInputs n C P)).getD a.val false,
        (run C.gates (fromInputs n C P)).getD b.val false]
  have ix: w.val = (fromInputs n C P).length + j :=
    hwj.trans (congrArg (· + j) hlen.symm)
  rw [ix,run_gate _ _ j hj,hg,inp]
  simp [← ix,show a.val < w.val from ha,show b.val < w.val from hb]
def toOrdered (n: Nat) (C: Circuit) (hmono: Monotone2 C) (sh: earlierBinary n C) :
    OrderedCircuit (n + C.size) where
  input:= raw n C
  parents:= parents n C
  isOr:= isOr n C
  inputParents:= by
    intro w hw
    simp [parents,raw_iff.mp hw]
  parentsCard:= by
    intro w hw
    have after: n ≤ w.val:= Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
    obtain ⟨a,b,_,_,_,hne,he⟩:= two_parents sh after
    simp [he,hne]
  earlier:= by
    intro w v hv
    by_cases less: w.val < n
    · simp [parents,less] at hv
    · obtain ⟨a,b,_,ha,hb,_,he⟩:= two_parents sh (Nat.le_of_not_lt less)
      rw [he,mem_insert,mem_singleton] at hv
      exact hv.elim (fun e => e ▸ ha) (fun e => e ▸ hb)
  value:= circuitValue n C
  inputValue:= value_of_input
  gateValue:= by
    intro P w hw
    have after: n ≤ w.val:= Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
    obtain ⟨a,b,inp,ha,hb,hne,he⟩:= two_parents sh after
    have hgc: actualGate n C w ∈ C.gates:= by
      unfold actualGate gateAt
      rw [List.getD_eq_getElem _ _ (gate_index w after)]
      exact List.getElem_mem (gate_index w after)
    have hop:= (hmono (actualGate n C w) hgc).1
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
    rw [value_of_gate P after ha hb inp,he]
    rcases hop with hop | hop <;> simp [isOr,hop,GateOp.eval]
def inputLift {n: Nat} (C: Circuit) (i: Fin n): Wire n C:= Fin.castAdd C.size i
def rowLift (C: Circuit) (r: Fin 6): Wire 12 C:= inputLift C (Fin.castAdd 6 r)
def colLift (C: Circuit) (r: Fin 6): Wire 12 C:= inputLift C (Fin.natAdd 6 r)
theorem same_pair (C: Circuit) (i j: Fin 6) :
    fromInputs 12 C {rowLift C i,colLift C j} = oneEach i j:= by
  unfold fromInputs oneEach
  rw [List.ofFn_add (n:= 6) (m:= 6)]
  congr 1
  · congr 1
    funext a
    have hn: (a: Nat) ≠ j.val + 6:= by omega
    simp [rowLift,colLift,inputLift,Fin.ext_iff,hn]
  · congr 1
    funext a
    have hn: (a.val + 6) ≠ i.val:= by omega
    simp [rowLift,colLift,inputLift,Fin.ext_iff,hn]
theorem output_on_pair {C: Circuit} (hm: Monotone2 C) (hs: earlierBinary 12 C)
    (ho: C.output < 12+C.size) (r c: Fin 6) :
    (toOrdered 12 C hm hs).value {rowLift C r,colLift C c} ⟨C.output,ho⟩ =
      C.eval (oneEach r c):= by
  change (C.wires (fromInputs 12 C {rowLift C r,colLift C c})).getD C.output false = _
  rw [same_pair,Circuit.eval]
end Group4.Fanout.OrderedBridge
namespace Group4.Sized
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout.OrderedBridge
variable {width: Nat}
def oneWord: (BitVec width):= BitVec.allOnes width
def gateWord (p: List (BitVec width)) (g: Gate): (BitVec width) :=
  let values:= g.inputs.map (fun w => p.getD w 0)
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
def wordRun (gates: List Gate) (p: List (BitVec width)): List (BitVec width) :=
  gates.foldl (fun ws g => ws ++ [gateWord ws g]) p
def readBit (k: Nat) (w: (BitVec width)): Bool:= w.getLsbD k
theorem read_getD (k: Nat) (p: List (BitVec width)) (w: Nat) :
    readBit k (p.getD w 0) = (p.map (readBit k)).getD w false:= by
  by_cases inside: w < p.length
  · simp [inside]
  · rw [List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside)]
    simp [readBit]
theorem gateBit {g: Gate} (k: Fin width) (ws: List (BitVec width))
    (hg: g.op ∈ ({GateOp.and,GateOp.or}: Set GateOp) ∧ g.inputs.length ≤ 2) :
    readBit k.val (gateWord ws g) =
      g.op.eval (g.inputs.map fun w => (ws.map (readBit k.val)).getD w false):= by
  obtain ⟨op,l⟩:= g
  have h₁:= hg.1
  have h₂:= hg.2
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h₁
  obtain rfl | rfl:= h₁
  all_goals
    rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
    · simp [gateWord,GateOp.eval,readBit,oneWord,k.isLt]
    · simpa [gateWord,GateOp.eval] using (read_getD k.val ws a)
    · simp only [gateWord,GateOp.eval,List.map_cons,List.map_nil]
      simp only [readBit,BitVec.getLsbD_and,BitVec.getLsbD_or]
      rw [← read_getD,← read_getD]
      simp [readBit]
    · simp at h₂
theorem wordRunBit (gs: List Gate) (k: Fin width) (roots: List (BitVec width))
    (valid: Monotone2 ⟨gs,0⟩) :
    (wordRun gs roots).map (readBit k.val) = run gs (roots.map (readBit k.val)):= by
  induction gs generalizing roots with
  | nil => rfl
  | cons g gs ih =>
    have step:= gateBit k roots (valid g (by simp))
    have remainder: Monotone2 ⟨gs,0⟩:= fun g' hg => valid g' (List.mem_cons_of_mem _ hg)
    change (wordRun gs (roots ++ [gateWord roots g])).map (readBit k.val) =
      run gs (roots.map (readBit k.val) ++ [g.op.eval (g.inputs.map
        (fun w => (roots.map (readBit k.val)).getD w false))])
    rw [ih _ remainder]
    simp only [List.map_append,List.map_singleton,step]
def Available (ws: List (BitVec width)) (x: (BitVec width)): Prop :=
  x = 0 ∨ x = oneWord ∨ x ∈ ws
inductive BuildStep (ws: List (BitVec width)): (BitVec width) → Prop
  | conj {a b}: a ∈ ws → b ∈ ws → BuildStep ws (a &&& b)
  | disj {a b}: a ∈ ws → b ∈ ws → BuildStep ws (a ||| b)
inductive Built (roots: List (BitVec width)): Nat → List (BitVec width) → Prop
  | base: Built roots 0 roots
  | add {n ws w}: Built roots n ws → BuildStep ws w → ¬Available ws w →
      Built roots (n+1) (ws ++ [w])
theorem available_getD {p ws: List (BitVec width)} (h: ∀ w ∈ p,Available ws w) (i: Nat) :
    Available ws (p.getD i 0):= by
  by_cases hi: i < p.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact Or.inl rfl
theorem available_and {ws: List (BitVec width)} {a b: (BitVec width)}
    (ha: Available ws a) (hb: Available ws b) :
    Available ws (a &&& b) ∨ BuildStep ws (a &&& b):= by
  rcases ha with rfl | rfl | ha
  · rw [show (0: (BitVec width)) &&& b = 0 from BitVec.zero_and]
    exact Or.inl (Or.inl rfl)
  · rw [show oneWord &&& b = b from BitVec.allOnes_and]
    exact Or.inl hb
  · rcases hb with rfl | rfl | hb
    · rw [show a &&& (0: (BitVec width)) = 0 from BitVec.and_zero]
      exact Or.inl (Or.inl rfl)
    · rw [show a &&& oneWord = a from BitVec.and_allOnes]
      exact Or.inl (Or.inr (Or.inr ha))
    · exact Or.inr (.conj ha hb)
theorem available_or {ws: List (BitVec width)} {a b: (BitVec width)}
    (ha: Available ws a) (hb: Available ws b) :
    Available ws (a ||| b) ∨ BuildStep ws (a ||| b):= by
  rcases ha with rfl | rfl | ha
  · rw [show (0: (BitVec width)) ||| b = b from BitVec.zero_or]
    exact Or.inl hb
  · rw [show oneWord ||| b = oneWord from BitVec.allOnes_or]
    exact Or.inl (Or.inr (Or.inl rfl))
  · rcases hb with rfl | rfl | hb
    · rw [show a ||| (0: (BitVec width)) = a from BitVec.or_zero]
      exact Or.inl (Or.inr (Or.inr ha))
    · rw [show a ||| oneWord = oneWord from BitVec.or_allOnes]
      exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr (.disj ha hb)
theorem gateWord_available {p ws: List (BitVec width)} (h: ∀ w ∈ p,Available ws w)
    (g: Gate) :
    Available ws (gateWord p g) ∨ BuildStep ws (gateWord p g):= by
  have hi (i: Nat):= available_getD h i
  obtain ⟨o,l⟩:= g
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
theorem available_append {ws: List (BitVec width)} {x w: (BitVec width)} (h: Available ws x) :
    Available (ws ++ [w]) x:= by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (List.mem_append_left _ h))
theorem wordRun_available (gs: List Gate) (p ws: List (BitVec width)) (n: Nat)
    (hb: Built roots n ws) (h: ∀ w ∈ p,Available ws w) :
    ∃ (k: Nat) (ys: List (BitVec width)),k ≤ n + gs.length ∧ Built roots k ys ∧
      ∀ w ∈ wordRun gs p,Available ys w:= by
  induction gs generalizing p ws n with
  | nil => exact ⟨n,ws,by simp,hb,h⟩
  | cons g gs ih =>
    have finish {k: Nat} {ys: List (BitVec width)} (hn: k ≤ n + 1) (hy: Built roots k ys)
        (hay: ∀ w ∈ p ++ [gateWord p g],Available ys w) :
        ∃ (t: Nat) (zs: List (BitVec width)),t ≤ n + (g :: gs).length ∧ Built roots t zs ∧
          ∀ w ∈ wordRun (g :: gs) p,Available zs w:= by
      obtain ⟨t,zs,ht,hz,hzmem⟩:= ih _ _ _ hy hay
      exact ⟨t,zs,by simp [List.length_cons] at *; omega,hz,hzmem⟩
    by_cases ha: Available ws (gateWord p g)
    · apply finish (k:= n) (ys:= ws) (by omega) hb
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact h w hw
      · simpa only [List.mem_singleton.mp hw] using ha
    · have hs:= (gateWord_available h g).resolve_left ha
      apply finish (k:= n+1) (ys:= ws ++ [gateWord p g]) (by omega) (.add hb hs ha)
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact available_append (h w hw)
      · exact Or.inr (Or.inr (List.mem_append_right _ hw))
theorem gateWord_available_of_zero {p ws: List (BitVec width)} (h: ∀ w ∈ p,Available ws w)
    {g: Gate} (hg: g.inputs.length ≤ 2) {z: Nat} (hz: z ∈ g.inputs) (hpz: p.getD z 0 = 0) :
    Available ws (gateWord p g):= by
  have hi (i: Nat):= available_getD h i
  obtain ⟨o,l⟩:= g
  cases o
  · rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
    · simp at hz
    · exact hi a
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      · simp only [gateWord,List.map_cons,List.map_nil,hpz]
        rw [show (0: BitVec width) &&& p.getD b 0 = 0 from BitVec.zero_and]
        exact Or.inl rfl
      · simp only [gateWord,List.map_cons,List.map_nil,hpz]
        rw [show p.getD a 0 &&& (0: BitVec width) = 0 from BitVec.and_zero]
        exact Or.inl rfl
    · simp at hg
  · rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
    · simp at hz
    · exact hi a
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      · simp only [gateWord,List.map_cons,List.map_nil,hpz]
        rw [show (0: BitVec width) ||| p.getD b 0 = p.getD b 0 from BitVec.zero_or]
        exact hi b
      · simp only [gateWord,List.map_cons,List.map_nil,hpz]
        rw [show p.getD a 0 ||| (0: BitVec width) = p.getD a 0 from BitVec.or_zero]
        exact hi a
    · simp at hg
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
theorem wordRun_available_drop {roots: List (BitVec width)} {z: Nat} (gs: List Gate) (p ws: List (BitVec width)) (n: Nat)
    (hb: Built roots n ws) (h: ∀ w ∈ p,Available ws w)
    (hm: Monotone2 ⟨gs,0⟩) (hread: ∃ g ∈ gs,z ∈ g.inputs)
    (hpz: p.getD z 0 = 0) (hzp: z < p.length) :
    ∃ (k: Nat) (ys: List (BitVec width)),k + 1 ≤ n + gs.length ∧ Built roots k ys ∧
      ∀ w ∈ wordRun gs p,Available ys w:= by
  induction gs generalizing p ws n with
  | nil => simp at hread
  | cons g gs ih =>
    have hg: g.inputs.length ≤ 2:= (hm g (by simp)).2
    have hm': Monotone2 ⟨gs,0⟩:= fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')
    have hnext_p: (p ++ [gateWord p g]).getD z 0 = 0:= by
      rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_append_left hzp]
      rw [List.getD_eq_getElem _ _ hzp] at hpz
      exact hpz
    have hnext_len: z < (p ++ [gateWord p g]).length:= by simp; omega
    by_cases hzg: z ∈ g.inputs
    · have ha: Available ws (gateWord p g):= gateWord_available_of_zero h hg hzg hpz
      have hay: ∀ w ∈ p ++ [gateWord p g],Available ws w:= fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · exact h w hw
        · simpa only [List.mem_singleton.mp hw] using ha
      obtain ⟨t,zs,ht,hz,hzmem⟩:= wordRun_available gs (p ++ [gateWord p g]) ws n hb hay
      exact ⟨t,zs,by simp [List.length_cons] at *; omega,hz,hzmem⟩
    · have hread': ∃ g' ∈ gs,z ∈ g'.inputs:= by
        obtain ⟨g',hg',hzg'⟩:= hread
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact False.elim (hzg hzg')
        · exact ⟨g',hg',hzg'⟩
      by_cases ha: Available ws (gateWord p g)
      · have hay: ∀ w ∈ p ++ [gateWord p g],Available ws w:= fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · exact h w hw
          · simpa only [List.mem_singleton.mp hw] using ha
        obtain ⟨t,zs,ht,hz,hzmem⟩:= ih (p ++ [gateWord p g]) ws n hb hay hm' hread' hnext_p hnext_len
        exact ⟨t,zs,by simp [List.length_cons] at *; omega,hz,hzmem⟩
      · have hs:= (gateWord_available h g).resolve_left ha
        have hay: ∀ w ∈ p ++ [gateWord p g],Available (ws ++ [gateWord p g]) w:= fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · exact available_append (h w hw)
          · exact Or.inr (Or.inr (List.mem_append_right _ hw))
        obtain ⟨t,zs,ht,hz,hzmem⟩:= ih (p ++ [gateWord p g]) (ws ++ [gateWord p g]) (n + 1) (.add hb hs ha) hay hm' hread' hnext_p hnext_len
        exact ⟨t,zs,by simp [List.length_cons] at *; omega,hz,hzmem⟩
theorem run_snoc (gs: List Gate) (g: Gate) (roots: List (BitVec width)) :
    wordRun (gs ++ [g]) roots = wordRun gs roots ++ [gateWord (wordRun gs roots) g]:= by
  simp [wordRun,List.foldl_append]
theorem builtLength {k: Nat} {ws: List (BitVec width)} (b: Built roots k ws): ws.length = roots.length + k:= by
  induction b with
  | base => rfl
  | add _ _ _ ih => simp [ih,Nat.add_assoc]
theorem stepData {ws: List (BitVec width)} {w: (BitVec width)} (step: BuildStep ws w) :
    ∃ (a b: (BitVec width)) (isOr: Bool),a ∈ ws ∧ b ∈ ws ∧
      w = if isOr then a ||| b else a &&& b:= by
  cases step with
  | conj ha hb => exact ⟨_,_,false,ha,hb,rfl⟩
  | disj ha hb => exact ⟨_,_,true,ha,hb,rfl⟩
theorem appendBinary {n: Nat} {C: Circuit} (old: earlierBinary n C)
    {a b: Nat} {op: GateOp}
    (aOld: a < n + C.gates.length) (bOld: b < n + C.gates.length) (ne: a ≠ b) :
    earlierBinary n ⟨C.gates ++ [⟨op,[a,b]⟩],0⟩:= by
  intro i hi
  by_cases before: i < C.gates.length
  · have same: gateAt ⟨C.gates ++ [⟨op,[a,b]⟩],0⟩ i = gateAt C i:= by
      unfold gateAt
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left before]
    rw [same]
    exact old i before
  · have eq: i = C.gates.length:= by simp only [List.length_append,List.length_singleton] at hi; omega
    subst i
    exact ⟨a,b,by simp [gateAt,List.getD_eq_getElem?_getD],aOld,bOld,ne⟩
theorem realizeBuilt {k: Nat} {ws: List (BitVec width)} (build: Built roots k ws) :
    ∃ C: Circuit,C.gates.length = k ∧ wordRun C.gates roots = ws ∧
      Monotone2 C ∧ earlierBinary roots.length C:= by
  induction build with
  | base =>
    refine ⟨⟨[],0⟩,rfl,rfl,?_,?_⟩
    · simp [Monotone2]
    · intro i h
      simp at h
  | @add k ws w prior step fresh ih =>
    obtain ⟨C,length,encoded,mono,binary⟩:= ih
    obtain ⟨a,b,mode,am,bm,equation⟩:= stepData step
    obtain ⟨i,hi,v_i⟩:= List.getElem_of_mem am
    obtain ⟨j,hj,v_j⟩:= List.getElem_of_mem bm
    have oldLength:= builtLength prior
    have different: i ≠ j:= by
      intro same
      subst j
      have swap: a = b:= v_i.symm.trans v_j
      have eqW: w = a:= by
        rw [← swap] at equation
        cases mode <;> simpa using equation
      exact fresh (Or.inr (Or.inr (eqW.symm ▸ am)))
    let op: GateOp:= if mode then .or else .and
    let g: Gate:= ⟨op,[i,j]⟩
    let grown: Circuit:= ⟨C.gates ++ [g],0⟩
    have evaluated: gateWord ws g = w:= by
      have argI: ws.getD i 0 = a:= by
        rw [List.getD_eq_getElem _ _ hi]
        exact v_i
      have argJ: ws.getD j 0 = b:= by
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
      · obtain rfl:= List.mem_singleton.mp appended
        cases mode <;> simp [g,op]
    · exact appendBinary binary (by omega) (by omega) different
theorem lastInMinimum {k: Nat} {ws: List (BitVec width)}
    (program: Built roots k ws) {target: (BitVec width)} (hits: target ∈ ws) (fresh: target ∉ roots)
    (minimal: ∀ j < k,¬∃ ys,Built roots j ys ∧ target ∈ ys) :
    0 < k ∧ ws.getD (roots.length+k-1) 0 = target:= by
  cases program with
  | base => exact False.elim (fresh hits)
  | @add k starting w run _ _ =>
    have hlen:= builtLength run
    have onlyLast: target = w:= by
      rcases List.mem_append.mp hits with older | new
      · exact False.elim (minimal k (by omega) ⟨starting,run,older⟩)
      · exact List.mem_singleton.mp new
    refine ⟨by omega,?_⟩
    have ix: roots.length+(k+1)-1 = starting.length:= by omega
    rw [ix,getD_at']
    exact onlyLast.symm
def represents {n: Nat} (input: Fin width → Fin n → Bool) (target: (BitVec width)) (C: Circuit): Prop :=
  ∀ p: Fin width,C.eval (List.ofFn (input p)) = readBit p.val target
theorem normalizeSamples {n: Nat} (input: Fin width → Fin n → Bool)
    (roots: List (BitVec width)) (length: roots.length = n)
    (real: ∀ p: Fin width,roots.map (readBit p.val) = List.ofFn (input p))
    (target: (BitVec width)) (proper: target ≠ 0 ∧ target ≠ oneWord ∧ target ∉ roots)
    {C: Circuit} (mono: Monotone2 C) (correct: represents input target C) :
    ∃ D: Circuit,Monotone2 D ∧ represents input target D ∧ D.size ≤ C.size ∧
      earlierBinary n D ∧ D.output + 1 = n+D.size ∧
      ∀ E: Circuit,Monotone2 E → represents input target E → D.size ≤ E.size:= by
  classical
  have reaches (F: Circuit) (ok: Monotone2 F) (samples: represents input target F) :
      ∃ k ≤ F.size,∃ ys,Built roots k ys ∧ target ∈ ys:= by
    have output: (wordRun F.gates roots).getD F.output 0 = target:= by
      apply BitVec.eq_of_getLsbD_eq
      intro p hp
      let i: Fin width:= ⟨p,hp⟩
      change readBit p ((wordRun F.gates roots).getD F.output 0) = readBit p target
      rw [read_getD,wordRunBit F.gates i roots ok,real i]
      exact samples i
    obtain ⟨k,ys,upper,run,h⟩:= wordRun_available F.gates roots roots 0
      (Built.base: Built roots 0 roots) (fun _ mem => Or.inr (Or.inr mem))
    have avail:= available_getD h F.output
    rw [output] at avail
    exact ⟨k,by simpa [Circuit.size] using upper,ys,run,
      (avail.resolve_left proper.1).resolve_left proper.2.1⟩
  obtain ⟨k,cap,ys,run,hit⟩:= reaches C mono correct
  let good (k: Nat):= ∃ ys,Built roots k ys ∧ target ∈ ys
  have goodSome: ∃ k,good k:= ⟨k,ys,run,hit⟩
  let k₀:= Nat.find goodSome
  have kCap: k₀ ≤ C.size:= (Nat.find_min' goodSome (show good k from ⟨ys,run,hit⟩)).trans cap
  obtain ⟨ys,run,hit⟩:= Nat.find_spec goodSome
  have last:= lastInMinimum run hit proper.2.2 (fun _ small => Nat.find_min goodSome small)
  obtain ⟨A,len,tab,mono,binary⟩:= realizeBuilt run
  let D: Circuit:= ⟨A.gates,n+k₀-1⟩
  have dlen: D.size = k₀:= len
  have kpos: 0 < k₀:= last.1
  have dOut: D.output+1 = n+D.size:= by
    change n+k₀-1+1 = _
    omega
  have same (i: Fin width): D.eval (List.ofFn (input i)) = readBit i.val target:= by
    have eq:= wordRunBit A.gates i roots mono
    rw [tab,real i] at eq
    have value:= congrArg (fun ls: List Bool => ls.getD (n+k₀-1) false) eq
    have hitLast: ys.getD (n+k₀-1) 0 = target:= by simpa only [length] using last.2
    rw [← read_getD,hitLast] at value
    exact value.symm
  refine ⟨D,mono,same,?_,?_,dOut,?_⟩
  · rw [dlen]; exact kCap
  · intro j hj
    obtain ⟨a,b,inputs,ha,hb,distinct⟩:= binary j hj
    exact ⟨a,b,inputs,by simpa only [length] using ha,by simpa only [length] using hb,distinct⟩
  · intro E allows answer
    obtain ⟨q,upper,words,trace,found⟩:= reaches E allows answer
    have smaller: k₀ ≤ q:= Nat.find_min' goodSome (show good q from ⟨words,trace,found⟩)
    rw [dlen]
    exact smaller.trans upper
end Group4.Sized
namespace PEqualNP.CircuitMoves
open PEqualNP.CircuitLowerBounds
def eraseRedirect (n m p i: ℕ): ℕ :=
  if i = n + m then p else if n + m < i then i - 1 else i
def eraseGate (n: ℕ) (C: Circuit) (m p: ℕ): Circuit :=
  if m < C.gates.length then
    { gates:= C.gates.take m ++
        (C.gates.drop (m + 1)).map (fun g => ⟨g.op,g.inputs.map (eraseRedirect n m p)⟩)
      output:= eraseRedirect n m p C.output }
  else C
end PEqualNP.CircuitMoves
namespace Group4.Fanout.NoDeadWire
open PEqualNP.CircuitLowerBounds PEqualNP.CircuitMoves
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OrderedBridge Finset
def renamed (n m: ℕ) (g: Gate): Gate :=
  ⟨g.op,g.inputs.map (eraseRedirect n m 0)⟩
theorem drop_gates (n m: ℕ) (C: Circuit) (hm: m < C.gates.length) :
    (eraseGate n C m 0).gates =
      C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m):= by
  unfold eraseGate
  rw [ite_eq_left hm]
  rfl
theorem drop_size (n m: ℕ) (C: Circuit) (hm: m < C.gates.length) :
    (eraseGate n C m 0).size + 1 = C.size:= by
  simp only [Circuit.size,drop_gates n m C hm,List.length_append,List.length_take,
    List.length_map,List.length_drop]
  omega
theorem drop_mono (n m: ℕ) (C: Circuit) (hm: m < C.gates.length)
    (hc: Monotone2 C): Monotone2 (eraseGate n C m 0):= by
  intro g hg
  rw [drop_gates n m C hm,List.mem_append,List.mem_map] at hg
  rcases hg with l | ⟨u,hu,rfl⟩
  · exact hc g (List.mem_of_mem_take l)
  · have h:= hc u (List.mem_of_mem_drop hu)
    exact ⟨h.1,by simpa [renamed] using h.2⟩
theorem read_append (w: List Bool) (b: Bool) (i: ℕ) :
    (w ++ [b]).getD i false =
      if i < w.length then w.getD i false else if i = w.length then b else false:= by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2
    simp
  · have: 1 ≤ i - w.length:= by omega
    rw [List.getElem?_eq_none (by simpa using this)]
    rfl
theorem unread_suffix (n m: ℕ) (gs: List Gate)
    (no: ∀ g ∈ gs,n + m ∉ g.inputs) (before after: List Bool)
    (lengths: before.length = after.length + 1) (loc: n + m ≤ after.length)
    (agree: ∀ i,i ≠ n + m → before.getD i false =
      after.getD (eraseRedirect n m 0 i) false) :
    ∀ i,i ≠ n + m → (run gs before).getD i false =
      (run (gs.map (renamed n m)) after).getD (eraseRedirect n m 0 i) false:= by
  induction gs generalizing before after with
  | nil => exact agree
  | cons g gs ih =>
    let b:= g.op.eval (g.inputs.map fun j => before.getD j false)
    let c:= (renamed n m g).op.eval ((renamed n m g).inputs.map fun j => after.getD j false)
    change ∀ i,i ≠ n + m → (run gs (before ++ [b])).getD i false =
      (run (gs.map (renamed n m)) (after ++ [c])).getD (eraseRedirect n m 0 i) false
    apply ih (fun g hg => no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
      (by simp; omega)
    have bc: b = c:= by
      simp only [b,c,renamed,List.map_map]
      congr 1
      exact List.map_congr_left fun j hj =>
        agree j (fun h => no g List.mem_cons_self (h ▸ hj))
    intro i hi
    have he:= agree i hi
    have er: eraseRedirect n m 0 i = (if n + m < i then i - 1 else i):= by
      simp [eraseRedirect,hi]
    rw [read_append,read_append]
    by_cases early: i < before.length
    · have ee: eraseRedirect n m 0 i < after.length:= by
        rw [er]
        split_ifs <;> omega
      simpa only [ite_eq_left early,ite_eq_left ee] using he
    · by_cases here: i = before.length
      · have ee: eraseRedirect n m 0 i = after.length:= by
          rw [er]
          split_ifs <;> omega
        rw [ite_eq_right early,ite_eq_left here,ite_eq_right (by omega),ite_eq_left ee]
        exact bc
      · have ee: after.length < eraseRedirect n m 0 i:= by
          rw [er]
          split_ifs <;> omega
        rw [ite_eq_right early,ite_eq_right here,ite_eq_right (by omega),ite_eq_right (by omega)]
theorem gateAt_eq {C: Circuit} {j: ℕ} (hj: j < C.gates.length) :
    gateAt C j = C.gates[j] :=
  List.getD_eq_getElem _ _ hj
theorem drop_eval (n m: ℕ) (C: Circuit) (hm: m < C.gates.length)
    (ho: C.output ≠ n + m)
    (no: ∀ j < C.gates.length,n + m ∉ (gateAt C j).inputs)
    (xs: List Bool) (len: xs.length = n) :
    C.eval xs = (eraseGate n C m 0).eval xs:= by
  let pre:= C.gates.take m
  let gs:= C.gates.drop (m + 1)
  let a:= run pre xs
  let b:= C.gates[m].op.eval (C.gates[m].inputs.map fun i => a.getD i false)
  have alen: a.length = n + m:= by
    simp [a,pre,run_length,len,Nat.min_eq_left hm.le]
  have gc: C.gates = (pre ++ [C.gates[m]]) ++ gs:= by
    simp [pre,gs]
  have old: run C.gates xs = run gs (a ++ [b]):= by
    rw [gc]
    have happ (l r: List Gate): run (l ++ r) xs = run r (run l xs):= by
      simp [run,List.foldl_append]
    rw [happ,run_snoc]
  have new: run (eraseGate n C m 0).gates xs = run (gs.map (renamed n m)) a:= by
    simp [drop_gates n m C hm,run,List.foldl_append,gs,a,pre]
  have out: (eraseGate n C m 0).output = eraseRedirect n m 0 C.output:= by
    simp [eraseGate,hm]
  have noSuffix: ∀ g ∈ gs,n + m ∉ g.inputs:= by
    intro g hg
    obtain ⟨j,hj,rfl⟩:= List.mem_iff_getElem.mp hg
    have small: m + 1 + j < C.gates.length:= by
      change j < (C.gates.drop (m + 1)).length at hj
      rw [List.length_drop] at hj
      omega
    have no':= no (m + 1 + j) small
    rw [gateAt_eq small] at no'
    simpa only [gs,List.getElem_drop] using no'
  have inputAgree: ∀ i,i ≠ n + m → (a ++ [b]).getD i false =
      a.getD (eraseRedirect n m 0 i) false:= by
    intro i hi
    rw [read_append,alen]
    by_cases h: i < n + m
    · simp [h,hi,eraseRedirect,show ¬n + m < i by omega]
    · rw [ite_eq_right h,ite_eq_right hi,eraseRedirect,ite_eq_right hi,ite_eq_left (by omega)]
      exact (List.getD_eq_default _ _ (by omega)).symm
  change (run C.gates xs).getD C.output false =
    (run (eraseGate n C m 0).gates xs).getD (eraseGate n C m 0).output false
  rw [old,new,out]
  exact unread_suffix n m gs noSuffix _ _ (by simp) alen.ge inputAgree _ ho
theorem drop_binary (n m: ℕ) (C: Circuit) (hm: m < C.gates.length)
    (shape: earlierBinary n C)
    (no: ∀ j < C.gates.length,n + m ∉ (gateAt C j).inputs) :
    earlierBinary n (eraseGate n C m 0):= by
  let D:= eraseGate n C m 0
  have len: D.gates.length + 1 = C.gates.length:= drop_size n m C hm
  have gs: D.gates = C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m) :=
    drop_gates n m C hm
  intro j hj
  change j < D.gates.length at hj
  by_cases pre: j < m
  · have old: j < C.gates.length:= by omega
    have eq: gateAt D j = gateAt C j:= by
      have all: j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m)).length:= by
        rwa [← gs]
      change D.gates.getD j ⟨.or,[]⟩ = gateAt C j
      rw [gs,List.getD_eq_getElem _ _ all,
        List.getElem_append_left (by simpa [List.length_take,Nat.min_eq_left hm.le] using pre),
        List.getElem_take,gateAt_eq old]
    rw [eq]
    exact shape j old
  · have old: j + 1 < C.gates.length:= by omega
    have eq: gateAt D j = renamed n m (gateAt C (j+1)):= by
      have after: (C.gates.take m).length ≤ j:= by simp [List.length_take]; omega
      have all: j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m)).length:= by
        rwa [← gs]
      change D.gates.getD j ⟨.or,[]⟩ = renamed n m (gateAt C (j+1))
      rw [gs,List.getD_eq_getElem _ _ all,List.getElem_append_right after,
        List.getElem_map,List.getElem_drop,gateAt_eq old]
      congr 2
      simp only [List.length_take,Nat.min_eq_left hm.le]
      omega
    obtain ⟨a,b,hp,ha,hb,hab⟩:= shape (j+1) old
    have an: a ≠ n+m:= fun e => no _ old (by simp [hp,← e])
    have bn: b ≠ n+m:= fun e => no _ old (by simp [hp,← e])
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
theorem erase_unused_at {n: ℕ} {C: Circuit} (hm: Monotone2 C) (hs: earlierBinary n C)
    (last: C.output + 1 = n + C.size) (m: ℕ) (bound: m < C.gates.length)
    (notOutput: C.output ≠ n + m)
    (unused: ∀ j < C.gates.length,n + m ∉ (gateAt C j).inputs) :
    ∃ D: Circuit,D.size + 1 = C.size ∧ Monotone2 D ∧ earlierBinary n D ∧
      D.output + 1 = n + D.size ∧ ∀ xs: List Bool,xs.length = n → C.eval xs = D.eval xs:= by
  let D:= eraseGate n C m 0
  have sizes: D.size + 1 = C.size:= drop_size n m C bound
  have above: n + m < C.output:= by
    change m < C.size at bound
    omega
  refine ⟨D,sizes,drop_mono n m C bound hm,drop_binary n m C bound hs unused,?_,?_⟩
  · have output: D.output = C.output - 1:= by
      simp [D,eraseGate,bound,eraseRedirect,notOutput,above]
    omega
  · exact drop_eval n m C bound notOutput unused
theorem all_used_of_minimal {n: ℕ} {C: Circuit} {P: Circuit → Prop}
    (hm: Monotone2 C) (hs: earlierBinary n C)
    (last: C.output + 1 = n + C.size)
    (inUse: ∀ w < n,w ≠ C.output → ∃ j < C.gates.length,w ∈ (gateAt C j).inputs)
    (preserve: ∀ D: Circuit,(∀ xs: List Bool,xs.length = n → C.eval xs = D.eval xs) → P D)
    (minimal: ∀ D: Circuit,Monotone2 D → earlierBinary n D →
      D.output + 1 = n + D.size → P D → C.size ≤ D.size) :
    ∀ w < n + C.size,w ≠ C.output → ∃ j < C.gates.length,w ∈ (gateAt C j).inputs:= by
  intro w hw hne
  by_cases h: w < n
  · exact inUse w h hne
  · by_contra! no
    let m:= w-n
    have eq: n+m=w:= by dsimp [m]; omega
    have small: m < C.gates.length:= by change m < C.size; omega
    obtain ⟨D,ds,dm,db,dl,same⟩ :=
      erase_unused_at hm hs last m small (by omega) (by simpa [eq] using no)
    have mc:= minimal D dm db dl (preserve D same)
    omega
theorem value_ignore {N: ℕ} (D: OrderedCircuit N) {v: Fin N}
    (no: ∀ t,v ∉ D.parents t) {P Q: Finset (Fin N)}
    (same: ∀ w,w ≠ v → (w ∈ P ↔ w ∈ Q)) :
    ∀ w,w ≠ v → D.value P w = D.value Q w:= by
  intro w
  induction w using (measure (fun v: Fin N => v.val)).wf.induction with
  | h w ih =>
    intro ne
    by_cases h: w ∈ D.input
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
def uses (pred: V → Finset V) (v: V): Finset V :=
  univ.filter fun w => v ∈ pred w
def leaving (pred: V → Finset V) (wires: Finset V): Finset V :=
  univ.filter fun w => w ∉ wires ∧ ∃ v ∈ wires,v ∈ pred w
theorem sum_uses (pred: V → Finset V) (wires: Finset V) :
    (∑ v ∈ wires,(uses pred v).card) =
      ∑ w: V,(pred w ∩ wires).card:= by
  classical
  calc
    _ = ∑ v ∈ wires,∑ w: V,if v ∈ pred w then 1 else 0:= by
      simp [uses,sum_boole]
    _ = ∑ w: V,∑ v ∈ wires,if v ∈ pred w then 1 else 0:= Finset.sum_comm
    _ = _:= by
      apply sum_congr rfl
      intro w _
      rw [sum_boole]
      apply congrArg Finset.card
      ext v
      simp [and_comm]
theorem leaving_le (pred: V → Finset V) (wires: Finset V) {source: V}
    (hs: source ∈ wires)
    (reachable: ∀ v ∈ wires,v ≠ source → (pred v ∩ wires).Nonempty)
    :
    (leaving pred wires).card ≤ 1 + ∑ v ∈ wires,((uses pred v).card - 1):= by
  classical
  let boundary:= leaving pred wires
  have dis: Disjoint wires boundary:= by
    rw [Finset.disjoint_left]
    intro w hw hb
    exact (Finset.mem_filter.mp hb).2.1 hw
  have boundaryCard: boundary.card ≤ ∑ v ∈ boundary,(pred v ∩ wires).card:= by
    have h:= sum_le_sum (s:= boundary) (f:= fun _ => 1) (g:= fun v => (pred v ∩ wires).card)
      (fun a ha => by
        obtain ⟨a',ha',hpred⟩:= (Finset.mem_filter.mp ha).2.2
        exact card_pos.mpr ⟨a',mem_inter.mpr ⟨hpred,ha'⟩⟩)
    simpa using h
  have wiresCard: wires.card - 1 ≤ ∑ v ∈ wires,(pred v ∩ wires).card:= by
    have h:= sum_le_sum (s:= wires.erase source) (f:= fun _ => 1)
      (g:= fun v => (pred v ∩ wires).card)
      (fun v hv => card_pos.mpr (reachable v (mem_of_mem_erase hv) (ne_of_mem_erase hv)))
    have k:= sum_le_sum_of_subset (f:= fun v => (pred v ∩ wires).card) (erase_subset source wires)
    simpa [card_erase_of_mem hs] using h.trans k
  have both:= sum_le_sum_of_subset (f:= fun v => (pred v ∩ wires).card)
    (subset_univ (wires ∪ boundary))
  rw [sum_union dis,← sum_uses pred wires] at both
  have outSum: (∑ v ∈ wires,(uses pred v).card) ≤
      (∑ v ∈ wires,((uses pred v).card - 1)) + wires.card:= by
    rw [card_eq_sum_ones wires,← sum_add_distrib]
    exact sum_le_sum (fun w _ => by omega)
  have: (leaving pred wires).card = boundary.card:= rfl
  have positive: 0 < wires.card:= card_pos.mpr ⟨source,hs⟩
  omega
end Group4.Fanout
namespace Group4.Fanout
open Finset
open scoped BigOperators
theorem mem_leaving_iff {V : Type} [Fintype V] [DecidableEq V]
    {pred: V → Finset V} {A: Finset V} {w: V} :
    w ∈ leaving pred A ↔ w ∉ A ∧ ∃ v ∈ A,v ∈ pred w:= by
  simp [leaving]
namespace OrderedCircuit
variable {N: Nat} {D: OrderedCircuit N}
theorem parent_pair_of_card {g a b: Fin N} (ha: a ∈ D.parents g)
    (hb: b ∈ D.parents g) (hne: a ≠ b) :
    D.parents g = {a,b}:= by
  have hgi: g ∉ D.input:= fun h => by simp [D.inputParents _ h] at ha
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
variable (S: D.Sparse)
noncomputable def excess (_S: D.Sparse): Nat :=
  ∑ w: Fin N,(D.outdeg w - 1)
theorem excess_count (hn: 0 < N) :
    S.excess + (N - 1) = 2 * (N - D.input.card):= by
  classical
  have hsum:= sum_uses D.parents (univ: Finset (Fin N))
  change (∑ w: Fin N,D.outdeg w) = _ at hsum
  simp only [inter_univ] at hsum
  have gateDec: ∀ w,(D.parents w).card = if w ∈ D.input then 0 else 2:= by
    intro w
    by_cases hw: w ∈ D.input
    · simp [hw,D.inputParents _ hw]
    · simp [hw,D.parentsCard _ hw]
  have totalOut: (∑ w: Fin N,D.outdeg w) = 2 * (N - D.input.card):= by
    rw [hsum]
    simp_rw [gateDec]
    rw [sum_ite]
    simp [filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ _),Nat.mul_comm]
  let nonoutput: Finset (Fin N):= univ.erase S.output
  have output0: D.outdeg S.output = 0:= by simp [outdeg,S.outputNoUsers]
  have hrem1:= sum_erase_add univ (fun w: Fin N => D.outdeg w - 1)
    (mem_univ S.output)
  have hrem2:= sum_erase_add univ D.outdeg (mem_univ S.output)
  simp only [output0,Nat.zero_sub,Nat.add_zero] at hrem1 hrem2
  have hs: (∑ x ∈ nonoutput,(D.outdeg x - 1)) + nonoutput.card =
      ∑ x ∈ nonoutput,D.outdeg x:= by
    rw [card_eq_sum_ones nonoutput,← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    have pos:= S.everyWireUsed w (ne_of_mem_erase hw)
    simpa using Nat.sub_add_cancel (show 1 ≤ D.outdeg w by omega)
  have hnon: nonoutput.card = N - 1:= by simp [nonoutput]
  unfold excess
  rw [←hrem1,←hnon,hs,hrem2,totalOut]
def active (_S: D.Sparse) (x: Fin N): Finset (Fin N) :=
  univ.filter fun w => D.value {x} w = true
theorem active_eq {x w}: w ∈ S.active x ↔ D.value {x} w = true:= by
  simp [active]
theorem active_parent {x} (hx: x ∈ D.input) :
    ∀ w ∈ S.active x,w ≠ x → (D.parents w ∩ S.active x).Nonempty:= by
  intro w hw hne
  have val:= S.active_eq.mp hw
  have hin: w ∉ D.input:= by
    intro q
    simpa [D.inputValue _ _ q,hne] using val
  rw [D.gateValue _ _ hin] at val
  cases p: D.isOr w
  · simp [p] at val
    obtain ⟨v,hv⟩:= card_pos.mp (by rw [D.parentsCard _ hin]; decide: 0 < (D.parents w).card)
    exact ⟨v,mem_inter.mpr ⟨hv,S.active_eq.mpr (val _ hv)⟩⟩
  · simp [p] at val
    obtain ⟨v,hv,yes⟩:= val
    exact ⟨v,mem_inter.mpr ⟨hv,S.active_eq.mpr yes⟩⟩
theorem boundary_le_branch_excess {x} (hx: x ∈ D.input) (T: Finset (Fin N))
    (ht: ∀ w ∈ T,2 ≤ D.outdeg w) :
    (leaving D.parents (S.active x)).card ≤
      1 + (S.active x ∩ T).card + (S.excess - T.card):= by
  classical
  have hxact: x ∈ S.active x:= by
    simp [active,D.inputValue _ _ hx]
  have general:= leaving_le D.parents (S.active x)
    (source:= x) hxact (S.active_parent hx)
  change (leaving D.parents (S.active x)).card ≤
    1 + ∑ w ∈ S.active x,(D.outdeg w - 1) at general
  let fee (w: Fin N): Nat:= if w ∈ T then 1 else 0
  let remainder (w: Fin N): Nat:= D.outdeg w - 1 - fee w
  have split (A: Finset (Fin N)) :
      (∑ w ∈ A,(D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A,remainder w:= by
    have pieces (w: Fin N): D.outdeg w - 1 = fee w + remainder w:= by
      by_cases hT: w ∈ T
      · have pos:= ht w hT
        simp only [fee,hT,ite_true,remainder]
        omega
      · simp [fee,hT,remainder]
    simp_rw [pieces]
    rw [sum_add_distrib]
    have check: A.filter (fun w => w ∈ T) = A ∩ T:= by
      ext w
      simp
    congr 1
    simp only [fee,sum_boole,check,Nat.cast_id]
  have limits:= sum_le_sum_of_subset (f:= remainder) (subset_univ (S.active x))
  have total:= split univ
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
noncomputable def branchReps (R: Finset (Fin N)): Finset (Fin N) :=
  R.filter S.Branch
noncomputable def unbranchReps (R: Finset (Fin N)): Finset (Fin N) :=
  R.filter fun w => ¬ S.Branch w
def dominates (R: Finset (Fin N)) (v w: Fin N): Prop :=
  ∀ z ∈ R,S.Adj w z → S.Adj v z
instance decidableDominates (R) (v w) : Decidable (S.dominates R v w) := by
  unfold dominates
  infer_instance
noncomputable def dominated (R: Finset (Fin N)) (v: Fin N): Finset (Fin N) :=
  ((S.branchReps R).erase v).filter (S.dominates R v)
noncomputable def unbranchNbrs (R: Finset (Fin N)) (v: Fin N): Finset (Fin N) :=
  (S.unbranchReps R).filter (S.Adj v)
noncomputable def branchWires (R: Finset (Fin N)): Finset (Fin N) :=
  (S.branchReps R).image D.endWire
theorem branch_count_le_excess {R: Finset (Fin N)}
    (separate: ∀ {v w},v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w) :
    (S.branchReps R).card ≤ S.excess:= by
  classical
  let T:= S.branchWires R
  have same: T.card = (S.branchReps R).card:= by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
  have paid: T.card ≤ ∑ w ∈ T,(D.outdeg w - 1):= by
    rw [card_eq_sum_ones T]
    apply sum_le_sum
    intro w hw
    obtain ⟨v,hv,rfl⟩:= mem_image.mp hw
    have take: 2 ≤ D.outdeg (D.endWire v):= (mem_filter.mp hv).2
    omega
  rw [←same]
  exact paid.trans (sum_le_sum_of_subset (f:= fun w => D.outdeg w - 1) (subset_univ T))
theorem active_branch_card {R: Finset (Fin N)} (sub: R ⊆ D.input) {x: Fin N} :
    (S.active x ∩ S.branchWires R).card ≤ 1 + (S.dominated R x).card:= by
  classical
  have inc: S.active x ∩ S.branchWires R ⊆ (insert x (S.dominated R x)).image D.endWire:= by
    intro w hw
    obtain ⟨v,hv,rfl⟩:= mem_image.mp (mem_inter.mp hw).2
    have vi: v ∈ D.input:= sub ((mem_filter.mp hv).1)
    have sig:= S.active_eq.mp (mem_inter.mp hw).1
    have dom: S.dominates R x v:= fun z _ hvz => S.support_dominates vi sig z hvz
    apply mem_image.mpr
    refine ⟨v,?_,rfl⟩
    by_cases e: v = x
    · simp [e]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,hv⟩,dom⟩)
  exact (card_le_card inc).trans (card_image_le.trans ((card_insert_le _ _).trans (by omega)))
theorem branch_compact_capacity {R: Finset (Fin N)} (sub: R ⊆ D.input)
    {v: Fin N} (hv: v ∈ R) :
    (leaving D.parents (S.active v)).card ≤
      2 + (S.dominated R v).card + (S.excess - (S.branchWires R).card):= by
  have hT: ∀ w ∈ S.branchWires R,2 ≤ D.outdeg w:= by
    intro w hw
    obtain ⟨x,hx,rfl⟩:= mem_image.mp hw
    exact (mem_filter.mp hx).2
  have hi:= S.boundary_le_branch_excess (sub hv) _ hT
  have hc:= S.active_branch_card sub (x:= v)
  omega
def needsNewExit (R: Finset (Fin N)) (v: Fin N): Prop :=
  ∃ p ∈ S.branchReps R,S.Adj v p ∧ ∀ u ∈ S.unbranchNbrs R v,¬ S.dominates R p u
noncomputable instance decidableNeedsNewExit (R) (v) :
    Decidable (S.needsNewExit R v) := by
  unfold needsNewExit
  infer_instance
theorem branch_exit_requirement {R: Finset (Fin N)} (sub: R ⊆ D.input)
    (separate: ∀ {v w},v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w)
    {v: Fin N} (hv: v ∈ R) :
    (S.unbranchNbrs R v).card + (if S.needsNewExit R v then 1 else 0) ≤
      (leaving D.parents (S.active v)).card:= by
  classical
  let U:= S.unbranchNbrs R v
  let L:= leaving D.parents (S.active v)
  have hvI:= sub hv
  have parts (u: Fin N) (hu: u ∈ U): u ∈ R ∧ ¬S.Branch u ∧ S.Adj v u:= by
    obtain ⟨h₁,h₂⟩:= mem_filter.mp hu
    obtain ⟨hu,hn⟩:= mem_filter.mp h₁
    exact ⟨hu,hn,h₂⟩
  have found (u: Fin N) (hu: u ∈ U): ∃ g,D.AndExit u g :=
    S.find_and_exit (sub (parts u hu).1) (parts u hu).2.1 hvI (S.adj_symm (parts u hu).2.2)
  let ex (u: Fin N): Fin N:= if h: u ∈ U then Classical.choose (found u h) else v
  have hx (u: Fin N) (hu: u ∈ U): D.AndExit u (ex u):= by
    simp only [ex,dif_pos hu]
    exact Classical.choose_spec (found u hu)
  have hsub: U.image ex ⊆ L:= by
    intro w hw
    obtain ⟨u,hu,rfl⟩:= mem_image.mp hw
    have hi:= parts u hu
    obtain ⟨off,z,hz,on⟩:= S.single_exit_boundary (sub hi.1) hvI (S.adj_symm hi.2.2) (hx u hu)
    apply mem_leaving_iff.mpr
    refine ⟨?_,z,S.active_eq.mpr on,hz⟩
    intro yes
    exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
  have hsame: (U.image ex).card = U.card:= by
    apply card_image_of_injOn
    intro a ha b hb hab
    have hA:= parts a ha
    have hB:= parts b hb
    apply separate hA.1 hB.1
    have exB: D.AndExit b (ex a):= hab.symm ▸ hx b hb
    exact S.single_exit_injective hvI (sub hA.1) (sub hB.1) hA.2.2 hB.2.2 (hx a ha) exB
  change U.card + (if S.needsNewExit R v then 1 else 0) ≤ L.card
  by_cases need: S.needsNewExit R v
  · rw [if_pos need]
    obtain ⟨p,hp,hvp,hn⟩:= need
    have hpI: p ∈ D.input:= sub ((mem_filter.mp hp).1)
    obtain ⟨g,_,off,_,a,ha,b,hb,diff,ona,_,_,onb⟩:= S.first_meet hvI hpI hvp
    have hg: g ∈ L:= by
      apply mem_leaving_iff.mpr
      refine ⟨?_,a,S.active_eq.mpr ona,ha⟩
      intro yes
      exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
    have fresh: g ∉ U.image ex:= by
      intro same
      obtain ⟨u,hu,eq⟩:= mem_image.mp same
      have exit: D.AndExit u g:= eq ▸ hx u hu
      have m:= D.exit_parent exit
      rw [parent_pair_of_card ha hb diff,mem_insert,mem_singleton] at m
      have uh:= parts u hu
      rcases m with ea | eb
      · have vu: D.value {v} (D.endWire u) = true:= ea.symm ▸ ona
        exact S.support_not_adj (sub uh.1) hvI vu (S.adj_symm uh.2.2)
      · have pu: D.value {p} (D.endWire u) = true:= eb.symm ▸ onb
        apply (hn _ hu)
        exact fun z _ huz => S.support_dominates (sub uh.1) pu z huz
    have ct:= card_le_card (insert_subset hg hsub)
    rw [card_insert_of_notMem fresh,hsame] at ct
    exact ct
  · have facts:= card_le_card hsub
    rw [hsame] at facts
    simpa [need] using facts
theorem branch_graph_necessary {R: Finset (Fin N)} (sub: R ⊆ D.input)
    (separate: ∀ {v w},v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w)
    {v: Fin N} (hv: v ∈ R) :
    (S.unbranchNbrs R v).card + (if S.needsNewExit R v then 1 else 0) ≤
      2 + (S.dominated R v).card + (S.excess - (S.branchReps R).card):= by
  have hi:= S.branch_exit_requirement sub separate hv
  have hc:= S.branch_compact_capacity sub hv
  have eq: (S.branchWires R).card = (S.branchReps R).card:= by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
  rw [eq] at hc
  exact hi.trans hc
end Sparse
end OrderedCircuit
end Group4.Fanout
namespace Group4.Finite
abbrev Matching:= List (Nat × Nat)
abbrev Graph:= List Nat
def maskOf (xs: List Nat): Nat:= xs.foldl (fun acc i => acc ||| (1 <<< i)) 0
def countBits (n w: Nat): Nat:= (List.range n).countP w.testBit
def members (n w: Nat): List Nat:= (List.range n).filter w.testBit
def locate (classes: List Nat) (v: Nat): Nat:= (classes.findIdx? (fun s => s.testBit v)).getD 0
def full (n: Nat): Nat:= (1 <<< n)-1
def neighborhoods (graph: Graph) (v: Nat): Nat:= graph.getD v 0
def others (n v: Nat): Nat:= full n ^^^ (1 <<< v)
def possibleDominates (g z: Graph) (b r: Nat): Bool :=
  (neighborhoods g r &&& (neighborhoods z b ||| (1 <<< b))) == 0
def pays (g z: Graph) (u limit: Nat): Bool :=
  let n:= g.length
  let b:= full n ^^^ u
  let bCount:= countBits n b
  bCount ≤ limit && (members n b).all fun v =>
    let peers:= ((members n (b &&& others n v)).filter (possibleDominates g z v)).length
    let demand:= members n (neighborhoods g v &&& u)
    let branchEdge:= (members n (neighborhoods g v &&& b)).any (fun w =>
      demand.all (fun j => !possibleDominates g z w j))
    demand.length + (if branchEdge then 1 else 0) ≤ 2 + (limit-bCount) + peers
def arcMasks (n: Nat) (arcs: List (Nat × Nat)): Graph :=
  (List.range n).map (fun i => arcs.foldl
    (fun acc (a,b) => if a == i then acc ||| (1 <<< b)
      else if b == i then acc ||| (1 <<< a) else acc) 0)
def complement (g: Graph): Graph :=
  g.map (fun mask => full g.length ^^^ mask)
end Group4.Finite
namespace Group4.Finite
theorem one_shift_test (p q: Nat): (1 <<< p).testBit q = decide (q = p):= by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega
theorem members_mem {n m q: Nat}: q ∈ members n m ↔ q < n ∧ m.testBit q = true:= by
  simp [members]
theorem members_count (n m: Nat): (members n m).length = countBits n m:= by
  simp [members,countBits,List.countP_eq_length_filter]
theorem maskFold_bit (l: List Nat) (i acc: Nat) :
    (l.foldl (fun acc a => acc ||| (1 <<< a)) acc).testBit i =
      (acc.testBit i || decide (i ∈ l)):= by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih,Nat.testBit_or,one_shift_test]
    simp [Bool.or_assoc]
theorem maskOf_bit (l: List Nat) (i: Nat): (maskOf l).testBit i = decide (i ∈ l):= by
  simp [maskOf,maskFold_bit]
def touch (i acc: Nat) (e: Nat × Nat): Nat :=
  if e.1 = i then acc ||| (1 <<< e.2) else if e.2 = i then acc ||| (1 <<< e.1) else acc
def endpoints (i j: Nat) (e: Nat × Nat): Prop :=
  (e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j)
instance endpointDecidable (i j : Nat) (e : Nat × Nat) :
    Decidable (endpoints i j e) := by
  unfold endpoints
  infer_instance
theorem touch_bit (i j acc: Nat) (e: Nat × Nat) :
    (touch i acc e).testBit j = (acc.testBit j || decide (endpoints i j e)):= by
  rcases e with ⟨a,b⟩
  change ((if a=i then acc ||| (1 <<< b) else if b=i then acc ||| (1 <<< a) else acc).testBit j) =
    (acc.testBit j || decide (endpoints i j (a,b)))
  by_cases h₁: a = i
  · have eq: (j=b) ↔ endpoints i j (a,b):= by
      unfold endpoints
      dsimp
      omega
    rw [if_pos h₁,Nat.testBit_or,one_shift_test,decide_eq_decide.mpr eq]
  · by_cases h₂: b = i
    · have eq: (j=a) ↔ endpoints i j (a,b):= by
        unfold endpoints
        dsimp
        omega
      rw [if_neg h₁,if_pos h₂,Nat.testBit_or,one_shift_test,decide_eq_decide.mpr eq]
    · have neq: ¬ endpoints i j (a,b):= by
        unfold endpoints
        dsimp
        omega
      simp [h₁,h₂,neq]
theorem arcs_fold_bit (l: List (Nat × Nat)) (i j acc: Nat) :
    (l.foldl (touch i) acc).testBit j =
      (acc.testBit j || l.any (fun e => decide (endpoints i j e))):= by
  induction l generalizing acc with
  | nil => simp
  | cons e t ih =>
    rw [List.foldl_cons,ih,touch_bit,Bool.or_assoc,List.any_cons]
theorem arcs_testBit {n i j: Nat} (l: List (Nat × Nat)) (h: i < n) :
    (neighborhoods (arcMasks n l) i).testBit j = true ↔
      ∃ e ∈ l,(e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j):= by
  have g: neighborhoods (arcMasks n l) i = l.foldl (touch i) 0:= by
    unfold neighborhoods
    rw [List.getD_eq_getElem _ _ (by simp [arcMasks,h])]
    simp [arcMasks] <;> (congr 1 <;> rfl)
  simp [g,arcs_fold_bit,endpoints]
end Group4.Finite
namespace Group4.Finite
def arc (g: Graph) (p q: Nat): Bool:= (neighborhoods g p).testBit q
def pairConflict (g z: Graph) (p q: Nat): Bool :=
  arc g p q && !(members g.length (neighborhoods g p)).all (fun u =>
    (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0)
def conflictMasks (g z: Graph): Graph :=
  (List.range g.length).map fun p =>
    maskOf ((List.range g.length).filter fun q => pairConflict g z p q || pairConflict g z q p)
def canAdd (g forbidden: Graph) (p chosen: Nat): Bool :=
  let ns:= neighborhoods g p &&& chosen
  (neighborhoods forbidden p &&& chosen) == 0 &&
    (ns == 0 ||
      ((ns &&& (ns - 1)) == 0 && (neighborhoods g ns.log2 &&& chosen) == 0))
def grow (g forbidden: Graph): Nat → Nat → Nat → Nat → List Nat
  | 0,_,_,chosen => [chosen]
  | rem+1,p,skip,chosen =>
    (if canAdd g forbidden p chosen then
      grow g forbidden rem (p+1) skip (chosen ||| (1 <<< p))
    else []) ++
    (if skip = 0 then [] else grow g forbidden rem (p+1) (skip-1) chosen)
def passingFast (g z: Graph) (cap: Nat): List Nat :=
  (grow g (conflictMasks g z) g.length 0 cap 0).filter (fun u => pays g z u cap)
def consume (bits: List Bool) (p chosen: Nat): Nat :=
  match bits with
  | [] => chosen
  | use :: rest => consume rest (p+1) (if use then chosen ||| (1 <<< p) else chosen)
def validSteps (g bad: Graph) (bits: List Bool) (p chosen: Nat): Prop :=
  match bits with
  | [] => True
  | use :: rest =>
    if use then
      canAdd g bad p chosen = true ∧ validSteps g bad rest (p+1) (chosen ||| (1 <<< p))
    else validSteps g bad rest (p+1) chosen
theorem grow_complete (g bad: Graph) (bits: List Bool) (p chosen skip: Nat)
    (budget: bits.count false ≤ skip)
    (follows: validSteps g bad bits p chosen) :
    consume bits p chosen ∈ grow g bad bits.length p skip chosen:= by
  induction bits generalizing p chosen skip with
  | nil => simp [consume,grow]
  | cons x xs ih =>
    cases x
    · have positive: skip ≠ 0:= by simp at budget; omega
      simp only [List.count_cons_self,List.length_cons] at budget ⊢
      simp only [consume,grow,Bool.false_eq_true,↓reduceIte,if_neg positive]
      apply List.mem_append_right
      apply ih
      · omega
      · simpa [validSteps] using follows
    · have h: canAdd g bad p chosen = true ∧
          validSteps g bad xs (p+1) (chosen ||| (1 <<< p)):= by
        simpa [validSteps] using follows
      simp only [List.count_cons,Bool.false_eq_true,beq_false,List.length_cons] at budget ⊢
      simp only [consume,grow,↓reduceIte,if_pos h.1]
      apply List.mem_append_left
      apply ih
      · simpa using budget
      · exact h.2
end Group4.Finite
namespace Group4.Finite
theorem and_mask_zero {m: Nat} {l: List Nat}
    (h: ∀ i ∈ l,m.testBit i = false): m &&& maskOf l = 0:= by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,maskOf_bit]
  by_cases p: i ∈ l
  · simp [p,h i p]
  · simp [p]
theorem and_mask_single {m: Nat} {l: List Nat} {q: Nat}
    (hq: q ∈ l) (on: m.testBit q = true)
    (unique: ∀ i ∈ l,m.testBit i = true → i=q) :
    m &&& maskOf l = 1 <<< q:= by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,maskOf_bit,one_shift_test]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨h₁,h₂⟩ => unique i h₂ h₁,fun e => e.symm ▸ ⟨on,hq⟩⟩
theorem canAdd_of_relation (g forbidden: Graph) (p: Nat) (selected: List Nat)
    (compatible: ∀ q ∈ selected,(neighborhoods forbidden p).testBit q = false)
    (oneNbr: ∀ q ∈ selected,∀ r ∈ selected,arc g p q = true → arc g p r = true → q=r)
    (disconnected: ∀ q ∈ selected,arc g p q = true → ∀ r ∈ selected,arc g q r = false) :
    canAdd g forbidden p (maskOf selected) = true:= by
  have noBad:= and_mask_zero compatible
  unfold canAdd
  dsimp
  rw [noBad]
  by_cases h: ∃ q ∈ selected,arc g p q = true
  · obtain ⟨q,hq,hx⟩:= h
    have sq:= and_mask_single hq hx (fun r hr hy => oneNbr _ hr _ hq hy hx)
    have sg: (1 <<< q: Nat) &&& ((1 <<< q) - 1) = 0:= by
      simp [Nat.shiftLeft_eq]
    have ln: (1 <<< q: Nat).log2 = q:= by simp [Nat.shiftLeft_eq,Nat.log2_two_pow]
    have qnone:= and_mask_zero (disconnected q hq hx)
    simp [sq,sg,ln,qnone]
  · have zero: neighborhoods g p &&& maskOf selected = 0:= by
      apply and_mask_zero
      intro q hq
      apply Bool.eq_false_iff.mpr
      intro yes
      exact h ⟨q,hq,yes⟩
    simp [zero]
def selectedIndices: Nat → List Bool → List Nat
  | _,[] => []
  | p,b::bs => if b then p :: selectedIndices (p+1) bs else selectedIndices (p+1) bs
theorem maskOf_append (a b: List Nat): maskOf (a++b) = maskOf a ||| maskOf b:= by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [maskOf_bit]
theorem maskOf_singleton (p: Nat): maskOf [p] = 1 <<< p:= by
  simp [maskOf]
theorem mask_append_single (l: List Nat) (p: Nat): maskOf (l++[p]) = maskOf l ||| (1 <<< p):= by
  rw [maskOf_append,maskOf_singleton]
theorem consume_selected (bits: List Bool) (p: Nat) (prior: List Nat) :
    consume bits p (maskOf prior) = maskOf (prior ++ selectedIndices p bits):= by
  induction bits generalizing p prior with
  | nil => simp [consume,selectedIndices]
  | cons b tail ih =>
    cases b
    · simp [consume,selectedIndices,ih]
    · simp only [consume,selectedIndices,ite_true,← mask_append_single,ih]
      rw [List.append_assoc]
      rfl
theorem valid_selected_steps (g bad: Graph) (bits: List Bool) (p: Nat) (prior: List Nat)
    (R: Nat → Prop) (prev: ∀ q ∈ prior,q < p ∧ R q)
    (future: ∀ q ∈ selectedIndices p bits,R q)
    (can: ∀ r,R r → ∀ known: List Nat,(∀ q ∈ known,q < r ∧ R q) →
      canAdd g bad r (maskOf known) = true) :
    validSteps g bad bits p (maskOf prior):= by
  induction bits generalizing p prior with
  | nil => trivial
  | cons b tail ih =>
    cases b
    · change validSteps g bad tail (p+1) (maskOf prior)
      apply ih
      · intro q hq
        obtain ⟨hq',hRq⟩:= prev q hq
        exact ⟨by omega,hRq⟩
      · exact future
    · change canAdd g bad p (maskOf prior) = true ∧
        validSteps g bad tail (p+1) (maskOf prior ||| (1 <<< p))
      have hp: R p:= future p (by simp [selectedIndices])
      refine ⟨can p hp prior prev,?_⟩
      rw [← mask_append_single]
      apply ih
      · intro q hq
        rcases List.mem_append.mp hq with h | h
        · obtain ⟨h0,hR⟩:= prev q h
          exact ⟨by omega,hR⟩
        · obtain rfl:= List.mem_singleton.mp h
          exact ⟨Nat.lt_succ_self _,hp⟩
      · exact fun q hq => future q (by simp [selectedIndices,hq])
theorem grow_of_selected (g bad: Graph) (bits: List Bool) (cap: Nat)
    (R: Nat → Prop) (budget: bits.count false ≤ cap)
    (future: ∀ q ∈ selectedIndices 0 bits,R q)
    (can: ∀ p,R p → ∀ prior: List Nat,(∀ q ∈ prior,q < p ∧ R q) →
      canAdd g bad p (maskOf prior) = true) :
    maskOf (selectedIndices 0 bits) ∈ grow g bad bits.length 0 cap 0:= by
  have steps:= valid_selected_steps g bad bits 0 [] R (by simp) future can
  have yes:= grow_complete g bad bits 0 (maskOf []) cap budget steps
  rw [consume_selected] at yes
  simpa [maskOf] using yes
theorem selectedIndices_filter (p count: Nat) (f: Nat → Bool) :
    selectedIndices p ((List.range' p count).map f) = (List.range' p count).filter f:= by
  induction count generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [List.range',List.map_cons,List.filter_cons]
    by_cases h: f p = true <;> simp [selectedIndices,h,ih]
theorem branch_count_false (n u: Nat) :
    ((List.range n).map u.testBit).count false = countBits n (full n ^^^ u):= by
  simp only [List.count_eq_countP,List.countP_map,countBits]
  apply List.countP_congr
  intro j hj
  have lt:= List.mem_range.mp hj
  have fullBit: (full n).testBit j = true:= by simp [full,Nat.shiftLeft_eq,lt]
  rw [Nat.testBit_xor,fullBit,Bool.true_xor]
  change (u.testBit j == false) = true ↔ (!u.testBit j) = true
  cases u.testBit j <;> decide
theorem maskOf_members {n u: Nat} (outside: ∀ i,n ≤ i → u.testBit i = false) :
    maskOf (members n u) = u:= by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [maskOf_bit,decide_eq_true_eq,members_mem]
  constructor
  · exact And.right
  · intro h
    by_cases ih: i<n
    · exact ⟨ih,h⟩
    · rw [outside i (Nat.le_of_not_lt ih)] at h
      contradiction
theorem passingFast_of_cap {g z: Graph} {u cap: Nat}
    (outside: ∀ i,g.length ≤ i → u.testBit i = false)
    (budget: countBits g.length (full g.length ^^^ u) ≤ cap)
    (can: ∀ p,p < g.length → u.testBit p = true →
      ∀ known: List Nat,(∀ q ∈ known,q < p ∧ q < g.length ∧ u.testBit q = true) →
        canAdd g (conflictMasks g z) p (maskOf known) = true)
    (payment: pays g z u cap = true) :
    u ∈ passingFast g z cap:= by
  let n:= g.length
  let bs:= (List.range n).map u.testBit
  have hselected: selectedIndices 0 bs = members n u:= by
    simp only [bs,members,List.range_eq_range']
    exact selectedIndices_filter 0 n u.testBit
  have hfuel: bs.count false ≤ cap:= by
    exact (branch_count_false n u).trans_le budget
  have selection: ∀ q ∈ selectedIndices 0 bs,q<n ∧ u.testBit q = true:= by
    intro q hq
    rw [hselected] at hq
    exact members_mem.mp hq
  have h:= grow_of_selected g (conflictMasks g z) bs cap
    (fun q => q<n ∧ u.testBit q = true) hfuel selection
    (fun p hp known prev => can p hp.1 hp.2 known prev)
  have length: bs.length = g.length:= by simp [bs,n]
  rw [hselected,maskOf_members outside,length] at h
  exact List.mem_filter.mpr ⟨h,payment⟩
end Group4.Finite
namespace Group4.Finite
theorem pairConflict_false {g z: Graph} {p q: Nat}
    (rowBound: ∀ j,g.length ≤ j → arc g q j = false)
    (compatible: arc g p q = true →
      ∀ a b,a < g.length → b < g.length →
        arc g p a = true → arc g q b = true → arc z a b = false ∧ a ≠ b) :
    pairConflict g z p q = false:= by
  by_cases hit: arc g p q = true
  · have all :
        (members g.length (neighborhoods g p)).all
          (fun u => (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0) = true:= by
      apply List.all_eq_true.mpr
      intro a ha
      obtain ⟨hr,onA⟩:= members_mem.mp ha
      apply beq_iff_eq.mpr
      apply Nat.eq_of_testBit_eq
      intro b
      simp only [Nat.testBit_and,Nat.testBit_or,one_shift_test,Nat.testBit_zero]
      by_cases hb: b < g.length
      · by_cases onB: arc g q b = true
        · obtain ⟨off,ne⟩:= compatible hit a b hr hb onA onB
          have bne: b ≠ a:= fun e => ne e.symm
          simp [show (neighborhoods z a).testBit b = false from off,bne]
        · have no: (neighborhoods g q).testBit b = false:= Bool.eq_false_iff.mpr onB
          simp [no]
      · have no: (neighborhoods g q).testBit b = false:= rowBound b (Nat.le_of_not_lt hb)
        simp [no]
    unfold pairConflict
    rw [hit,all]
    rfl
  · have no:= Bool.eq_false_iff.mpr hit
    simp [pairConflict,no]
theorem conflict_mask_bit_false {g z: Graph} {p q: Nat} (hp: p < g.length)
    (h1: pairConflict g z p q = false) (h2: pairConflict g z q p = false) :
    (neighborhoods (conflictMasks g z) p).testBit q = false:= by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by simp [conflictMasks,hp])]
  simp [conflictMasks,maskOf_bit,h1,h2]
end Group4.Finite
namespace Group4.Finite
theorem possibleDominates_relax {g z G Z: Graph}
    (keptTrue: ∀ a b,arc g a b = true → arc G a b = true)
    (keptFalse: ∀ a b,arc z a b = true → arc Z a b = true)
    {v r: Nat} (strong: possibleDominates G Z v r = true) :
    possibleDominates g z v r = true:= by
  have final: neighborhoods G r &&& (neighborhoods Z v ||| (1 <<< v)) = 0 :=
    beq_iff_eq.mp strong
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨left,right⟩:= Bool.and_eq_true_iff.mp bad
  have L:= keptTrue r bit left
  unfold arc at L
  have R: ((neighborhoods Z v).testBit bit || (1 <<< v).testBit bit) = true:= by
    apply Bool.or_eq_true_iff.mpr
    exact (Bool.or_eq_true_iff.mp right).imp (keptFalse v bit) id
  have truth:= Bool.and_eq_true_iff.mpr ⟨L,R⟩
  rw [← Nat.testBit_or,← Nat.testBit_and,final,Nat.zero_testBit] at truth
  contradiction
theorem members_nodup (n mask: Nat): (members n mask).Nodup :=
  (List.nodup_range (n:= n)).filter _
theorem pays_relax {g z G Z: Graph} (same: g.length = G.length)
    (keptTrue: ∀ a b,arc g a b = true → arc G a b = true)
    (keptFalse: ∀ a b,arc z a b = true → arc Z a b = true)
    {u cap: Nat} (bound: pays G Z u cap = true): pays g z u cap = true:= by
  let n:= G.length
  let b:= full n ^^^ u
  let bCount:= countBits n b
  simp only [pays,Bool.and_eq_true,decide_eq_true_eq,same] at bound ⊢
  refine ⟨bound.1,List.all_eq_true.mpr ?_⟩
  intro v vb
  have bv:= of_decide_eq_true (List.all_eq_true.mp bound.2 v vb)
  let d:= members n (neighborhoods g v &&& u)
  let D:= members n (neighborhoods G v &&& u)
  let p:= (members n (b &&& others n v)).filter (possibleDominates g z v)
  let P:= (members n (b &&& others n v)).filter (possibleDominates G Z v)
  let extra (g z: Graph) (l: List Nat) :=
    (members n (neighborhoods g v &&& b)).any fun w =>
      l.all fun j => !possibleDominates g z w j
  have adjSubset (mask: Nat) :
      members n (neighborhoods g v &&& mask) ⊆
        members n (neighborhoods G v &&& mask):= by
    intro a ha
    rw [members_mem,Nat.testBit_and,Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1,keptTrue v a ha.2.1,ha.2.2⟩
  have ds: d ⊆ D:= adjSubset u
  have nd: d.Nodup:= members_nodup _ _
  have bigNodup: D.Nodup:= members_nodup _ _
  have pNodup: P.Nodup:= (members_nodup _ _).filter _
  have peer_included: P ⊆ p:= by
    intro a ha
    obtain ⟨mem,dom⟩:= List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨mem,possibleDominates_relax keptTrue keptFalse dom⟩
  have peer_count:= pNodup.length_le_of_subset peer_included
  have deg_count:= nd.length_le_of_subset ds
  have strictCount :
      d.length + (if extra g z d then 1 else 0) ≤
        D.length + (if extra G Z D then 1 else 0):= by
    by_cases eq: d.length = D.length
    · have memEq: ∀ a ∈ D,a ∈ d:= by
        have inc: d.toFinset ⊆ D.toFinset:= fun a h =>
          List.mem_toFinset.mpr (ds (List.mem_toFinset.mp h))
        have card: D.toFinset.card ≤ d.toFinset.card:= by
          rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup bigNodup,eq]
        have eqF:= Finset.eq_of_subset_of_card_le inc card
        intro a ha
        rw [← List.mem_toFinset,eqF]
        exact List.mem_toFinset.mpr ha
      by_cases fresh: extra g z d = true
      · obtain ⟨w,hw,yes⟩:= List.any_eq_true.mp fresh
        have new: extra G Z D = true:= List.any_eq_true.mpr ⟨w,adjSubset b hw,by
          apply List.all_eq_true.mpr
          intro j hj
          have no:= List.all_eq_true.mp yes j (memEq j hj)
          cases e: possibleDominates G Z w j
          · rfl
          · have:= possibleDominates_relax keptTrue keptFalse e
            simp [this] at no⟩
        simp [eq,fresh,new]
      · simp [eq,fresh]
    · have lt: d.length < D.length:= by omega
      split_ifs <;> omega
  change (D.length + (if extra G Z D then 1 else 0) ≤ 2+(cap-bCount)+P.length) at bv
  apply decide_eq_true
  change (d.length + (if extra g z d then 1 else 0) ≤ 2+(cap-bCount)+p.length)
  omega
end Group4.Finite
namespace Group4.Fanout
open Finset OrderedCircuit
open Group4.Finite
structure Numbered {N: Nat} {D: OrderedCircuit N} (S: D.Sparse) (n: Nat) where
  classWire: Fin n → Fin N
  classWire_raw: ∀ q,classWire q ∈ D.input
  classWire_end_injective: Function.Injective (D.endWire ∘ classWire)
namespace Numbered
variable {N n: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Numbered S n)
set_option maxHeartbeats 1500000 in
abbrev Class (_K: Numbered S n):= Fin n
set_option maxHeartbeats 1500000 in
noncomputable def classBank: Finset (Fin N):= Finset.univ.image K.classWire
set_option maxHeartbeats 1500000 in
theorem classBank_subset: K.classBank ⊆ D.input:= by
  intro w hw
  obtain ⟨q,_,rfl⟩:= mem_image.mp hw
  exact K.classWire_raw q
set_option maxHeartbeats 1500000 in
theorem classBank_end_unique {v w: Fin N} (hv: v ∈ K.classBank) (hw: w ∈ K.classBank)
    (eq: D.endWire v = D.endWire w): v = w:= by
  obtain ⟨p,_,rfl⟩:= mem_image.mp hv
  obtain ⟨q,_,rfl⟩:= mem_image.mp hw
  exact congrArg K.classWire (K.classWire_end_injective eq)
set_option maxHeartbeats 1500000 in
abbrev classAdj (v w: K.Class): Prop :=
  S.Adj (K.classWire v) (K.classWire w)
set_option maxHeartbeats 1500000 in
noncomputable def neighbors (v: K.Class): List Nat :=
  ((List.finRange n).filter fun w => decide (K.classAdj v w)).map Fin.val
set_option maxHeartbeats 1500000 in
theorem neighbor_mem (v w: K.Class): w.val ∈ K.neighbors v ↔ K.classAdj v w:= by
  unfold neighbors
  rw [List.mem_map]
  constructor
  · rintro ⟨c,hc,e⟩
    have h:= List.mem_filter.mp hc
    exact (Fin.ext e: c = w) ▸ of_decide_eq_true h.2
  · intro h
    exact ⟨w,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩
set_option maxHeartbeats 1500000 in
noncomputable def actualGraph: Graph :=
  List.ofFn fun v: K.Class => maskOf (K.neighbors v)
set_option maxHeartbeats 1500000 in
theorem graph_length: K.actualGraph.length = n:= by
  simp [actualGraph]
set_option maxHeartbeats 1500000 in
theorem graph_bit (v w: K.Class) :
    (neighborhoods K.actualGraph v.val).testBit w.val = true ↔ K.classAdj v w:= by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by rw [K.graph_length]; exact v.isLt)]
  simp only [actualGraph,List.getElem_ofFn,maskOf_bit,decide_eq_true_eq]
  exact K.neighbor_mem v w
set_option maxHeartbeats 1500000 in
theorem class_adj_symm (v w: K.Class): K.classAdj v w ↔ K.classAdj w v :=
  ⟨S.adj_symm,S.adj_symm⟩
set_option maxHeartbeats 1500000 in
theorem not_class_loop (v: K.Class): ¬ K.classAdj v v :=
  S.not_loop (K.classWire_raw v)
set_option maxHeartbeats 1500000 in
noncomputable def unbranchMask: Nat :=
  maskOf (((List.finRange n).filter
    fun w => decide (¬ S.Branch (K.classWire w))).map Fin.val)
set_option maxHeartbeats 1500000 in
theorem unbranch_mask_bit (u: K.Class) :
    K.unbranchMask.testBit u.val = true ↔ ¬ S.Branch (K.classWire u):= by
  simp only [unbranchMask,maskOf_bit,decide_eq_true_eq]
  rw [List.mem_map]
  constructor
  · rintro ⟨v,hv,e⟩
    exact (Fin.ext e: v = u) ▸ of_decide_eq_true (List.mem_filter.mp hv).2
  · intro h
    exact ⟨u,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩
set_option maxHeartbeats 1500000 in
theorem classWire_injective: Function.Injective K.classWire :=
  fun _ _ eq => K.classWire_end_injective (congrArg D.endWire eq)
set_option maxHeartbeats 1500000 in
theorem count_class_predicate (mask : Nat) (pred : Fin N → Prop) [DecidablePred pred]
    (spec: ∀ v: K.Class,mask.testBit v.val = true ↔ pred (K.classWire v)) :
    countBits n mask = (K.classBank.filter pred).card:= by
  let chosen: Finset (Fin n):= univ.filter fun v => pred (K.classWire v)
  let integers:= members n mask
  have equalFirst: integers.toFinset = chosen.image Fin.val:= by
    ext w
    rw [List.mem_toFinset,mem_image]
    constructor
    · intro hw
      obtain ⟨hi,hit⟩:= members_mem.mp hw
      let v: Fin n:= ⟨w,hi⟩
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,(spec v).mp hit⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact members_mem.mpr ⟨v.isLt,(spec v).mpr (mem_filter.mp hv).2⟩
  have equalLast: chosen.image K.classWire = K.classBank.filter pred:= by
    ext w
    change w ∈ chosen.image K.classWire ↔ w ∈ (univ.image K.classWire).filter pred
    simp only [mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,rfl⟩,(mem_filter.mp hv).2⟩
    · rintro ⟨⟨v,rfl⟩,h⟩
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have norm: integers.Nodup:= (List.nodup_range (n:= n)).filter _
  calc
    countBits n mask = integers.length:= (members_count _ _).symm
    _ = integers.toFinset.card:= (List.toFinset_card_of_nodup norm).symm
    _ = (chosen.image Fin.val).card:= by rw [equalFirst]
    _ = chosen.card:= card_image_of_injective _ Fin.val_injective
    _ = (chosen.image K.classWire).card:= (card_image_of_injective _ K.classWire_injective).symm
    _ = (K.classBank.filter pred).card:= by rw [equalLast]
set_option maxHeartbeats 1500000 in
theorem branch_mask_bit (v: K.Class) :
    ((full n) ^^^ K.unbranchMask).testBit v.val = true ↔
      S.Branch (K.classWire v):= by
  have hi: (full n).testBit v.val = true:= by
    simp [full,Nat.shiftLeft_eq,v.isLt]
  rw [Nat.testBit_xor,hi,Bool.true_xor]
  calc
    _ ↔ ¬ K.unbranchMask.testBit v.val = true:= by
      cases K.unbranchMask.testBit v.val <;> decide
    _ ↔ _:= by simp [K.unbranch_mask_bit]
set_option maxHeartbeats 1500000 in
theorem count_branch_mask :
    countBits n
        (full n ^^^ K.unbranchMask) =
      (S.branchReps K.classBank).card :=
  K.count_class_predicate _ S.Branch K.branch_mask_bit
set_option maxHeartbeats 1500000 in
theorem full_bit {n j: Nat} (h: j<n): (full n).testBit j = true:= by
  simp [full,Nat.shiftLeft_eq,h]
set_option maxHeartbeats 1500000 in
theorem complement_graph_bit (v w: K.Class) :
    (neighborhoods (complement K.actualGraph) v.val).testBit w.val = true ↔ ¬ K.classAdj v w:= by
  have hv: v.val < K.actualGraph.length:= by rw [K.graph_length]; exact v.isLt
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by simpa [complement] using hv)]
  simp only [complement,List.getElem_map]
  rw [Nat.testBit_xor,full_bit (by rw [K.graph_length]; exact w.isLt),Bool.true_xor]
  have hx:= K.graph_bit v w
  unfold neighborhoods at hx
  rw [List.getD_eq_getElem _ _ hv] at hx
  cases e: K.actualGraph[v.val].testBit w.val <;> simp [e] at hx ⊢
  · exact hx
  · simp [hx]
set_option maxHeartbeats 1500000 in
theorem graph_off_scope (v: K.Class) (w: Nat) (h: n ≤ w) :
    (neighborhoods K.actualGraph v.val).testBit w = false:= by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by rw [K.graph_length]; exact v.isLt)]
  simp only [actualGraph,List.getElem_ofFn,maskOf_bit,decide_eq_false_iff_not]
  intro hit
  obtain ⟨w',_,eq⟩:= List.mem_map.mp hit
  have lt:= w'.isLt
  rw [eq] at lt
  omega
set_option maxHeartbeats 1500000 in
theorem actual_possible_iff (v r: K.Class) :
    possibleDominates K.actualGraph (complement K.actualGraph) v.val r.val = true ↔
      S.dominates K.classBank (K.classWire v) (K.classWire r):= by
  unfold possibleDominates
  rw [beq_iff_eq]
  constructor
  · intro e q hq hrq
    obtain ⟨w,_,rfl⟩:= mem_image.mp hq
    have yes:= (K.graph_bit r w).mpr hrq
    have bad:= congrArg (fun x: Nat => x.testBit w.val) e
    rw [Nat.testBit_and,Nat.testBit_or,yes,Bool.true_and,Nat.zero_testBit] at bad
    have off:= (Bool.or_eq_false_iff.mp bad).1
    by_contra ne
    exact Bool.false_ne_true (off.symm.trans ((K.complement_graph_bit v w).mpr ne))
  · intro condition
    apply Nat.eq_of_testBit_eq
    intro w
    simp only [Nat.testBit_and,Nat.testBit_or,one_shift_test,Nat.zero_testBit]
    by_cases inScope: w < n
    · let q: K.Class:= ⟨w,inScope⟩
      by_cases hit: K.classAdj r q
      · have h:= condition _ (mem_image_of_mem _ (mem_univ q)) hit
        have no: (neighborhoods (complement K.actualGraph) v.val).testBit w = false :=
          Bool.eq_false_iff.mpr (fun h' => (K.complement_graph_bit v q).mp h' h)
        have neq: w ≠ v.val:= by
          intro e
          have E: q = v:= Fin.ext e
          rw [E] at h
          exact K.not_class_loop v h
        simp [no,neq]
      · have off: (neighborhoods K.actualGraph r.val).testBit w = false :=
          Bool.eq_false_iff.mpr (fun h => hit ((K.graph_bit r q).mp h))
        simp [off]
    · simp [K.graph_off_scope r w (Nat.le_of_not_lt inScope)]
set_option maxHeartbeats 1500000 in
theorem count_of_nodup (l: List Nat) (nodup: l.Nodup)
    {n: Nat} (scope: ∀ w ∈ l,w<n): countBits n (maskOf l) = l.length:= by
  let p:= members n (maskOf l)
  have eq: ∀ w,w ∈ p ↔ w ∈ l:= by
    intro w
    change w ∈ members n (maskOf l) ↔ w ∈ l
    rw [members_mem,maskOf_bit,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨scope w h,h⟩⟩
  have np: p.Nodup:= (List.nodup_range (n:= n)).filter _
  have len: p.length = l.length:= Nat.le_antisymm
    (np.length_le_of_subset fun w h => (eq w).mp h)
    (nodup.length_le_of_subset fun w h => (eq w).mpr h)
  exact (members_count n (maskOf l)).symm.trans len
set_option maxHeartbeats 1500000 in
theorem demand_count (v: K.Class) :
    (members n
      (neighborhoods K.actualGraph v.val &&& K.unbranchMask)).length =
      (S.unbranchNbrs K.classBank (K.classWire v)).card:= by
  rw [members_count]
  have e:= K.count_class_predicate (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
    (fun w => ¬ S.Branch w ∧ S.Adj (K.classWire v) w) (fun a => by
      rw [Nat.testBit_and,Bool.and_eq_true,K.graph_bit,K.unbranch_mask_bit]
      exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩,fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩⟩)
  rw [e]
  simp [Sparse.unbranchNbrs,Sparse.unbranchReps,Finset.filter_filter]
set_option maxHeartbeats 1500000 in
theorem other_bit (v w: K.Class) :
    (others n v.val).testBit w.val = true ↔ w ≠ v:= by
  have hi:= full_bit w.isLt
  unfold others
  rw [Nat.testBit_xor,hi,Bool.true_xor,one_shift_test]
  by_cases h: w = v
  · simp [h]
  · have h': w.val ≠ v.val:= fun e => h (Fin.ext e)
    simp [h,h']
set_option maxHeartbeats 1500000 in
theorem peer_count (v: K.Class) (b: Nat)
    (branch: ∀ w: K.Class,b.testBit w.val = true ↔ S.Branch (K.classWire w)) :
    ((members n (b &&& others n v.val)).filter
      (possibleDominates K.actualGraph (complement K.actualGraph) v.val)).length =
      (S.dominated K.classBank (K.classWire v)).card:= by
  let list:= (members n (b &&& others n v.val)).filter
    (possibleDominates K.actualGraph (complement K.actualGraph) v.val)
  have nd: list.Nodup:= ((List.nodup_range (n:= n)).filter _).filter _
  have scope: ∀ w ∈ list,w<n:= fun w h => (members_mem.mp (List.mem_filter.mp h).1).1
  have count:= count_of_nodup list nd scope
  have matchesBit (w: K.Class): (maskOf list).testBit w.val = true ↔
      (S.Branch (K.classWire w) ∧ K.classWire w ≠ K.classWire v) ∧
      S.dominates K.classBank (K.classWire v) (K.classWire w):= by
    rw [maskOf_bit,decide_eq_true_eq,List.mem_filter,members_mem,
      Nat.testBit_and,Bool.and_eq_true,branch,K.other_bit,K.actual_possible_iff]
    have one: w ≠ v ↔ K.classWire w ≠ K.classWire v :=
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
theorem actual_pays {cap: Nat} (bound: S.excess ≤ cap) :
    pays K.actualGraph (complement K.actualGraph) K.unbranchMask cap = true:= by
  classical
  let b:= full n ^^^ K.unbranchMask
  have bcount: countBits n b = (S.branchReps K.classBank).card:= K.count_branch_mask
  have hclass (w: K.Class): K.classWire w ∈ K.classBank :=
    mem_image_of_mem _ (mem_univ w)
  have hbranch:= S.branch_count_le_excess K.classBank_end_unique
  simp only [pays,K.graph_length,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨bcount.trans_le (hbranch.trans bound),List.all_eq_true.mpr ?_⟩
  intro index hi
  let v: K.Class:= ⟨index,(members_mem.mp hi).1⟩
  let demand:= members n (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
  let peers:= ((members n (b &&& others n v.val)).filter
    (possibleDominates K.actualGraph (complement K.actualGraph) v.val)).length
  let extra:= (members n (neighborhoods K.actualGraph v.val &&& b)).any (fun w =>
    demand.all fun j => !possibleDominates K.actualGraph (complement K.actualGraph) w j)
  apply decide_eq_true
  change demand.length + (if extra then 1 else 0) ≤ 2 + (cap-countBits n b) + peers
  have needed:= S.branch_graph_necessary K.classBank_subset K.classBank_end_unique (hclass v)
  have extra_necessary (hex: extra = true): S.needsNewExit K.classBank (K.classWire v):= by
    obtain ⟨j,hj,yes⟩:= List.any_eq_true.mp hex
    obtain ⟨hj',hit⟩:= members_mem.mp hj
    rw [Nat.testBit_and,Bool.and_eq_true] at hit
    let w: K.Class:= ⟨j,hj'⟩
    refine ⟨K.classWire w,mem_filter.mpr ⟨hclass w,(K.branch_mask_bit w).mp hit.2⟩,
      (K.graph_bit v w).mp hit.1,?_⟩
    intro u hu dom
    obtain ⟨hu,huAdj⟩:= mem_filter.mp hu
    obtain ⟨hu,huBranch⟩:= mem_filter.mp hu
    obtain ⟨a,_,rfl⟩:= mem_image.mp hu
    have amem: a.val ∈ demand:= by
      apply members_mem.mpr
      refine ⟨a.isLt,?_⟩
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(K.graph_bit v a).mpr huAdj,(K.unbranch_mask_bit a).mpr huBranch⟩
    have fail:= List.all_eq_true.mp yes a.val amem
    have success:= (K.actual_possible_iff w a).mpr dom
    change (!possibleDominates K.actualGraph (complement K.actualGraph) w.val a.val) = true at fail
    simp [success] at fail
  have extra_le: (if extra then (1: Nat) else 0) ≤
      (if S.needsNewExit K.classBank (K.classWire v) then 1 else 0):= by
    by_cases h: extra = true
    · simp [h,extra_necessary h]
    · simp [h]
  have peerEq: peers = (S.dominated K.classBank (K.classWire v)).card :=
    K.peer_count v b K.branch_mask_bit
  rw [bcount,K.demand_count v,peerEq]
  omega
set_option maxHeartbeats 1500000 in
theorem unbranch_outside (i: Nat) (hi: n ≤ i) :
    K.unbranchMask.testBit i = false:= by
  unfold unbranchMask
  rw [maskOf_bit,decide_eq_false_iff_not]
  intro h
  obtain ⟨v,_,eq⟩:= List.mem_map.mp h
  have lt:= v.isLt
  rw [eq] at lt
  omega
set_option maxHeartbeats 1500000 in
theorem class_unbranch_unique {v w r: K.Class}
    (hv: ¬ S.Branch (K.classWire v))
    (hw: ¬ S.Branch (K.classWire w))
    (hr: ¬ S.Branch (K.classWire r))
    (hvw: K.classAdj v w) (hvr: K.classAdj v r): w = r:= by
  obtain ⟨_,vg⟩:= S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_,wg⟩:= S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  obtain ⟨_,rg⟩:= S.find_and_exit (K.classWire_raw r) hr (K.classWire_raw v) (S.adj_symm hvr)
  apply K.classWire_end_injective
  exact S.unbranch_neighbors_same_end
    (K.classWire_raw v) (K.classWire_raw w) (K.classWire_raw r) hvw hvr vg wg rg
set_option maxHeartbeats 1500000 in
theorem class_unbranch_cross {v w: K.Class}
    (hv: ¬ S.Branch (K.classWire v))
    (hw: ¬ S.Branch (K.classWire w))
    (hvw: K.classAdj v w) {a b: K.Class}
    (hva: K.classAdj v a) (hwb: K.classAdj w b): K.classAdj a b:= by
  obtain ⟨_,vg⟩:= S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_,wg⟩:= S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  exact S.unbranch_neighbors_cross (K.classWire_raw v) (K.classWire_raw w)
    hvw vg wg (K.classWire_raw a) (K.classWire_raw b) hva hwb
set_option maxHeartbeats 1500000 in
theorem passing_of_arcs {g z: Graph} (width: g.length = n)
    (outside: ∀ (v: K.Class) j,g.length ≤ j → arc g v.val j = false)
    (on: ∀ v w: K.Class,arc g v.val w.val = true → K.classAdj v w)
    (off: ∀ v w: K.Class,arc z v.val w.val = true → ¬ K.classAdj v w)
    {cap: Nat} (bound: S.excess ≤ cap) (payment: pays g z K.unbranchMask cap = true) :
    K.unbranchMask ∈ passingFast g z cap:= by
  apply passingFast_of_cap _ _ _ payment
  · intro i h
    rw [width] at h
    exact K.unbranch_outside i h
  · rw [width,K.count_branch_mask]
    exact (S.branch_count_le_excess K.classBank_end_unique).trans bound
  · intro p hp useP selected prior
    let v: K.Class:= ⟨p,width ▸ hp⟩
    have vUn:= (K.unbranch_mask_bit v).mp useP
    have idx (q: Nat) (hq: q ∈ selected): q < n :=
      width ▸ (prior q hq).2.1
    let point (q: Nat) (hq: q ∈ selected): K.Class:= ⟨q,idx q hq⟩
    have pointUn (q: Nat) (hq: q ∈ selected): ¬ S.Branch (K.classWire (point q hq)) :=
      (K.unbranch_mask_bit (point q hq)).mp (prior q hq).2.2
    have noConflict (a b: K.Class) (aUn: ¬ S.Branch (K.classWire a))
        (bUn: ¬ S.Branch (K.classWire b)): pairConflict g z a.val b.val = false:= by
      apply pairConflict_false (outside b)
      intro hab i j hi hj hai hbj
      let x: K.Class:= ⟨i,width ▸ hi⟩
      let y: K.Class:= ⟨j,width ▸ hj⟩
      have hxy:= K.class_unbranch_cross aUn bUn (on a b hab) (on a x hai) (on b y hbj)
      refine ⟨Bool.eq_false_iff.mpr (fun yes => off x y yes hxy),?_⟩
      intro eq
      have coincide: y = x:= Fin.ext eq.symm
      rw [coincide] at hxy
      exact K.not_class_loop x hxy
    apply canAdd_of_relation
    · intro q hq
      exact conflict_mask_bit_false hp
        (noConflict v (point q hq) vUn (pointUn q hq))
        (noConflict (point q hq) v (pointUn q hq) vUn)
    · intro q hq r hr hpq hpr
      exact congrArg (fun w: K.Class => w.val) (K.class_unbranch_unique vUn (pointUn q hq) (pointUn r hr)
        (on v (point q hq) hpq) (on v (point r hr) hpr))
    · intro q hq hpq r hr
      apply Bool.eq_false_iff.mpr
      intro hqr
      have eq:= K.class_unbranch_unique (pointUn q hq) vUn (pointUn r hr)
        ((K.class_adj_symm v (point q hq)).mp (on v (point q hq) hpq))
        (on (point q hq) (point r hr) hqr)
      have contradictionEq: p = r:= congrArg (fun w: K.Class => w.val) eq
      have earlier:= (prior r hr).1
      omega
end Numbered
end Group4.Fanout
namespace Target
open Group4.Fanout
open Group4.Finite (Matching Graph locate arcMasks neighborhoods arcs_testBit
  arc passingFast conflictMasks pays_relax complement)
open Finset
def table: Nat:= 190290842
def bitEdge (r c: Nat): Bool:= table.testBit (6*r+c)
def rowRange: List Nat:= List.range 5
def colRange: List Nat:= List.range 6
def range12: List Nat:= List.range 11
def matchingExtension (m: Matching) (r c: Nat): Bool :=
  !bitEdge r c && m.all (fun (p,q) => c != q && (bitEdge p c == bitEdge r q))
def matchingsFrom: Nat → Nat → Matching → List Matching
  | 0,_,m => [m]
  | k+1,r,m =>
    matchingsFrom k (r+1) m ++ colRange.flatMap (fun c =>
      if matchingExtension m r c then matchingsFrom k (r+1) (m ++ [(r,c)]) else [])
def matchings: List Matching:= matchingsFrom 5 0 []
def classes (m: Matching): List Nat :=
  let paired:= m.map (fun (i,j) => (1 <<< i) ||| (1 <<< (5+j)))
  let used:= paired.foldl (· ||| ·) 0
  paired ++ ((range12.filter (fun r => !used.testBit r)).map (fun r => 1 <<< r))
def forcedArcs (m: Matching) (label: Bool): List (Nat × Nat) :=
  let reps:= classes m
  rowRange.flatMap (fun r => colRange.filterMap (fun c =>
    if bitEdge r c == label then some (locate reps r,locate reps (5+c)) else none))
def forcedGraph (m: Matching) (label: Bool): Graph :=
  arcMasks (classes m).length (forcedArcs m label)
def possible (cap: Nat): List Matching :=
  matchings.filter fun m => !(passingFast (forcedGraph m true) (forcedGraph m false) cap).isEmpty
def compatiblePair (left right: Nat × Nat): Prop :=
  right.2 ≠ left.2 ∧ bitEdge left.1 right.2 = bitEdge right.1 left.2
def ready (lo span: Nat) (past future: Matching): Prop :=
  (∀ a ∈ future,lo ≤ a.1 ∧ a.1 < lo + span ∧ a.2 < 6 ∧ bitEdge a.1 a.2 = false) ∧
  future.Pairwise (fun a b => a.1 < b.1 ∧ compatiblePair a b) ∧
  ∀ a ∈ past,∀ b ∈ future,compatiblePair a b
theorem matchingsFrom_complete (span lo: Nat) (past future: Matching)
    (valid: ready lo span past future): past ++ future ∈ matchingsFrom span lo past:= by
  induction span generalizing lo past future with
  | zero =>
    cases future with
    | nil => simp [matchingsFrom]
    | cons a tail =>
      have needs:= valid.1 a (by simp)
      omega
  | succ span ih =>
    rcases future with _ | ⟨head,tail⟩
    · rw [matchingsFrom]
      apply List.mem_append_left
      exact ih (lo+1) past [] (by simp [ready])
    · have headSpec:= valid.1 head (by simp)
      have split:= List.pairwise_cons.mp valid.2.1
      by_cases atHead: head.1 = lo
      · rw [matchingsFrom]
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨head.2,List.mem_range.mpr headSpec.2.2.1,?_⟩
        have oldCompatible:= fun a m => valid.2.2 a m head (by simp)
        have good: matchingExtension past lo head.2 = true:= by
          simp only [matchingExtension,Bool.and_eq_true]
          refine ⟨by simpa [← atHead] using headSpec.2.2.2,?_⟩
          apply List.all_eq_true.mpr
          intro a m
          obtain ⟨ne,eq⟩:= oldCompatible a m
          simpa [Bool.and_eq_true,← atHead] using And.intro ne eq
        rw [if_pos good]
        have entry: (lo,head.2) = head:= by exact Prod.ext atHead.symm rfl
        rw [entry]
        change (past ++ ([head] ++ tail)) ∈ matchingsFrom span (lo+1) (past ++ [head])
        rw [← List.append_assoc]
        apply ih (lo+1) (past ++ [head]) tail
        refine ⟨?_,split.2,?_⟩
        · intro b hb
          have h:= valid.1 b (List.mem_cons_of_mem _ hb)
          have strict:= (split.1 b hb).1
          exact ⟨by omega,by omega,h.2.2⟩
        · intro a ma b mb
          rcases List.mem_append.mp ma with old | hit
          · exact valid.2.2 a old b (List.mem_cons_of_mem _ mb)
          · obtain rfl:= List.mem_singleton.mp hit
            exact (split.1 b mb).2
      · rw [matchingsFrom]
        apply List.mem_append_left
        apply ih (lo+1) past (head :: tail)
        refine ⟨?_,valid.2⟩
        intro b mb
        have h:= valid.1 b mb
        have bottom: lo+1 ≤ b.1:= by
          rcases List.mem_cons.mp mb with rfl | ht
          · omega
          · have strict:= (split.1 b ht).1
            omega
        exact ⟨bottom,by omega,h.2.2⟩
theorem allMatchings {pairs: Matching} (valid: ready 0 5 [] pairs): pairs ∈ matchings:= by
  simpa [matchings] using matchingsFrom_complete 5 0 [] pairs valid
def representativeIndex (m: Matching) (q: Nat): Nat :=
  (range12.find? (fun x => locate (classes m) x == q)).getD 0
def listedTogether (m: Matching) (v w: Nat): Bool :=
  v == w || m.any fun p => (v == p.1 && w == 5+p.2) || (w == p.1 && v == 5+p.2)
def classCheck (m: Matching): Bool :=
  (range12.all fun v => decide (locate (classes m) v < (classes m).length)) &&
  (range12.all fun v => range12.all fun w =>
    (locate (classes m) v == locate (classes m) w) == listedTogether m v w) &&
  ((List.range (classes m).length).all fun q =>
    decide (representativeIndex m q < 11) &&
      (locate (classes m) (representativeIndex m q) == q))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem classes_certified: matchings.all classCheck = true:= by
  decide +kernel
theorem checked {m: Matching} (hm: m ∈ matchings): classCheck m = true :=
  List.all_eq_true.mp classes_certified m hm
theorem class_index_lt {m: Matching} (hm: m ∈ matchings) {v: Nat} (hv: v < 11) :
    locate (classes m) v < (classes m).length:= by
  have h:= (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).1
  exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_range.mpr hv))
theorem class_index_eq {m: Matching} (hm: m ∈ matchings) {v w: Nat}
    (hv: v < 11) (hw: w < 11) :
    locate (classes m) v = locate (classes m) w ↔
      v = w ∨ ∃ p ∈ m,(v = p.1 ∧ w = 5+p.2) ∨ (w = p.1 ∧ v = 5+p.2):= by
  have h₁:= (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).2
  have h₂:= List.all_eq_true.mp (List.all_eq_true.mp h₁ v (List.mem_range.mpr hv)) w
    (List.mem_range.mpr hw)
  have h:= beq_iff_eq.mp h₂
  calc
    _ ↔ ((locate (classes m) v == locate (classes m) w) = true):= beq_iff_eq.symm
    _ ↔ _:= by rw [h]; simp [listedTogether,Bool.and_eq_true]
theorem representative_index_spec {m: Matching} (hm: m ∈ matchings) {q: Nat}
    (hq: q < (classes m).length) :
    representativeIndex m q < 11 ∧ locate (classes m) (representativeIndex m q) = q:= by
  have h₁:= (Bool.and_eq_true_iff.mp (checked hm)).2
  have h₂:= Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁ q (List.mem_range.mpr hq))
  exact ⟨of_decide_eq_true h₂.1,beq_iff_eq.mp h₂.2⟩
theorem forcedArcs_mem {m: Matching} {label: Bool} {a b: Nat} :
    (a,b) ∈ forcedArcs m label ↔ ∃ r < 5,∃ c < 6,bitEdge r c = label ∧
      locate (classes m) r = a ∧ locate (classes m) (5+c) = b:= by
  unfold forcedArcs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,hm⟩
    obtain ⟨c,hc,he⟩:= List.mem_filterMap.mp hm
    have rr:= List.mem_range.mp hr
    have cc:= List.mem_range.mp hc
    by_cases h: bitEdge r c = label
    · have ec: locate (classes m) r = a ∧ locate (classes m) (5+c) = b:= by
        simpa [h] using he
      exact ⟨r,rr,c,cc,h,ec.1,ec.2⟩
    · simp [h] at he
  · rintro ⟨r,hr,c,hc,h,hea,heb⟩
    refine ⟨r,List.mem_range.mpr hr,?_⟩
    exact List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc,by simp [h,hea,heb]⟩
theorem forcedGraph_length (m: Matching) (label: Bool) :
    (forcedGraph m label).length = (classes m).length:= by
  simp [forcedGraph,arcMasks]
theorem forcedGraph_outside {m: Matching} (hm: m ∈ matchings) {label i j}
    (hi: i < (classes m).length) (hj: (classes m).length ≤ j) :
    (neighborhoods (forcedGraph m label) i).testBit j = false:= by
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨⟨a,b⟩,he,side⟩:= (arcs_testBit (forcedArcs m label) hi).mp on
  obtain ⟨r,hr,c,hc,_,ea,eb⟩:= forcedArcs_mem.mp he
  rcases side with ⟨_,x⟩ | ⟨_,x⟩
  · change b = j at x
    have idx: locate (classes m) (5+c) < (classes m).length :=
      class_index_lt hm (by omega)
    rw [eb,x] at idx
    omega
  · change a = j at x
    have idx: locate (classes m) r < (classes m).length :=
      class_index_lt hm (by omega)
    rw [ea,x] at idx
    omega
theorem forcedGraph_scope {m: Matching} (hm: m ∈ matchings) {label i j}
    (on: (neighborhoods (forcedGraph m label) i).testBit j = true) :
    i < (classes m).length ∧ j < (classes m).length:= by
  have hi: i < (classes m).length:= by
    by_contra! h
    unfold neighborhoods at on
    have o:= List.getD_eq_default (forcedGraph m label) 0 (n:= i)
      (by simpa [forcedGraph_length] using h)
    rw [o,Nat.zero_testBit] at on
    contradiction
  refine ⟨hi,?_⟩
  by_contra! hj
  rw [forcedGraph_outside hm hi hj] at on
  contradiction
section EndMatching
variable {α: Type}
noncomputable def mateInEnds (left: Fin 5 → α) (right: Fin 6 → α) (r: Fin 5): Option (Fin 6):= by
  classical
  exact if h: ∃ c,left r = right c then some (Classical.choose h) else none
noncomputable def entryFromEnds (left: Fin 5 → α) (right: Fin 6 → α) (r: Fin 5): Option (Nat × Nat) :=
  (mateInEnds left right r).map fun c => (r.val,c.val)
noncomputable def matchingFromEnds (left: Fin 5 → α) (right: Fin 6 → α): Matching :=
  (List.finRange 5).filterMap (entryFromEnds left right)
theorem mate_sound {left: Fin 5 → α} {right: Fin 6 → α} {r c}
    (h: mateInEnds left right r = some c): left r = right c:= by
  unfold mateInEnds at h
  split_ifs at h with has
  · have eq:= Option.some.inj h
    rw [←eq]
    exact Classical.choose_spec has
theorem mate_complete {left: Fin 5 → α} {right: Fin 6 → α} {r c}
    (inj: Function.Injective right) (eq: left r = right c) :
    mateInEnds left right r = some c:= by
  have has: ∃ c',left r = right c':= ⟨c,eq⟩
  unfold mateInEnds
  rw [dif_pos has]
  exact congrArg some (inj ((Classical.choose_spec has).symm.trans eq))
theorem entry_sound {left: Fin 5 → α} {right: Fin 6 → α} {r p}
    (h: entryFromEnds left right r = some p) :
    ∃ c: Fin 6,p = (r.val,c.val) ∧ left r = right c:= by
  cases eq: mateInEnds left right r with
  | none => simp [entryFromEnds,eq] at h
  | some c =>
    have pe: (r.val,c.val) = p:= by simpa [entryFromEnds,eq] using h
    exact ⟨c,pe.symm,mate_sound eq⟩
theorem matching_mem_iff {left: Fin 5 → α} {right: Fin 6 → α} (inj: Function.Injective right)
    (r: Fin 5) (c: Fin 6): (r.val,c.val) ∈ matchingFromEnds left right ↔ left r = right c:= by
  constructor
  · intro h
    obtain ⟨r',_,hr⟩:= List.mem_filterMap.mp h
    obtain ⟨c',indices,eq⟩:= entry_sound hr
    have rr: r = r':= Fin.ext (congrArg Prod.fst indices)
    have cc: c = c':= Fin.ext (congrArg Prod.snd indices)
    simpa [rr,cc] using eq
  · intro h
    apply List.mem_filterMap.mpr
    refine ⟨r,by simp,?_⟩
    simp [entryFromEnds,mate_complete inj h]
theorem matching_ready {left: Fin 5 → α} {right: Fin 6 → α}
    (rowInj: Function.Injective left)
    (zero: ∀ r c,left r = right c → bitEdge r.val c.val = false)
    (cross: ∀ r r' c c',left r = right c → left r' = right c' →
      bitEdge r.val c'.val = bitEdge r'.val c.val) :
    ready 0 5 [] (matchingFromEnds left right):= by
  refine ⟨?_,?_,by simp⟩
  · intro p hp
    obtain ⟨r,_,ok⟩:= List.mem_filterMap.mp hp
    obtain ⟨c,rfl,eq⟩:= entry_sound ok
    exact ⟨Nat.zero_le _,by simpa using r.isLt,c.isLt,zero _ _ eq⟩
  · unfold matchingFromEnds
    refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_finRange 5)
    intro r r' strict p hp p' hp'
    obtain ⟨c,rfl,eq⟩:= entry_sound hp
    obtain ⟨c',rfl,eq'⟩:= entry_sound hp'
    refine ⟨strict,?_,cross _ _ _ _ eq eq'⟩
    intro same
    have hh: c' = c:= Fin.ext same
    have rr:= rowInj (eq.trans ((congrArg right hh.symm).trans eq'.symm))
    exact (ne_of_lt strict) rr
variable {N: Nat} {D: OrderedCircuit N} (S: D.Sparse)
variable {left: Fin 5 → Fin N} {right: Fin 6 → Fin N}
variable (leftInput: ∀ r,left r ∈ D.input) (rightInput: ∀ c,right c ∈ D.input)
variable (agreesPairs: ∀ r c,S.Adj (left r) (right c) ↔ bitEdge r.val c.val = true)
theorem rows_distinct :
    ∀ r r': Fin 5,r ≠ r' → ∃ c: Fin 6,bitEdge r.val c.val ≠ bitEdge r'.val c.val:= by
  decide +kernel
theorem cols_distinct :
    ∀ c c': Fin 6,c ≠ c' → ∃ r: Fin 5,bitEdge r.val c.val ≠ bitEdge r.val c'.val:= by
  decide +kernel
include leftInput agreesPairs in
theorem end_rows_injective: Function.Injective (D.endWire ∘ left):= by
  intro r r' same
  by_contra ne
  obtain ⟨c,bad⟩:= rows_distinct r r' ne
  apply bad
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c,← agreesPairs r' c]
  exact S.same_end_twins (leftInput r) (leftInput r') same (right c)
include rightInput agreesPairs in
theorem end_cols_injective: Function.Injective (D.endWire ∘ right):= by
  intro c c' same
  by_contra ne
  obtain ⟨r,bad⟩:= cols_distinct c c' ne
  apply bad
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c,← agreesPairs r c']
  have eq:= S.same_end_twins (rightInput c) (rightInput c') same (left r)
  exact ⟨fun h => S.adj_symm (eq.mp (S.adj_symm h)),
    fun h => S.adj_symm (eq.mpr (S.adj_symm h))⟩
include leftInput rightInput agreesPairs in
theorem end_match_zero (r: Fin 5) (c: Fin 6) (eq: D.endWire (left r) = D.endWire (right c)) :
    bitEdge r.val c.val = false:= by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact S.pos_distinct_ends (leftInput r) (rightInput c) ((agreesPairs r c).mpr yes) eq
include leftInput rightInput agreesPairs in
theorem end_match_cross (r r': Fin 5) (c c': Fin 6)
    (eq: D.endWire (left r) = D.endWire (right c))
    (eq': D.endWire (left r') = D.endWire (right c')) :
    bitEdge r.val c'.val = bitEdge r'.val c.val:= by
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c',← agreesPairs r' c]
  have a:= S.same_end_twins (leftInput r) (rightInput c) eq (right c')
  have b:= S.same_end_twins (leftInput r') (rightInput c') eq' (right c)
  exact ⟨fun h => b.mpr (S.adj_symm (a.mp h)),
    fun h => a.mpr (S.adj_symm (b.mp h))⟩
include leftInput rightInput agreesPairs in
theorem ends_ready: ready 0 5 [] (matchingFromEnds (D.endWire ∘ left) (D.endWire ∘ right)) :=
  matching_ready (end_rows_injective S leftInput agreesPairs)
    (end_match_zero S leftInput rightInput agreesPairs)
    (end_match_cross S leftInput rightInput agreesPairs)
include rightInput agreesPairs in
theorem end_matching_mem (r: Fin 5) (c: Fin 6) :
    (r.val,c.val) ∈ matchingFromEnds (D.endWire ∘ left) (D.endWire ∘ right) ↔
      D.endWire (left r) = D.endWire (right c) :=
  matching_mem_iff (end_cols_injective S rightInput agreesPairs) r c
end EndMatching
structure Realization {N: Nat} {D: OrderedCircuit N} (S: D.Sparse) where
  wire: Fin 11 → Fin N
  wire_input: ∀ v,wire v ∈ D.input
  table_agreement: ∀ (r: Fin 5) (c: Fin 6),
    S.Adj (wire (Fin.castAdd 6 r)) (wire (Fin.natAdd 5 c)) ↔ bitEdge r.val c.val = true
namespace Realization
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
abbrev row (r: Fin 5): Fin N:= K.wire (Fin.castAdd 6 r)
abbrev col (c: Fin 6): Fin N:= K.wire (Fin.natAdd 5 c)
noncomputable def matching: Matching :=
  matchingFromEnds (D.endWire ∘ K.row) (D.endWire ∘ K.col)
theorem matching_ready: ready 0 5 [] K.matching :=
  ends_ready S (fun r => K.wire_input _) (fun c => K.wire_input _) K.table_agreement
theorem matching_mem (r: Fin 5) (c: Fin 6) :
    (r.val,c.val) ∈ K.matching ↔ D.endWire (K.row r) = D.endWire (K.col c) :=
  end_matching_mem S (fun c => K.wire_input _) K.table_agreement r c
theorem endpoints_rows_injective: Function.Injective (D.endWire ∘ K.row) :=
  end_rows_injective S (fun r => K.wire_input _) K.table_agreement
theorem endpoints_cols_injective: Function.Injective (D.endWire ∘ K.col) :=
  end_cols_injective S (fun r => K.wire_input _) K.table_agreement
theorem matching_listed: K.matching ∈ matchings:= allMatchings K.matching_ready
theorem row_of_raw (v: Fin 11) (hv: v.val < 5) :
    v = Fin.castAdd 6 (⟨v.val,hv⟩: Fin 5):= Fin.ext rfl
theorem col_of_raw (v: Fin 11) (hv: ¬ v.val < 5) :
    v = Fin.natAdd 5 (⟨v.val-5,by have:= v.isLt; omega⟩: Fin 6):= by
  apply Fin.ext
  simp
  omega
theorem endpoints_same_raw_iff (v w: Fin 11) :
    D.endWire (K.wire v) = D.endWire (K.wire w) ↔
      v = w ∨ ∃ p ∈ K.matching,
        (v.val = p.1 ∧ w.val = 5+p.2) ∨ (w.val = p.1 ∧ v.val = 5+p.2):= by
  constructor
  · intro eq
    by_cases vR: v.val < 5 <;> by_cases wR: w.val < 5
    · left
      rw [row_of_raw v vR,row_of_raw w wR] at eq
      apply Fin.ext
      exact congrArg (fun q: Fin 5 => q.val) (K.endpoints_rows_injective eq)
    · right
      rw [row_of_raw v vR,col_of_raw w wR] at eq
      have hw:= w.isLt
      have yes:= (K.matching_mem ⟨v.val,vR⟩ ⟨w.val-5,by omega⟩).mpr eq
      exact ⟨(v.val,w.val-5),yes,Or.inl ⟨rfl,by omega⟩⟩
    · right
      rw [col_of_raw v vR,row_of_raw w wR] at eq
      have hv:= v.isLt
      have yes:= (K.matching_mem ⟨w.val,wR⟩ ⟨v.val-5,by omega⟩).mpr eq.symm
      exact ⟨(w.val,v.val-5),yes,Or.inr ⟨rfl,by omega⟩⟩
    · left
      rw [col_of_raw v vR,col_of_raw w wR] at eq
      have h: v.val - 5 = w.val - 5:= congrArg Fin.val (K.endpoints_cols_injective eq)
      exact Fin.ext (by omega)
  · rintro (rfl | ⟨p,hp,hpair⟩)
    · rfl
    · obtain ⟨_,pr,pc,_⟩:= K.matching_ready.1 p hp
      let r: Fin 5:= ⟨p.1,by simpa using pr⟩
      let c: Fin 6:= ⟨p.2,pc⟩
      have same:= (K.matching_mem r c).mp hp
      rcases hpair with ⟨rv,wv⟩ | ⟨wv,rv⟩
      · have eq1: v = Fin.castAdd 6 r:= Fin.ext rv
        have eq2: w = Fin.natAdd 5 c:= Fin.ext (by simpa [c,Nat.add_comm] using wv)
        simpa only [eq1,eq2] using same
      · have eq1: w = Fin.castAdd 6 r:= Fin.ext wv
        have eq2: v = Fin.natAdd 5 c:= Fin.ext (by simpa [c,Nat.add_comm] using rv)
        simpa only [eq1,eq2] using same.symm
theorem endpoints_class_eq (v w: Fin 11) :
    D.endWire (K.wire v) = D.endWire (K.wire w) ↔
      locate (classes K.matching) v.val = locate (classes K.matching) w.val:= by
  rw [K.endpoints_same_raw_iff,class_index_eq K.matching_listed v.isLt w.isLt]
  simp only [Fin.ext_iff]
abbrev Class:= Fin (classes K.matching).length
noncomputable def classIndex (v: Fin 11): K.Class :=
  ⟨locate (classes K.matching) v.val,class_index_lt K.matching_listed v.isLt⟩
noncomputable def classRaw (q: K.Class): Fin 11 :=
  ⟨representativeIndex K.matching q.val,
    (representative_index_spec K.matching_listed q.isLt).1⟩
theorem classIndex_raw (q: K.Class): K.classIndex (K.classRaw q) = q :=
  Fin.ext (representative_index_spec K.matching_listed q.isLt).2
theorem classRaw_end (v: Fin 11) :
    D.endWire (K.wire (K.classRaw (K.classIndex v))) = D.endWire (K.wire v):= by
  apply (K.endpoints_class_eq _ _).mpr
  exact congrArg Fin.val (K.classIndex_raw (K.classIndex v))
noncomputable def numbered: Numbered S (classes K.matching).length where
  classWire q:= K.wire (K.classRaw q)
  classWire_raw q:= K.wire_input (K.classRaw q)
  classWire_end_injective:= by
    intro p q eq
    have same:= (K.endpoints_class_eq _ _).mp eq
    have idx: K.classIndex (K.classRaw p) = K.classIndex (K.classRaw q):= Fin.ext same
    rwa [K.classIndex_raw,K.classIndex_raw] at idx
theorem class_adj_on_original (v w: Fin 11) :
    K.numbered.classAdj (K.classIndex v) (K.classIndex w) ↔
      S.Adj (K.wire v) (K.wire w):= by
  have first:= S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input v) (K.classRaw_end v)
    (K.numbered.classWire (K.classIndex w))
  have second:= S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input w) (K.classRaw_end w)
    (K.wire v)
  exact first.trans ⟨fun h => S.adj_symm (second.mp (S.adj_symm h)),
    fun h => S.adj_symm (second.mpr (S.adj_symm h))⟩
theorem graph_sample_bit (r: Fin 5) (c: Fin 6) :
    (neighborhoods K.numbered.actualGraph (K.classIndex (Fin.castAdd 6 r)).val).testBit
        (K.classIndex (Fin.natAdd 5 c)).val = bitEdge r.val c.val:= by
  apply Bool.eq_iff_iff.mpr
  rw [K.numbered.graph_bit]
  exact (K.class_adj_on_original _ _).trans (K.table_agreement r c)
theorem forced_arc_correct {label: Bool} {v w: K.Class}
    (h: (neighborhoods (forcedGraph K.matching label) v.val).testBit w.val = true) :
    (neighborhoods K.numbered.actualGraph v.val).testBit w.val = label:= by
  obtain ⟨e,he,side⟩:= (arcs_testBit (forcedArcs K.matching label) v.isLt).mp h
  rcases e with ⟨a,b⟩
  obtain ⟨r,hr,c,hc,entry,ea,eb⟩:= forcedArcs_mem.mp he
  let rr: Fin 5:= ⟨r,hr⟩
  let cc: Fin 6:= ⟨c,hc⟩
  have aidx: (K.classIndex (Fin.castAdd 6 rr)).val = a:= ea
  have bidx: (K.classIndex (Fin.natAdd 5 cc)).val = b:= eb
  have direct:= K.graph_sample_bit rr cc
  rw [aidx,bidx] at direct
  have ev: (neighborhoods K.numbered.actualGraph a).testBit b = label:= direct.trans entry
  rcases side with ⟨x,y⟩ | ⟨x,y⟩
  · change a = v.val at x
    change b = w.val at y
    rwa [x,y] at ev
  · change b = v.val at x
    change a = w.val at y
    rw [x,y] at ev
    apply Bool.eq_iff_iff.mpr
    rw [← ev,K.numbered.graph_bit,K.numbered.graph_bit]
    exact K.numbered.class_adj_symm _ _
theorem forced_passing {cap: Nat} (bound: S.excess ≤ cap) :
    K.numbered.unbranchMask ∈ passingFast (forcedGraph K.matching true) (forcedGraph K.matching false) cap:= by
  have width:= forcedGraph_length K.matching true
  have htrue: ∀ a b,arc (forcedGraph K.matching true) a b = true →
      arc K.numbered.actualGraph a b = true:= by
    intro a b h
    obtain ⟨ha,hb⟩:= forcedGraph_scope K.matching_listed h
    exact K.forced_arc_correct (v:= ⟨a,ha⟩) (w:= ⟨b,hb⟩) h
  have hfalse: ∀ a b,arc (forcedGraph K.matching false) a b = true →
      arc (complement K.numbered.actualGraph) a b = true:= by
    intro a b h
    obtain ⟨ha,hb⟩:= forcedGraph_scope K.matching_listed h
    let v: K.Class:= ⟨a,ha⟩
    let w: K.Class:= ⟨b,hb⟩
    apply (K.numbered.complement_graph_bit v w).mpr
    intro adj
    have no:= K.forced_arc_correct (v:= v) (w:= w) h
    have yes:= (K.numbered.graph_bit v w).mpr adj
    rw [no] at yes
    contradiction
  have payment:= pays_relax (width.trans K.numbered.graph_length.symm) htrue hfalse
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
  matching: Matching
  positive: Graph
  negative: Graph
  conflict: Graph
  masks: List Nat
def ProducerRow18.check (row: ProducerRow18): Bool :=
  decide (forcedGraph row.matching true = row.positive ∧
    forcedGraph row.matching false = row.negative ∧
    conflictMasks row.positive row.negative = row.conflict ∧
    (grow row.positive row.conflict row.positive.length 0 6 0).filter
      (fun u => pays row.positive row.negative u 6) = row.masks)
def ProducerRow18.cases (row: ProducerRow18): List (Matching × Nat) :=
  row.masks.map fun u => (row.matching,u)
theorem ProducerRow18.mask_mem {N: Nat} {D: OrderedCircuit N} {S: D.Sparse}
    (K: Realization S) (cap: S.excess ≤ 6) {row: ProducerRow18}
    (same: row.matching = K.matching) (checked: row.check = true) :
    K.numbered.unbranchMask ∈ row.masks:= by
  obtain ⟨positive,negative,incompat,payment⟩ :=
    of_decide_eq_true (show decide _ = true from checked)
  rw [same] at positive negative
  have hit:= K.forced_passing cap
  unfold passingFast at hit
  rwa [positive,negative,incompat,payment] at hit
def producerMaskMenu: List (Matching × List Nat):= [([(3,3)],[992]),([(3,3),(4,2)],[480]),([(3,3),(4,4)],[420,480]),([(2,2),(3,3)],[480]),([(1,0),(3,1),(4,2)],[28,140,196,136]),([(1,0),(3,3)],[480]),([(1,0),(3,3),(4,2)],[28,140,196,68,136,224,96]),([(1,0),(2,1),(4,5)],[28,44,164,40,224]),([(1,0),(2,2),(3,3)],[26,152,136,208,80,224,96]),([(1,0),(2,2),(3,5)],[26,28,144,224,160]),([(1,4),(3,3)],[480]),([(1,4),(2,2),(3,3)],[26,152,168,40,144,224,96]),([(1,4),(2,2),(3,5)],[26,28,40,224,96]),([(0,0),(3,1),(4,4)],[161,164,24,48]),([(0,0),(3,3)],[464,480]),([(0,0),(3,3),(4,4)],[193,65,129,196,68,132,24,112,80,224]),([(0,0),(2,1),(4,4)],[161,164,24,208,144]),([(0,2),(3,3)],[480]),([(0,2),(1,4),(3,1)],[25,145,161,144]),([(0,2),(1,4),(3,3)],[25,145,161,33,144,224,96]),([(0,5),(1,4),(2,1)],[25,81,97,80,224])]
def producerMasks (matching: Matching): List Nat :=
  (producerMaskMenu.lookup matching).getD []
def producerRowFromMatching (matching: Matching): ProducerRow18 :=
  let positive:= forcedGraph matching true
  let negative:= forcedGraph matching false
  ⟨matching,positive,negative,conflictMasks positive negative,producerMasks matching⟩
def rows18: List ProducerRow18:= matchings.map producerRowFromMatching
theorem roster18: matchings = rows18.map ProducerRow18.matching:= by
  simp [rows18,List.map_map,Function.comp_def,producerRowFromMatching]
def producerMasksExact (matching: Matching): Bool :=
  decide (passingFast (forcedGraph matching true) (forcedGraph matching false) 6 =
    producerMasks matching)
def producerMatchingBlock (start: Nat): List Matching :=
  (matchings.drop start).take 15
set_option maxHeartbeats 0 in
theorem producerMasksExact0: (producerMatchingBlock 0).all producerMasksExact = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem producerMasksExact15: (producerMatchingBlock 15).all producerMasksExact = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem producerMasksExact30: (producerMatchingBlock 30).all producerMasksExact = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem producerMasksExact45: (producerMatchingBlock 45).all producerMasksExact = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem producerMatchingBlocks: matchings = producerMatchingBlock 0 ++ producerMatchingBlock 15 ++ producerMatchingBlock 30 ++ producerMatchingBlock 45:= by decide +kernel
theorem producerMaskMenu_exact: matchings.all producerMasksExact = true:= by
  rw [producerMatchingBlocks]
  simp only [List.all_append,Bool.and_self,producerMasksExact0,producerMasksExact15,producerMasksExact30,producerMasksExact45]
theorem rows_checked18: rows18.all ProducerRow18.check = true:= by
  rw [rows18,List.all_map]
  apply List.all_eq_true.mpr
  intro matching member
  have result:= List.all_eq_true.mp producerMaskMenu_exact matching member
  simp only [producerMasksExact,decide_eq_true_eq] at result
  simpa [producerRowFromMatching,ProducerRow18.check,passingFast] using result
def producerCases18: List (Matching × Nat):= rows18.flatMap ProducerRow18.cases
theorem allProducerCases18 {N: Nat} {D: OrderedCircuit N} {S: D.Sparse}
    (K: Realization S) (cap: S.excess ≤ 6) :
    (K.matching,K.numbered.unbranchMask) ∈ producerCases18:= by
  have listed:= K.matching_listed
  rw [roster18] at listed
  obtain ⟨row,member,same⟩:= List.mem_map.mp listed
  have mask:= row.mask_mem K cap same (List.all_eq_true.mp rows_checked18 row member)
  apply List.mem_flatMap.mpr
  refine ⟨row,member,List.mem_map.mpr ?_⟩
  exact ⟨_,mask,by rw [same]⟩
end Target
namespace Group4.Fanout.OrderedCircuit.Sparse
open Finset
variable {N: Nat} {D: OrderedCircuit N} (S: D.Sparse)
def OnSide (_: D.Sparse) (gate vertex parent: Fin N): Prop :=
  D.isOr gate = false ∧ parent ∈ D.parents gate ∧ D.value {vertex} parent = true ∧
    ∀ other ∈ D.parents gate,other ≠ parent → D.value {vertex} other = false
theorem side_unique {g v a b: Fin N} (ha: S.OnSide g v a) (hb: S.OnSide g v b): a = b:= by
  by_contra ne
  have notB:= ha.2.2.2 b hb.2.1 (Ne.symm ne)
  exact Bool.false_ne_true (notB.symm.trans hb.2.2.1)
theorem side_of_parents {g v a b: Fin N} (hg: D.isOr g = false)
    (ha: a ∈ D.parents g) (hb: b ∈ D.parents g) (neq: a ≠ b)
    (yes: D.value {v} a = true) (no: D.value {v} b = false) :
    S.OnSide g v a:= by
  refine ⟨hg,ha,yes,?_⟩
  intro w hw hn
  rw [parent_pair_of_card ha hb neq,mem_insert,mem_singleton] at hw
  exact (hw.resolve_left hn) ▸ no
theorem pair_crosses {v w: Fin N} (hv: v ∈ D.input) (hw: w ∈ D.input) (h: S.Adj v w) :
    ∃ g a b,a ≠ b ∧ S.OnSide g v a ∧ S.OnSide g w b:= by
  obtain ⟨g,op,_,_,a,ha,b,hb,ne,vA,wA,vB,wB⟩:= S.first_meet hv hw h
  exact ⟨g,a,b,ne,S.side_of_parents op ha hb ne vA vB,
    S.side_of_parents op hb ha ne.symm wB wA⟩
theorem pin_occupies_side {u g: Fin N} (hu: u ∈ D.input) (exit: D.AndExit u g) :
    S.OnSide g u (D.endWire u):= by
  refine ⟨exit.2,D.exit_parent exit,S.own_end hu,?_⟩
  intro w hw hne
  apply Bool.eq_false_iff.mpr
  intro yes
  exact D.no_path_to_partner exit hw hne ((D.unbranch_singleton hu exit w).mp yes)
theorem pin_neighbors_cross {u v g: Fin N} (hu: u ∈ D.input) (hv: v ∈ D.input)
    (edge: S.Adj u v) (exit: D.AndExit u g) :
    ∃ parent,parent ≠ D.endWire u ∧ S.OnSide g v parent:= by
  obtain ⟨z,hz,ne⟩:= D.other_parent exit
  have zero: D.value {v} (D.endWire u) = false:= by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (S.support_not_adj hu hv yes) edge
  exact ⟨z,ne,S.side_of_parents exit.2 hz (D.exit_parent exit) ne
    (S.exit_guard hu hv edge exit hz ne) zero⟩
theorem pin_own_side_dominates {u v g: Fin N} (hu: u ∈ D.input)
    (h: S.OnSide g v (D.endWire u)) :
    ∀ w,S.Adj u w → S.Adj v w:= S.support_dominates hu h.2.2.1
theorem onSide_boundary {g v a: Fin N} (side: S.OnSide g v a) :
    g ∈ leaving D.parents (S.active v):= by
  rcases side with ⟨op,ha,active,other⟩
  have gi: g ∉ D.input:= by
    intro gi
    simp [D.inputParents _ gi] at ha
  have ne: ∃ b ∈ D.parents g,b ≠ a:= by
    have card:= D.parentsCard _ gi
    obtain ⟨b,hb⟩:= card_pos.mp (show 0 < ((D.parents g).erase a).card by
      rw [card_erase_of_mem ha,card]
      decide)
    exact ⟨b,mem_of_mem_erase hb,ne_of_mem_erase hb⟩
  obtain ⟨b,hb,bne⟩:= ne
  have off: g ∉ S.active v:= by
    intro live
    have yes:= S.active_eq.mp live
    rw [D.gateValue _ _ gi,if_neg (by simp [op]),decide_eq_true_eq] at yes
    exact Bool.false_ne_true ((other b hb bne).symm.trans (yes b hb))
  simp only [leaving,mem_filter,mem_univ,true_and]
  exact ⟨off,a,S.active_eq.mpr active,ha⟩
theorem cut_budget {v: Fin N} (hv: v ∈ D.input) (branch: Finset (Fin N))
    (eachBranch: ∀ w ∈ branch,2 ≤ D.outdeg w) (gates: Finset (Fin N))
    (counted: ∀ g ∈ gates,∃ parent,S.OnSide g v parent) :
    gates.card ≤ 1 + (S.active v ∩ branch).card + (S.excess - branch.card):= by
  apply Nat.le_trans _ (S.boundary_le_branch_excess hv branch eachBranch)
  apply card_le_card
  intro g hg
  obtain ⟨p,hp⟩:= counted g hg
  exact S.onSide_boundary hp
end Group4.Fanout.OrderedCircuit.Sparse
namespace Group4.CutCheck
structure Cut where
  posA: Nat
  posB: Nat
  negA: Nat
  negB: Nat
  pinA: Nat
  pinB: Nat
deriving DecidableEq
def flip (c: Cut): Cut :=
  ⟨c.posB,c.posA,c.negB,c.negA,c.pinB,c.pinA⟩
def aligned (v: Nat) (c: Cut): Cut :=
  if c.posA.testBit v then c else flip c
def touches (v: Nat) (c: Cut): Bool:= (c.posA ||| c.posB).testBit v
def merge (a b: Cut): Option Cut :=
  let r: Cut:= ⟨a.posA ||| b.posA,a.posB ||| b.posB,a.negA ||| b.negA,
    a.negB ||| b.negB,a.pinA ||| b.pinA,a.pinB ||| b.pinB⟩
  if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
      (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
  then none else some r
def selectEach {α: Type}: List α → List (α × List α)
  | [] => []
  | h :: t => (h,t) :: (selectEach t).map fun (x,rest) => (x,h :: rest)
def selectPairs {α: Type}: List α → List (α × α × List α)
  | [] => []
  | a :: rest =>
    (selectEach rest).map (fun (b,others) => (a,b,others)) ++
    (selectPairs rest).map (fun (b,c,others) => (b,c,a :: others))
def next (v: Nat) (cuts: List Cut): List (List Cut) :=
  let used:= cuts.filter (touches v)
  let other:= cuts.filter (fun c => !touches v c)
  (selectPairs used).filterMap fun (a,b,rest) =>
    (merge (aligned v a) (aligned v b)).map fun output => output :: (rest ++ other)
def excessAt (cap: List Nat) (cuts: List Cut) (v: Nat): Nat :=
  ((cuts.filter (touches v)).length - cap.getD v 0)
theorem selectEach_complete {α: Type} (prior after: List α) (chosen: α) :
    (chosen,prior ++ after) ∈ selectEach (prior ++ chosen :: after):= by
  induction prior with
  | nil => simp [selectEach]
  | cons a rest ih =>
    rw [List.cons_append,List.cons_append,selectEach]
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨(chosen,rest ++ after),ih,rfl⟩
theorem selectPairs_complete {α: Type} (prior between after: List α) (a b: α) :
    (a,b,prior ++ between ++ after) ∈
      selectPairs (prior ++ a :: (between ++ b :: after)):= by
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
def noLater (a b: Cut): Bool :=
  if a.posA ≠ b.posA then decide (a.posA < b.posA)
  else if a.posB ≠ b.posB then decide (a.posB < b.posB)
  else if a.negA ≠ b.negA then decide (a.negA < b.negA)
  else decide (a.negB ≤ b.negB)
def insert (x: Cut): List Cut → List Cut
  | [] => [x]
  | y :: ys => if noLater x y then x :: y :: ys else y :: insert x ys
def canonical (cuts: List Cut): List Cut :=
  cuts.foldr (fun c rest => let d:= flip c; insert (if noLater c d then c else d) rest) []
end Group4.CutCheck
namespace Group4.CutCheck
structure Model (cap: List Nat) where
  side: Nat → Nat → Bool → Bool
  opposite: ∀ gate v,side gate v false = true → side gate v true = false
  capacity: ∀ (v: Nat) (gates: List Nat),gates.Nodup →
    (∀ g ∈ gates,∃ b,side g v b = true) → gates.length ≤ cap.getD v 0
structure Paints {cap: List Nat} (M: Model cap) (c: Cut) (g: Nat) (o: Bool): Prop where
  left: ∀ v,c.posA.testBit v = true → M.side g v o = true
  right: ∀ v,c.posB.testBit v = true → M.side g v (!o) = true
  forbidsLeft: ∀ v,c.negA.testBit v = true → M.side g v o = false
  forbidsRight: ∀ v,c.negB.testBit v = true → M.side g v (!o) = false
def Bare (c: Cut): Prop:= c.pinA = 0 ∧ c.pinB = 0
def Feasible {cap: List Nat} (M: Model cap) (board: List Cut): Prop :=
  ∀ c ∈ board,Bare c ∧ ∃ code: Nat × Bool,Paints M c code.1 code.2
theorem noDouble {cap: List Nat} (M: Model cap)
    {g v: Nat} {o: Bool} (a: M.side g v o = true)
    (b: M.side g v (!o) = true): False:= by
  cases o
  · exact Bool.false_ne_true ((M.opposite g v a).symm.trans b)
  · exact Bool.false_ne_true ((M.opposite g v b).symm.trans a)
theorem paintedFlip {cap: List Nat} {M: Model cap} {g: Nat} {o: Bool}
    {c: Cut} (h: Paints M c g o): Paints M (flip c) g (!o):= by
  refine ⟨h.right,?_,h.forbidsRight,?_⟩
  · simpa [flip] using h.left
  · simpa [flip] using h.forbidsLeft
theorem paintedAlign {cap: List Nat} {M: Model cap} {g v: Nat} {o: Bool}
    {c: Cut} (h: Paints M c g o) (touch: touches v c = true) :
    ∃ color: Bool,Paints M (aligned v c) g color ∧ M.side g v color = true:= by
  rw [touches,Nat.testBit_or,Bool.or_eq_true] at touch
  by_cases yes: c.posA.testBit v = true
  · exact ⟨o,by simpa [aligned,yes] using h,h.left _ yes⟩
  · have other:= touch.resolve_left yes
    exact ⟨!o,by simpa [aligned,yes] using paintedFlip h,h.right _ other⟩
theorem bareAlign {c: Cut} (base: Bare c) (v: Nat): Bare (aligned v c):= by
  rcases base with ⟨a,b⟩
  by_cases has: c.posA.testBit v = true <;> simp [aligned,has,Bare,flip,a,b]
theorem noOverlap {p q: Nat}
    (separate: ∀ v,p.testBit v = true → q.testBit v = true → False) :
    p &&& q = 0:= by
  apply Nat.eq_of_testBit_eq
  intro v
  simp only [Nat.testBit_and,Nat.zero_testBit]
  cases hp: p.testBit v <;> cases hq: q.testBit v <;> first
  | rfl
  | exact False.elim (separate v hp hq)
theorem paintedMerge {cap: List Nat} {M: Model cap} {g: Nat} {o: Bool}
    {a b: Cut} (ha: Paints M a g o) (hb: Paints M b g o)
    (pa: Bare a) (pb: Bare b): ∃ r,merge a b = some r ∧ Bare r ∧ Paints M r g o:= by
  let r: Cut:= ⟨a.posA ||| b.posA,a.posB ||| b.posB,a.negA ||| b.negA,
    a.negB ||| b.negB,a.pinA ||| b.pinA,a.pinB ||| b.pinB⟩
  have all: Paints M r g o:= by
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
  have cross: r.posA &&& r.posB = 0:= noOverlap
    (fun v x y => noDouble M (all.left v x) (all.right v y))
  have absentA: r.posA &&& r.negA = 0:= noOverlap
    (fun v x y => Bool.false_ne_true ((all.forbidsLeft v y).symm.trans (all.left v x)))
  have absentB: r.posB &&& r.negB = 0:= noOverlap
    (fun v x y => Bool.false_ne_true ((all.forbidsRight v y).symm.trans (all.right v x)))
  refine ⟨r,?_,?_,all⟩
  · change
      (if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
        (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
      then none else some r) = some r
    simp [cross,absentA,absentB,pa.1,pa.2]
  · simp [r,Bare,pa.1,pa.2,pb.1,pb.2]
theorem insert_mem {x a: Cut} {board: List Cut}
    (h: x ∈ insert a board): x = a ∨ x ∈ board:= by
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
theorem feasible_canonical {cap: List Nat} {M: Model cap} {board: List Cut}
    (h: Feasible M board): Feasible M (canonical board):= by
  induction board with
  | nil => intro x hx; cases hx
  | cons a list ih =>
    have tail: Feasible M list:= fun c hc => h c (List.mem_cons_of_mem _ hc)
    intro c hc
    change c ∈ insert (if noLater a (flip a) then a else flip a) (canonical list) at hc
    rcases insert_mem hc with new | old
    · obtain ⟨pins,s,actual⟩:= h a List.mem_cons_self
      rw [new]
      by_cases earlier: noLater a (flip a) = true
      · simpa [earlier] using h a List.mem_cons_self
      · simp only [earlier,ite_false]
        exact ⟨⟨pins.2,pins.1⟩,⟨s.1,!s.2⟩,paintedFlip actual⟩
    · exact ih tail c old
theorem collision {α β : Type} [DecidableEq β] (f : α → β) (l : List α)
    (duplicated: ¬(l.map f).Nodup) :
    ∃ pre mid post a b,l = pre ++ a :: (mid ++ b :: post) ∧ f a = f b:= by
  induction l with
  | nil => exact False.elim (duplicated List.nodup_nil)
  | cons a old ih =>
    by_cases ha: f a ∈ old.map f
    · obtain ⟨b,inB,eq⟩:= List.mem_map.mp ha
      obtain ⟨mid,post,form⟩:= List.append_of_mem inB
      exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
    · have rest: ¬List.Nodup (old.map f):= by
        intro yes
        exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
      obtain ⟨pre,mid,post,b,c,form,eq⟩:= ih rest
      exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩
theorem stepCovers {cap: List Nat} (M: Model cap) {board: List Cut} {v: Nat}
    (possible: Feasible M board) (over: 0 < excessAt cap board v) :
    ∃ child ∈ next v board,Feasible M child:= by
  classical
  let used:= board.filter (touches v)
  let code (c: Cut): Nat × Bool :=
    if h: c ∈ board then Classical.choose (possible c h).2 else (0,false)
  have paint (c: Cut) (hc: c ∈ board): Paints M c (code c).1 (code c).2:= by
    have chosen:= Classical.choose_spec (possible c hc).2
    simpa [code,hc] using chosen
  have isOn (c: Cut) (hc: c ∈ used): ∃ o,M.side (code c).1 v o = true:= by
    have test:= List.mem_filter.mp hc
    obtain ⟨color,_,positive⟩:= paintedAlign (paint c test.1) test.2
    exact ⟨color,positive⟩
  let batch:= used.map (fun c => (code c).1)
  have duplicate: ¬batch.Nodup:= by
    intro no
    have less:= M.capacity v batch no (by
      intro g hg
      obtain ⟨c,hc,rfl⟩:= List.mem_map.mp hg
      exact isOn c hc)
    have hf: batch.length = used.length:= by simp [batch]
    change 0 < used.length - cap.getD v 0 at over
    omega
  obtain ⟨pre,mid,post,a,b,shape,same⟩:= collision (fun c => (code c).1) used duplicate
  have ha: a ∈ used:= by simp [shape]
  have hb: b ∈ used:= by simp [shape]
  have aTest:= List.mem_filter.mp ha
  have bTest:= List.mem_filter.mp hb
  obtain ⟨oa,pa,ta⟩:= paintedAlign (paint a aTest.1) aTest.2
  obtain ⟨ob,pb,tb⟩:= paintedAlign (paint b bTest.1) bTest.2
  rw [← same] at pb tb
  have color: oa = ob:= by
    cases oa <;> cases ob
    · rfl
    · exact False.elim (noDouble M (o:= false) ta tb)
    · exact False.elim (noDouble M (o:= true) ta tb)
    · rfl
  rw [← color] at pb
  obtain ⟨out,existsMerge,outZero,outPainted⟩:= paintedMerge pa pb
    (bareAlign (possible a aTest.1).1 v) (bareAlign (possible b bTest.1).1 v)
  let other:= board.filter (fun c => !touches v c)
  let tail:= pre ++ mid ++ post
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
      · have enters: c ∈ used:= by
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
def rootMask (n: Nat) (p: Nat → Bool): Nat :=
  maskOf ((List.range n).filter p)
theorem rootMask_bit {n v: Nat} {p: Nat → Bool} :
    (rootMask n p).testBit v = true ↔ v < n ∧ p v = true:= by
  simp [rootMask,maskOf_bit]
def rootEdge (graph: Graph) (a b: Nat): Bool :=
  (neighborhoods graph a).testBit b
def branchPair (graph: Graph) (u: Nat) (a b: Nat): Bool :=
  decide (a < b) && (!u.testBit a && (!u.testBit b && rootEdge graph a b))
def pairCut (a b: Nat): Cut:= ⟨1 <<< a,1 <<< b,0,0,0,0⟩
def knownZero (zeros: Graph) (a b: Nat): Bool :=
  (a == b) || rootEdge zeros a b
def pinBlocked (n: Nat) (graph zeros: Graph) (u a b: Nat): Bool :=
  (u.testBit b && decide (b ≠ a)) ||
    (List.range n).any (fun z => rootEdge graph a z && knownZero zeros b z)
def pairedPin (n: Nat) (graph: Graph) (u a: Nat): Bool :=
  (List.range n).any fun b => u.testBit b && rootEdge graph a b
def pinCut (n: Nat) (graph zeros: Graph) (u a: Nat): Cut :=
  ⟨1 <<< a,rootMask n (rootEdge graph a),rootMask n (pinBlocked n graph zeros u a),
    if pairedPin n graph u a then rootMask n (knownZero zeros a) else 0,0,0⟩
def rootCuts (n: Nat) (graph zeros: Graph) (u: Nat): List Cut :=
  ((List.range n).flatMap fun a =>
    (List.range n).filterMap fun b =>
      if branchPair graph u a b then some (pairCut a b) else none) ++
    ((List.range n).filterMap fun a =>
      if u.testBit a then some (pinCut n graph zeros u a) else none)
theorem rootCuts_cases {n u: Nat} {graph zeros: Graph} {c: Cut}
    (member: c ∈ rootCuts n graph zeros u) :
    (∃ a b: Fin n,branchPair graph u a.val b.val = true ∧ c = pairCut a.val b.val) ∨
      (∃ a: Fin n,u.testBit a.val = true ∧ c = pinCut n graph zeros u a.val):= by
  rcases List.mem_append.mp member with edge | pin
  · obtain ⟨a,ha,hit⟩:= List.mem_flatMap.mp edge
    obtain ⟨b,hb,found⟩:= List.mem_filterMap.mp hit
    have aLt: a < n:= List.mem_range.mp ha
    have bLt: b < n:= List.mem_range.mp hb
    by_cases h: branchPair graph u a b = true
    · exact Or.inl ⟨⟨a,aLt⟩,⟨b,bLt⟩,h,by simpa [h,eq_comm] using found⟩
    · simp [h] at found
  · obtain ⟨a,ha,found⟩:= List.mem_filterMap.mp pin
    have aLt: a < n:= List.mem_range.mp ha
    by_cases h: u.testBit a = true
    · exact Or.inr ⟨⟨a,aLt⟩,h,by simpa [h,eq_comm] using found⟩
    · simp [h] at found
def rootBranchCount (n u: Nat): Nat :=
  (List.range n).countP (fun w => !u.testBit w)
def rootEligible (n: Nat) (graph zeros: Graph) (u v w: Nat): Bool :=
  !u.testBit w && (List.range n).all (fun z => !rootEdge graph w z || !knownZero zeros v z)
def rootCap (n maxExcess: Nat) (graph zeros: Graph) (u v: Nat): Nat :=
  if u.testBit v then 1 else
    1 + (maxExcess - rootBranchCount n u) + (List.range n).countP (rootEligible n graph zeros u v)
def rootCaps (n maxExcess: Nat) (graph zeros: Graph) (u: Nat): List Nat :=
  (List.range n).map (rootCap n maxExcess graph zeros u)
theorem rootCaps_get {n v: Nat} (maxExcess: Nat) (graph zeros: Graph) (u: Nat) (h: v < n) :
    (rootCaps n maxExcess graph zeros u).getD v 0 = rootCap n maxExcess graph zeros u v:= by
  rw [List.getD_eq_getElem _ _ (by simpa [rootCaps] using h)]
  simp [rootCaps]
theorem count_range_mask (n: Nat) (p: Nat → Bool) :
    (List.range n).countP p = ((univ: Finset (Fin n)).filter (fun v => p v.val = true)).card:= by
  let marks:= (List.range n).filter p
  let indices:= (univ: Finset (Fin n)).filter (fun v => p v.val = true)
  have eq: marks.toFinset = indices.image Fin.val:= by
    ext j
    rw [List.mem_toFinset,mem_image]
    constructor
    · intro h
      obtain ⟨h1,h2⟩: j < n ∧ p j = true:= by simpa [marks] using h
      exact ⟨⟨j,h1⟩,by simp [indices,h2],rfl⟩
    · rintro ⟨j,h,rfl⟩
      have k: p j.val = true:= (mem_filter.mp h).2
      simp [marks,j.isLt,k]
  have unique: marks.Nodup:= (List.nodup_range (n:= n)).filter _
  calc
    (List.range n).countP p = marks.length:= by simp [marks,List.countP_eq_length_filter]
    _ = marks.toFinset.card:= (List.toFinset_card_of_nodup unique).symm
    _ = (indices.image Fin.val).card:= by rw [eq]
    _ = indices.card:= card_image_of_injective _ Fin.val_injective
section Actual
variable {N n: Nat} {D: OrderedCircuit N} (S: D.Sparse)
noncomputable def wireColor (D: OrderedCircuit N) (g p: Fin N): Bool:= by
  classical
  exact decide (∃ a ∈ D.parents g,a < p)
theorem wireColor_other {g p q: Fin N} (hp: p ∈ D.parents g)
    (hq: q ∈ D.parents g) (ne: p ≠ q): wireColor D g q = !wireColor D g p:= by
  classical
  unfold wireColor
  rw [parent_pair_of_card hp hq ne]
  by_cases less: p < q
  · have notLess: ¬ q < p:= not_lt_of_ge (le_of_lt less)
    simp [less,notLess]
  · have reverse: q < p:= lt_of_le_of_ne (le_of_not_gt less) ne.symm
    simp [less,reverse]
noncomputable def actualSide (rep: Fin n → Fin N) (g v: Nat) (b: Bool): Bool:= by
  classical
  exact if hg: g < N then
    if hv: v < n then
      decide (∃ p,S.OnSide ⟨g,hg⟩ (rep ⟨v,hv⟩) p ∧ wireColor D ⟨g,hg⟩ p = b)
    else false
  else false
theorem actualSide_iff (rep: Fin n → Fin N) (g: Fin N) (v: Fin n) (b: Bool) :
    actualSide S rep g.val v.val b = true ↔
      ∃ p,S.OnSide g (rep v) p ∧ wireColor D g p = b:= by
  simp [actualSide,g.isLt,v.isLt]
theorem actualSide_bounds (rep: Fin n → Fin N) {g v: Nat} {b: Bool}
    (h: actualSide S rep g v b = true): g < N ∧ v < n:= by
  by_cases gOk: g < N
  · by_cases vOk: v < n
    · exact ⟨gOk,vOk⟩
    · simp [actualSide,gOk,vOk] at h
  · simp [actualSide,gOk] at h
theorem actualSide_opposite (rep: Fin n → Fin N) (g v: Nat)
    (h: actualSide S rep g v false = true): actualSide S rep g v true = false:= by
  obtain ⟨gOk,vOk⟩:= actualSide_bounds S rep h
  let g': Fin N:= ⟨g,gOk⟩
  let v': Fin n:= ⟨v,vOk⟩
  obtain ⟨a,sideA,colorA⟩:= (actualSide_iff S rep g' v' false).mp h
  apply Bool.eq_false_iff.mpr
  intro both
  obtain ⟨b,sideB,colorB⟩:= (actualSide_iff S rep g' v' true).mp both
  have e:= S.side_unique sideA sideB
  rw [← e,colorA] at colorB
  contradiction
theorem unbranch_onSide_gate {v ex g p: Fin N} (vi: v ∈ D.input)
    (exit: D.AndExit v ex) (on: S.OnSide g v p): g = ex:= by
  have path:= (D.unbranch_singleton vi exit p).mp on.2.2.1
  rcases D.end_or_follow (D.end_spec v) p path with last | ⟨next,hnext⟩
  · rw [last] at on
    exact D.unique_user exit.1 on.2.1
  · have eq:= D.unique_user hnext.1 on.2.1
    have op:= on.1
    rw [eq,hnext.2] at op
    contradiction
theorem root_capacity (rep: Fin n → Fin N) (input: ∀ v,rep v ∈ D.input)
    (separate: Function.Injective (fun v => D.endWire (rep v)))
    (neighbors: ∀ a: Fin n,∃ b: Fin n,S.Adj (rep a) (rep b))
    (graph zeros: Graph) (u maxExcess: Nat)
    (edgeSpec: ∀ a b: Fin n,rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge: ∀ a b: Fin n,rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec: ∀ a: Fin n,u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound: S.excess ≤ maxExcess) (v: Fin n) (gates: Finset (Fin N))
    (counted: ∀ g ∈ gates,∃ p,S.OnSide g (rep v) p) :
    gates.card ≤ (rootCaps n maxExcess graph zeros u).getD v.val 0:= by
  classical
  rw [rootCaps_get _ _ _ _ v.isLt]
  by_cases noFork: u.testBit v.val = true
  · obtain ⟨w,adj⟩:= neighbors v
    obtain ⟨ex,hex⟩:= S.find_and_exit (input v) ((unbranchSpec v).mp noFork) (input w) adj
    have sub: gates ⊆ {ex}:= by
      intro g hg
      obtain ⟨p,hp⟩:= counted g hg
      exact Finset.mem_singleton.mpr (unbranch_onSide_gate S (input v) hex hp)
    have count:= card_le_card sub
    simpa [rootCap,noFork] using count
  · let forked:= (univ: Finset (Fin n)).filter (fun w => !u.testBit w.val = true)
    let terminal (w: Fin n):= D.endWire (rep w)
    let branch:= forked.image terminal
    have cardBranch: branch.card = rootBranchCount n u:= by
      rw [card_image_of_injective forked separate]
      exact (count_range_mask n (fun w => !u.testBit w)).symm
    have each: ∀ w ∈ branch,2 ≤ D.outdeg w:= by
      intro w hw
      obtain ⟨j,hj,rfl⟩:= mem_image.mp hw
      have off: !u.testBit j.val = true:= (mem_filter.mp hj).2
      have warm: S.Branch (rep j):= by
        by_contra no
        rw [(unbranchSpec j).mpr no] at off
        contradiction
      exact warm
    let sources:= (univ: Finset (Fin n)).filter (fun w => rootEligible n graph zeros u v.val w.val = true)
    have inclusion: S.active (rep v) ∩ branch ⊆ sources.image terminal:= by
      intro w hw
      obtain ⟨j,hj,rfl⟩:= mem_image.mp (mem_inter.mp hw).2
      have sig:= S.active_eq.mp (mem_inter.mp hw).1
      have dominates (z: Fin n) (edge: rootEdge graph j.val z.val = true) :
          (!knownZero zeros v.val z.val) = true:= by
        cases off: knownZero zeros v.val z.val
        · rfl
        exfalso
        have on:= S.support_dominates (input j) sig (rep z) (edgeSpec j z edge)
        rcases Bool.or_eq_true_iff.mp off with same | known
        · have eq: v = z:= Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (input z) (eq ▸ on)
        · exact noEdge v z known on
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by
        unfold rootEligible
        rw [Bool.and_eq_true]
        refine ⟨(mem_filter.mp hj).2,List.all_eq_true.mpr ?_⟩
        intro z hz
        let z': Fin n:= ⟨z,List.mem_range.mp hz⟩
        by_cases alt: rootEdge graph j.val z = true
        · exact Bool.or_eq_true_iff.mpr (Or.inr (dominates z' alt))
        · simp [Bool.eq_false_iff.mpr alt]⟩,rfl⟩
    have sigCount: (S.active (rep v) ∩ branch).card ≤ (List.range n).countP (rootEligible n graph zeros u v.val):= by
      exact (card_le_card inclusion).trans ((card_image_le).trans
        ((count_range_mask n (rootEligible n graph zeros u v.val)).symm.le))
    have spend:= S.cut_budget (input v) branch each gates counted
    have extra: S.excess - branch.card ≤ maxExcess - rootBranchCount n u:= by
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
variable {N n: Nat} {D: OrderedCircuit N} (S: D.Sparse)
theorem actualSide_capacity (rep: Fin n → Fin N) (cap: List Nat)
    (bound: ∀ v: Fin n,∀ gates: Finset (Fin N),
      (∀ g ∈ gates,∃ p,S.OnSide g (rep v) p) → gates.card ≤ cap.getD v.val 0)
    (v: Nat) (gates: List Nat) (unique: gates.Nodup)
    (hit: ∀ g ∈ gates,∃ b,actualSide S rep g v b = true) :
    gates.length ≤ cap.getD v 0:= by
  classical
  by_cases vOk: v < n
  · let j: Fin n:= ⟨v,vOk⟩
    have bounded (g: Nat) (hg: g ∈ gates): g < N:= by
      obtain ⟨b,hb⟩:= hit g hg
      exact (actualSide_bounds S rep hb).1
    let actual:= (univ: Finset (Fin N)).filter fun g => g.val ∈ gates
    have mapEq: actual.image Fin.val = gates.toFinset:= by
      ext k
      rw [mem_image,List.mem_toFinset]
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact (mem_filter.mp hg).2
      · intro hk
        let g: Fin N:= ⟨k,bounded k hk⟩
        exact ⟨g,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
    have count: actual.card = gates.length:= by
      rw [← List.toFinset_card_of_nodup unique,← mapEq,
        card_image_of_injective actual Fin.val_injective]
    have used:= bound j actual (by
      intro g hg
      obtain ⟨b,ok⟩:= hit g.val (mem_filter.mp hg).2
      obtain ⟨p,on,_⟩:= (actualSide_iff S rep g j b).mp ok
      exact ⟨p,on⟩)
    simpa [count,j] using used
  · cases gates with
    | nil => exact Nat.zero_le _
    | cons g gates =>
      obtain ⟨b,ok⟩:= hit g List.mem_cons_self
      exact (vOk (actualSide_bounds S rep ok).2).elim
noncomputable def numberedRootModel (rep: Fin n → Fin N) (input: ∀ v,rep v ∈ D.input)
    (separate: Function.Injective (fun v => D.endWire (rep v)))
    (neighbors: ∀ a: Fin n,∃ b: Fin n,S.Adj (rep a) (rep b))
    (graph zeros: Graph) (u maxExcess: Nat)
    (edgeSpec: ∀ a b: Fin n,rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge: ∀ a b: Fin n,rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec: ∀ a: Fin n,u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound: S.excess ≤ maxExcess): Model (rootCaps n maxExcess graph zeros u) where
  side:= actualSide S rep
  opposite:= actualSide_opposite S rep
  capacity:= actualSide_capacity S rep _
    (root_capacity S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec excessBound)
theorem oneBit_hit {a v: Nat} (h: (1 <<< a).testBit v = true): v = a:= by
  rw [one_shift_test] at h
  exact of_decide_eq_true h
theorem rootCuts_feasible (rep: Fin n → Fin N) (input: ∀ v,rep v ∈ D.input)
    (separate: Function.Injective (fun v => D.endWire (rep v)))
    (neighbors: ∀ a: Fin n,∃ b: Fin n,S.Adj (rep a) (rep b))
    (graph zeros: Graph) (u maxExcess: Nat)
    (edgeSpec: ∀ a b: Fin n,rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge: ∀ a b: Fin n,rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec: ∀ a: Fin n,u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound: S.excess ≤ maxExcess) :
    Feasible (numberedRootModel S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec
      excessBound) (rootCuts n graph zeros u):= by
  intro cut member
  rcases rootCuts_cases member with ⟨a,b,yes,rfl⟩ | ⟨a,unbranched,rfl⟩
  · have on: rootEdge graph a.val b.val = true:= by
      simp only [branchPair,Bool.and_eq_true] at yes
      exact yes.2.2.2
    obtain ⟨g,x,y,ne,hx,hy⟩:= S.pair_crosses (input a) (input b) (edgeSpec a b on)
    refine ⟨⟨rfl,rfl⟩,⟨g.val,wireColor D g x⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v vbit
      have same: v = a.val:= oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g a _).mpr ⟨x,hx,rfl⟩
    · intro v vbit
      have same: v = b.val:= oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g b _).mpr ⟨y,hy,wireColor_other hx.2.1 hy.2.1 ne⟩
    · intro v absent
      simp [pairCut] at absent
    · intro v absent
      simp [pairCut] at absent
  · obtain ⟨w,adj⟩:= neighbors a
    obtain ⟨g,exit⟩:= S.find_and_exit (input a) ((unbranchSpec a).mp unbranched) (input w) adj
    let endParent:= D.endWire (rep a)
    have own: S.OnSide g (rep a) endParent:= S.pin_occupies_side (input a) exit
    refine ⟨⟨rfl,rfl⟩,⟨g.val,wireColor D g endParent⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v vbit
      have same: v = a.val:= oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g a _).mpr ⟨endParent,own,rfl⟩
    · intro v vbit
      obtain ⟨vlt,neighbor⟩:= rootMask_bit.mp vbit
      let b: Fin n:= ⟨v,vlt⟩
      obtain ⟨p,other,on⟩:= S.pin_neighbors_cross (input a) (input b)
        (edgeSpec a b neighbor) exit
      exact (actualSide_iff S rep g b _).mpr ⟨p,on,wireColor_other own.2.1 on.2.1 other.symm⟩
    · intro v vbit
      obtain ⟨vlt,forbidden⟩:= rootMask_bit.mp vbit
      let b: Fin n:= ⟨v,vlt⟩
      apply Bool.eq_false_iff.mpr
      intro pos
      obtain ⟨p,active,color⟩:= (actualSide_iff S rep g b (wireColor D g endParent)).mp pos
      have equality: p = endParent:= by
        by_contra nonsame
        have reverse: endParent ≠ p:= fun same => nonsame same.symm
        have oth:= wireColor_other own.2.1 active.2.1 reverse
        have impossible: wireColor D g endParent = !wireColor D g endParent :=
          color.symm.trans oth
        cases eval: wireColor D g endParent <;> simp [eval] at impossible
      have onEnd: S.OnSide g (rep b) (D.endWire (rep a)):= by
        rw [equality] at active
        exact active
      unfold pinBlocked at forbidden
      rw [Bool.or_eq_true] at forbidden
      rcases forbidden with alt | alt
      · rw [Bool.and_eq_true] at alt
        have noBranch: u.testBit b.val = true:= alt.1
        have neVal: b.val ≠ a.val:= of_decide_eq_true alt.2
        obtain ⟨w',adj'⟩:= neighbors b
        obtain ⟨gb,exitb⟩:= S.find_and_exit (input b) ((unbranchSpec b).mp noBranch) (input w') adj'
        have path:= (D.unbranch_singleton (input b) exitb (D.endWire (rep a))).mp onEnd.2.2.1
        have ends:= D.paths_join_at_end (D.end_spec (rep a)).1 path
        exact neVal (congrArg Fin.val (separate ends).symm)
      · obtain ⟨w,wmem,collision⟩:= List.any_eq_true.mp alt
        let c: Fin n:= ⟨w,List.mem_range.mp wmem⟩
        rw [Bool.and_eq_true] at collision
        obtain ⟨aEdge,bAbsent⟩:= collision
        have reached:= S.pin_own_side_dominates (input a) onEnd (rep c) (edgeSpec a c aEdge)
        rcases Bool.or_eq_true_iff.mp bAbsent with same | known
        · have eq: b = c:= Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (input c) (eq ▸ reached)
        · exact noEdge b c known reached
    · intro v absent
      change (if pairedPin n graph u a.val then rootMask n (knownZero zeros a.val)
        else 0).testBit v = true at absent
      by_cases paired: pairedPin n graph u a.val = true
      · rw [if_pos paired] at absent
        obtain ⟨vlt,off⟩:= rootMask_bit.mp absent
        let c: Fin n:= ⟨v,vlt⟩
        obtain ⟨j,mem,hit⟩:= List.any_eq_true.mp paired
        let b: Fin n:= ⟨j,List.mem_range.mp mem⟩
        have edge:= edgeSpec a b (Bool.and_eq_true_iff.mp hit).2
        obtain ⟨gb,otherExit⟩:= S.find_and_exit (input b)
          ((unbranchSpec b).mp (Bool.and_eq_true_iff.mp hit).1) (input a) (S.adj_symm edge)
        have sameGate:= S.matching_exits (input a) (input b) edge exit otherExit
        subst gb
        have ends:= S.pos_distinct_ends (input a) (input b) edge
        apply Bool.eq_false_iff.mpr
        intro on
        obtain ⟨p,active,color⟩:= (actualSide_iff S rep g c _).mp on
        have otherParent: p ≠ endParent:= by
          intro eq
          rw [eq] at color
          cases val: wireColor D g endParent <;> simp [val] at color
        have memP:= active.2.1
        rw [Sparse.parents_pair (D:= D) exit otherExit ends,mem_insert,mem_singleton] at memP
        have sameParent:= memP.resolve_left otherParent
        have signal: D.value {rep c} (D.endWire (rep b)) = true:= sameParent ▸ active.2.2.1
        have adj:= S.support_dominates (input b) signal (rep a) (S.adj_symm edge)
        rcases Bool.or_eq_true_iff.mp off with same | known
        · have eq: a = c:= Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (input c) (eq ▸ adj)
        · exact noEdge a c known (S.adj_symm adj)
      · simp [paired] at absent
end Actual
end Group4.CutCheck
namespace Group4.Fanout.OrderedCircuit.Sparse
open Finset
open scoped BigOperators
variable {N: Nat} {D: OrderedCircuit N} (S: D.Sparse)
def activeExcess (x: Fin N): Nat :=
  ∑ w ∈ S.active x,(D.outdeg w - 1)
def TightBoundary (x: Fin N): Prop :=
  (leaving D.parents (S.active x)).card = 1 + S.activeExcess x
theorem edge_count (A: Finset (Fin N)) (used: ∀ w ∈ A,1 ≤ D.outdeg w) :
    (∑ g: Fin N,(D.parents g ∩ A).card) =
      (∑ w ∈ A,(D.outdeg w - 1)) + A.card:= by
  rw [← sum_uses D.parents A]
  change (∑ w ∈ A,D.outdeg w) = _
  rw [card_eq_sum_ones A,← sum_add_distrib]
  exact sum_congr rfl fun w hw => (Nat.sub_add_cancel (used w hw)).symm
def LiveInput (_shape: D.Sparse) (x: Fin N): Prop :=
  x ∈ D.input
theorem live_is_input {x: Fin N} (hx: S.LiveInput x): x ∈ D.input :=
  hx
theorem active_used {x: Fin N} (hx: S.LiveInput x) {w: Fin N}
    (hw: w ∈ S.active x): 1 ≤ D.outdeg w:= by
  have hn: w ≠ S.output:= by
    intro eq
    have on:= S.active_eq.mp hw
    rw [eq,S.singletonFalse x (S.live_is_input hx)] at on
    contradiction
  exact S.everyWireUsed w hn
theorem leaving_parent {A: Finset (Fin N)} {g: Fin N}
    (h: g ∈ leaving D.parents A): g ∉ A ∧ ∃ p ∈ A,p ∈ D.parents g:= by
  simpa only [leaving,mem_filter,mem_univ,true_and] using h
theorem tight_parent_count {x g: Fin N} (hx: S.LiveInput x)
    (t: S.TightBoundary x) (hg: g ∈ S.active x) :
    (D.parents g ∩ S.active x).card ≤ 1:= by
  classical
  by_cases eq: g = x
  · subst g
    simp [D.inputParents _ (S.live_is_input hx)]
  let A:= S.active x
  let B:= leaving D.parents A
  let f (w: Fin N):= (D.parents w ∩ A).card
  have xIn: x ∈ A:= S.active_eq.mpr (by simp [D.inputValue _ _ (S.live_is_input hx)])
  have takeA (w: Fin N) (hw: w ∈ A.erase x): 1 ≤ f w :=
    card_pos.mpr (S.active_parent (S.live_is_input hx) w (mem_of_mem_erase hw) (ne_of_mem_erase hw))
  have takeB (w: Fin N) (hw: w ∈ B): 1 ≤ f w:= by
    obtain ⟨_,p,hp,hread⟩:= leaving_parent (D:= D) hw
    exact card_pos.mpr ⟨p,mem_inter.mpr ⟨hread,hp⟩⟩
  have dis: Disjoint (A.erase x) B:= by
    rw [Finset.disjoint_left]
    intro w ha hb
    exact (leaving_parent (D:= D) hb).1 (mem_of_mem_erase ha)
  by_contra! failure
  have strict: A.card - 1 < ∑ w ∈ A.erase x,f w:= by
    have grow:= Finset.sum_lt_sum (s:= A.erase x) (f:= fun _ => 1) (g:= f)
      takeA ⟨g,mem_erase.mpr ⟨eq,hg⟩,failure⟩
    simpa [card_erase_of_mem xIn] using grow
  have bCount: B.card ≤ ∑ w ∈ B,f w:= by
    simpa using Finset.sum_le_sum (s:= B) (f:= fun _ => 1) (g:= f) takeB
  have fit:= Finset.sum_le_sum_of_subset (f:= f) (subset_univ (A.erase x ∪ B))
  rw [sum_union dis] at fit
  have total: ∑ w: Fin N,f w = S.activeExcess x + A.card :=
    edge_count A (fun w hw => S.active_used hx hw)
  have budget: B.card = 1 + S.activeExcess x:= t
  have Apos: 0 < A.card:= card_pos.mpr ⟨x,xIn⟩
  omega
theorem gate_not_input {g p: Fin N} (read: p ∈ D.parents g): g ∉ D.input:= by
  intro h
  simpa [D.inputParents _ h] using read
theorem active_or_of_tight {x g: Fin N} (hx: S.LiveInput x) (t: S.TightBoundary x)
    (gInput: g ∉ D.input) (on: g ∈ S.active x): D.isOr g = true:= by
  by_contra! hop
  have no: D.isOr g = false:= Bool.eq_false_iff.mpr hop
  have all: D.parents g ⊆ S.active x:= by
    have value:= S.active_eq.mp on
    rw [D.gateValue _ _ gInput] at value
    intro p hp
    exact S.active_eq.mpr ((by simpa [no] using value :
      ∀ q ∈ D.parents g,D.value {x} q = true) p hp)
  have one:= S.tight_parent_count hx t on
  rw [inter_eq_left.mpr all,D.parentsCard _ gInput] at one
  omega
theorem tight_onSide {x g p: Fin N} (hx: S.LiveInput x) (t: S.TightBoundary x)
    (op: D.isOr g = false) (read: p ∈ D.parents g) (active: p ∈ S.active x) :
    S.OnSide g x p:= by
  refine ⟨op,read,S.active_eq.mp active,?_⟩
  intro q hq diff
  apply Bool.eq_false_iff.mpr
  intro qon
  have inputs:= parent_pair_of_card read hq diff.symm
  have gInput:= gate_not_input read
  have on: D.value {x} g = true:= D.gate_true gInput ⟨p,read,S.active_eq.mp active⟩ (by
    intro _
    rw [inputs]
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact S.active_eq.mp active
    · have eq: w = q:= mem_singleton.mp hw
      subst w
      exact qon)
  exact Bool.false_ne_true (op.symm.trans (S.active_or_of_tight hx t gInput (S.active_eq.mpr on)))
end Group4.Fanout.OrderedCircuit.Sparse
namespace Group4.Fanout.OrderedCircuit.Sparse
open Finset
open scoped BigOperators
variable {N: Nat} {D: OrderedCircuit N} (S: D.Sparse)
def otherExcess (D: OrderedCircuit N) (T: Finset (Fin N)) (w: Fin N): Nat :=
  D.outdeg w - 1 - (if w ∈ T then 1 else 0)
theorem split_excess (A T: Finset (Fin N)) (hT: ∀ w ∈ T,2 ≤ D.outdeg w) :
    (∑ w ∈ A,(D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A,otherExcess D T w:= by
  have split (w: Fin N): (D.outdeg w - 1) =
      (if w ∈ T then 1 else 0) + otherExcess D T w:= by
    by_cases hit: w ∈ T
    · have pos:= hT w hit
      simp only [otherExcess,hit,ite_true]
      omega
    · simp [otherExcess,hit]
  simp_rw [split]
  rw [sum_add_distrib]
  simp
theorem boundary_le_active_excess {x: Fin N} (hx: x ∈ D.input) :
    (leaving D.parents (S.active x)).card ≤ 1 + S.activeExcess x:= by
  have xIn: x ∈ S.active x:= S.active_eq.mpr (by simp [D.inputValue _ _ hx])
  exact leaving_le D.parents (S.active x) xIn (S.active_parent hx)
set_option maxHeartbeats 1500000 in
theorem saturated_boundary (T allowed: Finset (Fin N)) {cap: Nat}
    (within: S.excess ≤ cap) (hT: ∀ w ∈ T,2 ≤ D.outdeg w)
    {v: Fin N} (input: v ∈ D.input)
    (limited: S.active v ∩ T ⊆ allowed)
    (enough: 1 + allowed.card + (cap - T.card) ≤ (leaving D.parents (S.active v)).card) :
    S.TightBoundary v ∧ allowed ⊆ S.active v ∧
      ∑ w ∈ S.active v,otherExcess D T w = cap - T.card:= by
  have globalSplit:= split_excess univ T hT
  rw [univ_inter] at globalSplit
  change S.excess = _ at globalSplit
  have localSplit: S.activeExcess v = (S.active v ∩ T).card +
      ∑ w ∈ S.active v,otherExcess D T w:= split_excess (S.active v) T hT
  have fees:= sum_le_sum_of_subset (f:= otherExcess D T) (subset_univ (S.active v))
  have counts:= card_le_card limited
  have boundary:= S.boundary_le_active_excess input
  have exactCount: (S.active v ∩ T).card = allowed.card:= by omega
  have equal: S.active v ∩ T = allowed:= eq_of_subset_of_card_le limited exactCount.ge
  refine ⟨by unfold TightBoundary; omega,?_,by omega⟩
  intro w hw
  rw [← equal] at hw
  exact (mem_inter.mp hw).1
theorem common_residual_branch (T X: Finset (Fin N)) {cap: Nat} (count: T.card < cap)
    (within: S.excess ≤ cap) (hT: ∀ w ∈ T,2 ≤ D.outdeg w)
    (nonempty: X.Nonempty)
    (each: ∀ v ∈ X,S.TightBoundary v ∧
      ∑ w ∈ S.active v,otherExcess D T w = cap - T.card) :
    ∃ p,2 ≤ D.outdeg p ∧ ∀ v ∈ X,p ∈ S.active v ∧ S.TightBoundary v:= by
  obtain ⟨a,ha⟩:= nonempty
  have globalSplit:= split_excess univ T hT
  rw [univ_inter] at globalSplit
  change S.excess = _ at globalSplit
  have paid: ∃ p ∈ S.active a,0 < otherExcess D T p:= by
    by_contra! none
    have zero: ∑ w ∈ S.active a,otherExcess D T w = 0 :=
      sum_eq_zero fun w hw => Nat.eq_zero_of_le_zero (none w hw)
    have:= (each a ha).2
    omega
  obtain ⟨p,_,positive⟩:= paid
  refine ⟨p,by unfold otherExcess at positive; omega,?_⟩
  intro v hv
  refine ⟨?_,(each v hv).1⟩
  by_contra absent
  have spent:= sum_le_sum_of_subset (f:= otherExcess D T)
    (subset_univ (insert p (S.active v)))
  rw [sum_insert absent,(each v hv).2] at spent
  omega
end Group4.Fanout.OrderedCircuit.Sparse
namespace Group4.Fanout.OrderedCircuit.Sparse
open Finset
open scoped BigOperators
variable {N: Nat} {D: OrderedCircuit N} (S: D.Sparse)
theorem tight_group_boundaries (X: Finset (Fin N)) (p: Fin N)
    (nonempty: X.Nonempty) (input: ∀ x ∈ X,S.LiveInput x)
    (branch: 2 ≤ D.outdeg p)
    (each: ∀ x ∈ X,p ∈ S.active x ∧ S.TightBoundary x) :
    ∃ g h,g ≠ h ∧
      (∃ a,∀ x ∈ X,S.OnSide g x a) ∧
      (∃ a,∀ x ∈ X,S.OnSide h x a):= by
  classical
  obtain ⟨seed,seedIn⟩:= nonempty
  let A: Finset (Fin N):= univ.filter fun w => ∀ x ∈ X,w ∈ S.active x
  let B:= leaving D.parents A
  let f (w: Fin N):= (D.parents w ∩ A).card
  have parts {w: Fin N} (hw: w ∈ A) (x: Fin N) (hx: x ∈ X) :
      w ∈ S.active x:= (mem_filter.mp hw).2 x hx
  have pIn: p ∈ A:= mem_filter.mpr ⟨mem_univ _,fun x hx => (each x hx).1⟩
  have f_le_one (g: Fin N): f g ≤ 1:= by
    by_contra! big
    obtain ⟨a,ha⟩:= card_pos.mp (show 0 < f g by omega)
    have others: 0 < ((D.parents g ∩ A).erase a).card:= by
      rw [card_erase_of_mem ha]
      exact Nat.sub_pos_of_lt big
    obtain ⟨b,hb⟩:= card_pos.mp others
    have hA:= mem_inter.mp ha
    have hB:= mem_inter.mp (mem_of_mem_erase hb)
    have pair:= parent_pair_of_card hA.1 hB.1 (ne_of_mem_erase hb).symm
    have gInput:= gate_not_input hA.1
    have gOn: g ∈ S.active seed:= S.active_eq.mpr (D.gate_true gInput
      ⟨a,hA.1,S.active_eq.mp (parts hA.2 seed seedIn)⟩ (by
        intro _
        rw [pair]
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact S.active_eq.mp (parts hA.2 seed seedIn)
        · have eq: w = b:= mem_singleton.mp hw
          subst w
          exact S.active_eq.mp (parts hB.2 seed seedIn)))
    have small:= S.tight_parent_count (input seed seedIn) (each seed seedIn).2 gOn
    have subsets: D.parents g ∩ A ⊆ D.parents g ∩ S.active seed:= by
      intro z hz
      exact mem_inter.mpr ⟨(mem_inter.mp hz).1,parts (mem_inter.mp hz).2 seed seedIn⟩
    exact (not_lt_of_ge ((card_le_card subsets).trans small)) big
  let least:= A.min' ⟨p,pIn⟩
  have leastIn: least ∈ A:= A.min'_mem _
  have zero: f least = 0:= by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    have fine:= mem_inter.mp hw
    have le: least ≤ w:= A.min'_le _ fine.2
    exact (not_lt_of_ge le) (D.earlier fine.1)
  have dis: Disjoint (A.erase least) B:= by
    rw [Finset.disjoint_left]
    intro w wa wb
    exact (leaving_parent (D:= D) wb).1 (mem_of_mem_erase wa)
  have sub:= subset_univ (A.erase least ∪ B)
  have sumSub: (∑ w ∈ A.erase least ∪ B,f w) = ∑ w: Fin N,f w:= by
    apply sum_subset sub
    intro w _ hn
    by_cases wIn: w ∈ A
    · have eq: w = least:= by
        by_contra different
        exact hn (mem_union_left _ (mem_erase.mpr ⟨different,wIn⟩))
      simpa [eq] using zero
    · apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro v hv
      have edge:= mem_inter.mp hv
      apply hn
      exact mem_union_right _ (by
        simpa only [B,leaving,mem_filter,mem_univ,true_and] using
          (show w ∉ A ∧ ∃ y ∈ A,y ∈ D.parents w from ⟨wIn,v,edge.2,edge.1⟩))
  have upper:= Finset.sum_le_sum (s:= A.erase least ∪ B) (f:= f) (g:= fun _ => 1)
    (fun w _ => f_le_one w)
  rw [sumSub,← card_eq_sum_ones,card_union_of_disjoint dis,card_erase_of_mem leastIn] at upper
  have expense: 1 ≤ ∑ w ∈ A,(D.outdeg w - 1):= by
    have paid:= single_le_sum (s:= A) (f:= fun v => D.outdeg v - 1) (fun _ _ => Nat.zero_le _) pIn
    omega
  have total:= edge_count A (fun w hw => S.active_used (input seed seedIn) (parts hw seed seedIn))
  change (∑ g: Fin N,f g) = _ at total
  have positive: 0 < A.card:= card_pos.mpr ⟨p,pIn⟩
  have many: 2 ≤ B.card:= by omega
  obtain ⟨g,hg⟩:= card_pos.mp (show 0 < B.card by omega)
  obtain ⟨h,hh⟩:= card_pos.mp (show 0 < (B.erase g).card by rw [card_erase_of_mem hg]; omega)
  have onSide (v: Fin N) (hv: v ∈ B) :
      ∃ a,∀ x ∈ X,S.OnSide v x a:= by
    obtain ⟨out,a,inside,read⟩:= leaving_parent (D:= D) hv
    have vInput:= gate_not_input read
    have isAnd: D.isOr v = false:= by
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
abbrev Pair:= Nat × Nat
def coalesce (board: List Cut): List (List Cut) :=
  (selectPairs board).flatMap fun (a,b,tail) =>
    [b,CutCheck.flip b].filterMap (fun v => (merge a v).map fun w => canonical (w :: tail))
def closure: Nat → List Cut → List (List Cut)
  | 0,b => [b]
  | n+1,b => b :: (coalesce b).flatMap (closure n)
structure Constraint where
  posL: Nat
  posR: Nat
  pureL: Nat
  pureR: Nat
  negL: Nat
  negR: Nat
deriving DecidableEq
def Constraint.empty: Constraint:= ⟨0,0,0,0,0,0⟩
def allows (c: Constraint) (v x: Nat): Bool :=
  (!c.posL.testBit v || x.testBit 0) && (!c.posR.testBit v || x.testBit 1) &&
  (!c.pureL.testBit v || x == 1) && (!c.pureR.testBit v || x == 2) &&
  (!c.negL.testBit v || x != 1) && (!c.negR.testBit v || x != 2)
def column (v: Nat): List Constraint → Nat → List (List Nat)
  | [],_ => [[]]
  | c :: more,k =>
    (List.range 4).flatMap fun x =>
      if allows c v x && (x==0 || k>0) then
        (column v more (if x==0 then k else k-1)).map (x :: ·)
      else []
def used: List Nat → Nat
  | [] => 0
  | x::xs => (if x==0 then 0 else 1)+used xs
def allColumns (rows: List Constraint): List (Nat × Nat) → List (List (List Nat))
  | [] => [[]]
  | vk::others => (column vk.1 rows vk.2).flatMap fun c =>
    (allColumns rows others).map (c :: ·)
def allowedArcs (arcs: List (Nat × Nat)) (cols: List (List Nat)): Bool :=
  arcs.all fun (i,j) => (cols.getD j []).zip (cols.getD i []) |>.all fun (a,b) =>
    a &&& b == a
def nonemptyRows (m: Nat) (cols: List (List Nat)): Bool :=
  (List.range m).all fun w => cols.any fun col => col.getD w 0 != 0
def completed (caps: List (Nat × Nat)) (arcs: List (Nat × Nat)) (seed: List Constraint)
    (slack: Nat): List (List (List Nat)) :=
  (List.range (slack+1)).flatMap fun extra =>
    let rows:= seed ++ List.replicate extra Constraint.empty
    (allColumns rows caps).filter (fun mat => allowedArcs arcs mat && nonemptyRows rows.length mat)
abbrev Arcs:= List (Nat × Nat)
def inheritMask (n: Nat) (arcs: Arcs) (bits: Nat): Nat :=
  bits ||| rootMask n (fun v => arcs.any fun vw => vw.1==v && bits.testBit vw.2)
def term (n: Nat) (arcs: Arcs) (c: Cut): Constraint :=
  ⟨inheritMask n arcs c.posA,inheritMask n arcs c.posB,c.posA,c.posB,c.negA,c.negB⟩
def spare (n u: Nat):= 6 - rootBranchCount n u
def actualCap (n u: Nat) (arcs: Arcs) (v: Nat) :=
  (if u.testBit v then 1 else 2 + spare n u) + arcs.countP (fun vw=>vw.1==v)
def demand (qs: List Constraint) (v: Nat):= qs.countP (fun c => (c.posL ||| c.posR).testBit v)
def decodeRow (cols: List (List Nat)) (j: Nat): Pair :=
  (rootMask cols.length (fun v => ((cols.getD v []).getD j 0).testBit 0),
   rootMask cols.length (fun v => ((cols.getD v []).getD j 0).testBit 1))
def knownRaw (m: Finite.Matching) (mask: Nat): Nat :=
  rootMask 30 fun i => mask.testBit (Finite.locate (classes m) (i/6)) ||
    mask.testBit (Finite.locate (classes m) (5+(i % 6)))
def canonicalPair (p: Pair): Pair:= (min p.1 p.2,max p.1 p.2)
def insertPair (x: Pair): List Pair → List Pair
  | [] => [x]
  | y::ys => if x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2) then x::y::ys
      else y::insertPair x ys
def sortedFamily (ps: List Pair): List Pair:= ps.foldr insertPair []
def physical (m: Finite.Matching) (cols: List (List Nat)): List Pair :=
  let rows:= (cols.head?.getD []).length
  sortedFamily ((List.range rows).map fun j =>
    let (a,b):= decodeRow cols j
    canonicalPair (knownRaw m a,knownRaw m b))
def pureCount (xs: List Nat): Nat:= xs.countP (fun x => x == 1 || x == 2)
def critical (n u: Nat) (arcs: Arcs) (cols: List (List Nat)) (v: Nat): Bool :=
  !u.testBit v && decide (actualCap n u arcs v ≤ pureCount (cols.getD v []))
def supportedSource (n u: Nat) (a: Arcs) (v s: Nat): Bool :=
  if s == n then decide (0 < spare n u) else s == v || a.contains (v,s)
def criticalGroup (n u: Nat) (arcs: Arcs) (cols: List (List Nat)) (s: Nat): List Nat :=
  (List.range n).filter fun v => critical n u arcs cols v && supportedSource n u arcs v s
def paintsGroup (vs: List Nat) (cols: List (List Nat)) (j: Nat): Bool :=
  [1,2].any fun color => vs.all fun v => (cols.getD v []).getD j 0 == color
def sharedColumns (n u: Nat) (arcs: Arcs) (cols: List (List Nat)): Bool :=
  let rows:= (cols.head?.getD []).length
  (List.range (n+1)).all fun s =>
    let vs:= criticalGroup n u arcs cols s
    vs.isEmpty || decide (∃ i: Fin rows,∃ j: Fin rows,i ≠ j ∧
      paintsGroup vs cols i.val = true ∧ paintsGroup vs cols j.val = true)
def touchGroup (n u: Nat) (arcs: Arcs) (cols: List (List Nat)) (s: Nat): List Nat :=
  (List.range n).filter fun v => (!u.testBit v &&
    decide (actualCap n u arcs v ≤ used (cols.getD v []))) && supportedSource n u arcs v s
def paintsTouch (vs: List Nat) (cols: List (List Nat)) (j: Nat) (bit: Bool): Bool :=
  vs.all fun v => ((cols.getD v []).getD j 0).testBit (if bit then 1 else 0)
def touchColumns (n u: Nat) (arcs: Arcs) (cols: List (List Nat)): Bool :=
  let rows:= (cols.head?.getD []).length
  (List.range (n+1)).all fun s =>
    let vs:= touchGroup n u arcs cols s
    vs.isEmpty || decide (∃ i: Fin rows,∃ a: Bool,∃ j: Fin rows,∃ b: Bool,
      (i ≠ j ∨ a ≠ b) ∧ paintsTouch vs cols i.val a = true ∧ paintsTouch vs cols j.val b = true)
def maskStock (n: Nat):= (List.range n).map (fun i => 2^i)
def maskRows (cols: List (List Nat)):= (List.range (cols.head?.getD []).length).map (decodeRow cols)
def maskSeeds (n: Nat) (rows: List (Nat × Nat)):= 0 :: (maskStock n ++ rows.map (fun p => p.1 &&& p.2))
def maskNeeds (n: Nat) (rows: List (Nat × Nat)) :=
  ((rows.flatMap (fun p => [p.1,p.2])).filter (fun w => !(maskSeeds n rows).contains w)).dedup
def twoLive (p: Nat × Nat): Bool:= p.1 != 0 && p.2 != 0 && (p.1 &&& p.2) == 0
def readyUnion (pool: List Nat) (w: Nat): Bool :=
  pool.any fun a => decide (a < w) && (pool.any fun b => decide (b < w) && (a ||| b) == w)
def submasksFuel: Nat → Nat → List Nat
  | 0,w => (List.range (w + 1)).filter (fun a => (a ||| w) == w)
  | _ + 1,0 => [0]
  | k + 1,w + 1 =>
    let rest:= submasksFuel k ((w + 1) / 2)
    let evens:= rest.map (2 * ·)
    if (w + 1).testBit 0 then evens ++ rest.map (fun x => 2 * x + 1) else evens
def smallWords (w: Nat): List Nat :=
  (submasksFuel 16 w).filter (fun a => decide (0 < a) && decide (a < w))
def insertParents (seeds known: List Nat) (a b: Nat): List Nat :=
  ((a :: b :: known).filter (fun x => !seeds.contains x)).dedup
def feasibleUnions (seeds: List Nat) (budget: Nat): Nat → List Nat → Bool
  | 0,known => decide (known.length ≤ budget)
  | fuel + 1,known =>
    decide (known.length ≤ budget) &&
      match known.find? (fun w => !readyUnion (seeds ++ known) w) with
      | none => true
      | some w =>
        if known.length == budget then false
        else
          let sw:= smallWords w
          if known.length + 1 == budget then
            let pool:= (seeds ++ known).filter (fun a => decide (0 < a) && decide (a < w) && ((a ||| w) == w))
            pool.any fun a => sw.any fun b =>
              (a ||| b) == w && feasibleUnions seeds budget fuel (insertParents seeds known a b)
          else
            sw.any fun a => sw.any fun b =>
              decide (a < b) && (a ||| b) == w && feasibleUnions seeds budget fuel (insertParents seeds known a b)
def massReplay (cap n: Nat) (cols: List (List Nat)): Bool :=
  let rows:= maskRows cols
  let base:= rows.length + rows.countP twoLive
  let known:= maskNeeds n rows
  decide (base + known.length ≤ cap+n) &&
    (if cap+n < base + known.length + 4 then
       feasibleUnions (maskSeeds n rows) (cap+n-base) 4 known else true)
def opportunities (n: Nat) (g z: Finite.Graph) (u: Nat): Arcs :=
  (List.range n).flatMap fun v => (List.range n).filterMap fun w =>
    if v != w && !u.testBit v && rootEligible n g z u v w then some (v,w) else none
def consistent (arcs: Arcs): Bool :=
  arcs.all fun (v,w) => !(arcs.contains (w,v)) && arcs.all (fun (x,y) => x != w || arcs.contains (v,y))
def options (m: Finite.Matching) (u: Nat): List Arcs :=
  (opportunities (classes m).length (forcedGraph m true) (forcedGraph m false) u).sublists.filter consistent
end Target.Producer
namespace ProducerOrder
abbrev Pair:= Nat × Nat
inductive Closure (history: List Nat): Nat → Prop where
  | zero: Closure history 0
  | prev {v}: v ∈ history → Closure history v
  | join {a b}: Closure history a → Closure history b → Closure history (a ||| b)
  | meet {a b}: Closure history a → Closure history b → Closure history (a &&& b)
theorem Closure.zeroAt {ws: List Nat} {w p: Nat} (g: Closure ws w)
    (empty: ∀ a ∈ ws,a.testBit p = false): w.testBit p = false:= by
  induction g with
  | zero => simp
  | prev mem => exact empty _ mem
  | join _ _ x y => simp [Nat.testBit_or,x,y]
  | meet _ _ x y => simp [Nat.testBit_and,x,y]
theorem Closure.monoAt {ws: List Nat} {w p n: Nat} (g: Closure ws w)
    (inc: ∀ a ∈ ws,a.testBit p = true → a.testBit n = true) :
    w.testBit p = true → w.testBit n = true:= by
  induction g with
  | zero => simp
  | prev mem => exact inc _ mem
  | join _ _ x y => simp only [Nat.testBit_or,Bool.or_eq_true]; exact Or.imp x y
  | meet _ _ x y => simp only [Nat.testBit_and,Bool.and_eq_true]; exact And.imp x y
inductive Generated: List Pair → List Nat → Prop where
  | nil: Generated [] []
  | gate {old s a b u v}: Generated old s → Closure s u → Closure s v →
    Generated ((a,b)::old) (((a ||| u) &&& (b ||| v))::s)
def survey (p n: Nat): List Pair → Bool × Bool
  | [] => (false,true)
  | (a,b)::more =>
    let (was,good):= survey p n more
    let possible:= was || (a.testBit p && b.testBit p)
    let keeps:= (!a.testBit p || a.testBit n) && (!b.testBit p || b.testBit n)
    (possible,good && (!possible || keeps))
theorem survey_sound {ss: List Pair} {words: List Nat} (g: Generated ss words) (p n: Nat) :
    ((survey p n ss).1 = false → ∀ w ∈ words,w.testBit p = false) ∧
    ((survey p n ss).2 = true → ∀ w ∈ words,w.testBit p = true → w.testBit n = true):= by
  induction g with
  | nil => simp
  | @gate old h a b u v g lu rv ih =>
    rcases e: survey p n old with ⟨was,good⟩
    simp only [e] at ih
    let z:= (a ||| u) &&& (b ||| v)
    have zero (notWas: was = false) (no: (a.testBit p && b.testBit p) = false) :
        z.testBit p = false:= by
      have x:= lu.zeroAt (ih.1 notWas)
      have y:= rv.zeroAt (ih.1 notWas)
      simpa [z,Nat.testBit_and,Nat.testBit_or,x,y] using no
    have mono (hg: good = true) (keepA: a.testBit p = true → a.testBit n = true)
        (keepB: b.testBit p = true → b.testBit n = true) :
        z.testBit p = true → z.testBit n = true:= by
      have x:= lu.monoAt (ih.2 hg)
      have y:= rv.monoAt (ih.2 hg)
      simp only [z,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]
      exact And.imp (Or.imp keepA x) (Or.imp keepB y)
    simp only [survey,e]
    constructor
    · intro impossible w hw
      have h0: was = false ∧ (a.testBit p && b.testBit p) = false:= by simpa using impossible
      rcases List.mem_cons.mp hw with rfl | rest
      · exact zero h0.1 h0.2
      · exact ih.1 h0.1 _ rest
    · intro ok w hw
      simp only [Bool.and_eq_true] at ok
      have good0: good = true:= ok.1
      rcases List.mem_cons.mp hw with rfl | rest
      · by_cases can: (was || (a.testBit p && b.testBit p)) = true
        · have keep:= ok.2
          simp only [can,Bool.not_true,Bool.false_or,Bool.and_eq_true] at keep
          apply mono good0
          · cases aa: a.testBit p <;> simp_all
          · cases bb: b.testBit p <;> simp_all
        · have h0: was = false ∧ (a.testBit p && b.testBit p) = false:= by simpa using can
          intro on
          have off:= zero h0.1 h0.2
          change z.testBit p = true at on
          rw [off] at on
          contradiction
      · exact ih.2 good0 _ rest
def tagCheck (rev: List Pair) (tag: Nat): Bool :=
  let p:= tag / 30
  let n:= tag % 30
  Nat.testBit 190290842 p && !Nat.testBit 190290842 n && (survey p n rev).2
end ProducerOrder
namespace ProducerWire
open Group4.Fanout
open Target ProducerOrder Finset
def bits (f: Nat → Bool): Nat → Nat
  | 0 => 0
  | n+1 => bits f n ||| (if f n then 2^n else 0)
theorem bits_test (f: Nat → Bool) (n i: Nat) :
    (bits f n).testBit i = (decide (i < n) && f i):= by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits,Nat.testBit_or,ih]
    rcases Nat.lt_trichotomy i n with h | h | h
    · have h1: i < n+1:= by omega
      have h2: n ≠ i:= by omega
      cases f n <;> simp [h,h1,h2]
    · subst i
      cases f n <;> simp
    · have h1: ¬ i < n+1:= by omega
      have h0: ¬ i < n:= by omega
      have h2: n ≠ i:= by omega
      cases f n <;> simp [h1,h0,h2]
def packed (f: Fin 5 → Fin 6 → Bool): Nat :=
  bits (fun k => f ⟨k / 6 % 5,Nat.mod_lt _ (by decide)⟩ ⟨k % 6,Nat.mod_lt _ (by decide)⟩) 30
theorem packed_or (f g: Fin 5 → Fin 6 → Bool) :
    packed (fun r c => f r c || g r c) = packed f ||| packed g:= by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [packed,Nat.testBit_or,bits_test]
  cases decide (i < 30) <;> simp
theorem packed_and (f g: Fin 5 → Fin 6 → Bool) :
    packed (fun r c => f r c && g r c) = packed f &&& packed g:= by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [packed,Nat.testBit_and,bits_test]
  cases decide (i < 30) <;> simp
theorem packed_zero: packed (fun _ _ => false) = 0:= by decide +kernel
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
def reading (w: Fin N): Nat:= packed (fun r c => D.value {K.row r,K.col c} w)
def raw (w: Fin N): Nat:= packed (fun r c => D.value {K.row r} w || D.value {K.col c} w)
theorem raw_reading (w: Fin N): raw K w ||| reading K w = reading K w:= by
  rw [raw,reading,←packed_or]
  congr 1
  funext r c
  have a: D.value {K.row r} w = true → D.value {K.row r,K.col c} w = true :=
    D.value_mono (by simp) w
  have b: D.value {K.col c} w = true → D.value {K.row r,K.col c} w = true :=
    D.value_mono (by simp) w
  cases h: D.value {K.row r} w <;> cases j: D.value {K.col c} w <;> simp_all
theorem raw_input {w: Fin N} (hw: w ∈ D.input): raw K w = reading K w:= by
  unfold raw reading
  congr 1
  funext r c
  simp [D.inputValue _ _ hw]
theorem output_raw: raw K S.output = 0:= by
  unfold raw
  convert packed_zero using 2
  funext r c
  simp [S.singletonFalse _ (K.wire_input _)]
theorem output_reading: reading K S.output = 190290842:= by
  have eqn: (fun r c => D.value {K.row r,K.col c} S.output) =
      (fun r c => bitEdge r.val c.val):= by
    funext r c
    exact Bool.eq_iff_iff.mpr (K.table_agreement r c)
  rw [reading,eqn]
  decide +kernel
noncomputable def unoriented (w: Fin N): Fin N × Fin N :=
  if h: w ∉ D.input then
    let ex:= Finset.card_eq_two.mp (D.parentsCard w h)
    (ex.choose,ex.choose_spec.choose)
  else (w,w)
theorem unoriented_parents {w: Fin N} (hw: w ∉ D.input) :
    D.parents w = {(unoriented (D:=D) w).1,(unoriented (D:=D) w).2}:= by
  simpa [unoriented,hw] using ((Finset.card_eq_two.mp (D.parentsCard w hw)).choose_spec.choose_spec).2
noncomputable def sides (w: Fin N): Fin N × Fin N :=
  let p:= unoriented (D:=D) w
  if raw K p.1 ≤ raw K p.2 then p else (p.2,p.1)
theorem sides_parents {w: Fin N} (hw: w ∉ D.input) :
    D.parents w = {(sides K w).1,(sides K w).2}:= by
  by_cases h: raw K (unoriented (D:=D) w).1 ≤ raw K (unoriented (D:=D) w).2
  · simpa [sides,h] using unoriented_parents (D:=D) hw
  · simpa [sides,h,Finset.pair_comm] using unoriented_parents (D:=D) hw
theorem sides_sorted (w: Fin N): raw K (sides K w).1 ≤ raw K (sides K w).2:= by
  by_cases h: raw K (unoriented (D:=D) w).1 ≤ raw K (unoriented (D:=D) w).2
  · simpa [sides,h] using h
  · simpa [sides,h] using le_of_not_ge h
noncomputable def pairWord (w: Fin N): Pair:= (raw K (sides K w).1,raw K (sides K w).2)
theorem op_value {w: Fin N} (hw: w ∉ D.input) (P: Finset (Fin N)) :
    D.value P w = if D.isOr w then D.value P (sides K w).1 || D.value P (sides K w).2
      else D.value P (sides K w).1 && D.value P (sides K w).2:= by
  rw [D.gateValue P w hw,sides_parents K hw]
  cases D.isOr w <;> simp
theorem reading_gate {w: Fin N} (hw: w ∉ D.input) :
    reading K w = if D.isOr w then reading K (sides K w).1 ||| reading K (sides K w).2
      else reading K (sides K w).1 &&& reading K (sides K w).2:= by
  cases form: D.isOr w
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
theorem raw_or {w: Fin N} (hw: w ∉ D.input) (isOr: D.isOr w = true) :
    raw K w = raw K (sides K w).1 ||| raw K (sides K w).2:= by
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
variable {N: Nat} {D: OrderedCircuit N} (S: D.Sparse)
def otherExcess (D: OrderedCircuit N) (T: Finset (Fin N)) (w: Fin N): Nat :=
  D.outdeg w - 1 - (if w ∈ T then 1 else 0)
theorem split_excess (A T: Finset (Fin N)) (hT: ∀ w ∈ T,2 ≤ D.outdeg w) :
    (∑ w ∈ A,(D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A,otherExcess D T w:= by
  have split (w: Fin N): (D.outdeg w - 1) =
      (if w ∈ T then 1 else 0) + otherExcess D T w:= by
    by_cases hit: w ∈ T
    · have pos:= hT w hit
      simp only [otherExcess,hit,ite_true]
      omega
    · simp [otherExcess,hit]
  simp_rw [split]
  rw [sum_add_distrib]
  simp
theorem joinsAndBoundary (T: Finset (Fin N)) {slack: Nat} (spends: S.excess ≤ T.card + slack)
    (branch: ∀ w ∈ T,2 ≤ D.outdeg w) {x: Fin N} (hx: x ∈ D.input)
    (J: Finset (Fin N)) (joins: ∀ w ∈ J,w ∈ (S.active x).erase x ∧
      2 ≤ (D.parents w ∩ S.active x).card) :
    (leaving D.parents (S.active x)).card + J.card ≤ 1 + (S.active x ∩ T).card + slack:= by
  classical
  let A:= S.active x
  let L:= leaving D.parents A
  have memL (v: Fin N): v ∈ L ↔ v ∉ A ∧ ∃ q ∈ A,q ∈ D.parents v:= by simp [L,leaving]
  have root: x ∈ A:= by simp [A,OrderedCircuit.Sparse.active,D.inputValue _ _ hx]
  have tally:= sum_le_sum (s:= (univ: Finset (Fin N)))
    (f:= fun v => (if v ∈ A.erase x then 1 else 0) + (if v ∈ J then 1 else 0) +
        (if v ∈ L then 1 else 0)) (g:= fun v => (D.parents v ∩ A).card) (by
      intro v _
      by_cases hv: v ∈ A.erase x
      · have va:= mem_of_mem_erase hv
        have notL: v ∉ L:= fun h => ((memL v).mp h).1 va
        by_cases j: v ∈ J
        · simpa [hv,j,notL] using (joins v j).2
        · have pos:= Finset.card_pos.mpr (S.active_parent hx v va (ne_of_mem_erase hv))
          simpa [hv,j,notL] using pos
      · have nj: v ∉ J:= fun j => hv (joins v j).1
        by_cases lv: v ∈ L
        · obtain ⟨a,ha,hp⟩:= ((memL v).mp lv).2
          have pos: 0 < (D.parents v ∩ A).card:= card_pos.mpr ⟨a,mem_inter.mpr ⟨hp,ha⟩⟩
          simpa [hv,nj,lv] using pos
        · simp [hv,nj,lv])
  simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem root] at tally
  rw [← sum_uses D.parents A] at tally
  change _ ≤ ∑ w ∈ A,D.outdeg w at tally
  have globalSplit:= split_excess (D:= D) univ T branch
  rw [univ_inter] at globalSplit
  change S.excess = _ at globalSplit
  have localSplit:= split_excess (D:= D) A T branch
  have fees:= sum_le_sum_of_subset (f:= otherExcess D T) (subset_univ A)
  have total: (∑ w ∈ A,D.outdeg w) ≤ A.card + (A ∩ T).card + slack:= by
    have le: (∑ w ∈ A,D.outdeg w) ≤ ∑ w ∈ A,(1 + (D.outdeg w - 1)):= by
      exact sum_le_sum (fun w _ => by omega)
    simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at le
    omega
  have nonempty: 0 < A.card:= card_pos.mpr ⟨x,root⟩
  change L.card + J.card ≤ 1 + (A ∩ T).card + slack
  omega
theorem singletonHeredity {x y a h: Fin N} (trigger: D.value {y} (D.endWire x) = true)
    (parent: a ∈ D.parents h) (isAnd: D.isOr h = false)
    (active: D.value {x} a = true): D.value {y} a = true:= by
  classical
  by_cases path: D.orPath x a
  · rcases D.end_or_follow (D.end_spec x) a path with eq | ⟨b,hb⟩
    · rwa [eq]
    · have hb':= D.unique_user hb.1 parent
      have impossible:= hb.2
      rw [← hb',isAnd] at impossible
      contradiction
  · have sup: ({x}: Finset (Fin N)) ⊆ {x,y}:= by simp
    have sup': ({y}: Finset (Fin N)) ⊆ {x,y}:= by simp
    have eq: D.value {x,y} (D.endWire x) = D.value {y} (D.endWire x):= by
      rw [D.value_mono sup' _ trigger,trigger]
    have same:= D.stable_off_end (P:= {x,y}) (Q:= {y}) (D.end_spec x)
      (fun z _ ne => by simp [ne]) eq path
    exact same ▸ D.value_mono sup _ active
end ProducerEnd
namespace ProducerWire
open Group4.Fanout
open Group4.Finite
open Target ProducerEnd
def physical (m: Matching) (b: Nat): Nat:= packed (fun r c =>
  b.testBit (locate (classes m) r.val) || b.testBit (locate (classes m) (5+c.val)))
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
theorem parent_class_value {h w: Fin N} (parent: w ∈ D.parents h) (isAnd: D.isOr h = false)
    (i: Fin 11) :
    D.value {K.wire i} w = D.value {K.numbered.classWire (K.classIndex i)} w:= by
  apply Bool.eq_iff_iff.mpr
  have ends:= K.classRaw_end i
  change D.endWire (K.numbered.classWire (K.classIndex i)) = D.endWire (K.wire i) at ends
  constructor
  · apply singletonHeredity (D:=D) (x:=K.wire i) (y:=K.numbered.classWire (K.classIndex i)) _ parent isAnd
    rw [←ends]
    exact S.own_end (K.numbered.classWire_raw _)
  · apply singletonHeredity (D:=D) (x:=K.numbered.classWire (K.classIndex i)) (y:=K.wire i) _ parent isAnd
    rw [ends]
    exact S.own_end (K.wire_input i)
theorem raw_of_mask {h w: Fin N} (parent: w ∈ D.parents h) (isAnd: D.isOr h = false)
    (b: Nat) (spec: ∀ v: K.Class,b.testBit v.val = D.value {K.numbered.classWire v} w) :
    raw K w = physical K.matching b:= by
  unfold raw physical
  apply congrArg packed
  funext r c
  have x:= (parent_class_value K parent isAnd (Fin.castAdd 6 r)).trans (spec (K.classIndex (Fin.castAdd 6 r))).symm
  have y:= (parent_class_value K parent isAnd (Fin.natAdd 5 c)).trans (spec (K.classIndex (Fin.natAdd 5 c))).symm
  exact congrArg₂ (· || ·) x y
end ProducerWire
namespace ProducerOrder
inductive Shape where
  | zero | left | right | both | either
  deriving DecidableEq
def Shape.word (a b: Nat): Shape → Nat
  | .zero => 0
  | .left => a
  | .right => b
  | .both => a &&& b
  | .either => a ||| b
def combine: Bool → Shape → Shape → Shape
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
theorem combine_word (op: Bool) (a b: Nat) (x y: Shape) :
    (combine op x y).word a b = if op then x.word a b ||| y.word a b
      else x.word a b &&& y.word a b:= by
  apply Nat.eq_of_testBit_eq
  intro i
  cases op <;> cases x <;> cases y <;>
    simp only [combine,Shape.word,Nat.testBit_and,Nat.testBit_or,ite_true,ite_false,Bool.false_eq_true,Nat.zero_testBit]
  all_goals cases a.testBit i <;> cases b.testBit i <;> decide
theorem asShape {ws: List Nat} {a b w: Nat} (raw: ∀ v ∈ ws,v = a ∨ v = b)
    (h: Closure ws w): ∃ k: Shape,w = k.word a b:= by
  induction h with
  | zero => exact ⟨.zero,rfl⟩
  | prev m => rcases raw _ m with rfl | rfl
              · exact ⟨.left,rfl⟩
              · exact ⟨.right,rfl⟩
  | join _ _ u v =>
    obtain ⟨x,rfl⟩:= u
    obtain ⟨y,rfl⟩:= v
    exact ⟨combine true x y,(combine_word true a b x y).symm⟩
  | meet _ _ u v =>
    obtain ⟨x,rfl⟩:= u
    obtain ⟨y,rfl⟩:= v
    exact ⟨combine false x y,(combine_word false a b x y).symm⟩
def small: List Nat → List Nat
  | [] => [0]
  | [a] => [0,a]
  | a::b::_ => [0,a,b,a &&& b,a ||| b]
theorem in_small {ws: List Nat} (len: ws.length ≤ 2) {w: Nat} (h: Closure ws w) :
    w ∈ small ws:= by
  rcases ws with _ | ⟨a,_ | ⟨b,tail⟩⟩
  · obtain ⟨k,hk⟩:= asShape (a:=0) (b:=0) (by simp) h
    cases k <;> simpa [small,Shape.word] using hk
  · obtain ⟨k,hk⟩:= asShape (a:=a) (b:=a) (by simp) h
    cases k <;> simp_all [small,Shape.word]
  · have tl: tail = []:= by simpa using len
    subst tail
    obtain ⟨k,rfl⟩:= asShape (a:=a) (b:=b) (by simp) h
    cases k <;> simp [small,Shape.word]
theorem Generated.length_eq {rs: List Pair} {ws: List Nat} (g: Generated rs ws) :
    ws.length = rs.length:= by induction g <;> simp_all
end ProducerOrder
namespace ProducerOrder
inductive Cert where
  | single: Nat → Cert
  | multiple: List Nat → Cert
end ProducerOrder
namespace ProducerWire
open Group4.Fanout
open Target ProducerOrder Finset
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
noncomputable def producers: Finset (Fin N) :=
  univ.filter fun w => w ∉ D.input ∧ D.isOr w = false ∧
    (raw K (sides K w).1 ≠ 0 ∨ raw K (sides K w).2 ≠ 0)
noncomputable def reverseWires: List (Fin N):= (producers K).sort (· ≥ ·)
noncomputable def chronological: List Pair:= ((reverseWires K).map (pairWord K)).reverse
theorem sides_earlier {w: Fin N} (hw: w ∉ D.input) :
    (sides K w).1 < w ∧ (sides K w).2 < w:= by
  constructor <;> apply D.earlier <;> rw [sides_parents K hw] <;> simp
theorem enriched (w: Fin N) (history: List (Fin N))
    (covers: ∀ i ∈ producers K,i ≤ w → i ∈ history) :
    ∃ x,Closure (history.map (reading K)) x ∧ reading K w = raw K w ||| x:= by
  induction w using (measure (fun v: Fin N => v.val)).wf.induction with
  | h w ih =>
    by_cases input: w ∈ D.input
    · exact ⟨0,.zero,by simp [raw_input K input]⟩
    by_cases used: w ∈ producers K
    · exact ⟨_,.prev (List.mem_map.mpr ⟨_,covers w used le_rfl,rfl⟩),(raw_reading K w).symm⟩
    let a:= (sides K w).1
    let b:= (sides K w).2
    have ea: a < w:= (sides_earlier K input).1
    have eb: b < w:= (sides_earlier K input).2
    obtain ⟨x,cx,ax⟩:= ih a ea (fun i hi hle => covers i hi (hle.trans ea.le))
    obtain ⟨y,cy,byy⟩:= ih b eb (fun i hi hle => covers i hi (hle.trans eb.le))
    cases op: D.isOr w
    · have empty: raw K a = 0 ∧ raw K b = 0:= by
        simpa [producers,input,op,a,b] using used
      have val: reading K w = x &&& y:= by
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
theorem generated_aux (ws: List (Fin N))
    (all: ∀ w ∈ ws,w ∈ producers K) (sorted: ws.Pairwise (· > ·))
    (initial: ∀ w ∈ ws,∀ j ∈ producers K,j < w → j ∈ ws) :
    Generated (ws.map (pairWord K)) (ws.map (reading K)):= by
  induction ws with
  | nil => exact .nil
  | cons w rest ih =>
    have known:= all w (by simp)
    have spec: w ∉ D.input ∧ D.isOr w = false ∧
        (raw K (sides K w).1 ≠ 0 ∨ raw K (sides K w).2 ≠ 0):= by
      simpa [producers] using known
    obtain ⟨below,ord⟩:= List.pairwise_cons.mp sorted
    have earlier (j: Fin N) (hj: j ∈ producers K) (lt: j < w): j ∈ rest:= by
      rcases List.mem_cons.mp (initial w (by simp) j hj lt) with eq | mem
      · exact (lt.ne eq).elim
      · exact mem
    have prior:= ih (fun v hv => all v (by simp [hv])) ord (fun v hv j hj hlt =>
      earlier j hj (hlt.trans (below v hv)))
    have left:= (sides_earlier K spec.1).1
    have right:= (sides_earlier K spec.1).2
    obtain ⟨x,cx,ax⟩:= enriched K (sides K w).1 rest (fun j hj hle => earlier j hj (lt_of_le_of_lt hle left))
    obtain ⟨y,cy,byy⟩:= enriched K (sides K w).2 rest (fun j hj hle => earlier j hj (lt_of_le_of_lt hle right))
    have value:= reading_gate K spec.1
    simp only [spec.2.1,Bool.false_eq_true,ite_false,ax,byy] at value
    simp only [List.map_cons,pairWord,value]
    exact Generated.gate prior cx cy
theorem generated: Generated (chronological K).reverse ((reverseWires K).map (reading K)):= by
  rw [chronological,List.reverse_reverse]
  apply generated_aux
  · intro w hw
    simpa [reverseWires] using hw
  · exact (producers K).sortedGT_sort.pairwise
  · intro w hw j hj lt
    simpa [reverseWires] using hj
theorem final_in_closure: Closure ((reverseWires K).map (reading K)) 190290842:= by
  obtain ⟨x,cx,eq⟩:= enriched K S.output (reverseWires K)
    (fun j hj _ => by simpa [reverseWires] using hj)
  rw [output_raw,output_reading,Nat.zero_or] at eq
  exact eq ▸ cx
end ProducerWire
namespace ProducerNormal
open Group4.Fanout
open Finset
variable {N: Nat} (D: OrderedCircuit N)
end ProducerNormal
namespace Target.Producer
open Group4
open CutCheck
theorem noDouble {cap: List Nat} (M: Model cap)
    {g v: Nat} {o: Bool} (a: M.side g v o = true)
    (b: M.side g v (!o) = true): False:= by
  cases o
  · exact Bool.false_ne_true ((M.opposite g v a).symm.trans b)
  · exact Bool.false_ne_true ((M.opposite g v b).symm.trans a)
theorem paintedFlip {cap: List Nat} {M: Model cap} {g: Nat} {o: Bool}
    {c: Cut} (h: Paints M c g o): Paints M (CutCheck.flip c) g (!o):= by
  refine ⟨h.right,?_,h.forbidsRight,?_⟩
  · simpa [CutCheck.flip] using h.left
  · simpa [CutCheck.flip] using h.forbidsLeft
theorem noOverlap {p q: Nat}
    (separate: ∀ v,p.testBit v = true → q.testBit v = true → False) :
    p &&& q = 0:= by
  apply Nat.eq_of_testBit_eq
  intro v
  simp only [Nat.testBit_and,Nat.zero_testBit]
  cases hp: p.testBit v <;> cases hq: q.testBit v <;> first
  | rfl
  | exact False.elim (separate v hp hq)
theorem paintedMerge {cap: List Nat} {M: Model cap} {g: Nat} {o: Bool}
    {a b: Cut} (ha: Paints M a g o) (hb: Paints M b g o)
    (pa: Bare a) (pb: Bare b): ∃ r,merge a b = some r ∧ Bare r ∧ Paints M r g o:= by
  let r: Cut:= ⟨a.posA ||| b.posA,a.posB ||| b.posB,a.negA ||| b.negA,
    a.negB ||| b.negB,a.pinA ||| b.pinA,a.pinB ||| b.pinB⟩
  have all: Paints M r g o:= by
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
  have cross: r.posA &&& r.posB = 0:= noOverlap
    (fun v x y => noDouble M (all.left v x) (all.right v y))
  have absentA: r.posA &&& r.negA = 0:= noOverlap
    (fun v x y => Bool.false_ne_true ((all.forbidsLeft v y).symm.trans (all.left v x)))
  have absentB: r.posB &&& r.negB = 0:= noOverlap
    (fun v x y => Bool.false_ne_true ((all.forbidsRight v y).symm.trans (all.right v x)))
  refine ⟨r,?_,?_,all⟩
  · change
      (if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
        (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
      then none else some r) = some r
    simp [cross,absentA,absentB,pa.1,pa.2]
  · simp [r,Bare,pa.1,pa.2,pb.1,pb.2]
theorem collision {α β : Type} [DecidableEq β] (f : α → β) (l : List α)
    (duplicated: ¬(l.map f).Nodup) :
    ∃ pre mid post a b,l = pre ++ a :: (mid ++ b :: post) ∧ f a = f b:= by
  induction l with
  | nil => exact False.elim (duplicated List.nodup_nil)
  | cons a old ih =>
    by_cases ha: f a ∈ old.map f
    · obtain ⟨b,inB,eq⟩:= List.mem_map.mp ha
      obtain ⟨mid,post,form⟩:= List.append_of_mem inB
      exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
    · have rest: ¬List.Nodup (old.map f):= by
        intro yes
        exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
      obtain ⟨pre,mid,post,b,c,form,eq⟩:= ih rest
      exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩
def Identified {cap: List Nat} (M: Model cap) (board: List Cut): Prop :=
  ∃ code: Cut → Nat × Bool,(board.map (fun c => (code c).1)).Nodup ∧
    ∀ c ∈ board,Bare c ∧ Paints M c (code c).1 (code c).2
theorem coalesce_or_distinct {cap: List Nat} {M: Model cap} {board: List Cut}
    (possible: Feasible M board): Identified M board ∨
    ∃ child ∈ coalesce board,child.length < board.length ∧ Feasible M child:= by
  classical
  let code (c: Cut): Nat × Bool :=
    if hc: c ∈ board then (possible c hc).2.choose else (0,false)
  have paint (c: Cut) (mem: c ∈ board): Paints M c (code c).1 (code c).2:= by
    simpa [code,mem] using (possible c mem).2.choose_spec
  by_cases sep: (board.map (fun c => (code c).1)).Nodup
  · exact Or.inl ⟨code,sep,fun c m => ⟨(possible c m).1,paint c m⟩⟩
  right
  obtain ⟨pre,mid,post,a,b,shape,same⟩:= collision _ _ sep
  let tail:= pre ++ mid ++ post
  have ma: a ∈ board:= by simp [shape]
  have mb: b ∈ board:= by simp [shape]
  have rest {v: Cut} (h: v ∈ tail): v ∈ board:= by simp [tail] at h; simp [shape]; tauto
  have common: ∃ z ∈ [b,CutCheck.flip b],Bare z ∧ Paints M z (code a).1 (code a).2:= by
    by_cases eq: (code a).2 = (code b).2
    · exact ⟨b,by simp,(possible b mb).1,same.symm ▸ eq.symm ▸ paint b mb⟩
    · have opp: (!(code b).2) = (code a).2:= by cases A: (code a).2 <;> cases B: (code b).2 <;> simp_all
      exact ⟨CutCheck.flip b,by simp,⟨(possible b mb).1.2,(possible b mb).1.1⟩,
        same.symm ▸ opp ▸ paintedFlip (paint b mb)⟩
  obtain ⟨z,mz,bare,pz⟩:= common
  obtain ⟨w,mer,bw,pw⟩:= paintedMerge (paint a ma) pz (possible a ma).1 bare
  refine ⟨canonical (w::tail),List.mem_flatMap.mpr ⟨(a,b,tail),?_,?_⟩,?_,?_⟩
  · rw [shape]
    exact selectPairs_complete pre mid post a b
  · apply List.mem_filterMap.mpr
    exact ⟨z,mz,by simpa [mer]⟩
  · have ins (x: Cut) (l: List Cut): (CutCheck.insert x l).length = l.length + 1:= by
      induction l with
      | nil => rfl
      | cons a l ih =>
        unfold CutCheck.insert; split <;> simp [ih]
    have can (l: List Cut): (canonical l).length = l.length:= by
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
theorem closure_identified {cap: List Nat} {M: Model cap} {board: List Cut} (p: Feasible M board)
    {fuel: Nat} (room: board.length ≤ fuel): ∃ b ∈ closure fuel board,Identified M b:= by
  induction fuel generalizing board with
  | zero =>
    have z: board = []:= List.length_eq_zero_iff.mp (by omega)
    subst board
    exact ⟨[],by simp [closure],fun c => (0,false),by simp,by simp⟩
  | succ n ih =>
    rcases coalesce_or_distinct p with distinct|⟨child,mc,smaller,g⟩
    · exact ⟨board,List.mem_cons_self,distinct⟩
    · obtain ⟨r,mr,codes⟩:= ih g (by omega)
      exact ⟨r,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,mc,mr⟩),codes⟩
end Target.Producer
namespace Target.Producer
open Group4
open CutCheck
end Target.Producer
namespace Target.Producer
open Finset
open Group4
theorem column_complete {v k: Nat} {rows: List Constraint} {xs: List Nat}
    (fit: List.Forall₂ (fun c x => x < 4 ∧ allows c v x = true) rows xs)
    (budget: used xs ≤ k): xs ∈ column v rows k:= by
  induction fit generalizing k with
  | nil => simp [column]
  | @cons c x cs xs ok tail ih =>
    simp only [used] at budget
    have has: x=0 ∨ k>0:= by by_cases eq: x = 0 <;> simp_all <;> omega
    have rest: used xs ≤ (if x==0 then k else k-1):= by by_cases eq: x = 0 <;> simp_all <;> omega
    apply List.mem_flatMap.mpr
    refine ⟨x,List.mem_range.mpr ok.1,?_⟩
    have yes: (allows c v x && (x==0 || decide (k>0))) = true:= by simpa [ok.2] using has
    simp only [yes,ite_true]
    exact List.mem_map.mpr ⟨xs,ih rest,rfl⟩
theorem columns_complete {rows: List Constraint} {caps: List (Nat × Nat)} {cs: List (List Nat)}
    (fit: List.Forall₂ (fun vk c => c ∈ column vk.1 rows vk.2) caps cs) :
    cs ∈ allColumns rows caps:= by
  induction fit with
  | nil => simp [allColumns]
  | cons ok _ ih =>
    exact List.mem_flatMap.mpr ⟨_,ok,List.mem_map.mpr ⟨_,ih,rfl⟩⟩
theorem completed_cover {caps arcs seed slack extra cs}
    (size: extra ≤ slack)
    (fits: List.Forall₂ (fun vk c => c ∈ column vk.1 (seed ++ List.replicate extra Constraint.empty) vk.2) caps cs)
    (arcsOk: allowedArcs arcs cs = true) (bits: nonemptyRows (seed.length+extra) cs = true) :
    cs ∈ completed caps arcs seed slack:= by
  apply List.mem_flatMap.mpr
  refine ⟨extra,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨columns_complete fits,?_⟩⟩
  simpa [arcsOk] using bits
end Target.Producer
namespace Target.Producer
open Group4
open CutCheck
open Target
open ProducerOrder
theorem insertPair_perm (x: Pair) (ps: List Pair): (insertPair x ps).Perm (x::ps):= by
  induction ps with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold insertPair
    split
    · exact .refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap _ _ _)
theorem sortedFamily_perm (ps: List Pair): (sortedFamily ps).Perm ps:= by
  induction ps with
  | nil => exact .refl _
  | cons x tail ih => exact (insertPair_perm x (sortedFamily tail)).trans (List.Perm.cons x ih)
open Finset
theorem mem_submasksFuel: ∀ (fuel w a: Nat),a ≤ w → a ||| w = w → a ∈ submasksFuel fuel w
  | 0,w,a,hle,hor =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),beq_iff_eq.mpr hor⟩
  | _ + 1,0,a,hle,_ => by
    have ha: a = 0:= by omega
    subst ha; simp [submasksFuel]
  | k + 1,w + 1,a,hle,hor => by
    have hdiv: (a / 2) ||| ((w + 1) / 2) = (w + 1) / 2:= by
      apply Nat.eq_of_testBit_eq; intro i
      have hi:= congrArg (fun x => x.testBit (i + 1)) hor
      rw [Nat.testBit_or,Nat.testBit_succ,Nat.testBit_succ] at hi
      rw [Nat.testBit_or]
      exact hi
    have hrec: a / 2 ∈ submasksFuel k ((w + 1) / 2) :=
      mem_submasksFuel k ((w + 1) / 2) (a / 2) (by omega) hdiv
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h0 | h1
    · have ha: a = 2 * (a / 2):= by omega
      rw [ha]
      change 2 * (a / 2) ∈ (let rest:= submasksFuel k ((w + 1) / 2); let evens:= rest.map (2 * ·); if (w + 1).testBit 0 then evens ++ rest.map (fun x => 2 * x + 1) else evens)
      dsimp only
      cases hw: (w + 1).testBit 0 with
      | true => simp only [ite_true,List.mem_append,List.mem_map]; exact Or.inl ⟨a / 2,hrec,rfl⟩
      | false => simp only [Bool.false_eq_true,ite_false,List.mem_map]; exact ⟨a / 2,hrec,rfl⟩
    · have ha0: a.testBit 0 = true:= by simp [Nat.testBit_zero,h1]
      have hw: (w + 1).testBit 0 = true:= by
        have hi:= congrArg (fun x => x.testBit 0) hor
        rw [Nat.testBit_or,ha0,Bool.true_or] at hi
        exact hi.symm
      have ha: a = 2 * (a / 2) + 1:= by omega
      rw [ha]
      change 2 * (a / 2) + 1 ∈ (let rest:= submasksFuel k ((w + 1) / 2); let evens:= rest.map (2 * ·); if (w + 1).testBit 0 then evens ++ rest.map (fun x => 2 * x + 1) else evens)
      dsimp only
      simp only [hw,ite_true,List.mem_append,List.mem_map]
      exact Or.inr ⟨a / 2,hrec,rfl⟩
theorem find?_pred {α: Type} {p: α → Bool}: ∀ {xs: List α} {x: α},xs.find? p = some x → p x = true
  | [],_,h => by cases h
  | y :: ys,x,h => by
    simp only [List.find?] at h
    cases hp: p y with
    | true => simp [hp] at h; subst h; exact hp
    | false => simp [hp] at h; exact find?_pred h
theorem feasible_sound (seeds: List Nat) (U: Finset Nat) (budget: Nat) (bound: U.card ≤ budget)
    (joins: ∀ w ∈ U,∃ a ∈ seeds.toFinset ∪ U,∃ b ∈ seeds.toFinset ∪ U,a<w ∧ b<w ∧ a ||| b = w) :
    ∀ fuel known,known.Nodup → known.toFinset ⊆ U → feasibleUnions seeds budget fuel known = true:= by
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
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      rw [← List.toFinset_card_of_nodup nd]
      exact (card_le_card sub).trans bound
    · split
      next => rfl
      next w eq =>
        have hw: w ∈ known:= List.mem_of_find?_eq_some eq
        have hnot: readyUnion (seeds ++ known) w = false:= by
          have hp:= find?_pred eq
          cases hr: readyUnion (seeds ++ known) w <;> simp [hr] at hp ⊢
        obtain ⟨a,ma,b,mb,la,lb,val⟩:= joins w (sub (List.mem_toFinset.mpr hw))
        have hne: a ≠ b:= by intro h; subst h; rw [Nat.or_self] at val; omega
        have hpos_a: 0 < a:= by
          by_contra h
          have h0: a = 0:= by omega
          rw [h0,Nat.zero_or] at val; omega
        have hpos_b: 0 < b:= by
          by_contra h
          have h0: b = 0:= by omega
          have hz: a ||| 0 = a:= Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or,Nat.zero_testBit]
          rw [h0,hz] at val; omega
        have hba_val: b ||| a = w:= by
          rw [← val]; exact Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or,Bool.or_comm]
        have aw: a ||| w = w:= by rw [← val,← Nat.or_assoc,Nat.or_self]
        have bw: b ||| w = w:= by rw [← val,Nat.or_left_comm b a b,Nat.or_self]
        have sa: a ∈ smallWords w :=
          List.mem_filter.mpr ⟨mem_submasksFuel 16 w a (by omega) aw,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpos_a,decide_eq_true la⟩⟩
        have sb: b ∈ smallWords w :=
          List.mem_filter.mpr ⟨mem_submasksFuel 16 w b (by omega) bw,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpos_b,decide_eq_true lb⟩⟩
        have hsub_ins: ∀ x y,x ∈ seeds.toFinset ∪ U → y ∈ seeds.toFinset ∪ U → (insertParents seeds known x y).toFinset ⊆ U:= by
          intro x y hx hy z hz
          obtain ⟨mem,off⟩:= List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hz))
          have notSeed: z ∉ seeds.toFinset:= by
            intro on
            have yes:= List.contains_iff_mem.mpr (List.mem_toFinset.mp on)
            change (!seeds.contains z) = true at off
            rw [yes] at off; contradiction
          rcases List.mem_cons.mp mem with e | rest
          · exact e ▸ (mem_union.mp hx).resolve_left (e ▸ notSeed)
          rcases List.mem_cons.mp rest with e | rem
          · exact e ▸ (mem_union.mp hy).resolve_left (e ▸ notSeed)
          · exact sub (List.mem_toFinset.mpr rem)
        cases hfull: (known.length == budget) with
        | true =>
          have hlen: known.length = budget:= beq_iff_eq.mp hfull
          have hcard: U.card ≤ known.toFinset.card:= by rw [List.toFinset_card_of_nodup nd,hlen]; exact bound
          have heqU: known.toFinset = U:= Finset.eq_of_subset_of_card_le sub hcard
          have ha_p: a ∈ seeds ++ known:= by
            rw [← heqU] at ma
            rcases mem_union.mp ma with h1 | h2
            · exact List.mem_append_left _ (List.mem_toFinset.mp h1)
            · exact List.mem_append_right _ (List.mem_toFinset.mp h2)
          have hb_p: b ∈ seeds ++ known:= by
            rw [← heqU] at mb
            rcases mem_union.mp mb with h1 | h2
            · exact List.mem_append_left _ (List.mem_toFinset.mp h1)
            · exact List.mem_append_right _ (List.mem_toFinset.mp h2)
          have hru: readyUnion (seeds ++ known) w = true:= by
            unfold readyUnion
            exact List.any_eq_true.mpr ⟨a,ha_p,Bool.and_eq_true_iff.mpr ⟨decide_eq_true la,
              List.any_eq_true.mpr ⟨b,hb_p,Bool.and_eq_true_iff.mpr ⟨decide_eq_true lb,beq_iff_eq.mpr val⟩⟩⟩⟩
          rw [hru] at hnot; contradiction
        | false =>
          simp only [Bool.false_eq_true,ite_false]
          cases hone: (known.length + 1 == budget) with
          | true =>
            simp only [ite_true]
            have hlen1: known.length + 1 = budget:= beq_iff_eq.mp hone
            have hor: a ∈ seeds ++ known ∨ b ∈ seeds ++ known:= by
              by_cases ha_in: a ∈ seeds ++ known
              · exact Or.inl ha_in
              by_cases hb_in: b ∈ seeds ++ known
              · exact Or.inr hb_in
              exfalso
              have haU: a ∈ U:= (mem_union.mp ma).resolve_left (fun hs => ha_in (List.mem_append_left _ (List.mem_toFinset.mp hs)))
              have hbU: b ∈ U:= (mem_union.mp mb).resolve_left (fun hs => hb_in (List.mem_append_left _ (List.mem_toFinset.mp hs)))
              have haK: a ∉ known.toFinset:= fun hk => ha_in (List.mem_append_right _ (List.mem_toFinset.mp hk))
              have hbK: b ∉ known.toFinset:= fun hk => hb_in (List.mem_append_right _ (List.mem_toFinset.mp hk))
              have hna: a ∉ insert b known.toFinset:= by
                intro hm; rcases Finset.mem_insert.mp hm with rfl | hk
                · exact hne rfl
                · exact haK hk
              have hct:= card_le_card (insert_subset haU (insert_subset hbU sub))
              rw [card_insert_of_notMem hna,card_insert_of_notMem hbK,List.toFinset_card_of_nodup nd] at hct
              omega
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
variable {N: Nat} {D: OrderedCircuit N} (S: D.Sparse)
def RawTouch (x g: Fin N): Prop :=
  D.isOr g = false ∧ ∃ p ∈ D.parents g,D.value {x} p = true
theorem rawGate {x g: Fin N} (hit: RawTouch (D:=D) x g): g ∉ D.input:= by
  intro inp
  obtain ⟨_,p,mem,_⟩:= hit
  simp [D.inputParents g inp] at mem
theorem countsRaw (T: Finset (Fin N)) {slack: Nat} (sat: S.excess ≤ T.card + slack)
    (forks: ∀ t ∈ T,2 ≤ D.outdeg t) {x: Fin N} (inp: x ∈ D.input) (gates: Finset (Fin N))
    (hit: ∀ g ∈ gates,RawTouch (D:=D) x g) :
    gates.card ≤ 1+(S.active x ∩ T).card + slack:= by
  classical
  let A:= S.active x
  let J:= gates ∩ A
  let L:= leaving D.parents A
  have meets (g: Fin N) (mem: g ∈ J) :
      g ∈ (S.active x).erase x ∧ 2 ≤ (D.parents g ∩ S.active x).card:= by
    obtain ⟨mg,inside⟩:= mem_inter.mp mem
    have h:= hit g mg
    have notInput:= rawGate h
    have neq: g ≠ x:= fun eq => notInput (eq ▸ inp)
    have on:= S.active_eq.mp inside
    rw [D.gateValue _ _ notInput] at on
    have all: D.parents g ⊆ S.active x:= by
      simp [h.1] at on
      intro p mp
      exact S.active_eq.mpr (on p mp)
    exact ⟨mem_erase.mpr ⟨neq,inside⟩,by rw [Finset.inter_eq_left.mpr all,D.parentsCard _ notInput]⟩
  have budget:= joinsAndBoundary S T sat forks inp J meets
  have leaves: gates \ A ⊆ L:= by
    intro g mg
    obtain ⟨atG,off⟩:= mem_sdiff.mp mg
    obtain ⟨_,p,mp,on⟩:= hit g atG
    simpa [L,leaving] using (show g ∉ A ∧ ∃ p ∈ A,p ∈ D.parents g from ⟨off,p,S.active_eq.mpr on,mp⟩)
  have less:= card_le_card leaves
  have total:= Finset.card_sdiff_add_card_inter gates A
  change L.card + (gates ∩ A).card ≤ _ at budget
  omega
theorem unbranchRaw {x g w: Fin N} (inp: x ∈ D.input) (exit: D.AndExit x w)
    (hit: RawTouch (D:=D) x g): g=w:= by
  obtain ⟨op,p,mp,on⟩:= hit
  have path:= (D.unbranch_singleton inp exit p).mp on
  rcases D.end_or_follow (D.end_spec x) p path with last|⟨q,mq⟩
  · rw [last] at mp
    exact D.unique_user exit.1 mp
  · have eq:= D.unique_user mq.1 mp
    rw [eq,mq.2] at op
    contradiction
theorem countsUnbranch {x w: Fin N} (inp: x ∈ D.input) (exit: D.AndExit x w)
    (gs: Finset (Fin N)) (h: ∀ g ∈ gs,RawTouch (D:=D) x g): gs.card ≤ 1:= by
  have sub: gs ⊆ {w}:= by intro g mem; simpa using unbranchRaw inp exit (h g mem)
  simpa using Finset.card_le_card sub
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset ProducerEnd
variable {N: Nat} {D: OrderedCircuit N} (S: D.Sparse)
def Trigger (x y: Fin N): Prop:= D.value {x} (D.endWire y)=true
theorem activeAfter {x: Fin N} (inp: x ∈ D.input) (w: Fin N) (on: w ∈ S.active x) :
    D.orPath x w ∨ D.endWire x ≤ w:= by
  induction w using (measure (fun y: Fin N => y.val)).wf.induction with
  | h w ih =>
    by_cases eq: w=x
    · exact Or.inl (eq ▸ .refl)
    obtain ⟨p,mem⟩:= S.active_parent inp w on eq
    obtain ⟨mp,act⟩:= mem_inter.mp mem
    rcases ih p (D.earlier mp) act with path | le
    · rcases D.end_or_follow (D.end_spec x) p path with eqEnd|⟨g,hg⟩
      · exact Or.inr (eqEnd ▸ (D.earlier mp).le)
      · exact Or.inl (path.tail ((D.unique_user hg.1 mp) ▸ hg))
    · exact Or.inr (le.trans (D.earlier mp).le)
include S in
theorem triggerOrder {x y: Fin N} (inp: x ∈ D.input)
    (on: Trigger (D:=D) x y): D.endWire x ≤ D.endWire y:= by
  rcases activeAfter S inp _ (S.active_eq.mpr on) with path|le
  · exact le_of_eq (D.paths_join_at_end path (D.end_spec y).1)
  · exact le
theorem triggerTrans {x y z: Fin N} (xy: Trigger (D:=D) x y) (yz: Trigger (D:=D) y z) :
    Trigger (D:=D) x z:= by
  by_cases path: D.orPath y (D.endWire z)
  · have eq:= D.paths_join_at_end path (D.end_spec z).1
    simpa [Trigger,←eq] using xy
  · have xp: ({x}: Finset (Fin N)) ⊆ {x,y}:= by simp
    have yp: ({y}: Finset (Fin N)) ⊆ {x,y}:= by simp
    have agree: D.value {x,y} (D.endWire y) = D.value {x} (D.endWire y) :=
      (D.value_mono xp _ xy).trans xy.symm
    have eq:= D.stable_off_end (P:={x,y}) (Q:={x}) (D.end_spec y)
      (fun v _ ne => by simp [ne]) agree path
    exact eq.symm.trans (D.value_mono yp _ yz)
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target
theorem chance {n g z u v w} :
    (v,w) ∈ opportunities n g z u ↔ v<n ∧ w<n ∧ v ≠ w ∧ u.testBit v=false ∧
      rootEligible n g z u v w = true:= by
  simp only [opportunities,List.mem_flatMap,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨a,ha,b,hb,entry⟩
    split at entry
    next hit =>
      obtain ⟨rfl,rfl⟩: a=v ∧ b=w:= by simpa using entry
      have good:= hit
      simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at good
      exact ⟨ha,hb,good.1.1,good.1.2,good.2⟩
    next => contradiction
  · rintro ⟨ha,hb,ne,un,eligible⟩
    exact ⟨v,ha,w,hb,by simp [ne,un,eligible]⟩
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
abbrev BranchClass (a: K.Class):= S.Branch (K.numbered.classWire a)
abbrev Activate (a b: K.Class):= Trigger (D:=D) (K.numbered.classWire a) (K.numbered.classWire b)
theorem branching {v: K.Class}: K.numbered.unbranchMask.testBit v.val = false ↔ BranchClass K v:= by
  classical
  have bit:= K.numbered.unbranch_mask_bit v
  cases h: K.numbered.unbranchMask.testBit v.val <;> simp_all [BranchClass]
theorem eligible {a b: K.Class} (branch: BranchClass K b) (act: Activate K a b) :
    rootEligible (classes K.matching).length (forcedGraph K.matching true) (forcedGraph K.matching false)
      K.numbered.unbranchMask a.val b.val = true:= by
  have un: (!K.numbered.unbranchMask.testBit b.val) = true:= by
    simp [(branching K).mpr branch]
  apply Bool.and_eq_true_iff.mpr ⟨un,List.all_eq_true.mpr ?_⟩
  intro j mem
  let t: K.Class:= ⟨j,List.mem_range.mp mem⟩
  by_cases on: rootEdge (forcedGraph K.matching true) b.val j=true
  · have edge:= (K.numbered.graph_bit b t).mp (K.forced_arc_correct (w:=t) on)
    have dom: K.numbered.classAdj a t :=
      S.support_dominates (K.numbered.classWire_raw b) act _ edge
    have ne: a.val ≠ j:= by
      intro h
      have eq: a=t:= Fin.ext h
      exact S.not_loop (K.numbered.classWire_raw a) (eq ▸ dom)
    have off: rootEdge (forcedGraph K.matching false) a.val j = false:= by
      apply Bool.eq_false_iff.mpr
      intro z
      have h:= K.forced_arc_correct (label:=false) (v:=a) (w:=t) z
      rw [(K.numbered.graph_bit a t).mpr dom] at h
      contradiction
    simp [on,knownZero,ne,off]
  · simp [on]
noncomputable def actualArcs: Arcs:= by
  classical
  let n:= (classes K.matching).length
  exact (opportunities n (forcedGraph K.matching true) (forcedGraph K.matching false) K.numbered.unbranchMask).filter fun (v,w) =>
    if vi: v<n then if wi: w<n then decide (Activate K ⟨v,vi⟩ ⟨w,wi⟩) else false else false
theorem actual_arc {a b: K.Class}: (a.val,b.val) ∈ actualArcs K ↔
    a≠b ∧ BranchClass K a ∧ BranchClass K b ∧ Activate K a b:= by
  classical
  simp only [actualArcs,List.mem_filter,chance,dif_pos a.isLt,dif_pos b.isLt,decide_eq_true_eq]
  have ua:= K.numbered.unbranch_mask_bit a
  have ub:= K.numbered.unbranch_mask_bit b
  constructor
  · rintro ⟨⟨_,_,ne,un,el⟩,active⟩
    have notB:= (Bool.and_eq_true_iff.mp el).1
    exact ⟨fun eq => ne (congrArg Fin.val eq),(branching K).mp un,(branching K).mp (by simpa using notB),active⟩
  · rintro ⟨ne,ba,bb,act⟩
    exact ⟨⟨a.isLt,b.isLt,fun eq => ne (Fin.ext eq),(branching K).mpr ba,eligible K bb act⟩,act⟩
theorem actual_bounds {v w: Nat} (h: (v,w) ∈ actualArcs K) :
    v < (classes K.matching).length ∧ w < (classes K.matching).length:= by
  obtain ⟨ch,_⟩:= List.mem_filter.mp h
  have bounds:= chance.mp ch
  exact ⟨bounds.1,bounds.2.1⟩
theorem actual_option: actualArcs K ∈ options K.matching K.numbered.unbranchMask:= by
  classical
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_sublists.mpr (List.filter_sublist ..)
  · apply List.all_eq_true.mpr
    rintro ⟨v,w⟩ edge
    obtain ⟨vb,wb⟩:= actual_bounds K edge
    let a: K.Class:= ⟨v,vb⟩
    let b: K.Class:= ⟨w,wb⟩
    obtain ⟨ne,ba,bb,act⟩:= (actual_arc K (a:=a) (b:=b)).mp edge
    have slt {x y: K.Class} (h: Activate K x y) (diff: x ≠ y) :
        D.endWire (K.numbered.classWire x) < D.endWire (K.numbered.classWire y) :=
      lt_of_le_of_ne (triggerOrder S (K.numbered.classWire_raw x) h)
        (fun eq => diff (K.numbered.classWire_end_injective eq))
    apply Bool.and_eq_true_iff.mpr
    constructor
    · simp only [Bool.not_eq_true',Bool.eq_false_iff]
      intro mem
      obtain ⟨_,_,_,other⟩:= (actual_arc K (a:=b) (b:=a)).mp (List.contains_iff_mem.mp mem)
      exact (not_lt_of_ge (slt act ne).le) (slt other ne.symm)
    · apply List.all_eq_true.mpr
      rintro ⟨x,y⟩ elem
      by_cases eq: x=w
      · subst x
        obtain ⟨_,yb⟩:= actual_bounds K elem
        let c: K.Class:= ⟨y,yb⟩
        obtain ⟨diff,_,bc,second⟩:= (actual_arc K (a:=b) (b:=c)).mp elem
        have neq: a ≠ c:= by
          intro e
          exact (ne_of_lt ((slt act ne).trans (slt second diff))) (congrArg (fun t: K.Class => D.endWire (K.numbered.classWire t)) e)
        have secondHit:= (actual_arc K (a:=a) (b:=c)).mpr ⟨neq,ba,bc,triggerTrans act second⟩
        simpa using (List.contains_iff_mem.mpr secondHit)
      · simp [eq]
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
noncomputable def forkClasses: Finset K.Class:= by classical exact univ.filter (BranchClass K)
noncomputable def exits: Finset (Fin N):= (forkClasses K).image (D.endWire ∘ K.numbered.classWire)
theorem allExits {t: Fin N} (m: t ∈ exits K): 2 ≤ D.outdeg t:= by
  classical
  obtain ⟨v,vt,rfl⟩:= mem_image.mp m
  exact (mem_filter.mp vt).2
theorem exits_card (bound: S.excess ≤ 6): 6 ≤ (exits K).card + spare (classes K.matching).length K.numbered.unbranchMask:= by
  classical
  let n:= (classes K.matching).length
  let p (i: Nat):= !K.numbered.unbranchMask.testBit i
  let marks:= (List.range n).filter p
  have eq: marks.toFinset = (forkClasses K).image Fin.val:= by
    ext i
    constructor
    · intro h
      have inR:= List.mem_filter.mp (List.mem_toFinset.mp h: i ∈ marks)
      let q: K.Class:= ⟨i,List.mem_range.mp inR.1⟩
      apply mem_image.mpr
      refine ⟨q,mem_filter.mpr ⟨mem_univ _,(branching K).mp ?_⟩,rfl⟩
      simpa [p,q] using inR.2
    · intro h
      obtain ⟨q,m,rfl⟩:= mem_image.mp h
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr q.isLt,by simp [p,(branching K).mpr (mem_filter.mp m).2]⟩
  have nodup: marks.Nodup:= (List.nodup_range (n:=n)).filter _
  have count: 6 ≤ rootBranchCount n K.numbered.unbranchMask + spare n K.numbered.unbranchMask:= by
    unfold spare
    omega
  change 6 ≤ (List.range n).countP p + spare (classes K.matching).length K.numbered.unbranchMask at count
  rw [List.countP_eq_length_filter] at count
  change 6 ≤ marks.length + spare (classes K.matching).length K.numbered.unbranchMask at count
  rw [←List.toFinset_card_of_nodup nodup,eq,card_image_of_injective _ Fin.val_injective] at count
  simpa only [exits,card_image_of_injective _ K.numbered.classWire_end_injective] using count
theorem line_neighbors_row: ∀ r: Fin 5,∃ c: Fin 6,
    bitEdge r.val c.val = true:= by decide +kernel
theorem line_neighbors_col: ∀ c: Fin 6,∃ r: Fin 5,
    bitEdge r.val c.val = true:= by decide +kernel
theorem fullNeighbors {N: Nat} {D: OrderedCircuit N} {S: D.Sparse}
    (K: Realization S) (a: K.Class): ∃ b: K.Class,K.numbered.classAdj a b:= by
  let v:= K.classRaw a
  have eq: K.classIndex v = a:= K.classIndex_raw a
  by_cases isRow: v.val < 5
  · let r: Fin 5:= ⟨v.val,isRow⟩
    have vr: v = Fin.castAdd 6 r:= Fin.ext rfl
    obtain ⟨c,edge⟩:= line_neighbors_row r
    refine ⟨K.classIndex (Fin.natAdd 5 c),?_⟩
    rw [← eq,vr]
    exact (K.class_adj_on_original _ _).mpr ((K.table_agreement r c).mpr edge)
  · let c: Fin 6:= ⟨v.val-5,by have:= v.isLt; omega⟩
    have vc: v = Fin.natAdd 5 c:= by
      apply Fin.ext
      simp [c]
      omega
    obtain ⟨r,edge⟩:= line_neighbors_col c
    refine ⟨K.classIndex (Fin.castAdd 6 r),?_⟩
    rw [← eq,vc]
    exact (K.class_adj_on_original _ _).mpr (S.adj_symm ((K.table_agreement r c).mpr edge))
theorem hasNeighbor (_cap: S.excess ≤ 6) (a: K.Class): ∃ b: K.Class,K.numbered.classAdj a b :=
  fullNeighbors K a
theorem rowCapacity (cap: S.excess ≤ 6) (a: K.Class) (gates: Finset (Fin N))
    (hit: ∀ g ∈ gates,RawTouch (D:=D) (K.numbered.classWire a) g) :
    gates.card ≤ actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) a.val:= by
  classical
  by_cases ba: BranchClass K a
  · let W: Finset K.Class:= (forkClasses K).filter fun b => Activate K a b
    have same: S.active (K.numbered.classWire a) ∩ exits K = W.image (D.endWire ∘ K.numbered.classWire):= by
      ext w
      constructor
      · intro m
        obtain ⟨v,mv,rfl⟩:= mem_image.mp (mem_inter.mp m).2
        exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mv,S.active_eq.mp (mem_inter.mp m).1⟩,rfl⟩
      · intro m
        obtain ⟨v,hv,rfl⟩:= mem_image.mp m
        obtain ⟨f,on⟩:= mem_filter.mp hv
        exact mem_inter.mpr ⟨S.active_eq.mpr on,mem_image.mpr ⟨v,f,rfl⟩⟩
    have within:= countsRaw S (exits K) (cap.trans (exits_card K cap)) (fun _ h => allExits K h)
      (K.numbered.classWire_raw a) gates hit
    rw [same,card_image_of_injective _ K.numbered.classWire_end_injective] at within
    let ls:= (actualArcs K).filter fun vw => vw.1==a.val
    have sub: (W.erase a).image (fun b => (a.val,b.val)) ⊆ ls.toFinset:= by
      intro p h
      obtain ⟨b,hb,rfl⟩:= mem_image.mp h
      obtain ⟨ne,inW⟩:= mem_erase.mp hb
      obtain ⟨br,active⟩:= mem_filter.mp inW
      have arc:= (actual_arc K (a:=a) (b:=b)).mpr ⟨ne.symm,ba,(mem_filter.mp br).2,active⟩
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨arc,by simp⟩)
    have inject: Function.Injective (fun b: K.Class => (a.val,b.val)):= fun _ _ h => Fin.ext (congrArg Prod.snd h)
    have le:= (card_le_card sub).trans ls.toFinset_card_le
    rw [card_image_of_injective _ inject] at le
    have compare: W.card ≤ (W.erase a).card+1:= by
      by_cases ha: a ∈ W <;> simp [ha,Finset.card_erase_of_mem] <;> omega
    unfold actualCap
    rw [(branching K).mpr ba,List.countP_eq_length_filter]
    change gates.card ≤ 2 + spare (classes K.matching).length K.numbered.unbranchMask + ls.length
    omega
  · have no: K.numbered.unbranchMask.testBit a.val=true:= (K.numbered.unbranch_mask_bit a).mpr ba
    have someNeighbor:= hasNeighbor K cap a
    obtain ⟨b,adj⟩:= someNeighbor
    obtain ⟨e,ex⟩:= S.find_and_exit (K.numbered.classWire_raw a) ba (K.numbered.classWire_raw b) adj
    have le:= countsUnbranch (K.numbered.classWire_raw a) ex gates hit
    simp [actualCap,no]
    omega
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
noncomputable def capList:= (List.range (classes K.matching).length).map (actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K))
theorem capAt (a: K.Class): (capList K).getD a.val 0 =
    actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) a.val:= by
  rw [List.getD_eq_getElem _ _ (by simpa [capList] using a.isLt)]
  simp [capList]
noncomputable def exactModel (bound: S.excess ≤ 6): Model (capList K) where
  side:= actualSide S K.numbered.classWire
  opposite:= actualSide_opposite S K.numbered.classWire
  capacity:= actualSide_capacity S K.numbered.classWire (capList K) (by
    intro v gs hit
    rw [capAt]
    apply rowCapacity K bound v gs
    intro g mem
    obtain ⟨p,h⟩:= hit g mem
    exact ⟨h.1,p,h.2.1,h.2.2.1⟩)
end Target.Producer
namespace Target.Producer
open Group4
open Target
open ProducerWire (packed bits raw pairWord sides sides_parents)
open Fanout
theorem physical_eq_known (m: Finite.Matching) (b: Nat) :
    ProducerWire.physical m b = knownRaw m b:= by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [knownRaw,CutCheck.rootMask_bit]
  simp only [ProducerWire.physical,packed,ProducerWire.bits_test,
    Bool.and_eq_true,decide_eq_true_eq]
  by_cases lt: i < 30
  · have sm: i / 6 < 5:= by omega
    simp [lt,Nat.mod_eq_of_lt sm]
  · simp [lt]
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
theorem raw_known {g p: Fin N} (par: p ∈ D.parents g) (op: D.isOr g = false)
    (b: Nat) (bs: ∀ q: K.Class,b.testBit q.val = D.value {K.numbered.classWire q} p) :
    raw K p = knownRaw K.matching b :=
  (ProducerWire.raw_of_mask K par op b bs).trans (physical_eq_known _ _)
theorem packed_nonzero (f: Fin 5 → Fin 6 → Bool) :
    packed f ≠ 0 ↔ ∃ r c,f r c = true:= by
  constructor
  · contrapose!
    intro none
    have eq: f = fun _ _ => false:= by funext r c; simpa using none r c
    rw [eq]
    exact ProducerWire.packed_zero
  · rintro ⟨r,c,yes⟩ no
    let k:= 6*r.val+c.val
    have bit:= congrArg (fun n: Nat => n.testBit k) no
    have bound: k < 30:= by dsimp [k]; omega
    have rr: (⟨k/6 % 5,Nat.mod_lt _ (by decide)⟩: Fin 5) = r:= by ext; dsimp [k]; omega
    have cc: (⟨k % 6,Nat.mod_lt _ (by decide)⟩: Fin 6) = c:= by ext; dsimp [k]; omega
    simp only [packed,ProducerWire.bits_test,Nat.zero_testBit,bound,
      decide_true,Bool.true_and,rr,cc,yes] at bit
    contradiction
theorem raw_nonzero {g p: Fin N} (par: p ∈ D.parents g) (op: D.isOr g = false) :
    raw K p ≠ 0 ↔ ∃ q: K.Class,D.value {K.numbered.classWire q} p = true:= by
  rw [raw,packed_nonzero]
  constructor
  · rintro ⟨r,c,on⟩
    simp only [Bool.or_eq_true] at on
    rcases on with a | b
    · exact ⟨_,(ProducerWire.parent_class_value K par op (Fin.castAdd 6 r)).symm.trans a⟩
    · exact ⟨_,(ProducerWire.parent_class_value K par op (Fin.natAdd 5 c)).symm.trans b⟩
  · rintro ⟨q,on⟩
    let j:= K.classRaw q
    have val: D.value {K.wire j} p = true:= on
    by_cases lt: j.val < 5
    · let r:= (⟨j.val,lt⟩: Fin 5)
      have e: Fin.castAdd 6 r = j:= Fin.ext rfl
      exact ⟨r,0,Bool.or_eq_true_iff.mpr (Or.inl (by simpa [Realization.row,e] using val))⟩
    · let c:= (⟨j.val-5,by have:= j.isLt; omega⟩: Fin 6)
      have e: Fin.natAdd 5 c = j:= by apply Fin.ext; simp [c]; omega
      refine ⟨0,c,Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
      change D.value {K.wire (Fin.natAdd 5 c)} p = true
      rw [e]
      exact val
theorem producer_iff_touch (g: Fin N) :
    g ∈ ProducerWire.producers K ↔ ∃ q: K.Class,RawTouch (D:=D) (K.numbered.classWire q) g:= by
  simp only [ProducerWire.producers,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨gate,op,h⟩
    have pr:= sides_parents K gate
    rcases h with h | h
    · have hp: (sides K g).1 ∈ D.parents g:= by rw [pr]; simp
      obtain ⟨q,on⟩:= (raw_nonzero K hp op).mp h
      exact ⟨q,op,_,hp,on⟩
    · have hp: (sides K g).2 ∈ D.parents g:= by rw [pr]; simp
      obtain ⟨q,on⟩:= (raw_nonzero K hp op).mp h
      exact ⟨q,op,_,hp,on⟩
  · rintro ⟨q,h⟩
    have gate:= rawGate h
    obtain ⟨op,p,hp,on⟩:= h
    have nz:= (raw_nonzero K hp op).mpr ⟨q,on⟩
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
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
noncomputable def chosen (g: Fin N) (o: Bool): Fin N :=
  let lr:= sides K g
  if wireColor D g lr.1 = o then lr.1 else lr.2
theorem chosen_spec {g: Fin N} (inp: g ∉ D.input) (o: Bool) :
    chosen K g o ∈ D.parents g ∧ wireColor D g (chosen K g o) = o ∧
    chosen K g (!o) ≠ chosen K g o ∧ D.parents g = {chosen K g o,chosen K g (!o)}:= by
  classical
  let a:= (sides K g).1
  let b:= (sides K g).2
  have pars: D.parents g={a,b}:= sides_parents K inp
  have diff: a ≠ b:= by
    intro eq
    have count:= D.parentsCard g inp
    simp [pars,eq] at count
  have wa: a ∈ D.parents g:= by rw [pars]; simp
  have wb: b ∈ D.parents g:= by rw [pars]; simp
  have color:= wireColor_other (D:=D) wa wb diff
  change (if wireColor D g a = o then a else b) ∈ D.parents g ∧ _
  cases x: wireColor D g a <;> cases o <;>
    simp [chosen,←show (sides K g).1=a from rfl,←show (sides K g).2=b from rfl] at *
  all_goals first | exact ⟨wa,(by simpa [a] using x),diff.symm,pars⟩ | skip
  all_goals simp_all [a,b,Finset.pair_comm]
  all_goals exact fun e => diff e.symm
theorem pure_eq {g: Fin N} (inp: g ∉ D.input) (op: D.isOr g=false) (v: K.Class) (o: Bool) :
    actualSide S K.numbered.classWire g.val v.val o = true ↔
      D.value {K.numbered.classWire v} (chosen K g o)=true ∧
      D.value {K.numbered.classWire v} (chosen K g (!o))=false:= by
  rw [actualSide_iff]
  have ⟨pa,ca,ne,parents⟩:= chosen_spec K inp o
  have ⟨pb,cb,_,_⟩:= chosen_spec K inp (!o)
  constructor
  · rintro ⟨p,h,code⟩
    have mem:= h.2.1
    rw [parents,Finset.mem_insert,Finset.mem_singleton] at mem
    have eq: p=chosen K g o:= mem.resolve_right (by intro e; rw [e,cb] at code; cases o <;> contradiction)
    subst p
    exact ⟨h.2.2.1,h.2.2.2 _ pb ne⟩
  · rintro ⟨yes,no⟩
    refine ⟨_,⟨op,pa,yes,?_⟩,ca⟩
    intro p mem diff
    rw [parents,Finset.mem_insert,Finset.mem_singleton] at mem
    exact (mem.resolve_left diff) ▸ no
def binaryLabel (a b: Bool): Nat:= (if a then 1 else 0) + (if b then 2 else 0)
noncomputable def label (g: Fin N × Bool) (v: K.Class): Nat :=
  binaryLabel (D.value {K.numbered.classWire v} (chosen K g.1 g.2))
    (D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)))
theorem label_bits (g: Fin N × Bool) (v: K.Class) :
    (label K g v).testBit 0 = D.value {K.numbered.classWire v} (chosen K g.1 g.2) ∧
    (label K g v).testBit 1 = D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) ∧ label K g v < 4:= by
  unfold label
  cases D.value {K.numbered.classWire v} (chosen K g.1 g.2) <;>
    cases D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) <;> decide
theorem pureLabels {g: Fin N} (inp: g ∉ D.input) (op: D.isOr g=false) (v: K.Class) (o: Bool) :
    (actualSide S K.numbered.classWire g.val v.val o = true ↔ label K (g,o) v = 1) ∧
    (actualSide S K.numbered.classWire g.val v.val (!o) = true ↔ label K (g,o) v = 2):= by
  rw [pure_eq K inp op v o,pure_eq K inp op v (!o)]
  simp only [Bool.not_not,label]
  cases D.value {K.numbered.classWire v} (chosen K g o) <;>
    cases D.value {K.numbered.classWire v} (chosen K g (!o)) <;> decide
theorem labelTouch {g: Fin N × Bool} (inp: g.1 ∉ D.input) (op: D.isOr g.1=false) (v: K.Class) :
    label K g v ≠ 0 ↔ RawTouch (D:=D) (K.numbered.classWire v) g.1:= by
  obtain ⟨pl,_,_,ps⟩:= chosen_spec K inp g.2
  unfold RawTouch label
  simp only [op,true_and,ps,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    by_cases l: D.value {K.numbered.classWire v} (chosen K g.1 g.2)=true
    · exact ⟨_,Or.inl rfl,l⟩
    · refine ⟨_,Or.inr rfl,?_⟩
      cases r: D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) <;> simp_all [binaryLabel]
  · rintro ⟨p,eq,on⟩
    rcases eq with rfl|rfl <;> simp [binaryLabel,on]
    all_goals split <;> decide
theorem inherited {b: Nat} {v: K.Class} {g: Fin N} {p: Fin N}
    (par: p ∈ D.parents g) (op: D.isOr g=false)
    (base: ∀ a: K.Class,b.testBit a.val = true → D.value {K.numbered.classWire a} p = true)
    (yes: (inheritMask (classes K.matching).length (actualArcs K) b).testBit v.val=true) :
    D.value {K.numbered.classWire v} p = true:= by
  rcases Bool.or_eq_true_iff.mp (by simpa only [inheritMask,Nat.testBit_or] using yes) with own|prev
  · exact base v own
  · obtain ⟨_,matchAny⟩:= rootMask_bit.mp prev
    obtain ⟨⟨i,j⟩,arc,hit⟩:= List.any_eq_true.mp matchAny
    obtain ⟨src,hitTarget⟩:= Bool.and_eq_true_iff.mp hit
    have iv: i=v.val:= beq_iff_eq.mp src
    subst i
    let w: K.Class:= ⟨j,(actual_bounds K arc).2⟩
    have activation:= ((actual_arc K (a:=v) (b:=w)).mp arc).2.2.2
    exact ProducerEnd.singletonHeredity activation par op (base w hitTarget)
theorem rowAllows {g: Fin N} (inp: g ∉ D.input) (op: D.isOr g=false)
    {u: Bool} {bound: S.excess ≤ 6} {c: Cut} (h: Paints (exactModel K bound) c g.val u) (v: K.Class) :
    allows (term (classes K.matching).length (actualArcs K) c) v.val (label K (g,u) v) = true:= by
  let n:= (classes K.matching).length
  have p1 (w: K.Class) (p: c.posA.testBit w.val = true): label K (g,u) w=1 :=
    (pureLabels K inp op w u).1.mp (h.left _ p)
  have p2 (w: K.Class) (p: c.posB.testBit w.val = true): label K (g,u) w=2 :=
    (pureLabels K inp op w u).2.mp (h.right _ p)
  have left (p: (inheritMask n (actualArcs K) c.posA).testBit v.val = true) :
      (label K (g,u) v).testBit 0 = true:= by
    rw [(label_bits K (g,u) v).1]
    apply inherited K (chosen_spec K inp u).1 op _ p
    intro w hw
    rw [←(label_bits K (g,u) w).1,p1 w hw]
    decide
  have right (p: (inheritMask n (actualArcs K) c.posB).testBit v.val = true) :
      (label K (g,u) v).testBit 1 = true:= by
    rw [(label_bits K (g,u) v).2.1]
    apply inherited K (chosen_spec K inp (!u)).1 op _ p
    intro w hw
    rw [←(label_bits K (g,u) w).2.1,p2 w hw]
    decide
  have nl (p: c.negA.testBit v.val = true): label K (g,u) v ≠ 1:= by
    intro eq
    have y:= (pureLabels K inp op v u).1.mpr eq
    exact Bool.false_ne_true ((h.forbidsLeft _ p).symm.trans y)
  have nr (p: c.negB.testBit v.val = true): label K (g,u) v ≠ 2:= by
    intro eq
    exact Bool.false_ne_true ((h.forbidsRight _ p).symm.trans ((pureLabels K inp op v u).2.mpr eq))
  simp only [allows,term,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne]
  simp only [n] at left right
  grind
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire ProducerOrder
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
noncomputable def encode (rs: List (Fin N × Bool)): List (List Nat) :=
  List.ofFn (fun v: K.Class => rs.map fun g => label K g v)
theorem encodeAt (rs: List (Fin N × Bool)) (v: K.Class) :
    (encode K rs).getD v.val [] = rs.map (fun g => label K g v):= by
  rw [List.getD_eq_getElem _ _ (by simpa [encode] using v.isLt)]
  simp [encode]
theorem encodeBit (rs: List (Fin N × Bool)) (v: K.Class) (j: Fin rs.length) :
    ((encode K rs).getD v.val []).getD j.val 0 = label K rs[j.val] v:= by
  rw [encodeAt,List.getD_eq_getElem _ _ (by simpa using j.isLt)]
  simp
theorem encodeHeight (rs: List (Fin N × Bool)): ((encode K rs).head?.getD []).length = rs.length:= by
  have pos:= (K.classIndex 0).isLt
  have n0: 0 < (classes K.matching).length:= by omega
  have e:= encodeAt K rs ⟨0,n0⟩
  simpa [List.getD_eq_getElem?_getD,List.head?_eq_getElem?] using congrArg List.length e
theorem encodePhysical (rs: List (Fin N × Bool))
    (valid: ∀ g ∈ rs,g.1 ∈ producers K) :
    (Target.Producer.physical K.matching (encode K rs)).Perm (rs.map (fun g => pairWord K g.1)):= by
  let cols:= encode K rs
  have same (j: Fin rs.length) :
      (let (a,b):= decodeRow cols j.val; canonicalPair (knownRaw K.matching a,knownRaw K.matching b)) =
      pairWord K rs[j.val].1:= by
    let g:= rs[j.val].1
    let o:= rs[j.val].2
    have isProd:= valid rs[j.val] (List.getElem_mem j.isLt)
    obtain ⟨inp,op,_⟩:= (Finset.mem_filter.mp isProd).2
    let dl:= (decodeRow cols j.val).1
    let dr:= (decodeRow cols j.val).2
    have sz: cols.length = (classes K.matching).length:= by simp [cols,encode]
    have lc: raw K (chosen K g o) = knownRaw K.matching dl:= by
      apply raw_known K (chosen_spec K inp o).1 op
      intro v
      apply Bool.eq_iff_iff.mpr
      change (rootMask cols.length _).testBit v.val = true ↔ _
      rw [rootMask_bit,sz,encodeBit]
      simp [v.isLt,(label_bits K rs[j.val] v).1,g,o]
    have rc: raw K (chosen K g (!o)) = knownRaw K.matching dr:= by
      apply raw_known K (chosen_spec K inp (!o)).1 op
      intro v
      apply Bool.eq_iff_iff.mpr
      change (rootMask cols.length _).testBit v.val = true ↔ _
      rw [rootMask_bit,sz,encodeBit]
      simp [v.isLt,(label_bits K rs[j.val] v).2.1,g,o]
    change canonicalPair (knownRaw K.matching dl,knownRaw K.matching dr) = pairWord K g
    rw [←lc,←rc]
    have ord:= sides_sorted K g
    by_cases h: wireColor D g (sides K g).1=o
    · have ne: wireColor D g (sides K g).1 ≠ !o:= by rw [h]; cases o <;> decide
      simp [canonicalPair,pairWord,chosen,h,ne,min_eq_left ord,max_eq_right ord]
    · have yes: wireColor D g (sides K g).1 = !o:= by
        have gen (x y: Bool): x ≠ y → x = !y:= by cases x <;> cases y <;> decide
        exact gen _ _ h
      simp [canonicalPair,pairWord,chosen,h,yes,min_eq_right ord,max_eq_left ord]
  unfold Target.Producer.physical
  rw [encodeHeight]
  apply (sortedFamily_perm _).trans
  apply List.Perm.of_eq
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have inR: j<rs.length:= by simpa using hj'
    simpa [List.getElem_map,cols] using same ⟨j,inR⟩
end Target.Producer
namespace Target.Producer
open Group4
open Fanout CutCheck Target ProducerWire ProducerEnd
theorem labelSubset (a b c d: Bool) (ac: a = true → c = true) (bd: b = true → d = true) :
    binaryLabel a b &&& binaryLabel c d = binaryLabel a b:= by
  revert a b c d
  decide +kernel
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
theorem matrices_arcs (rs: List (Fin N × Bool)) (valid: ∀ g ∈ rs,g.1 ∈ producers K) :
    allowedArcs (actualArcs K) (encode K rs) = true:= by
  apply List.all_eq_true.mpr
  rintro ⟨i,j⟩ arc
  let a: K.Class:= ⟨i,(actual_bounds K arc).1⟩
  let b: K.Class:= ⟨j,(actual_bounds K arc).2⟩
  have act:= ((actual_arc K (a:=a) (b:=b)).mp arc).2.2.2
  change (((encode K rs).getD b.val []).zip ((encode K rs).getD a.val [])).all _ = true
  rw [encodeAt,encodeAt]
  induction rs with
  | nil => simp
  | cons gate others ih =>
    have mem:= valid gate (by simp)
    obtain ⟨inp,op,_⟩:= (Finset.mem_filter.mp mem).2
    have one:= singletonHeredity act (chosen_spec K inp gate.2).1 op
    have two:= singletonHeredity act (chosen_spec K inp (!gate.2)).1 op
    have step: label K gate b &&& label K gate a = label K gate b:= labelSubset _ _ _ _ one two
    have rest:= ih (fun g hg => valid g (by simp [hg]))
    simp [step,rest]
theorem matrices_nonempty (rs: List (Fin N × Bool)) (valid: ∀ g ∈ rs,g.1 ∈ producers K) :
    nonemptyRows rs.length (encode K rs) = true:= by
  apply List.all_eq_true.mpr
  intro j hj
  have hj':= List.mem_range.mp hj
  let gate:= rs[j]'hj'
  have mem: gate.1 ∈ producers K:= valid gate (List.getElem_mem hj')
  obtain ⟨q,hq⟩:= (producer_iff_touch K gate.1).mp mem
  have inp:= rawGate hq
  obtain ⟨_,p,par,yes⟩:= hq
  have pair:= (chosen_spec K inp gate.2).2.2.2
  rw [pair,Finset.mem_insert,Finset.mem_singleton] at par
  let col:= rs.map fun g => label K g q
  have isin: col ∈ encode K rs:= List.mem_ofFn.mpr ⟨q,rfl⟩
  apply List.any_eq_true.mpr
  refine ⟨col,isin,?_⟩
  have elem: col.getD j 0 = label K gate q:= by
    rw [List.getD_eq_getElem _ _ (by simpa [col] using hj')]
    simp [col,gate]
  rw [elem]
  apply bne_iff_ne.mpr
  intro zero
  rcases par with left | right
  · rw [left] at yes
    have e:= (label_bits K gate q).1
    rw [yes,zero] at e
    contradiction
  · rw [right] at yes
    have e:= (label_bits K gate q).2.1
    rw [yes,zero] at e
    contradiction
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
theorem used_filter {A: Type} (f: A → Nat) (xs: List A): used (xs.map f) = (xs.filter (fun a => f a != 0)).length:= by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases zero: f a=0 <;> simp [used,zero,ih,Nat.add_comm]
theorem used_append (xs ys: List Nat): used (xs++ys)=used xs+used ys:= by
  induction xs with
  | nil => simp [used]
  | cons a xs ih => simp [used,ih,Nat.add_assoc]
theorem columnCap (bound: S.excess ≤ 6) (rs: List (Fin N × Bool))
    (nd: (rs.map Prod.fst).Nodup) (prods: ∀ g ∈ rs,g.1 ∈ producers K) (v: K.Class) :
    used (rs.map (fun g => label K g v)) ≤ actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val:= by
  classical
  let ls:= (rs.filter (fun g => label K g v != 0)).map Prod.fst
  have unique: ls.Nodup:= nd.sublist (List.filter_sublist.map Prod.fst)
  have good (g: Fin N) (mem: g ∈ ls.toFinset): RawTouch (D:=D) (K.numbered.classWire v) g:= by
    obtain ⟨p,hit,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp mem: g ∈ ls)
    obtain ⟨mr,on⟩:= List.mem_filter.mp hit
    obtain ⟨ni,op,_⟩:= (Finset.mem_filter.mp (prods p mr)).2
    exact (labelTouch K ni op v).mp (bne_iff_ne.mp on)
  have h:= rowCapacity K bound v ls.toFinset good
  rw [List.toFinset_card_of_nodup unique] at h
  simpa [used_filter,ls] using h
def requiredAt (c: Constraint) (v: Nat): Bool:= (c.posL ||| c.posR).testBit v
theorem payment (v: Nat) {ts: List Constraint} {xs: List Nat}
    (ok: List.Forall₂ (fun t x => allows t v x = true) ts xs) :
    demand ts v ≤ used xs:= by
  induction ok with
  | nil => simp [demand,used]
  | @cons a x as xs hit rest ih =>
    have claim: requiredAt a v = true → x≠0:= by
      intro att zero
      subst x
      simp [allows] at hit
      simp [requiredAt,Nat.testBit_or,hit] at att
    change (a::as).countP (fun c => requiredAt c v) ≤ _
    simp only [List.countP_cons,used]
    change as.countP (fun c => requiredAt c v) ≤ _ at ih
    by_cases empty: x=0
    · have no: requiredAt a v=false:= Bool.eq_false_iff.mpr (fun h => claim h empty)
      simp [no,empty,ih]
    · cases w: requiredAt a v <;> simp [empty,w] <;> omega
theorem extraPaid (rs: List (Fin N × Bool)) (prods: ∀ g ∈ rs,g.1 ∈ producers K) :
    rs.length ≤ ((List.ofFn fun v: K.Class => used (rs.map (fun g => label K g v))): List Nat).sum:= by
  induction rs with
  | nil => simp [used]
  | cons g rs ih =>
    have pg:= prods g List.mem_cons_self
    obtain ⟨v,hit⟩:= (producer_iff_touch K _).mp pg
    obtain ⟨ni,op,_⟩:= (Finset.mem_filter.mp pg).2
    have nonzero:= (labelTouch K ni op v).mpr hit
    have old:= ih (fun x h => prods x (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.map_cons,used,List.sum_ofFn] at old ⊢
    rw [Finset.sum_add_distrib]
    have cost: (1: Nat) ≤ ∑ i: K.Class,if label K g i==0 then 0 else 1:= by
      exact le_trans (by simp [nonzero]: 1 ≤ (if label K g v==0 then 0 else 1))
        (Finset.single_le_sum (f:=fun i => if label K g i==0 then 0 else 1) (fun _ _ => Nat.zero_le _) (mem_univ v))
    simpa [Nat.add_comm] using Nat.add_le_add cost old
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
structure Roster (cuts: List Cut) where
  first: List (Fin N × Bool)
  more: List (Fin N × Bool)
  nodups: ((first ++ more).map Prod.fst).Nodup
  sameGates: ((first ++ more).map Prod.fst).Perm (reverseWires K)
  producers: ∀ g ∈ first ++ more,g.1 ∈ ProducerWire.producers K
  painted: ∀ v: K.Class,
    List.Forall₂ (fun c g => allows (term (classes K.matching).length (actualArcs K) c) v.val (label K g v)=true) cuts first
theorem roster {cap: S.excess ≤ 6} {cuts: List Cut} (ids: Identified (exactModel K cap) cuts)
    (inScope: ∀ c∈cuts,∃ v: K.Class,touches v.val c = true): Nonempty (Roster K cuts):= by
  classical
  obtain ⟨code,separate,paint⟩:= ids
  have inGate (c: Cut) (mc: c ∈ cuts) :
      ∃ g: Fin N,g.val=(code c).1 ∧ g∈producers K:= by
    obtain ⟨v,took⟩:= inScope c mc
    have pa:= (paint c mc).2
    have active: ∃ o,actualSide S K.numbered.classWire (code c).1 v.val o = true:= by
      rcases Bool.or_eq_true_iff.mp (by simpa only [touches,Nat.testBit_or] using took) with l|r
      · exact ⟨_,pa.left _ l⟩
      · exact ⟨_,pa.right _ r⟩
    obtain ⟨o,h⟩:= active
    let g: Fin N:= ⟨(code c).1,(actualSide_bounds S K.numbered.classWire h).1⟩
    obtain ⟨p,side,_⟩:= (actualSide_iff S K.numbered.classWire g v o).mp h
    exact ⟨g,rfl,(producer_iff_touch K _).mpr ⟨v,side.1,p,side.2.1,side.2.2.1⟩⟩
  let tag (c: Cut): Fin N × Bool :=
    (if h: c∈cuts then (inGate c h).choose else K.wire 0,(code c).2)
  have ident (c: Cut) (h: c∈cuts): (tag c).1.val = (code c).1 ∧ (tag c).1∈producers K:= by
    simpa [tag,h] using (inGate c h).choose_spec
  let front:= cuts.map tag
  let gs:= front.map Prod.fst
  have distinct: gs.Nodup:= by
    apply List.Nodup.of_map Fin.val
    rw [show gs.map Fin.val = cuts.map (fun c => (code c).1) by
      simp only [gs,front,List.map_map]; exact List.map_congr_left fun c h => (ident c h).1]
    exact separate
  have present {g: Fin N} (mem: g∈gs): g∈producers K:= by
    obtain ⟨p,hit,rfl⟩:= List.mem_map.mp mem
    obtain ⟨c,mc,rfl⟩:= List.mem_map.mp hit
    exact (ident c mc).2
  let extras:= ((producers K) \ gs.toFinset).sort (· ≤ ·)
  let longer:= extras.map (fun g => (g,false))
  have allgs: (front++longer).map Prod.fst = gs++extras:= by simp [gs,longer,Function.comp_def]
  have newMem (g: Fin N): g∈extras ↔ g∈producers K ∧ g∉gs:= by simp [extras]
  have nd: (gs++extras).Nodup:= by
    apply List.nodup_append.mpr
    exact ⟨distinct,Finset.sort_nodup _ _,fun x hx y hy eq => ((newMem _).mp hy).2 (eq ▸ hx)⟩
  have same: (gs++extras).Perm (reverseWires K):= by
    apply (List.perm_ext_iff_of_nodup nd (Finset.sort_nodup _ _)).mpr
    intro x
    simp only [List.mem_append,reverseWires,Finset.mem_sort,newMem]
    tauto
  refine ⟨⟨front,longer,allgs ▸ nd,allgs ▸ same,?_,?_⟩⟩
  · intro g m
    have hit:= (same.mem_iff).mp (show g.1∈gs++extras by rw [←allgs]; exact List.mem_map.mpr ⟨_,m,rfl⟩)
    simpa [reverseWires] using hit
  · intro v
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [front],?_⟩
    intro i hi hr
    let c:= cuts[i]
    have cm: c∈cuts:= List.getElem_mem hi
    have p:= (paint c cm).2
    have real:= ident c cm
    obtain ⟨gate,op,_⟩:= (mem_filter.mp real.2).2
    have p': Paints (exactModel K cap) c (tag c).1.val (tag c).2:= real.1 ▸ p
    simpa [front,c] using rowAllows K gate op p' v
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
theorem noOverlapNat {a b: Nat} (h: ∀ i,a.testBit i=true → b.testBit i=true → False) :
    a &&& b = 0:= by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.zero_testBit]
  cases l: a.testBit i <;> cases r: b.testBit i <;> first | rfl | exact (h _ l r).elim
theorem price {qs: List Cut} (bound: S.excess ≤ 6) (r: Roster K qs) (v: K.Class) :
    demand (qs.map (term (classes K.matching).length (actualArcs K))) v.val ≤
      actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val:= by
  have allowed:= r.painted v
  have hp:= payment v.val (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr allowed) :
    List.Forall₂ (fun t x => allows t v.val x = true) (qs.map (term _ _)) (r.first.map fun g => label K g v))
  have cap:= columnCap K bound _ r.nodups r.producers v
  rw [List.map_append,used_append] at cap
  omega
theorem conflictsClear {cap: S.excess ≤ 6} {qs: List Cut} (ids: Identified (exactModel K cap) qs) :
    ((qs.map (term (classes K.matching).length (actualArcs K))).any (fun t =>
      t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0)) = false:= by
  classical
  obtain ⟨code,_,paint⟩:= ids
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨t,mem,wrong⟩:= List.any_eq_true.mp bad
  obtain ⟨c,hc,rfl⟩:= List.mem_map.mp mem
  have h:= (paint c hc).2
  let n:= (classes K.matching).length
  have no (pos pure: Nat) (o: Bool) (co: Bool)
      (base: ∀ i,pos.testBit i=true → actualSide S K.numbered.classWire (code c).1 i o = true)
      (single: ∀ i,pure.testBit i=true → actualSide S K.numbered.classWire (code c).1 i co = true)
      (opposite: co = !o): inheritMask n (actualArcs K) pos &&& pure = 0:= by
    apply noOverlapNat
    intro i inheritedI own
    have real:= single i own
    obtain ⟨gi,vi⟩:= actualSide_bounds S K.numbered.classWire real
    let g: Fin N:= ⟨(code c).1,gi⟩
    let v: K.Class:= ⟨i,vi⟩
    obtain ⟨q,pureSide,_⟩:= (actualSide_iff S K.numbered.classWire g v co).mp real
    have ni:= rawGate (D:=D) (x:=K.numbered.classWire v) ⟨pureSide.1,q,pureSide.2.1,pureSide.2.2.1⟩
    have conj:= (pure_eq K ni pureSide.1 v co).mp real
    have refute: D.value {K.numbered.classWire v} (chosen K g o)=false:= by
      simpa [opposite] using conj.2
    have yep: D.value {K.numbered.classWire v} (chosen K g o)=true:= by
      apply inherited K (chosen_spec K ni o).1 pureSide.1 _ inheritedI
      intro a hit
      exact ((pure_eq K ni pureSide.1 a o).mp (base a.val hit)).1
    exact Bool.false_ne_true (refute.symm.trans yep)
  have l:= no c.posA c.posB _ _ h.left h.right rfl
  have r:= no c.posB c.posA _ _ h.right h.left (by simp)
  simpa [term,n,l,r] using wrong
theorem fullBudgetGuard {qs: List Cut} (bound: S.excess ≤ 6) (r: Roster K qs) :
    (((List.range (classes K.matching).length).map (fun v => (v,actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v))).any
      (fun (v,c) => demand (qs.map (term (classes K.matching).length (actualArcs K))) v > c)) = false:= by
  apply Bool.eq_false_iff.mpr
  intro wrong
  obtain ⟨_,inR,greater⟩:= List.any_eq_true.mp wrong
  obtain ⟨v,mem,rfl⟩:= List.mem_map.mp inR
  exact Nat.not_lt_of_ge (price K bound r ⟨v,List.mem_range.mp mem⟩) (of_decide_eq_true greater)
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S) {qs: List Cut}
noncomputable def rowCaps {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S) :=
  (List.range (classes K.matching).length).map (fun v => (v,actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v))
noncomputable def rowTerms {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S) (qs: List Cut) :=
  qs.map (term (classes K.matching).length (actualArcs K))
def clear {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S) (qs: List Cut) :=
  ((rowTerms K qs).any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
   (rowCaps K).any (fun (v,c) => demand (rowTerms K qs) v > c)) = false
theorem fitsFirst (R: Roster K qs) (v: K.Class) :
    List.Forall₂ (fun t x => x < 4 ∧ allows t v.val x = true)
      (rowTerms K qs) (R.first.map (fun g => label K g v)):= by
  have p:= R.painted v
  apply List.forall₂_iff_get.mpr
  refine ⟨by simpa [rowTerms] using p.length_eq,?_⟩
  intro i a b
  have iq: i < qs.length:= by simpa [rowTerms] using a
  have ir: i < R.first.length:= by simpa using b
  have good:= p.get iq ir
  simpa [rowTerms] using And.intro (label_bits K R.first[i] v).2.2 good
theorem fitsMore (v: K.Class) (xs: List (Fin N × Bool)) :
    List.Forall₂ (fun t x => x < 4 ∧ allows t v.val x = true)
      (List.replicate xs.length Constraint.empty) (xs.map (fun g => label K g v)):= by
  induction xs with
  | nil => exact .nil
  | cons g xs ih =>
    simp only [List.length_cons,List.replicate_succ,List.map_cons]
    apply List.Forall₂.cons _ ih
    exact ⟨(label_bits K g v).2.2,by simp [allows,Constraint.empty]⟩
theorem roster_completed (R: Roster K qs) (bound: S.excess ≤ 6) :
    encode K (R.first++R.more) ∈ completed (rowCaps K) (actualArcs K) (rowTerms K qs)
      (((rowCaps K).map (fun (v,c) => c - demand (rowTerms K qs) v)).sum):= by
  let rs:= R.first++R.more
  have lengths: qs.length = R.first.length:= (R.painted (K.classIndex 0)).length_eq
  have cap (v: K.Class):= columnCap K bound rs R.nodups R.producers v
  have fee (v: K.Class): demand (rowTerms K qs) v.val ≤ used (R.first.map (fun g => label K g v)) :=
    payment v.val ((fitsFirst K R v).imp fun _ _ ⟨_,h⟩ => h)
  have spare (v: K.Class): used (R.more.map (fun g => label K g v)) ≤
      actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val - demand (rowTerms K qs) v.val:= by
    have total:= cap v
    rw [show rs = R.first ++ R.more from rfl,List.map_append,used_append] at total
    have owed:= fee v
    omega
  have slack_eq: ((rowCaps K).map (fun (v,c) => c - demand (rowTerms K qs) v)) =
      List.ofFn (fun v: K.Class => actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val - demand (rowTerms K qs) v.val):= by
    apply List.ext_getElem <;> simp [rowCaps]
  have extra:= extraPaid K R.more (fun g hg => R.producers g (by simp [hg]))
  apply completed_cover (extra:= R.more.length)
  · rw [slack_eq,List.sum_ofFn]
    rw [List.sum_ofFn] at extra
    exact extra.trans (Finset.sum_le_sum (fun i _ => spare i))
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simp [encode,rowCaps],?_⟩
    intro i h₁ h₂
    have hi: i < (classes K.matching).length:= by simpa [rowCaps] using h₁
    let v: K.Class:= ⟨i,hi⟩
    have f:= List.rel_append (fitsFirst K R v) (fitsMore K v R.more)
    have cf:= column_complete f (k:= actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val)
      (by simpa [rs] using cap v)
    simpa [rowCaps,encode,rs,v] using cf
  · exact matrices_arcs K rs R.producers
  · simpa [rowTerms,lengths,rs] using matrices_nonempty K rs R.producers
open OrderedCircuit
theorem pure_boundary (R: Roster K qs) (v: K.Class) :
    pureCount ((encode K (R.first ++ R.more)).getD v.val []) ≤
      (leaving D.parents (S.active (K.numbered.classWire v))).card:= by
  classical
  let rs:= R.first ++ R.more
  let keep (p: Fin N × Bool):= label K p v == 1 || label K p v == 2
  let ls:= (rs.filter keep).map Prod.fst
  have unique: ls.Nodup:= R.nodups.sublist (List.filter_sublist.map Prod.fst)
  have incl: ls.toFinset ⊆ leaving D.parents (S.active (K.numbered.classWire v)):= by
    intro g hg
    obtain ⟨p,hp,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp hg: g ∈ ls)
    obtain ⟨pr,yes⟩:= List.mem_filter.mp hp
    obtain ⟨ni,op,_⟩:= (mem_filter.mp (R.producers p pr)).2
    have lab:= pureLabels K ni op v p.2
    have side: ∃ o,actualSide S K.numbered.classWire p.1.val v.val o = true:= by
      rcases Bool.or_eq_true_iff.mp yes with one | two
      · exact ⟨p.2,lab.1.mpr (beq_iff_eq.mp one)⟩
      · exact ⟨!p.2,lab.2.mpr (beq_iff_eq.mp two)⟩
    obtain ⟨o,ho⟩:= side
    obtain ⟨a,pa,_⟩:= (actualSide_iff S K.numbered.classWire p.1 v o).mp ho
    exact S.onSide_boundary pa
  have bound:= card_le_card incl
  rw [List.toFinset_card_of_nodup unique] at bound
  rw [encodeAt,pureCount,List.countP_map,List.countP_eq_length_filter]
  simpa only [ls,rs,keep,Function.comp_def,List.length_map] using bound
theorem activated_card (v: K.Class) (ba: BranchClass K v) :
    (S.active (K.numbered.classWire v) ∩ exits K).card ≤
      1 + (actualArcs K).countP (fun vw => vw.1 == v.val):= by
  classical
  let W:= (forkClasses K).filter (Activate K v)
  have same: S.active (K.numbered.classWire v) ∩ exits K = W.image (D.endWire ∘ K.numbered.classWire):= by
    ext w
    constructor
    · intro m
      obtain ⟨i,mi,rfl⟩:= mem_image.mp (mem_inter.mp m).2
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mi,S.active_eq.mp (mem_inter.mp m).1⟩,rfl⟩
    · intro m
      obtain ⟨i,hi,rfl⟩:= mem_image.mp m
      obtain ⟨f,on⟩:= mem_filter.mp hi
      exact mem_inter.mpr ⟨S.active_eq.mpr on,mem_image.mpr ⟨i,f,rfl⟩⟩
  let ls:= (actualArcs K).filter fun vw => vw.1 == v.val
  have sub: (W.erase v).image (fun b => (v.val,b.val)) ⊆ ls.toFinset:= by
    intro p h
    obtain ⟨b,hb,rfl⟩:= mem_image.mp h
    obtain ⟨ne,inW⟩:= mem_erase.mp hb
    obtain ⟨br,act⟩:= mem_filter.mp inW
    have edge:= (actual_arc K (a:=v) (b:=b)).mpr ⟨ne.symm,ba,(mem_filter.mp br).2,act⟩
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨edge,by simp⟩)
  have inj: Function.Injective (fun b: K.Class => (v.val,b.val)):= fun _ _ e => Fin.ext (congrArg Prod.snd e)
  have le:= (card_le_card sub).trans ls.toFinset_card_le
  rw [card_image_of_injective _ inj] at le
  have compare: W.card ≤ (W.erase v).card+1:= by
    by_cases h: v ∈ W <;> simp [h,Finset.card_erase_of_mem] <;> omega
  rw [same,card_image_of_injective _ K.numbered.classWire_end_injective,List.countP_eq_length_filter]
  change W.card ≤ 1 + ls.length
  omega
theorem critical_saturated (R: Roster K qs) (cap: S.excess ≤ 6) (v: K.Class)
    (crit: critical (classes K.matching).length K.numbered.unbranchMask (actualArcs K) (encode K (R.first ++ R.more)) v.val = true) :
    S.TightBoundary (K.numbered.classWire v) ∧
    ∑ w ∈ S.active (K.numbered.classWire v),(D.outdeg w - 1 - (if w ∈ exits K then 1 else 0)) =
      (exits K).card + spare (classes K.matching).length K.numbered.unbranchMask - (exits K).card:= by
  classical
  obtain ⟨fork,enough⟩:= Bool.and_eq_true_iff.mp crit
  have off: K.numbered.unbranchMask.testBit v.val = false:= by simpa using fork
  have bound:= (of_decide_eq_true enough).trans (pure_boundary K R v)
  have ac:= activated_card K v ((branching K).mp off)
  simp only [actualCap,off,Bool.false_eq_true,ite_false] at bound
  have sat:= S.saturated_boundary (exits K) (S.active (K.numbered.classWire v) ∩ exits K)
    (cap.trans (exits_card K cap)) (fun _ h => allExits K h) (K.numbered.classWire_raw v)
    (Finset.Subset.rfl) (by omega)
  exact ⟨sat.1,sat.2.2⟩
theorem locate_painted (R: Roster K qs) {vs: List Nat} (scope: ∀ v ∈ vs,v < (classes K.matching).length)
    {g p: Fin N} (nonempty: vs ≠ [])
    (paint: ∀ (v: K.Class),v.val ∈ vs → S.OnSide g (K.numbered.classWire v) p) :
    ∃ i: Fin (R.first ++ R.more).length,((R.first ++ R.more)[i.val]).1 = g ∧
      paintsGroup vs (encode K (R.first ++ R.more)) i.val = true:= by
  classical
  let rs:= R.first ++ R.more
  obtain ⟨v,hv⟩:= List.exists_mem_of_ne_nil vs nonempty
  let a: K.Class:= ⟨v,scope v hv⟩
  have side:= paint a hv
  have prod:= (producer_iff_touch K g).mpr ⟨a,side.1,p,side.2.1,side.2.2.1⟩
  have mem: g ∈ rs.map Prod.fst:= R.sameGates.mem_iff.mpr (by simpa [reverseWires] using prod)
  obtain ⟨w,hw,eq⟩:= List.mem_map.mp mem
  obtain ⟨i,hi⟩:= List.mem_iff_get.mp hw
  change rs[i.val] = w at hi
  refine ⟨i,(congrArg Prod.fst hi).trans eq,?_⟩
  obtain ⟨ni,op,_⟩:= (mem_filter.mp prod).2
  let color:= wireColor D g p
  have pure (v: K.Class) (mem: v.val ∈ vs): actualSide S K.numbered.classWire g.val v.val color = true :=
    (actualSide_iff S K.numbered.classWire g v color).mpr ⟨p,paint v mem,rfl⟩
  have test (v: Nat) (hv: v ∈ vs): ((encode K rs).getD v []).getD i.val 0 =
      (if color = w.2 then 1 else 2):= by
    let x: K.Class:= ⟨v,scope v hv⟩
    change ((encode K rs).getD x.val []).getD i.val 0 = _
    rw [encodeBit,hi]
    have eqw: (g,w.2) = w:= Prod.ext eq.symm rfl
    rw [←eqw]
    have pl:= pureLabels K ni op x w.2
    have pos:= pure x hv
    by_cases c: color = w.2
    · simp [c,pl.1.mp (c ▸ pos)]
    · have co: color = !w.2:= (show ∀ a b: Bool,a ≠ b → a = !b by decide) color w.2 c
      simpa only [if_neg c] using pl.2.mp (co ▸ pos)
  unfold paintsGroup
  apply List.any_eq_true.mpr
  refine ⟨if color=w.2 then 1 else 2,by split <;> simp,?_⟩
  exact List.all_eq_true.mpr (fun x hx => beq_iff_eq.mpr (test x hx))
theorem shared_columns_ok (R: Roster K qs) (cap: S.excess ≤ 6) :
    sharedColumns (classes K.matching).length K.numbered.unbranchMask (actualArcs K)
      (encode K (R.first ++ R.more)) = true:= by
  classical
  let n:= (classes K.matching).length
  let u:= K.numbered.unbranchMask
  let rs:= R.first ++ R.more
  let cols:= encode K rs
  apply List.all_eq_true.mpr
  intro s hs
  let vs:= criticalGroup n u (actualArcs K) cols s
  apply Bool.or_eq_true_iff.mpr
  by_cases empty: vs = []
  · left; change vs.isEmpty = true; simp [empty]
  right
  change decide (∃ i: Fin (cols.head?.getD []).length,∃ j: Fin (cols.head?.getD []).length,i ≠ j ∧ paintsGroup vs cols i.val = true ∧ paintsGroup vs cols j.val = true) = true
  apply decide_eq_true
  have detail (v: Nat) (h: v ∈ vs): v < n ∧ critical n u (actualArcs K) cols v = true ∧
      supportedSource n u (actualArcs K) v s = true:= by
    obtain ⟨vr,p⟩:= List.mem_filter.mp h
    exact ⟨List.mem_range.mp vr,Bool.and_eq_true_iff.mp p⟩
  let indices: Finset K.Class:= univ.filter (fun a => a.val ∈ vs)
  let X:= indices.image K.numbered.classWire
  have inX (a: K.Class) (h: a.val ∈ vs): K.numbered.classWire a ∈ X :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨v0,vh⟩:= List.exists_mem_of_ne_nil vs empty
  let a0: K.Class:= ⟨v0,(detail v0 vh).1⟩
  have nonempty: X.Nonempty:= ⟨_,inX a0 vh⟩
  have input: ∀ x ∈ X,x ∈ D.input:= by
    intro x h
    obtain ⟨a,_,rfl⟩:= mem_image.mp h
    exact K.numbered.classWire_raw a
  have info (a: K.Class) (h: a ∈ indices) :=
    critical_saturated K R cap a (detail _ (mem_filter.mp h).2).2.1
  have origin: ∃ p,2 ≤ D.outdeg p ∧ ∀ x ∈ X,p ∈ S.active x ∧ S.TightBoundary x:= by
    by_cases extra: s = n
    · have sp: 0 < spare n u:= by
        simpa [supportedSource,extra] using (detail _ vh).2.2
      apply S.common_residual_branch (exits K) X (cap:= (exits K).card + spare n u) (by omega)
        (cap.trans (exits_card K cap)) (fun _ h => allExits K h) nonempty
      intro x hx
      obtain ⟨a,ha,rfl⟩:= mem_image.mp hx
      exact info a ha
    · have sb: s < n:= by have:= List.mem_range.mp hs; change s < n+1 at this; omega
      let j: K.Class:= ⟨s,sb⟩
      have supported (a: K.Class) (h: a.val ∈ vs) :
          BranchClass K j ∧ Activate K a j:= by
        have src:= (detail _ h).2.2
        simp only [supportedSource,beq_iff_eq,extra,ite_false,Bool.or_eq_true,List.contains_iff_mem] at src
        rcases src with same | arc
        · have e: j = a:= Fin.ext same
          subst a
          have ua:= Bool.and_eq_true_iff.mp (detail _ h).2.1
          exact ⟨(branching K).mp (by simpa using ua.1),S.own_end (K.numbered.classWire_raw j)⟩
        · have b:= (actual_arc K (a:=a) (b:=j)).mp arc
          exact ⟨b.2.2.1,b.2.2.2⟩
      refine ⟨D.endWire (K.numbered.classWire j),(supported a0 vh).1,?_⟩
      intro x hx
      obtain ⟨a,ha,rfl⟩:= mem_image.mp hx
      exact ⟨S.active_eq.mpr (supported a (mem_filter.mp ha).2).2,(info a ha).1⟩
  obtain ⟨p,big,each⟩:= origin
  obtain ⟨g,h,diff,⟨pg,onG⟩,⟨ph,onH⟩⟩:= S.tight_group_boundaries X p nonempty input big each
  obtain ⟨i,gi,ci⟩:= locate_painted K R (vs:=vs) (fun v hv => (detail v hv).1) empty
    (fun a ha => onG _ (inX a ha))
  obtain ⟨j,hj,cj⟩:= locate_painted K R (vs:=vs) (fun v hv => (detail v hv).1) empty
    (fun a ha => onH _ (inX a ha))
  have height:= encodeHeight K rs
  let ii: Fin (cols.head?.getD []).length:= ⟨i.val,height.symm ▸ i.isLt⟩
  let jj: Fin (cols.head?.getD []).length:= ⟨j.val,height.symm ▸ j.isLt⟩
  refine ⟨ii,jj,?_,ci,cj⟩
  intro eq
  have ij: i = j:= Fin.ext (show ii.val = jj.val from congrArg Fin.val eq)
  exact diff (gi.symm.trans (ij ▸ hj))
def residualFee {N: Nat} (D: OrderedCircuit N) (T: Finset (Fin N)) (w: Fin N): Nat :=
  D.outdeg w - 1 - (if w ∈ T then 1 else 0)
theorem residualSum {N: Nat} {D: OrderedCircuit N} (A T: Finset (Fin N)) (hT: ∀ w ∈ T,2 ≤ D.outdeg w) :
    (∑ w ∈ A,(D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A,residualFee D T w:= by
  have split (w: Fin N): (D.outdeg w - 1) =
      (if w ∈ T then 1 else 0) + residualFee D T w:= by
    by_cases hit: w ∈ T
    · have pos:= hT w hit
      simp only [residualFee,hit,ite_true]
      omega
    · simp [residualFee,hit]
  simp_rw [split]
  rw [sum_add_distrib]
  simp
theorem countWireEdges {N: Nat} {D: OrderedCircuit N} (A: Finset (Fin N)) (used: ∀ w ∈ A,1 ≤ D.outdeg w) :
    (∑ g: Fin N,(D.parents g ∩ A).card) =
      (∑ w ∈ A,(D.outdeg w - 1)) + A.card:= by
  rw [← sum_uses D.parents A]
  change (∑ w ∈ A,D.outdeg w) = _
  rw [card_eq_sum_ones A,← sum_add_distrib]
  exact sum_congr rfl fun w hw => (Nat.sub_add_cancel (used w hw)).symm
theorem localJoins {N: Nat} {D: OrderedCircuit N} (S: D.Sparse) {x: Fin N} (hx: x ∈ D.input)
    (J: Finset (Fin N)) (joins: ∀ w ∈ J,w ∈ (S.active x).erase x ∧
      2 ≤ (D.parents w ∩ S.active x).card) :
    (leaving D.parents (S.active x)).card + J.card ≤ 1 + S.activeExcess x:= by
  classical
  let A:= S.active x
  let L:= leaving D.parents A
  have memL (v: Fin N): v ∈ L ↔ v ∉ A ∧ ∃ q ∈ A,q ∈ D.parents v:= by simp [L,leaving]
  have root: x ∈ A:= by simp [A,OrderedCircuit.Sparse.active,D.inputValue _ _ hx]
  have tally:= sum_le_sum (s:= (univ: Finset (Fin N)))
    (f:= fun v => (if v ∈ A.erase x then 1 else 0) + (if v ∈ J then 1 else 0) +
        (if v ∈ L then 1 else 0)) (g:= fun v => (D.parents v ∩ A).card) (by
      intro v _
      by_cases hv: v ∈ A.erase x
      · have va:= mem_of_mem_erase hv
        have notL: v ∉ L:= fun h => ((memL v).mp h).1 va
        by_cases j: v ∈ J
        · simpa [hv,j,notL] using (joins v j).2
        · have pos:= Finset.card_pos.mpr (S.active_parent hx v va (ne_of_mem_erase hv))
          simpa [hv,j,notL] using pos
      · have nj: v ∉ J:= fun j => hv (joins v j).1
        by_cases lv: v ∈ L
        · obtain ⟨a,ha,hp⟩:= ((memL v).mp lv).2
          have pos: 0 < (D.parents v ∩ A).card:= card_pos.mpr ⟨a,mem_inter.mpr ⟨hp,ha⟩⟩
          simpa [hv,nj,lv] using pos
        · simp [hv,nj,lv])
  simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem root] at tally
  rw [← sum_uses D.parents A] at tally
  change _ ≤ ∑ w ∈ A,D.outdeg w at tally
  have total: (∑ w ∈ A,D.outdeg w) ≤ A.card + S.activeExcess x:= by
    have le: (∑ w ∈ A,D.outdeg w) ≤ ∑ w ∈ A,(1 + (D.outdeg w - 1)):= by
      exact sum_le_sum (fun w _ => by omega)
    simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at le
    exact le
  have nonempty: 0 < A.card:= card_pos.mpr ⟨x,root⟩
  change L.card + J.card ≤ 1 + S.activeExcess x
  omega
theorem touchBudget {N: Nat} {D: OrderedCircuit N} (S: D.Sparse) {x: Fin N}
    (inp: x ∈ D.input) (gates H: Finset (Fin N))
    (hit: ∀ g ∈ gates,RawTouch (D:=D) x g)
    (ors: ∀ g ∈ H,D.isOr g = true ∧ g ∈ (S.active x).erase x ∧
        2 ≤ (D.parents g ∩ S.active x).card) :
    gates.card + H.card ≤ 1 + S.activeExcess x:= by
  classical
  let A:= S.active x
  let J:= gates ∩ A
  let L:= leaving D.parents A
  have meets (g: Fin N) (mem: g ∈ J) :
      g ∈ (S.active x).erase x ∧ 2 ≤ (D.parents g ∩ S.active x).card:= by
    obtain ⟨mg,inside⟩:= mem_inter.mp mem
    have h:= hit g mg
    have notInput:= rawGate h
    have neq: g ≠ x:= fun eq => notInput (eq ▸ inp)
    have on:= S.active_eq.mp inside
    rw [D.gateValue _ _ notInput] at on
    have all: D.parents g ⊆ S.active x:= by
      simp [h.1] at on
      intro p mp
      exact S.active_eq.mpr (on p mp)
    exact ⟨mem_erase.mpr ⟨neq,inside⟩,by rw [Finset.inter_eq_left.mpr all,D.parentsCard _ notInput]⟩
  have dis: Disjoint J H:= by
    rw [Finset.disjoint_left]
    intro g gj gh
    have a:= (hit g (mem_inter.mp gj).1).1
    have b:= (ors g gh).1
    rw [a] at b
    contradiction
  have budget:= localJoins S inp (J ∪ H) (fun w h => (mem_union.mp h).elim
    (meets w) (fun e => (ors w e).2))
  rw [card_union_of_disjoint dis] at budget
  have leaves: gates \ A ⊆ L:= by
    intro g mg
    obtain ⟨atG,off⟩:= mem_sdiff.mp mg
    obtain ⟨_,p,mp,on⟩:= hit g atG
    simpa [L,leaving] using (show g ∉ A ∧ ∃ p ∈ A,p ∈ D.parents g from ⟨off,p,S.active_eq.mpr on,mp⟩)
  have less:= card_le_card leaves
  have total:= Finset.card_sdiff_add_card_inter gates A
  change L.card + ((gates ∩ A).card + H.card) ≤ _ at budget
  omega
theorem touchCommon {N: Nat} {D: OrderedCircuit N} (S: D.Sparse) {P: Fin N → Prop} (T X: Finset (Fin N)) {cap: Nat} (count: T.card < cap)
    (within: S.excess ≤ cap) (hT: ∀ w ∈ T,2 ≤ D.outdeg w)
    (nonempty: X.Nonempty)
    (each: ∀ v ∈ X,P v ∧
      ∑ w ∈ S.active v,residualFee D T w = cap - T.card) :
    ∃ p,2 ≤ D.outdeg p ∧ ∀ v ∈ X,p ∈ S.active v ∧ P v:= by
  obtain ⟨a,ha⟩:= nonempty
  have globalSplit:= residualSum univ T hT
  rw [univ_inter] at globalSplit
  change S.excess = _ at globalSplit
  have paid: ∃ p ∈ S.active a,0 < residualFee D T p:= by
    by_contra! none
    have zero: ∑ w ∈ S.active a,residualFee D T w = 0 :=
      sum_eq_zero fun w hw => Nat.eq_zero_of_le_zero (none w hw)
    have:= (each a ha).2
    omega
  obtain ⟨p,_,positive⟩:= paid
  refine ⟨p,by unfold residualFee at positive; omega,?_⟩
  intro v hv
  refine ⟨?_,(each v hv).1⟩
  by_contra absent
  have spent:= sum_le_sum_of_subset (f:= residualFee D T)
    (subset_univ (insert p (S.active v)))
  rw [sum_insert absent,(each v hv).2] at spent
  omega
def unmergedOr {N: Nat} {D: OrderedCircuit N} (S: D.Sparse) (x: Fin N): Prop :=
  ∀ g: Fin N,D.isOr g = true → (D.parents g ∩ S.active x).card ≤ 1
theorem saturatedTouch (R: Roster K qs) (cap: S.excess ≤ 6) (v: K.Class)
    (fork: K.numbered.unbranchMask.testBit v.val = false)
    (enough: actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val ≤
      used ((encode K (R.first ++ R.more)).getD v.val [])) :
    unmergedOr S (K.numbered.classWire v) ∧
      ∑ w ∈ S.active (K.numbered.classWire v),residualFee D (exits K) w =
        (exits K).card + spare (classes K.matching).length K.numbered.unbranchMask - (exits K).card:= by
  classical
  let rs:= R.first ++ R.more
  let ls:= (rs.filter (fun g => label K g v != 0)).map Prod.fst
  have unique: ls.Nodup:= R.nodups.sublist (List.filter_sublist.map Prod.fst)
  let x:= K.numbered.classWire v
  let A:= S.active x
  let T:= exits K
  have good (g: Fin N) (mem: g ∈ ls.toFinset): RawTouch (D:=D) x g:= by
    obtain ⟨p,hit,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp mem: g ∈ ls)
    obtain ⟨mr,on⟩:= List.mem_filter.mp hit
    obtain ⟨ni,op,_⟩:= (mem_filter.mp (R.producers p mr)).2
    exact (labelTouch K ni op v).mp (bne_iff_ne.mp on)
  have size: actualCap (classes K.matching).length K.numbered.unbranchMask (actualArcs K) v.val ≤ ls.toFinset.card:= by
    rw [List.toFinset_card_of_nodup unique]
    rw [encodeAt,used_filter] at enough
    simpa only [ls,List.length_map,rs] using enough
  simp only [actualCap,fork,Bool.false_eq_true,ite_false] at size
  have paid:= activated_card K v ((branching K).mp fork)
  change (A ∩ T).card ≤ _ at paid
  have br (w: Fin N) (h: w ∈ T):= allExits K h
  have global:= residualSum (D:=D) univ T br
  rw [univ_inter] at global
  change S.excess = _ at global
  have loc:= residualSum (D:=D) A T br
  change S.activeExcess x = _ at loc
  have fees:= sum_le_sum_of_subset (f:=residualFee D T) (subset_univ A)
  have high:= cap.trans (exits_card K cap)
  change S.excess ≤ T.card + spare (classes K.matching).length K.numbered.unbranchMask at high
  have inp: x ∈ D.input:= K.numbered.classWire_raw v
  have raw:= touchBudget S inp ls.toFinset ∅ good (by simp)
  simp only [card_empty,Nat.add_zero] at raw
  constructor
  · intro g isOr
    by_contra! big
    change 1 < (D.parents g ∩ A).card at big
    obtain ⟨p,hp⟩:= card_pos.mp (show 0 < (D.parents g ∩ A).card by omega)
    obtain ⟨read,active⟩:= mem_inter.mp hp
    have ni: g ∉ D.input:= by intro ig; simp [D.inputParents g ig] at read
    have on: g ∈ A:= S.active_eq.mpr (D.gate_true ni ⟨p,read,S.active_eq.mp active⟩ (by simp [isOr]))
    have extra:= touchBudget S inp ls.toFinset {g} good (by
      intro h mh
      obtain rfl:= mem_singleton.mp mh
      exact ⟨isOr,mem_erase.mpr ⟨fun e => ni (e ▸ inp),on⟩,big⟩)
    simp only [card_singleton] at extra
    omega
  · change (∑ w ∈ A,residualFee D T w) = T.card + spare (classes K.matching).length K.numbered.unbranchMask - T.card
    omega
theorem sharedTouches (X: Finset (Fin N)) (p: Fin N) (nonempty: X.Nonempty)
    (inputs: ∀ x ∈ X,x ∈ D.input) (branch: 2 ≤ D.outdeg p)
    (each: ∀ x ∈ X,p ∈ S.active x ∧ unmergedOr S x) :
    ∃ (e f: Fin N × Fin N),e ≠ f ∧
      (D.isOr e.1 = false ∧ e.2 ∈ D.parents e.1 ∧ ∀ x ∈ X,e.2 ∈ S.active x) ∧
      (D.isOr f.1 = false ∧ f.2 ∈ D.parents f.1 ∧ ∀ x ∈ X,f.2 ∈ S.active x):= by
  classical
  obtain ⟨seed,seedIn⟩:= nonempty
  let A: Finset (Fin N):= univ.filter fun w => ∀ x ∈ X,w ∈ S.active x
  have parts {w: Fin N} (hw: w ∈ A): ∀ x ∈ X,w ∈ S.active x:= (mem_filter.mp hw).2
  have pIn: p ∈ A:= mem_filter.mpr ⟨mem_univ _,fun x hx => (each x hx).1⟩
  let F (w: Fin N):= (D.parents w ∩ A).card
  let first:= A.min' ⟨p,pIn⟩
  have firstIn: first ∈ A:= A.min'_mem _
  have zero: F first = 0:= by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    have e:= mem_inter.mp hw
    exact (not_lt_of_ge (A.min'_le _ e.2)) (D.earlier e.1)
  have ors (g: Fin N): (if D.isOr g then F g else 0) ≤ if g ∈ A.erase first then 1 else 0:= by
    split
    next isOr =>
      by_cases pos: 0 < F g
      · obtain ⟨w,hw⟩:= card_pos.mp pos
        obtain ⟨read,wa⟩:= mem_inter.mp hw
        have ni: g ∉ D.input:= by intro ig; simp [D.inputParents g ig] at read
        have inside: g ∈ A:= mem_filter.mpr ⟨mem_univ _,fun x hx => S.active_eq.mpr
          (D.gate_true ni ⟨w,read,S.active_eq.mp (parts wa x hx)⟩ (by simp [isOr]))⟩
        have neq: g ≠ first:= by intro e; rw [e,zero] at pos; omega
        rw [if_pos (mem_erase.mpr ⟨neq,inside⟩)]
        have sub: D.parents g ∩ A ⊆ D.parents g ∩ S.active seed:= by
          intro w hw
          exact mem_inter.mpr ⟨(mem_inter.mp hw).1,parts (mem_inter.mp hw).2 seed seedIn⟩
        exact (card_le_card sub).trans ((each seed seedIn).2 g isOr)
      · have: F g = 0:= by omega
        simp [this]
    next => exact Nat.zero_le _
  have orSum:= Finset.sum_le_sum (s:= (univ: Finset (Fin N))) (fun w _ => ors w)
  simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem firstIn] at orSum
  have expense: 1 ≤ ∑ w ∈ A,(D.outdeg w - 1):= by
    have bound:= single_le_sum (s:= A) (f:= fun v => D.outdeg v - 1)
      (fun _ _ => Nat.zero_le _) pIn
    omega
  have total:= countWireEdges (D:=D) A (fun w hw => S.active_used (inputs seed seedIn) (parts hw seed seedIn))
  change (∑ g: Fin N,F g) = _ at total
  have split: (∑ g: Fin N,F g) =
      (∑ g: Fin N,if D.isOr g then F g else 0) +
      (∑ g: Fin N,if D.isOr g then 0 else F g):= by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro w _
    cases h: D.isOr w <;> simp [h]
  let E:= (univ: Finset (Fin N × Fin N)).filter fun e => D.isOr e.1 = false ∧ e.2 ∈ D.parents e.1 ∩ A
  have card: E.card = ∑ g: Fin N,if D.isOr g then 0 else F g:= by
    calc
      E.card = ∑ e: Fin N × Fin N,if D.isOr e.1 = false ∧ e.2 ∈ D.parents e.1 ∩ A then 1 else 0:= by simp [E]
      _ = _:= by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro g _
        cases h: D.isOr g <;> simp [h,F]
        congr 1
        ext w
        simp
  have positive: 0 < A.card:= card_pos.mpr ⟨p,pIn⟩
  obtain ⟨e,he,f,hf,ne⟩:= Finset.one_lt_card.mp (show 1 < E.card by omega)
  have translate (v: Fin N × Fin N) (h: v ∈ E):= (mem_filter.mp h).2
  obtain ⟨oe,me⟩:= translate e he
  obtain ⟨of_,mf⟩:= translate f hf
  exact ⟨e,f,ne,⟨oe,(mem_inter.mp me).1,parts (mem_inter.mp me).2⟩,
    ⟨of_,(mem_inter.mp mf).1,parts (mem_inter.mp mf).2⟩⟩
noncomputable def gateAddress (slot: Fin N × Bool) (other: Bool): Fin N × Fin N :=
  (slot.1,chosen K slot.1 (if other then !slot.2 else slot.2))
theorem locateTouch (R: Roster K qs) {vs: List Nat} (scope: ∀ v ∈ vs,v < (classes K.matching).length)
    {g p: Fin N} (nonempty: vs ≠ []) (op: D.isOr g = false) (read: p ∈ D.parents g)
    (paint: ∀ (v: K.Class),v.val ∈ vs → p ∈ S.active (K.numbered.classWire v)) :
    ∃ i: Fin (R.first ++ R.more).length,∃ bit: Bool,
      gateAddress K ((R.first ++ R.more)[i.val]) bit = (g,p) ∧
      paintsTouch vs (encode K (R.first ++ R.more)) i.val bit = true:= by
  classical
  let rs:= R.first ++ R.more
  obtain ⟨v,hv⟩:= List.exists_mem_of_ne_nil vs nonempty
  let a: K.Class:= ⟨v,scope v hv⟩
  have prod:= (producer_iff_touch K g).mpr ⟨a,op,p,read,S.active_eq.mp (paint a hv)⟩
  have mem: g ∈ rs.map Prod.fst:= R.sameGates.mem_iff.mpr (by simpa [reverseWires] using prod)
  obtain ⟨w,hw,eq⟩:= List.mem_map.mp mem
  obtain ⟨i,hi⟩:= List.mem_iff_get.mp hw
  change rs[i.val] = w at hi
  obtain ⟨ni,_,_⟩:= (mem_filter.mp prod).2
  obtain ⟨_,_,_,pars⟩:= chosen_spec K ni w.2
  rw [pars,Finset.mem_insert,Finset.mem_singleton] at read
  have same: (g,w.2) = w:= Prod.ext eq.symm rfl
  rcases read with left | right
  · refine ⟨i,false,?_,?_⟩
    · change gateAddress K (rs[i.val]) false = _
      rw [hi,←same]
      exact Prod.ext rfl left.symm
    · apply List.all_eq_true.mpr
      intro v hv
      let x: K.Class:= ⟨v,scope v hv⟩
      change (((encode K rs).getD x.val []).getD i.val 0).testBit 0 = true
      rw [encodeBit,hi,←same,(label_bits K (g,w.2) x).1,←left]
      exact S.active_eq.mp (paint x hv)
  · refine ⟨i,true,?_,?_⟩
    · change gateAddress K (rs[i.val]) true = _
      rw [hi,←same]
      exact Prod.ext rfl right.symm
    · apply List.all_eq_true.mpr
      intro v hv
      let x: K.Class:= ⟨v,scope v hv⟩
      change (((encode K rs).getD x.val []).getD i.val 0).testBit 1 = true
      rw [encodeBit,hi,←same,(label_bits K (g,w.2) x).2.1,←right]
      exact S.active_eq.mp (paint x hv)
theorem touch_columns_ok (R: Roster K qs) (cap: S.excess ≤ 6) :
    touchColumns (classes K.matching).length K.numbered.unbranchMask (actualArcs K)
      (encode K (R.first ++ R.more)) = true:= by
  classical
  let n:= (classes K.matching).length
  let u:= K.numbered.unbranchMask
  let rs:= R.first ++ R.more
  let cols:= encode K rs
  apply List.all_eq_true.mpr
  intro s hs
  let vs:= touchGroup n u (actualArcs K) cols s
  apply Bool.or_eq_true_iff.mpr
  by_cases empty: vs = []
  · left; change vs.isEmpty = true; simp [empty]
  right
  change decide (∃ i: Fin (cols.head?.getD []).length,∃ a: Bool,∃ j: Fin (cols.head?.getD []).length,∃ b: Bool,(i ≠ j ∨ a ≠ b) ∧ paintsTouch vs cols i.val a = true ∧ paintsTouch vs cols j.val b = true) = true
  apply decide_eq_true
  have detail (v: Nat) (h: v ∈ vs): v < n ∧ (!u.testBit v && decide (actualCap n u (actualArcs K) v ≤ used (cols.getD v []))) = true ∧
      supportedSource n u (actualArcs K) v s = true:= by
    obtain ⟨vr,p⟩:= List.mem_filter.mp h
    exact ⟨List.mem_range.mp vr,Bool.and_eq_true_iff.mp p⟩
  let indices: Finset K.Class:= univ.filter (fun a => a.val ∈ vs)
  let X:= indices.image K.numbered.classWire
  have inX (a: K.Class) (h: a.val ∈ vs): K.numbered.classWire a ∈ X :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨v0,vh⟩:= List.exists_mem_of_ne_nil vs empty
  let a0: K.Class:= ⟨v0,(detail v0 vh).1⟩
  have nonempty: X.Nonempty:= ⟨_,inX a0 vh⟩
  have input: ∀ x ∈ X,x ∈ D.input:= by
    intro x h
    obtain ⟨a,_,rfl⟩:= mem_image.mp h
    exact K.numbered.classWire_raw a
  have info (a: K.Class) (h: a ∈ indices) :=
    saturatedTouch K R cap a
      (by simpa using (Bool.and_eq_true_iff.mp (detail _ (mem_filter.mp h).2).2.1).1)
      (of_decide_eq_true (Bool.and_eq_true_iff.mp (detail _ (mem_filter.mp h).2).2.1).2)
  have origin: ∃ p,2 ≤ D.outdeg p ∧ ∀ x ∈ X,p ∈ S.active x ∧ unmergedOr S x:= by
    by_cases extra: s = n
    · have sp: 0 < spare n u:= by
        simpa [supportedSource,extra] using (detail _ vh).2.2
      apply touchCommon S (exits K) X (cap:= (exits K).card + spare n u) (by omega)
        (cap.trans (exits_card K cap)) (fun _ h => allExits K h) nonempty
      intro x hx
      obtain ⟨a,ha,rfl⟩:= mem_image.mp hx
      exact info a ha
    · have sb: s < n:= by have:= List.mem_range.mp hs; change s < n+1 at this; omega
      let j: K.Class:= ⟨s,sb⟩
      have supported (a: K.Class) (h: a.val ∈ vs) :
          BranchClass K j ∧ Activate K a j:= by
        have src:= (detail _ h).2.2
        simp only [supportedSource,beq_iff_eq,extra,ite_false,Bool.or_eq_true,List.contains_iff_mem] at src
        rcases src with same | arc
        · have e: j = a:= Fin.ext same
          subst a
          have ua:= Bool.and_eq_true_iff.mp (detail _ h).2.1
          exact ⟨(branching K).mp (by simpa using ua.1),S.own_end (K.numbered.classWire_raw j)⟩
        · have b:= (actual_arc K (a:=a) (b:=j)).mp arc
          exact ⟨b.2.2.1,b.2.2.2⟩
      refine ⟨D.endWire (K.numbered.classWire j),(supported a0 vh).1,?_⟩
      intro x hx
      obtain ⟨a,ha,rfl⟩:= mem_image.mp hx
      exact ⟨S.active_eq.mpr (supported a (mem_filter.mp ha).2).2,(info a ha).1⟩
  obtain ⟨p,big,each⟩:= origin
  obtain ⟨e,f,ne,⟨oe,me,ae⟩,⟨of_,mf,af⟩⟩:= sharedTouches X p nonempty input big each
  obtain ⟨i,a,ie,ci⟩:= locateTouch K R (vs:=vs) (fun v hv => (detail v hv).1) empty oe me
    (fun q hq => ae _ (inX q hq))
  obtain ⟨j,b,jf,cj⟩:= locateTouch K R (vs:=vs) (fun v hv => (detail v hv).1) empty of_ mf
    (fun q hq => af _ (inX q hq))
  have height:= encodeHeight K rs
  let ii: Fin (cols.head?.getD []).length:= ⟨i.val,height.symm ▸ i.isLt⟩
  let jj: Fin (cols.head?.getD []).length:= ⟨j.val,height.symm ▸ j.isLt⟩
  refine ⟨ii,a,jj,b,?_,ci,cj⟩
  by_contra! same
  obtain ⟨ij,ab⟩:= same
  have eq: i = j:= Fin.ext (show ii.val = jj.val from congrArg Fin.val ij)
  subst j
  subst b
  exact ne (ie.symm.trans jf)
noncomputable def footprint (w: Fin N): Nat :=
  rootMask (classes K.matching).length fun i => if h: i < (classes K.matching).length then
    D.value {K.numbered.classWire ⟨i,h⟩} w else false
theorem footprint_bit (w: Fin N) (v: K.Class) :
    (footprint K w).testBit v.val = D.value {K.numbered.classWire v} w:= by
  apply Bool.eq_iff_iff.mpr
  simp [footprint,rootMask_bit,v.isLt]
theorem footprint_outside (w: Fin N) {i: Nat} (hi: ¬ i < (classes K.matching).length) :
    (footprint K w).testBit i = false:= by
  apply Bool.eq_false_iff.mpr
  intro on
  exact hi (rootMask_bit.mp on).1
theorem footprint_ne (w: Fin N): footprint K w ≠ 0 ↔
    ∃ v: K.Class,D.value {K.numbered.classWire v} w = true:= by
  constructor
  · intro non
    by_contra! no
    apply non
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h: i < (classes K.matching).length
    · let v: K.Class:= ⟨i,h⟩
      simpa using (footprint_bit K w v).trans (Bool.eq_false_iff.mpr (no v))
    · simpa using footprint_outside K w h
  · rintro ⟨v,on⟩ zero
    have e:= (footprint_bit K w v).trans on
    simp [zero] at e
noncomputable def signals (g: Fin N × Bool): Nat × Nat :=
  (footprint K (chosen K g.1 g.2),footprint K (chosen K g.1 (!g.2)))
theorem footprint_gate {g: Fin N} (ni: g ∉ D.input) (o: Bool) :
    footprint K g = if D.isOr g then (signals K (g,o)).1 ||| (signals K (g,o)).2
      else (signals K (g,o)).1 &&& (signals K (g,o)).2:= by
  obtain ⟨_,_,_,pars⟩:= chosen_spec K ni o
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside: i < (classes K.matching).length
  · let v: K.Class:= ⟨i,inside⟩
    cases op: D.isOr g <;> simp only [op,Bool.false_eq_true,Bool.true_eq,ite_true,ite_false,
      signals,Nat.testBit_or,Nat.testBit_and]
    all_goals
      change (footprint K g).testBit v.val = _
      rw [footprint_bit]
      simp only [show i = v.val from rfl,footprint_bit,D.gateValue _ _ ni,op,pars]
    all_goals cases l: D.value {K.numbered.classWire v} (chosen K g o) <;>
      cases r: D.value {K.numbered.classWire v} (chosen K g (!o)) <;> simp [l,r]
  · cases op: D.isOr g <;> simp [op,signals,footprint_outside K _ inside,Nat.testBit_or,Nat.testBit_and]
theorem input_footprint {w: Fin N} (iw: w ∈ D.input) (raw: footprint K w ≠ 0) :
    ∃ v: K.Class,w = K.numbered.classWire v ∧ footprint K w = 2^v.val:= by
  obtain ⟨v,on⟩:= (footprint_ne K w).mp raw
  have e: w = K.numbered.classWire v:= by simpa [D.inputValue _ _ iw] using on
  refine ⟨v,e,?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h: i < (classes K.matching).length
  · let j: K.Class:= ⟨i,h⟩
    change (footprint K w).testBit j.val = _
    rw [footprint_bit,D.inputValue _ _ iw]
    by_cases same: j = v
    · subst v
      simp [e,Nat.testBit_two_pow,j]
    · have diff: w ≠ K.numbered.classWire j:= by
        intro wj
        exact same (K.numbered.classWire_injective (wj.symm.trans e))
      have neq: v.val ≠ i:= fun vi => same (Fin.ext vi.symm)
      simp [diff,Nat.testBit_two_pow,neq,Ne.symm neq]
  · have ne: v.val ≠ i:= by have:= v.isLt; omega
    simp [footprint_outside K w h,Nat.testBit_two_pow,ne,Ne.symm ne]
theorem decode_signals (rs: List (Fin N × Bool)) (j: Fin rs.length) :
    decodeRow (encode K rs) j.val = signals K rs[j.val]:= by
  have size: (encode K rs).length = (classes K.matching).length:= by simp [encode]
  apply Prod.ext
  all_goals apply Nat.eq_of_testBit_eq; intro i; apply Bool.eq_iff_iff.mpr
  all_goals simp only [decodeRow,signals,rootMask_bit,size]
  · by_cases hi: i < (classes K.matching).length
    · let v: K.Class:= ⟨i,hi⟩
      change (_ ∧ (((encode K rs).getD v.val []).getD j.val 0).testBit 0 = true) ↔
        (footprint K _).testBit v.val = true
      rw [encodeBit,footprint_bit,(label_bits K rs[j.val] v).1]
      simp [hi]
    · simp [hi,footprint_outside K _ hi]
  · by_cases hi: i < (classes K.matching).length
    · let v: K.Class:= ⟨i,hi⟩
      change (_ ∧ (((encode K rs).getD v.val []).getD j.val 0).testBit 1 = true) ↔
        (footprint K _).testBit v.val = true
      rw [encodeBit,footprint_bit,(label_bits K rs[j.val] v).2.1]
      simp [hi]
    · simp [hi,footprint_outside K _ hi]
theorem roster_masks (rs: List (Fin N × Bool)): maskRows (encode K rs) = rs.map (signals K):= by
  unfold maskRows
  rw [encodeHeight]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h: i < rs.length:= by simpa using h1
    simpa using decode_signals K rs ⟨i,h⟩
theorem gate_membership {w: Fin N} (ni: w ∉ D.input) (o: Bool) :
    w ∈ producers K ↔ D.isOr w = false ∧ ((signals K (w,o)).1 ≠ 0 ∨ (signals K (w,o)).2 ≠ 0):= by
  obtain ⟨l,_,_,ps⟩:= chosen_spec K ni o
  have r: chosen K w (!o) ∈ D.parents w:= by simp [ps]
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
    · obtain ⟨v,on⟩:= (footprint_ne K _).mp left
      exact ⟨v,op,_,l,on⟩
    · obtain ⟨v,on⟩:= (footprint_ne K _).mp right
      exact ⟨v,op,_,r,on⟩
noncomputable def strictGates: Finset (Fin N):= by
  classical
  exact univ.filter fun w => w ∉ D.input ∧ D.isOr w = true ∧
    (signals K (w,false)).1 ≠ footprint K w ∧ (signals K (w,false)).2 ≠ footprint K w
noncomputable def emptyJoins: Finset (Fin N):= by
  classical exact (producers K).filter (fun w => twoLive (signals K (w,false)))
theorem mass_account :
    (strictGates K).card + (producers K).card + (emptyJoins K).card ≤ S.excess + (classes K.matching).length:= by
  classical
  let A:= univ.filter fun w => footprint K w = 0
  let I:= D.input
  let F (w: Fin N):= (D.parents w ∩ A).card
  have zeroUse (w: Fin N) :
      (if w ∈ strictGates K then 1 else 0) + (if w ∈ producers K then 1 else 0) +
      (if w ∈ emptyJoins K then 1 else 0) + F w ≤
      (if w ∈ (univ \ I) then 1 else 0) + (if w ∈ (A \ I) then 1 else 0):= by
    by_cases iw: w ∈ I
    · have off: w ∉ producers K:= by intro p; exact (mem_filter.mp p).2.1 iw
      simp [F,emptyJoins,strictGates,I,show w ∈ D.input from iw,off,D.inputParents _ iw]
    have ni: w ∉ D.input:= iw
    obtain ⟨_,_,diff,pars⟩:= chosen_spec K ni false
    let a:= (signals K (w,false)).1
    let b:= (signals K (w,false)).2
    have read: F w = (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0):= by
      have neq: chosen K w false ≠ chosen K w true:= diff.symm
      change ((D.parents w) ∩ A).card = _
      rw [pars]
      by_cases h: a = 0 <;> by_cases k: b = 0
      all_goals
        simp only [a,b,signals,Bool.not_false] at h k
        simp [A,h,k,Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,Finset.singleton_inter_of_mem,
          Finset.singleton_inter_of_notMem,neq,a,b,signals]
    have p:= gate_membership K ni false
    change w ∈ producers K ↔ D.isOr w = false ∧ (a≠0 ∨ b≠0) at p
    have value:= footprint_gate K ni false
    change footprint K w = if D.isOr w then a ||| b else a &&& b at value
    have st: w ∈ strictGates K ↔ D.isOr w = true ∧ a ≠ footprint K w ∧ b ≠ footprint K w:= by
      simp [strictGates,ni,a,b]
    have ej: w ∈ emptyJoins K ↔ w ∈ producers K ∧ a ≠ 0 ∧ b ≠ 0 ∧ a &&& b = 0:= by
      simp [emptyJoins,twoLive,a,b,and_assoc]
    simp only [mem_sdiff,mem_univ,true_and,iw,not_false_eq_true,and_true,ite_true,mem_filter,
      A,read,st,ej,p]
    cases op: D.isOr w <;> by_cases az: a = 0 <;> by_cases bz: b = 0
    all_goals simp_all
    all_goals split_ifs <;> omega
  have all:= sum_le_sum (s:= (univ: Finset (Fin N))) (fun w _ => zeroUse w)
  simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at all
  have uses: A.card ≤ (∑ w: Fin N,F w) + 1:= by
    have lt:= Finset.sum_le_sum (s:= A.erase S.output) (f:= fun _ => 1) (g:= D.outdeg)
      (fun w h => S.everyWireUsed w (ne_of_mem_erase h))
    have subset:= sum_le_sum_of_subset (f:= D.outdeg) (erase_subset S.output A)
    have count: (∑ w ∈ A,D.outdeg w) = ∑ w: Fin N,F w:= sum_uses D.parents A
    have erase: A.card - 1 ≤ (A.erase S.output).card:= Finset.pred_card_le_card_erase
    simp only [←card_eq_sum_ones] at lt
    omega
  have inputs: (I \ A).card ≤ (classes K.matching).length:= by
    have sub: I \ A ⊆ (univ: Finset K.Class).image K.numbered.classWire:= by
      intro w hw
      obtain ⟨iw,off⟩:= mem_sdiff.mp hw
      have raw: footprint K w ≠ 0:= fun h => off (mem_filter.mpr ⟨mem_univ _,h⟩)
      obtain ⟨v,e,_⟩:= input_footprint K iw raw
      exact mem_image.mpr ⟨v,mem_univ _,e.symm⟩
    exact (card_le_card sub).trans (by simpa using (card_image_le (s:=(univ: Finset K.Class)) (f:=K.numbered.classWire)))
  have total:= S.excess_count (Nat.zero_lt_of_lt S.output.isLt)
  change S.excess + (N-1) = 2*(N - I.card) at total
  have ia:= card_sdiff_add_card_inter I A
  have ai:= card_sdiff_add_card_inter A I
  rw [inter_comm A I] at ai
  rw [Finset.card_sdiff_of_subset (subset_univ I),card_univ,Fintype.card_fin] at all
  have iBound: I.card ≤ N:= by simpa using card_le_card (subset_univ I)
  have nonzero:= S.output.isLt
  omega
theorem counted_joins (R: Roster K qs) :
    (maskRows (encode K (R.first ++ R.more))).countP twoLive = (emptyJoins K).card:= by
  classical
  let rs:= R.first ++ R.more
  let ls:= (rs.filter (fun p => twoLive (signals K p))).map Prod.fst
  have unique: ls.Nodup:= R.nodups.sublist (List.filter_sublist.map Prod.fst)
  have orient (p: Fin N × Bool): twoLive (signals K p) = twoLive (signals K (p.1,false)):= by
    rcases p with ⟨g,o⟩
    cases o <;> simp [signals,twoLive,Nat.and_comm,Bool.and_comm,Bool.and_left_comm,Bool.and_assoc]
  have eq: ls.toFinset = emptyJoins K:= by
    ext g
    simp only [ls,List.mem_toFinset,List.mem_map,emptyJoins,mem_filter]
    constructor
    · rintro ⟨p,h,rfl⟩
      obtain ⟨pr,on⟩:= List.mem_filter.mp h
      exact ⟨R.producers p pr,(orient p) ▸ on⟩
    · rintro ⟨pr,on⟩
      have m:= R.sameGates.mem_iff.mpr (by simpa [reverseWires] using pr)
      obtain ⟨p,hp,rfl⟩:= List.mem_map.mp m
      exact ⟨p,List.mem_filter.mpr ⟨hp,(orient p).symm ▸ on⟩,rfl⟩
  rw [←eq,List.toFinset_card_of_nodup unique,roster_masks,List.countP_map,List.countP_eq_length_filter]
  simp only [ls,rs,Function.comp_def,List.length_map]
theorem projected_size (R: Roster K qs) :
    (maskRows (encode K (R.first ++ R.more))).length = (producers K).card:= by
  have h:= R.sameGates.length_eq
  simpa [roster_masks,reverseWires] using h
set_option maxHeartbeats 1500000 in
theorem actual_decomposition (R: Roster K qs) (cap: S.excess ≤ 6) :
    let n:= (classes K.matching).length
    let rows:= maskRows (encode K (R.first ++ R.more))
    let seeds:= (maskSeeds n rows).toFinset
    ∃ U: Finset Nat,U.card ≤ (strictGates K).card ∧ (maskNeeds n rows).toFinset ⊆ U ∧
      rows.length + rows.countP twoLive + U.card ≤ 6+n ∧
      ∀ w ∈ U,∃ a ∈ seeds ∪ U,∃ b ∈ seeds ∪ U,a<w ∧ b<w ∧ a ||| b = w:= by
  classical
  let n:= (classes K.matching).length
  let rs:= R.first ++ R.more
  let rows:= maskRows (encode K rs)
  let seeds:= (maskSeeds n rows).toFinset
  let V:= (univ: Finset (Fin N)).image (footprint K)
  let U:= V \ seeds
  have before (w: Fin N): footprint K w ∈ seeds ∪ U:= by
    by_cases hit: footprint K w ∈ seeds
    · exact mem_union_left _ hit
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ w),hit⟩)
  have prodSeed {g: Fin N} (p: g ∈ producers K): footprint K g ∈ seeds:= by
    have mem:= R.sameGates.mem_iff.mpr (by simpa [reverseWires] using p)
    obtain ⟨slot,hw,hg⟩:= List.mem_map.mp mem
    have gw: signals K slot ∈ rows:= by simpa [rows,rs,roster_masks] using List.mem_map_of_mem (f:=signals K) hw
    obtain ⟨ni,op,_⟩:= (mem_filter.mp p).2
    have out:= footprint_gate K ni slot.2
    have eqw: (g,slot.2) = slot:= Prod.ext hg.symm rfl
    simp only [op,Bool.false_eq_true,ite_false,eqw] at out
    apply List.mem_toFinset.mpr
    simp only [maskSeeds,List.mem_cons,List.mem_append]
    right; right
    exact List.mem_map.mpr ⟨_,gw,out.symm⟩
  have generation (w: Nat) (hw: w ∈ U) :
      ∃ g ∈ strictGates K,footprint K g = w ∧
      ∃ a ∈ seeds ∪ U,∃ b ∈ seeds ∪ U,a<w ∧ b<w ∧ a ||| b=w:= by
    obtain ⟨known,off⟩:= mem_sdiff.mp hw
    obtain ⟨v,_,xv⟩:= mem_image.mp known
    let occursAt:= (univ: Finset (Fin N)).filter fun g => footprint K g = w
    have yes: occursAt.Nonempty:= ⟨v,mem_filter.mpr ⟨mem_univ _,xv⟩⟩
    let g:= occursAt.min' yes
    have eq:= (mem_filter.mp (occursAt.min'_mem yes)).2
    change footprint K g = w at eq
    have nz: w ≠ 0:= by intro e; exact off (by simp [seeds,maskSeeds,e])
    have ni: g ∉ D.input:= by
      intro inp
      obtain ⟨v,_,h⟩:= input_footprint K inp (eq ▸ nz)
      apply off
      apply List.mem_toFinset.mpr
      simp only [maskSeeds,List.mem_cons,List.mem_append]
      right;left
      exact List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,h.symm.trans eq⟩
    have nonprod: g ∉ producers K:= fun p => off (eq ▸ prodSeed p)
    have a:= (chosen_spec K ni false)
    let l:= chosen K g false
    let r:= chosen K g true
    have left: l ∈ D.parents g:= a.1
    have right: r ∈ D.parents g:= by simp [a.2.2.2,r]
    have diff {p: Fin N} (read: p ∈ D.parents g): footprint K p ≠ w:= by
      intro h
      have bound:= occursAt.min'_le p (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact (not_lt_of_ge bound) (D.earlier read)
    have val:= footprint_gate K ni false
    change footprint K g = if D.isOr g then footprint K l ||| footprint K r else footprint K l &&& footprint K r at val
    have op: D.isOr g = true:= by
      cases h: D.isOr g
      · have ns:= (gate_membership K ni false).not.mp nonprod
        simp only [h,true_and,not_or,ne_eq,not_not] at ns
        change footprint K l = 0 ∧ footprint K r = 0 at ns
        simp [h,ns.1,ns.2,eq,nz] at val
      · rfl
    rw [op,if_pos rfl,eq] at val
    have live: g ∈ strictGates K:= mem_filter.mpr ⟨mem_univ _,ni,op,
      (by change footprint K l ≠ footprint K g; rw [eq]; exact diff left),
      (by change footprint K r ≠ footprint K g; rw [eq]; exact diff right)⟩
    refine ⟨g,live,eq,_,before l,_,before r,?_,?_,val.symm⟩
    · rw [val]
      exact lt_of_le_of_ne Nat.left_le_or (fun e => diff left (e.trans val.symm))
    · rw [val]
      exact lt_of_le_of_ne Nat.right_le_or (fun e => diff right (e.trans val.symm))
  have sub: U ⊆ (strictGates K).image (footprint K):= by
    intro w hw
    obtain ⟨g,mg,eq,_⟩:= generation w hw
    exact mem_image.mpr ⟨g,mg,eq⟩
  have bound:= (card_le_card sub).trans card_image_le
  have ac:= mass_account K
  have sz:= projected_size K R
  have two:= counted_joins K R
  change rows.length = _ at sz
  change rows.countP twoLive = _ at two
  refine ⟨U,bound,?_,by change rows.length + rows.countP twoLive + U.card ≤ 6+n; dsimp [n]; omega,?_⟩
  · intro w hw
    obtain ⟨mw,hno⟩:= List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hw))
    obtain ⟨p,pr,h⟩:= List.mem_flatMap.mp mw
    obtain ⟨slot,mr,rfl⟩:= List.mem_map.mp (show p ∈ rs.map (signals K) by simpa only [rows,roster_masks] using pr)
    have av: w ∈ V:= by
      rcases List.mem_cons.mp h with e|h
      · exact mem_image.mpr ⟨chosen K slot.1 slot.2,mem_univ _,e.symm⟩
      · have e:= List.mem_singleton.mp h
        exact mem_image.mpr ⟨chosen K slot.1 (!slot.2),mem_univ _,e.symm⟩
    refine mem_sdiff.mpr ⟨av,?_⟩
    intro hit
    have yes:= List.contains_iff_mem.mpr (List.mem_toFinset.mp hit)
    change (!(maskSeeds n rows).contains w) = true at hno
    change (maskSeeds n rows).contains w = true at yes
    rw [yes] at hno
    contradiction
  · intro w hw
    obtain ⟨_,_,_,out⟩:= generation w hw
    exact out
theorem mass_ok (R: Roster K qs) (cap: S.excess ≤ 6) :
    massReplay 6 (classes K.matching).length (encode K (R.first ++ R.more)) = true:= by
  classical
  obtain ⟨U,_,sub,bound,joins⟩:= actual_decomposition K R cap
  let rows:= maskRows (encode K (R.first ++ R.more))
  let n:= (classes K.matching).length
  let need:= maskNeeds n rows
  have nd: need.Nodup:= List.nodup_dedup _
  have small:= card_le_card sub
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
theorem strict_floor (R: Roster K qs) (cap: S.excess ≤ 6) (limit fuel: Nat)
    (reject: let rows:= maskRows (encode K (R.first ++ R.more))
              let n:= (classes K.matching).length
              feasibleUnions (maskSeeds n rows) limit fuel (maskNeeds n rows) = false) :
    limit < (strictGates K).card:= by
  by_contra! low
  obtain ⟨U,cost,sub,_,joins⟩:= actual_decomposition K R cap
  have accepted:= feasible_sound _ U limit (cost.trans low) joins fuel _
    (List.nodup_dedup _) sub
  dsimp only [maskNeeds] at reject
  rw [reject] at accepted
  contradiction
end Target.Producer
namespace ProducerOrder
def triMasks: List Nat:= [0,128,136,160,168,170,192,200,204,224,232,234,236,238,240,248,250,252,254]
def index3 (a b c: Bool): Nat:= a.toNat + 2 * b.toNat + 4 * c.toNat
def render3 (k a b c: Nat): Nat :=
  let all:= a ||| b ||| c
  let na:= all ^^^ a
  let nb:= all ^^^ b
  let nc:= all ^^^ c
  (if k.testBit 1 then a &&& nb &&& nc else 0) |||
  (if k.testBit 2 then na &&& b &&& nc else 0) |||
  (if k.testBit 3 then a &&& b &&& nc else 0) |||
  (if k.testBit 4 then na &&& nb &&& c else 0) |||
  (if k.testBit 5 then a &&& nb &&& c else 0) |||
  (if k.testBit 6 then na &&& b &&& c else 0) |||
  (if k.testBit 7 then a &&& b &&& c else 0)
theorem render3_bit (k a b c p: Nat) (hz: k.testBit 0 = false) :
    (render3 k a b c).testBit p = k.testBit (index3 (a.testBit p) (b.testBit p) (c.testBit p)):= by
  have I (i v: Nat): (if k.testBit i then v else 0).testBit p = (k.testBit i && v.testBit p):= by
    cases k.testBit i <;> simp
  unfold render3
  simp only [Nat.testBit_or,I,Nat.testBit_and,Nat.testBit_xor]
  cases a.testBit p <;> cases b.testBit p <;> cases c.testBit p <;> simp [index3,hz]
theorem triZero: triMasks.all (fun k => !k.testBit 0) = true:= by decide
theorem triClosed: triMasks.all (fun i => triMasks.all (fun j =>
    triMasks.contains (i ||| j) && triMasks.contains (i &&& j))) = true:= by decide +kernel
theorem maskZero {k: Nat} (h: k ∈ triMasks): k.testBit 0 = false:= by
  simpa using List.all_eq_true.mp triZero k h
theorem tri_a (a b c: Bool): Nat.testBit 170 (index3 a b c) = a:= by
  cases a <;> cases b <;> cases c <;> decide
theorem tri_b (a b c: Bool): Nat.testBit 204 (index3 a b c) = b:= by
  cases a <;> cases b <;> cases c <;> decide
theorem tri_c (a b c: Bool): Nat.testBit 240 (index3 a b c) = c:= by
  cases a <;> cases b <;> cases c <;> decide
theorem asThree {w a b c: Nat} (h: Closure [a,b,c] w) :
    ∃ k ∈ triMasks,render3 k a b c = w:= by
  induction h with
  | zero => refine ⟨0,by decide,?_⟩; simp [render3]
  | prev mem =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · refine ⟨170,by decide,Nat.eq_of_testBit_eq fun p => ?_⟩
      rw [render3_bit _ _ _ _ _ (by decide)]
      exact tri_a _ _ _
    · refine ⟨204,by decide,Nat.eq_of_testBit_eq fun p => ?_⟩
      rw [render3_bit _ _ _ _ _ (by decide)]
      exact tri_b _ _ _
    · refine ⟨240,by decide,Nat.eq_of_testBit_eq fun p => ?_⟩
      rw [render3_bit _ _ _ _ _ (by decide)]
      exact tri_c _ _ _
  | join _ _ x y =>
    obtain ⟨i,hi,rfl⟩:= x
    obtain ⟨j,hj,rfl⟩:= y
    have mem:= List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp triClosed i hi) j hj)).1
    refine ⟨i ||| j,mem,Nat.eq_of_testBit_eq fun p => ?_⟩
    simp only [Nat.testBit_or,render3_bit _ _ _ _ _ (maskZero mem),render3_bit _ _ _ _ _ (maskZero hi),render3_bit _ _ _ _ _ (maskZero hj)]
  | meet _ _ x y =>
    obtain ⟨i,hi,rfl⟩:= x
    obtain ⟨j,hj,rfl⟩:= y
    have mem:= List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp triClosed i hi) j hj)).2
    refine ⟨i &&& j,mem,Nat.eq_of_testBit_eq fun p => ?_⟩
    simp only [Nat.testBit_and,render3_bit _ _ _ _ _ (maskZero mem),render3_bit _ _ _ _ _ (maskZero hi),render3_bit _ _ _ _ _ (maskZero hj)]
def threeWords: List Nat → List Nat
  | a :: b :: c :: _ => (triMasks.map (fun k => render3 k a b c)).eraseDups
  | xs => small xs
theorem inThree {ws: List Nat} (len: ws.length ≤ 3) {w: Nat} (h: Closure ws w): w ∈ threeWords ws:= by
  rcases ws with _ | ⟨a,_ | ⟨b,_ | ⟨c,s⟩⟩⟩
  · exact in_small (by decide) h
  · exact in_small (by simp) h
  · exact in_small (by simp) h
  · have empty: s = []:= List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
    subst s
    obtain ⟨k,hk,eq⟩:= asThree h
    simpa [threeWords] using (List.mem_map.mpr ⟨k,hk,eq⟩: w ∈ triMasks.map (fun k => render3 k a b c))
def common (p neg: Nat): List Nat → Nat
  | [] => neg
  | w :: ws => if w.testBit p then w &&& common p neg ws else common p neg ws
theorem common_spec {p n neg: Nat} {ws: List Nat} (h: (common p neg ws).testBit n = true) :
    neg.testBit n = true ∧ ∀ w ∈ ws,w.testBit p = true → w.testBit n = true:= by
  induction ws with
  | nil => exact ⟨h,by simp⟩
  | cons w ws ih =>
    cases v: w.testBit p
    · simp [common,v] at h
      obtain ⟨hn,hw⟩:= ih h
      exact ⟨hn,by simpa [v] using hw⟩
    · simp [common,v] at h
      obtain ⟨hn,hw⟩:= ih h.2
      exact ⟨hn,by simpa [v,h.1] using hw⟩
def fourBlocked (positives: List Nat) (neg: Nat) (ws: List Nat): Bool :=
  positives.any fun p => common p neg ws != 0
theorem blocked_sound {ps: List Nat} {neg t: Nat} (pos: ∀ p ∈ ps,t.testBit p = true)
    (off: ∀ n,neg.testBit n = true → t.testBit n = false) {ws: List Nat}
    (yes: fourBlocked ps neg ws = true): ¬ Closure ws t:= by
  intro final
  obtain ⟨p,hp,h⟩:= List.any_eq_true.mp yes
  have ne: common p neg ws ≠ 0:= by simpa using h
  obtain ⟨n,hn⟩: ∃ n,(common p neg ws).testBit n = true:= by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq fun i => by simpa using no i)
  obtain ⟨negative,all⟩:= common_spec hn
  exact Bool.false_ne_true ((off n negative).symm.trans (final.monoAt all (pos p hp)))
def fourHistories: List Pair → List (List Nat)
  | [] => [[]]
  | (a,b)::more => (fourHistories more).flatMap fun ws =>
      let opts:= threeWords ws
      let made:= opts.flatMap fun u => opts.map fun v => (a ||| u) &&& (b ||| v)
      made.eraseDups.map (· :: ws)
theorem inFour {rs: List Pair} {ws: List Nat} (g: Generated rs ws) (len: rs.length ≤ 4) :
    ws ∈ fourHistories rs:= by
  induction g with
  | nil => simp [fourHistories]
  | @gate old s a b u v prev lu rv ih =>
    have sl: s.length ≤ 3:= by rw [prev.length_eq]; simp only [List.length_cons] at len; omega
    refine List.mem_flatMap.mpr ⟨s,ih (by simp only [List.length_cons] at len; omega),?_⟩
    apply List.mem_map.mpr
    refine ⟨(a ||| u) &&& (b ||| v),?_,rfl⟩
    simpa using (List.mem_flatMap.mpr ⟨u,inThree sl lu,List.mem_map.mpr ⟨v,inThree sl rv,rfl⟩⟩ :
      (a ||| u) &&& (b ||| v) ∈ (threeWords s).flatMap (fun x => (threeWords s).map (fun y => (a ||| x) &&& (b ||| y))))
def exactFour (t width: Nat) (rev: List Pair): Bool :=
  let all:= 2 ^ width - 1
  let neg:= all &&& (all ^^^ t)
  let ps:= (List.range width).filter fun p => t.testBit p
  decide (rev.length ≤ 4) && (fourHistories rev).all (fourBlocked ps neg)
theorem exactFour_sound {t width: Nat} {rev: List Pair}
    (yes: exactFour t width rev = true) {ws: List Nat} (generated: Generated rev ws): ¬ Closure ws t:= by
  have both:= Bool.and_eq_true_iff.mp yes
  apply blocked_sound (t:= t) (fun p hp => (List.mem_filter.mp hp).2) _
    (List.all_eq_true.mp both.2 _ (inFour generated (of_decide_eq_true both.1)))
  intro n h
  generalize hm: 2 ^ width - 1 = m at h
  simp only [Nat.testBit_and,Nat.testBit_xor] at h
  revert h
  cases m.testBit n <;> cases t.testBit n <;> decide
end ProducerOrder
open Group4.Fanout Group4.CutCheck Group4.Finite
open Target ProducerOrder
namespace ProducerOrder
def starts (p: Nat) (a: Pair):= a.1.testBit p && a.2.testBit p
def distinguishes (p n: Nat) (a: Pair) :=
  (a.1.testBit p && !a.1.testBit n) || (a.2.testBit p && !a.2.testBit n)
theorem appears {rs: List Pair} (p n: Nat) (off: ∀ a ∈ rs,starts p a = false) :
    (survey p n rs).1 = false:= by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    rw [survey]
    have h:= off a (by simp)
    exact Bool.or_eq_false_iff.mpr ⟨ih (fun b hb => off b (by simp [hb])),h⟩
theorem keeps {rs: List Pair} (p n: Nat) (off: ∀ a ∈ rs,distinguishes p n a = false) :
    (survey p n rs).2 = true:= by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    rw [survey]
    have h:= off a (by simp)
    have old:= ih (fun b hb => off b (by simp [hb]))
    simp only [distinguishes,Bool.or_eq_false_iff,Bool.and_eq_false_imp,Bool.not_eq_false'] at h
    have sideA: (!a.1.testBit p || a.1.testBit n) = true:= by
      cases e: a.1.testBit p <;> simp [e,h.1]
    have sideB: (!a.2.testBit p || a.2.testBit n) = true:= by
      cases e: a.2.testBit p <;> simp [e,h.2]
    simp [sideA,sideB,old]
def potential (rs: List Pair): Bool :=
  (List.range 30).all fun p => !table.testBit p || (rs.any (starts p) &&
    (List.range 30).all fun n => table.testBit n || rs.any (distinguishes p n))
theorem potentialOfRealization {N: Nat} {D: OrderedCircuit N} {S: D.Sparse}
    (K: Realization S) {fam: List Pair} (perm: (ProducerWire.chronological K).Perm fam) :
    potential fam = true:= by
  let ws:= (ProducerWire.reverseWires K).map (ProducerWire.reading K)
  have generated:= ProducerWire.generated K
  have final: Closure ws table:= ProducerWire.final_in_closure K
  have physical (a: Pair) (h: a ∈ (ProducerWire.chronological K).reverse): a ∈ fam :=
    perm.mem_iff.mp (List.mem_reverse.mp h)
  apply List.all_eq_true.mpr
  intro p _
  by_cases yes: table.testBit p = true
  · simp only [yes,Bool.not_true,Bool.false_or,Bool.and_eq_true]
    constructor
    · by_contra! no
      have allOff (a: Pair) (ha: a ∈ (ProducerWire.chronological K).reverse): starts p a = false:= by
        apply Bool.eq_false_iff.mpr
        intro on
        exact no (List.any_eq_true.mpr ⟨a,physical a ha,on⟩)
      have zero:= (survey_sound generated p 0).1 (appears p 0 allOff)
      exact Bool.false_ne_true ((final.zeroAt zero).symm.trans yes)
    · apply List.all_eq_true.mpr
      intro n _
      by_cases nz: table.testBit n = true
      · simp [nz]
      · simp only [Bool.eq_false_iff.mpr nz,Bool.false_or]
        by_contra! no
        have allOff (a: Pair) (ha: a ∈ (ProducerWire.chronological K).reverse) :
            distinguishes p n a = false:= by
          apply Bool.eq_false_iff.mpr
          intro on
          exact no (List.any_eq_true.mpr ⟨a,physical a ha,on⟩)
        exact nz (final.monoAt ((survey_sound generated p n).2 (keeps p n allOff)) yes)
  · simp [Bool.eq_false_iff.mpr yes]
end ProducerOrder
namespace Target.Producer
open Group4 Group4.Finite Group4.CutCheck Group4.Fanout Target
def touched (m: Matching) (qs: List Cut): Bool :=
  qs.all fun c => (List.range (classes m).length).any fun v => Group4.CutCheck.touches v c
set_option maxHeartbeats 1000000 in
theorem physical_feasible {N: Nat} {D: OrderedCircuit N} {S: D.Sparse}
    (K: Realization S) (bound: S.excess ≤ 6) :
    Feasible (exactModel K bound)
      (rootCuts (classes K.matching).length (forcedGraph K.matching true)
        (forcedGraph K.matching false) K.numbered.unbranchMask):= by
  let rep:= K.numbered.classWire
  let neighbor (v: K.Class):= hasNeighbor K bound v
  let G:= forcedGraph K.matching true
  let Z:= forcedGraph K.matching false
  have on (a b: K.Class) (h: rootEdge G a.val b.val = true): S.Adj (rep a) (rep b) :=
    (K.numbered.graph_bit a b).mp (K.forced_arc_correct (label:= true) (v:= a) (w:= b) h)
  have off (a b: K.Class) (h: rootEdge Z a.val b.val = true): ¬ S.Adj (rep a) (rep b):= by
    intro e
    have y:= (K.numbered.graph_bit a b).mpr e
    rw [K.forced_arc_correct (label:= false) (v:= a) (w:= b) h] at y
    contradiction
  have weak:= rootCuts_feasible S rep K.numbered.classWire_raw K.numbered.classWire_end_injective
    neighbor G Z K.numbered.unbranchMask 6 on off K.numbered.unbranch_mask_bit bound
  intro c mem
  obtain ⟨bare,code,p⟩:= weak c mem
  exact ⟨bare,code,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩
end Target.Producer
namespace EntryBudget
abbrev Side:= Nat × Nat
abbrev Offer:= Nat × Nat
def additions (offers: List Offer) (foot: Nat): List Nat :=
  match offers with
  | [] => [0]
  | (i,v)::rest =>
    let old:= additions rest foot
    if foot.testBit i then old ++ old.map (· ||| v) else old
end EntryBudget
namespace EntryBudget
theorem additions_zero (entries: List Offer) (f: Nat): 0 ∈ additions entries f:= by
  induction entries with
  | nil => simp [additions]
  | cons e es ih =>
    rcases e with ⟨i,v⟩
    simp only [additions]
    split
    · exact List.mem_append_left _ ih
    · exact ih
theorem additions_cons (e: Offer) {es: List Offer} {f w: Nat}
    (h: w ∈ additions es f): w ∈ additions (e::es) f:= by
  rcases e with ⟨i,v⟩
  simp only [additions]
  split
  · exact List.mem_append_left _ h
  · exact h
theorem additions_take {es: List Offer} {i v f w: Nat} (hf: f.testBit i = true)
    (h: w ∈ additions es f): w ||| v ∈ additions ((i,v)::es) f:= by
  simp only [additions,hf,ite_true,List.mem_append,List.mem_map]
  exact Or.inr ⟨w,h,rfl⟩
theorem additions_join (es: List Offer) {f g x y: Nat} (hx: x ∈ additions es f)
    (hy: y ∈ additions es g): x ||| y ∈ additions es (f ||| g):= by
  induction es generalizing x y with
  | nil => simp_all [additions]
  | cons e es ih =>
    rcases e with ⟨i,v⟩
    have decomp {s w: Nat} (h: w ∈ additions ((i,v)::es) s) :
        w ∈ additions es s ∨ ∃ q ∈ additions es s,s.testBit i = true ∧ w = q ||| v:= by
      simp only [additions] at h
      split at h
      · rename_i b
        rcases List.mem_append.mp h with keep | add
        · exact Or.inl keep
        · obtain ⟨q,m,rfl⟩:= List.mem_map.mp add
          exact Or.inr ⟨q,m,b,rfl⟩
      · exact Or.inl h
    rcases decomp hx with keep | ⟨u,mu,hu,rfl⟩
    · rcases decomp hy with keepY | ⟨w,mw,hw,rfl⟩
      · exact additions_cons _ (ih keep keepY)
      · rw [← Nat.or_assoc]
        exact additions_take (by simp [Nat.testBit_or,hw]) (ih keep mw)
    · rcases decomp hy with keepY | ⟨w,mw,hw,rfl⟩
      · have e: (u ||| v) ||| y = (u ||| y) ||| v:= by ac_rfl
        rw [e]
        exact additions_take (by simp [Nat.testBit_or,hu]) (ih mu keepY)
      · have e: (u ||| v) ||| (w ||| v) = (u ||| w) ||| (v ||| v):= by ac_rfl
        rw [e,Nat.or_self]
        exact additions_take (by simp [Nat.testBit_or,hu]) (ih mu mw)
end EntryBudget
namespace EntryBudget
theorem additions_entry {os: List Offer} {i v f: Nat} (mem: (i,v) ∈ os)
    (hf: f.testBit i = true): v ∈ additions os f:= by
  induction os with
  | nil => simp at mem
  | cons e rest ih =>
    rcases List.mem_cons.mp mem with eq | old
    · subst e
      simpa using additions_take (es:=rest) (v:=v) hf (additions_zero rest f)
    · exact additions_cons _ (ih old)
theorem additions_existing {os: List Offer} {i v f w: Nat} (mem: (i,v) ∈ os)
    (hf: f.testBit i = true) (hw: w ∈ additions os f): w ||| v ∈ additions os f:= by
  simpa using additions_join os hw (additions_entry mem hf)
end EntryBudget
namespace EntryBudget
def wideSide (project: Nat → Nat) (offers: List Offer) (f: Nat): List Nat :=
  ((additions offers f).map (fun x => project f ||| x)).dedup
def pool (project: Nat → Nat) (rows: List Side) (offers: List Offer) (built: List Nat): List Nat :=
  (0 :: built ++ rows.flatMap (fun (a,b) =>
    (wideSide project offers a).flatMap fun x => (wideSide project offers b).map fun y => x &&& y)).dedup
theorem pool_zero (p rows os bs): 0 ∈ pool p rows os bs:= by simp [pool]
theorem pool_built {p rows os bs v} (h: v ∈ bs): v ∈ pool p rows os bs:= by
  simp [pool,h]
theorem pool_product {p rows os bs a b x y} (h: (a,b) ∈ rows)
    (ha: x ∈ wideSide p os a) (hb: y ∈ wideSide p os b): x &&& y ∈ pool p rows os bs:= by
  apply List.mem_dedup.mpr
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨(a,b),h,List.mem_flatMap.mpr ⟨x,ha,List.mem_map.mpr ⟨y,hb,rfl⟩⟩⟩
end EntryBudget
namespace EntryBudget
structure State where
  offers: List Offer
  built: List Nat
def Produced (p: Nat → Nat) (rows: List Side) (s: State) (foot word: Nat): Prop :=
  if foot = 0 then word ∈ pool p rows s.offers s.built else word ∈ wideSide p s.offers foot
inductive Step (p: Nat → Nat) (n: Nat) (rows: List Side): State → State → Prop where
  | combine {s x y} (op: Bool): x ∈ pool p rows s.offers s.built →
    y ∈ pool p rows s.offers s.built →
    (if op then x ||| y else x &&& y) ∉ pool p rows s.offers s.built →
    Step p n rows s ⟨s.offers,(if op then x ||| y else x &&& y)::s.built⟩
  | inject {s i v}: v ∈ pool p rows s.offers s.built → v ≠ 0 → i < n →
    (i,v) ∉ s.offers → Step p n rows s ⟨(i,v)::s.offers,s.built⟩
inductive Path (p: Nat → Nat) (n: Nat) (rows: List Side): State → Nat → Prop where
  | start: Path p n rows ⟨[],[]⟩ 0
  | advance {a b cost}: Path p n rows a cost → Step p n rows a b →
    Path p n rows b (cost+1)
theorem wideSide_cons {p es f x} (e: Offer) (h: x ∈ wideSide p es f) :
    x ∈ wideSide p (e::es) f:= by
  obtain ⟨q,m,rfl⟩:= List.mem_map.mp (List.mem_dedup.mp h)
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨q,additions_cons _ m,rfl⟩)
theorem pool_mono {p rows} {o1 o2: List Offer} {b1 b2: List Nat} {v: Nat}
    (bs: ∀ x ∈ b1,x ∈ b2)
    (os: ∀ f x,x ∈ wideSide p o1 f → x ∈ wideSide p o2 f)
    (h: v ∈ pool p rows o1 b1): v ∈ pool p rows o2 b2:= by
  rcases List.mem_cons.mp (List.mem_dedup.mp h) with rfl | h
  · exact pool_zero _ _ _ _
  rcases List.mem_append.mp h with old | h
  · exact pool_built (bs _ old)
  obtain ⟨⟨a,b⟩,m,h⟩:= List.mem_flatMap.mp h
  obtain ⟨x,mx,h⟩:= List.mem_flatMap.mp h
  obtain ⟨y,my,rfl⟩:= List.mem_map.mp h
  exact pool_product m (os _ _ mx) (os _ _ my)
theorem Step.keeps {p n rows s s' f v} (h: Step p n rows s s') :
    Produced p rows s f v → Produced p rows s' f v:= by
  cases h with
  | combine op hx hy fresh =>
    by_cases z: f = 0 <;> simp only [Produced,z,ite_true,ite_false]
    · exact pool_mono (fun _ m => List.mem_cons_of_mem _ m) (fun _ _ m => m)
    · exact id
  | inject hv hn hi fresh =>
    by_cases z: f = 0 <;> simp only [Produced,z,ite_true,ite_false]
    · exact pool_mono (fun _ m => m) (fun _ _ m => wideSide_cons _ m)
    · exact wideSide_cons _
end EntryBudget
namespace EntryBudget
def Update (p: Nat → Nat) (n: Nat) (rows: List Side) (s s': State) (charge: Prop): Prop :=
  s' = s ∨ charge ∧ Step p n rows s s'
theorem joinWide {p: Nat → Nat} {s: State} {a b x y}
    (morph: p (a ||| b) = p a ||| p b)
    (hx: x ∈ wideSide p s.offers a) (hy: y ∈ wideSide p s.offers b) :
    x ||| y ∈ wideSide p s.offers (a ||| b):= by
  obtain ⟨u,mu,rfl⟩:= List.mem_map.mp (List.mem_dedup.mp hx)
  obtain ⟨v,mv,rfl⟩:= List.mem_map.mp (List.mem_dedup.mp hy)
  apply List.mem_dedup.mpr
  refine List.mem_map.mpr ⟨u ||| v,additions_join _ mu mv,?_⟩
  rw [morph]
  ac_rfl
theorem zeroJoin {p n rows} {s: State} {x y: Nat} (op: Bool)
    (hx: x ∈ pool p rows s.offers s.built) (hy: y ∈ pool p rows s.offers s.built) :
    let z:= if op then x ||| y else x &&& y
    ∃ s',Update p n rows s s' (x ≠ 0 ∧ y ≠ 0) ∧ z ∈ pool p rows s'.offers s'.built:= by
  dsimp only
  by_cases keep: (if op then x ||| y else x &&& y) ∈ pool p rows s.offers s.built
  · exact ⟨s,Or.inl rfl,keep⟩
  have charge: x ≠ 0 ∧ y ≠ 0:= by
    have zz:= pool_zero p rows s.offers s.built
    constructor
    · intro eq; subst x; cases op <;> simp_all
    · intro eq; subst y; cases op <;> simp_all
  exact ⟨_,Or.inr ⟨charge,.combine op hx hy keep⟩,pool_built (List.mem_cons_self ..)⟩
theorem mixedJoin {p n rows} {s: State} {f x y i: Nat}
    (ix: i < n) (hf: f.testBit i = true)
    (hx: x ∈ wideSide p s.offers f) (hy: y ∈ pool p rows s.offers s.built) :
    ∃ s',Update p n rows s s' (y ≠ 0) ∧ x ||| y ∈ wideSide p s'.offers f:= by
  by_cases z: y = 0
  · exact ⟨s,Or.inl rfl,by simpa [z] using hx⟩
  obtain ⟨q,mq,rfl⟩:= List.mem_map.mp (List.mem_dedup.mp hx)
  by_cases old: (i,y) ∈ s.offers
  · refine ⟨s,Or.inl rfl,List.mem_dedup.mpr (List.mem_map.mpr ⟨q ||| y,additions_existing old hf mq,?_⟩)⟩
    exact (Nat.or_assoc ..).symm
  · refine ⟨_,Or.inr ⟨z,.inject hy z ix old⟩,List.mem_dedup.mpr (List.mem_map.mpr
      ⟨q ||| y,additions_take hf mq,?_⟩)⟩
    exact (Nat.or_assoc ..).symm
end EntryBudget
namespace EntryBudget
open Finset
theorem traverse {N: Nat} (p: Nat → Nat) (n: Nat) (rows: List Side)
    (foot word: Fin N → Nat) (charged: Finset (Fin N))
    (advance: ∀ w (s: State),(∀ j < w,Produced p rows s (foot j) (word j)) →
      ∃ s',Update p n rows s s' (w ∈ charged) ∧ Produced p rows s' (foot w) (word w)) :
    ∃ s k,Path p n rows s k ∧ k ≤ charged.card ∧
      ∀ w,Produced p rows s (foot w) (word w):= by
  classical
  have through (t: Nat) (ht: t ≤ N) :
      ∃ (s: State) (spent: Finset (Fin N)),Path p n rows s spent.card ∧ spent ⊆ charged ∧
        (∀ j ∈ spent,j.val < t) ∧ ∀ w: Fin N,w.val < t → Produced p rows s (foot w) (word w):= by
    induction t with
    | zero =>
      exact ⟨⟨[],[]⟩,∅,by simpa using (Path.start (p:=p) (n:=n) (rows:=rows)),
        empty_subset _,by simp,by simp⟩
    | succ t ih =>
      let w: Fin N:= ⟨t,by omega⟩
      obtain ⟨s,spent,path,subset,before,prior⟩:= ih (by omega)
      obtain ⟨s',update,hw⟩:= advance w s (fun j lt => prior j lt)
      have extend (pres: ∀ j: Fin N,j.val < t → Produced p rows s' (foot j) (word j)) :
          ∀ j: Fin N,j.val < t+1 → Produced p rows s' (foot j) (word j):= by
        intro j lt
        by_cases e: j = w
        · simpa [e] using hw
        · apply pres j
          have ne: j.val ≠ t:= fun eq => e (Fin.ext eq)
          omega
      rcases update with rfl | ⟨paid,step⟩
      · exact ⟨_,spent,path,subset,fun j hj => (before j hj).trans (Nat.lt_succ_self _),extend prior⟩
      · have newWire: w ∉ spent:= fun hw => Nat.lt_irrefl t (before w hw)
        refine ⟨s',insert w spent,by rw [card_insert_of_notMem newWire]; exact .advance path step,
          insert_subset paid subset,?_,extend (fun j hj => step.keeps (prior j hj))⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | old
        · exact Nat.lt_succ_self _
        · exact (before j old).trans (Nat.lt_succ_self _)
  obtain ⟨s,spent,path,subset,_,done⟩:= through N le_rfl
  exact ⟨s,spent.card,path,card_le_card subset,fun w => done w w.isLt⟩
end EntryBudget
namespace EntryBudget
def packBits (cells: List Nat) (w: Nat): Nat :=
  match cells with
  | [] => 0
  | b :: bs => (if w.testBit b then 1 else 0) + 2 * packBits bs w
theorem packBits_zero (cells: List Nat): packBits cells 0 = 0:= by
  induction cells with
  | nil => rfl
  | cons b bs ih => simp [packBits,ih]
theorem bit_add_two_testBit (x y i: Nat) (hx: x ≤ 1) :
    (x + 2 * y).testBit i = match i with | 0 => decide (x = 1) | k + 1 => y.testBit k:= by
  cases i with
  | zero =>
    have hmod: (x + 2 * y) % 2 = x:= by omega
    rw [Nat.testBit_zero,hmod]
  | succ k =>
    rw [Nat.testBit_succ]
    have hdiv: (x + 2 * y) / 2 = y:= by omega
    rw [hdiv]
theorem packBits_or (cells: List Nat) (a b: Nat) :
    packBits cells (a ||| b) = packBits cells a ||| packBits cells b:= by
  induction cells with
  | nil => simp [packBits]
  | cons c cs ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [packBits,Nat.testBit_or,ih]
    rw [bit_add_two_testBit _ _ _ (by split <;> omega),
        bit_add_two_testBit _ _ _ (by split <;> omega),
        bit_add_two_testBit _ _ _ (by split <;> omega)]
    cases i with
    | zero => cases a.testBit c <;> cases b.testBit c <;> rfl
    | succ k => simp [Nat.testBit_or]
theorem packBits_and (cells: List Nat) (a b: Nat) :
    packBits cells (a &&& b) = packBits cells a &&& packBits cells b:= by
  induction cells with
  | nil => simp [packBits]
  | cons c cs ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [packBits,Nat.testBit_and,ih]
    rw [bit_add_two_testBit _ _ _ (by split <;> omega),
        bit_add_two_testBit _ _ _ (by split <;> omega),
        bit_add_two_testBit _ _ _ (by split <;> omega)]
    cases i with
    | zero => cases a.testBit c <;> cases b.testBit c <;> rfl
    | succ k => simp [Nat.testBit_and]
theorem testBit_one_shl (a z: Nat): (1 <<< a).testBit z = decide (a = z):= by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
theorem testBit_eq_false_of_lt_pow2 {k x i: Nat} (hx: x < 2 ^ k) (hi: k ≤ i) :
    x.testBit i = false:= by
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))
def rowSides (rows: List Side): List Nat :=
  (rows.flatMap fun r => [r.1,r.2]).dedup
theorem mem_rowSides_left {rows: List Side} {a b: Nat} (h: (a,b) ∈ rows) :
    a ∈ rowSides rows :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨(a,b),h,by simp⟩)
theorem mem_rowSides_right {rows: List Side} {a b: Nat} (h: (a,b) ∈ rows) :
    b ∈ rowSides rows :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨(a,b),h,by simp⟩)
def toMaskAcc (xs: List Nat) (acc: Nat): Nat :=
  xs.foldl (fun m x => m ||| (1 <<< x)) acc
theorem testBit_toMaskAcc {xs: List Nat} {acc z: Nat} :
    (toMaskAcc xs acc).testBit z = true ↔ z ∈ xs ∨ acc.testBit z = true:= by
  induction xs generalizing acc with
  | nil => simp [toMaskAcc]
  | cons h t ih =>
    simp only [toMaskAcc,List.foldl_cons]
    rw [show t.foldl (fun m x => m ||| (1 <<< x)) (acc ||| (1 <<< h)) = toMaskAcc t (acc ||| (1 <<< h)) from rfl]
    rw [ih,Nat.testBit_or,Bool.or_eq_true,testBit_one_shl,decide_eq_true_eq]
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
def toMask (xs: List Nat): Nat:= toMaskAcc xs 0
theorem testBit_toMask {xs: List Nat} {z: Nat} :
    (toMask xs).testBit z = true ↔ z ∈ xs:= by
  simp [toMask,testBit_toMaskAcc]
abbrev BState:= Nat × List Nat
def bAbs (p: Nat → Nat) (rows: List Side) (s: State): BState :=
  (toMask (pool p rows s.offers s.built),
   (rowSides rows).map fun f => toMask (wideSide p s.offers f))
def lookupMask: List Nat → List Nat → Nat → Nat
  | f :: fs,w :: ws,k => if f == k then w else lookupMask fs ws k
  | _,_,_ => 0
theorem lookupMask_map (fs: List Nat) (g: Nat → Nat) {k: Nat} (hk: k ∈ fs) :
    lookupMask fs (fs.map g) k = g k:= by
  induction fs with
  | nil => simp at hk
  | cons f rest ih =>
    simp only [List.map_cons,lookupMask]
    by_cases e: f = k
    · subst e; simp
    · simp only [beq_eq_false_iff_ne.mpr e,Bool.false_eq_true,ite_false]
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact absurd rfl e
      · exact ih hk'
def bCombine (a: BState) (v: Nat): BState :=
  (a.1 ||| (1 <<< v),a.2)
def activeBits (width m: Nat): List Nat :=
  (List.range width).filter m.testBit
theorem mem_activeBits {width m x: Nat} :
    x ∈ activeBits width m ↔ x < width ∧ m.testBit x = true:= by
  simp [activeBits]
def orWithBitAcc (xs: List Nat) (v acc: Nat): Nat :=
  xs.foldl (fun a x => a ||| (1 <<< (x ||| v))) acc
theorem testBit_orWithBitAcc {xs: List Nat} {v acc z: Nat} :
    (orWithBitAcc xs v acc).testBit z = true ↔
      (∃ x ∈ xs,x ||| v = z) ∨ acc.testBit z = true:= by
  induction xs generalizing acc with
  | nil => simp [orWithBitAcc]
  | cons h t ih =>
    simp only [orWithBitAcc,List.foldl_cons]
    rw [show t.foldl (fun a x => a ||| (1 <<< (x ||| v))) (acc ||| (1 <<< (h ||| v))) =
      orWithBitAcc t v (acc ||| (1 <<< (h ||| v))) from rfl]
    rw [ih,Nat.testBit_or,Bool.or_eq_true,testBit_one_shl,decide_eq_true_eq]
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
def orWithBit (width m v: Nat): Nat :=
  orWithBitAcc (activeBits width m) v m
def prodMaskInner (ys: List Nat) (x acc: Nat): Nat :=
  ys.foldl (fun a y => a ||| (1 <<< (x &&& y))) acc
theorem testBit_prodMaskInner {ys: List Nat} {x acc z: Nat} :
    (prodMaskInner ys x acc).testBit z = true ↔
      (∃ y ∈ ys,x &&& y = z) ∨ acc.testBit z = true:= by
  induction ys generalizing acc with
  | nil => simp [prodMaskInner]
  | cons h t ih =>
    simp only [prodMaskInner,List.foldl_cons]
    rw [show t.foldl (fun a y => a ||| (1 <<< (x &&& y))) (acc ||| (1 <<< (x &&& h))) =
      prodMaskInner t x (acc ||| (1 <<< (x &&& h))) from rfl]
    rw [ih,Nat.testBit_or,Bool.or_eq_true,testBit_one_shl,decide_eq_true_eq]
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
def prodMaskOuter (xs ys: List Nat) (acc: Nat): Nat :=
  xs.foldl (fun a x => prodMaskInner ys x a) acc
theorem testBit_prodMaskOuter {xs ys: List Nat} {acc z: Nat} :
    (prodMaskOuter xs ys acc).testBit z = true ↔
      (∃ x ∈ xs,∃ y ∈ ys,x &&& y = z) ∨ acc.testBit z = true:= by
  induction xs generalizing acc with
  | nil => simp [prodMaskOuter]
  | cons h t ih =>
    simp only [prodMaskOuter,List.foldl_cons]
    rw [show t.foldl (fun a x => prodMaskInner ys x a) (prodMaskInner ys h acc) =
      prodMaskOuter t ys (prodMaskInner ys h acc) from rfl]
    rw [ih,testBit_prodMaskInner]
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
def rowsProdAcc (width i: Nat) (sides: List Nat) (wides: List Nat) (rs: List Side) (acc: Nat): Nat :=
  rs.foldl (fun a r =>
    if r.1.testBit i || r.2.testBit i then
      prodMaskOuter (activeBits width (lookupMask sides wides r.1))
                    (activeBits width (lookupMask sides wides r.2)) a
    else a) acc
theorem testBit_rowsProdAcc {width i: Nat} {sides wides: List Nat} {rs: List Side} {acc z: Nat} :
    (rowsProdAcc width i sides wides rs acc).testBit z = true ↔
      (∃ r ∈ rs,(r.1.testBit i = true ∨ r.2.testBit i = true) ∧
        ∃ x < width,(lookupMask sides wides r.1).testBit x = true ∧
        ∃ y < width,(lookupMask sides wides r.2).testBit y = true ∧ x &&& y = z) ∨
      acc.testBit z = true:= by
  induction rs generalizing acc with
  | nil => simp [rowsProdAcc]
  | cons h t ih =>
    simp only [rowsProdAcc,List.foldl_cons]
    let nxt:= if h.1.testBit i || h.2.testBit i then
      prodMaskOuter (activeBits width (lookupMask sides wides h.1))
                    (activeBits width (lookupMask sides wides h.2)) acc else acc
    rw [show t.foldl (fun a r =>
        if r.1.testBit i || r.2.testBit i then
          prodMaskOuter (activeBits width (lookupMask sides wides r.1))
                        (activeBits width (lookupMask sides wides r.2)) a
        else a) nxt = rowsProdAcc width i sides wides t nxt from rfl]
    rw [ih]
    by_cases htch: (h.1.testBit i || h.2.testBit i) = true
    · have hnxt: nxt.testBit z = true ↔
          (∃ x < width,(lookupMask sides wides h.1).testBit x = true ∧
           ∃ y < width,(lookupMask sides wides h.2).testBit y = true ∧ x &&& y = z) ∨
          acc.testBit z = true:= by
        simp only [nxt,htch,ite_true,testBit_prodMaskOuter,mem_activeBits]
        constructor
        · rintro (⟨x,⟨hx,hmx⟩,y,⟨hy,hmy⟩,rfl⟩ | hz)
          · exact Or.inl ⟨x,hx,hmx,y,hy,hmy,rfl⟩
          · exact Or.inr hz
        · rintro (⟨x,hx,hmx,y,hy,hmy,rfl⟩ | hz)
          · exact Or.inl ⟨x,⟨hx,hmx⟩,y,⟨hy,hmy⟩,rfl⟩
          · exact Or.inr hz
      rw [hnxt]
      have htch': h.1.testBit i = true ∨ h.2.testBit i = true:= Bool.or_eq_true_iff.mp htch
      simp only [List.mem_cons]
      constructor
      · rintro (⟨r,hr,hrest⟩ | (⟨x,hx,hmx,y,hy,hmy,rfl⟩ | hz))
        · exact Or.inl ⟨r,Or.inr hr,hrest⟩
        · exact Or.inl ⟨h,Or.inl rfl,htch',x,hx,hmx,y,hy,hmy,rfl⟩
        · exact Or.inr hz
      · rintro (⟨r,rfl | hr,_,x,hx,hmx,y,hy,hmy,rfl⟩ | hz)
        · exact Or.inr (Or.inl ⟨x,hx,hmx,y,hy,hmy,rfl⟩)
        · exact Or.inl ⟨r,hr,‹_›,x,hx,hmx,y,hy,hmy,rfl⟩
        · exact Or.inr (Or.inr hz)
    · have hnxt: nxt = acc:= by simp [nxt,htch]
      rw [hnxt]
      simp only [List.mem_cons]
      constructor
      · rintro (⟨r,hr,hrest⟩ | hz)
        · exact Or.inl ⟨r,Or.inr hr,hrest⟩
        · exact Or.inr hz
      · rintro (⟨r,rfl | hr,hbi,hrest⟩ | hz)
        · exact absurd (Bool.or_eq_true_iff.mpr hbi) htch
        · exact Or.inl ⟨r,hr,hbi,hrest⟩
        · exact Or.inr hz
def bInject (width: Nat) (sides: List Nat) (rows: List Side) (a: BState) (i v: Nat): BState :=
  let wides':= (sides.zip a.2).map fun fw =>
    if fw.1.testBit i then orWithBit width fw.2 v else fw.2
  (rowsProdAcc width i sides wides' rows a.1,wides')
theorem wideSide_inject_iff_b {p: Nat → Nat} {os: List Offer} {i v f z: Nat} :
    z ∈ wideSide p ((i,v) :: os) f ↔
      z ∈ wideSide p os f ∨ (f.testBit i = true ∧ ∃ x ∈ wideSide p os f,z = x ||| v):= by
  simp only [wideSide,List.mem_dedup,List.mem_map,additions]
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
theorem bAbs_combine {p: Nat → Nat} {rows: List Side} {s: State} {v: Nat} :
    bAbs p rows ⟨s.offers,v :: s.built⟩ = bCombine (bAbs p rows s) v:= by
  unfold bAbs bCombine
  congr 1
  apply Nat.eq_of_testBit_eq
  intro z
  apply Bool.eq_iff_iff.mpr
  rw [testBit_toMask,Nat.testBit_or,Bool.or_eq_true,testBit_toMask,testBit_one_shl,decide_eq_true_eq]
  simp only [pool,List.mem_dedup,List.mem_cons,List.mem_append,eq_comm]
  tauto
theorem zip_map_eq_b {α β γ: Type} (xs: List α) (f: α → β) (g: α × β → γ) :
    (xs.zip (xs.map f)).map g = xs.map (fun x => g (x,f x)):= by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]
theorem nat_or_lt_pow2 {k x y: Nat} (hx: x < 2 ^ k) (hy: y < 2 ^ k): x ||| y < 2 ^ k:= by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_or,testBit_eq_false_of_lt_pow2 hx hi,testBit_eq_false_of_lt_pow2 hy hi]
  rfl
theorem nat_and_lt_pow2 {k x y: Nat} (hx: x < 2 ^ k): x &&& y < 2 ^ k :=
  Nat.lt_of_le_of_lt Nat.and_le_left hx
theorem bAbs_inject {p: Nat → Nat} {rows: List Side} {s: State} {i v width: Nat}
    (hbnd: ∀ f ∈ rowSides rows,∀ x ∈ wideSide p s.offers f,x < width)
    (hbnd': ∀ f ∈ rowSides rows,∀ x ∈ wideSide p ((i,v) :: s.offers) f,x < width) :
    bAbs p rows ⟨(i,v) :: s.offers,s.built⟩ = bInject width (rowSides rows) rows (bAbs p rows s) i v:= by
  have hw: ∀ f ∈ rowSides rows,toMask (wideSide p ((i,v) :: s.offers) f) =
      if f.testBit i then orWithBit width (toMask (wideSide p s.offers f)) v
      else toMask (wideSide p s.offers f):= by
    intro f hf
    apply Nat.eq_of_testBit_eq
    intro z
    apply Bool.eq_iff_iff.mpr
    rw [testBit_toMask,wideSide_inject_iff_b]
    split
    · rename_i hbit
      rw [orWithBit,testBit_orWithBitAcc,testBit_toMask]
      simp only [mem_activeBits,testBit_toMask,hbit,true_and]
      constructor
      · rintro (h1 | ⟨x,hx,rfl⟩)
        · exact Or.inr h1
        · exact Or.inl ⟨x,⟨hbnd f hf x hx,hx⟩,rfl⟩
      · rintro (⟨x,⟨_,hx⟩,rfl⟩ | h1)
        · exact Or.inr ⟨x,hx,rfl⟩
        · exact Or.inl h1
    · rename_i hbit
      rw [testBit_toMask]
      simp [hbit]
  unfold bAbs bInject
  dsimp only
  have h2: (rowSides rows).map (fun f => toMask (wideSide p ((i,v) :: s.offers) f)) =
      ((rowSides rows).zip ((rowSides rows).map fun f => toMask (wideSide p s.offers f))).map fun fw =>
        if fw.1.testBit i then orWithBit width fw.2 v else fw.2:= by
    rw [zip_map_eq_b]
    exact List.map_congr_left hw
  refine Prod.ext ?_ h2
  rw [← h2]
  apply Nat.eq_of_testBit_eq
  intro z
  apply Bool.eq_iff_iff.mpr
  rw [testBit_toMask,testBit_rowsProdAcc,testBit_toMask]
  constructor
  · intro hz
    simp only [pool,List.mem_dedup,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map] at hz
    rcases hz with (rfl | hbuilt) | ⟨⟨a,b⟩,hmem,x,hx,y,hy,rfl⟩
    · exact Or.inr (pool_zero _ _ _ _)
    · exact Or.inr (pool_built hbuilt)
    · by_cases htch: a.testBit i = true ∨ b.testBit i = true
      · left
        refine ⟨(a,b),hmem,htch,x,hbnd' a (mem_rowSides_left hmem) x hx,?_,
                y,hbnd' b (mem_rowSides_right hmem) y hy,?_,rfl⟩
        · rw [lookupMask_map _ _ (mem_rowSides_left hmem),testBit_toMask]; exact hx
        · rw [lookupMask_map _ _ (mem_rowSides_right hmem),testBit_toMask]; exact hy
      · right
        have ha0: a.testBit i = false:= by cases h: a.testBit i <;> simp_all
        have hb0: b.testBit i = false:= by cases h: b.testBit i <;> simp_all
        have hx': x ∈ wideSide p s.offers a:= by simpa [wideSide_inject_iff_b,ha0] using hx
        have hy': y ∈ wideSide p s.offers b:= by simpa [wideSide_inject_iff_b,hb0] using hy
        exact pool_product hmem hx' hy'
  · intro hz
    rcases hz with ⟨⟨a,b⟩,hmem,_,x,_,hx,y,_,hy,rfl⟩ | hold
    · rw [lookupMask_map _ _ (mem_rowSides_left hmem),testBit_toMask] at hx
      rw [lookupMask_map _ _ (mem_rowSides_right hmem),testBit_toMask] at hy
      exact pool_product hmem hx hy
    · exact pool_mono (fun _ m => m) (fun _ _ m => wideSide_cons _ m) hold
def hashB (a: BState): Nat :=
  (a.2.foldl (fun h x => h * 17 + x) a.1) % 31
def bucketMem (buckets: List (List BState)) (a: BState): Bool :=
  (buckets.getD (hashB a) []).contains a
theorem mem_flatten_of_bucketMem {buckets: List (List BState)} {a: BState}
    (h: bucketMem buckets a = true): a ∈ buckets.flatten:= by
  have hm: a ∈ buckets.getD (hashB a) []:= List.contains_iff_mem.mp h
  by_cases hlt: hashB a < buckets.length
  · rw [List.getD_eq_getElem _ _ hlt] at hm
    exact List.mem_flatten.mpr ⟨buckets[hashB a],List.getElem_mem hlt,hm⟩
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hm
    simp at hm
def stepIntoB (width n: Nat) (sides: List Nat) (rows: List Side) (a: BState) (buckets: List (List BState)): Bool :=
  let ws:= activeBits width a.1
  (ws.all fun x => ws.all fun y =>
    !(x < y) ||
    ((a.1.testBit (x ||| y) || bucketMem buckets (bCombine a (x ||| y))) &&
     (a.1.testBit (x &&& y) || bucketMem buckets (bCombine a (x &&& y))))) &&
  (ws.all fun v =>
    v == 0 ||
    (List.range n).all fun i =>
      let a':= bInject width sides rows a i v
      a' == a || bucketMem buckets a')
def hitsInOneB (width n t: Nat) (sides: List Nat) (rows: List Side) (a: BState): Bool :=
  let ws:= activeBits width a.1
  a.1.testBit t ||
  (ws.any fun x => ws.any fun y => x < y && ((x ||| y) == t || (x &&& y) == t)) ||
  (ws.any fun v => v != 0 && (List.range n).any fun i =>
    (bInject width sides rows a i v).1.testBit t)
theorem path_bounded {k n: Nat} {p: Nat → Nat} {rows: List Side}
    (hp: ∀ f,p f < 2 ^ k) :
    ∀ {s: State} {c: Nat},Path p n rows s c →
      (∀ x ∈ pool p rows s.offers s.built,x < 2 ^ k) ∧
      (∀ f,∀ x ∈ wideSide p s.offers f,x < 2 ^ k):= by
  have add_lt: ∀ {os: List Offer},(∀ e ∈ os,e.2 < 2 ^ k) →
      ∀ f q,q ∈ additions os f → q < 2 ^ k:= by
    intro os
    induction os with
    | nil =>
      intro _ f q hq
      simp only [additions,List.mem_singleton] at hq
      subst hq
      exact Nat.two_pow_pos k
    | cons e rest ih =>
      rcases e with ⟨i,v⟩
      intro hos f q hq
      have hv: v < 2 ^ k:= hos (i,v) (List.mem_cons_self ..)
      have hrest: ∀ e' ∈ rest,e'.2 < 2 ^ k:= fun e' he' => hos e' (List.mem_cons_of_mem _ he')
      simp only [additions] at hq
      split at hq
      · rcases List.mem_append.mp hq with h1 | h2
        · exact ih hrest f q h1
        · rcases List.mem_map.mp h2 with ⟨q',hq',rfl⟩
          exact nat_or_lt_pow2 (ih hrest f q' hq') hv
      · exact ih hrest f q hq
  have wide_of_offers: ∀ {os: List Offer},(∀ e ∈ os,e.2 < 2 ^ k) →
      ∀ f,∀ x ∈ wideSide p os f,x < 2 ^ k:= by
    intro os hos f x hx
    rcases List.mem_map.mp (List.mem_dedup.mp hx) with ⟨q,hq,rfl⟩
    exact nat_or_lt_pow2 (hp f) (add_lt hos f q hq)
  have pool_of: ∀ {os: List Offer} {bs: List Nat},
      (∀ e ∈ os,e.2 < 2 ^ k) → (∀ b ∈ bs,b < 2 ^ k) →
      ∀ x ∈ pool p rows os bs,x < 2 ^ k:= by
    intro os bs hos hbs x hx
    simp only [pool,List.mem_dedup,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map] at hx
    rcases hx with (rfl | hb) | ⟨⟨a,b⟩,_,u,hu,_,_,rfl⟩
    · exact Nat.two_pow_pos k
    · exact hbs x hb
    · exact nat_and_lt_pow2 (wide_of_offers hos a u hu)
  have inv: ∀ {s: State} {c: Nat},Path p n rows s c →
      (∀ e ∈ s.offers,e.2 < 2 ^ k) ∧ (∀ b ∈ s.built,b < 2 ^ k):= by
    intro s c path
    induction path with
    | start => simp
    | @advance a b r prior step ih =>
      rcases ih with ⟨hos,hbs⟩
      cases step with
      | @combine x y op hx hy _ =>
        have hx':= pool_of hos hbs x hx
        have hy':= pool_of hos hbs y hy
        refine ⟨hos,fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · cases op
          · exact nat_and_lt_pow2 hx'
          · exact nat_or_lt_pow2 hx' hy'
        · exact hbs z hz'
      | @inject i v hv _ _ _ =>
        have hv':= pool_of hos hbs v hv
        refine ⟨fun e he => ?_,hbs⟩
        rcases List.mem_cons.mp he with rfl | he'
        · exact hv'
        · exact hos e he'
  intro s c path
  obtain ⟨hos,hbs⟩:= inv path
  exact ⟨pool_of hos hbs,wide_of_offers hos⟩
theorem step_into_sound {k n: Nat} {p: Nat → Nat} {rows: List Side}
    (hp: ∀ f,p f < 2 ^ k) {a b: State} {c: Nat} (pa: Path p n rows a c)
    (hst: Step p n rows a b) {buckets: List (List BState)}
    (ha: bAbs p rows a ∈ buckets.flatten)
    (hok: stepIntoB (2 ^ k) n (rowSides rows) rows (bAbs p rows a) buckets = true) :
    bAbs p rows b ∈ buckets.flatten:= by
  have pb: Path p n rows b (c + 1):= .advance pa hst
  obtain ⟨hpa,hwa⟩:= path_bounded hp pa
  obtain ⟨_,hwb⟩:= path_bounded hp pb
  obtain ⟨hcomb,hinj⟩:= Bool.and_eq_true_iff.mp hok
  cases hst with
  | @combine x y op hx hy fresh =>
    rw [bAbs_combine]
    by_cases heq: x = y
    · subst heq; cases op <;> simp_all
    have hxm: x ∈ activeBits (2 ^ k) (bAbs p rows a).1:= mem_activeBits.mpr ⟨hpa x hx,testBit_toMask.mpr hx⟩
    have hym: y ∈ activeBits (2 ^ k) (bAbs p rows a).1:= mem_activeBits.mpr ⟨hpa y hy,testBit_toMask.mpr hy⟩
    have check (u w: Nat) (hum: u ∈ activeBits (2 ^ k) (bAbs p rows a).1)
        (hwm: w ∈ activeBits (2 ^ k) (bAbs p rows a).1) (hlt: u < w)
        (heqv: (if op then u ||| w else u &&& w) = (if op then x ||| y else x &&& y)) :
        bCombine (bAbs p rows a) (if op then x ||| y else x &&& y) ∈ buckets.flatten:= by
      have h1:= List.all_eq_true.mp hcomb u hum
      have h2:= List.all_eq_true.mp h1 w hwm
      simp only [hlt,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h2
      have hnf: (bAbs p rows a).1.testBit (if op then x ||| y else x &&& y) = false:= by
        cases hc: (bAbs p rows a).1.testBit (if op then x ||| y else x &&& y)
        · rfl
        · exact absurd (testBit_toMask.mp hc) fresh
      cases op
      · simp only [Bool.false_eq_true,ite_false] at heqv hnf ⊢
        rw [← heqv] at hnf ⊢
        exact mem_flatten_of_bucketMem (by simpa [hnf] using h2.2)
      · simp only [ite_true] at heqv hnf ⊢
        rw [← heqv] at hnf ⊢
        exact mem_flatten_of_bucketMem (by simpa [hnf] using h2.1)
    rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
    · exact check x y hxm hym hlt rfl
    · exact check y x hym hxm hgt (by cases op <;> simp [Nat.or_comm,Nat.and_comm])
  | @inject i v hv hnz hi _ =>
    rw [bAbs_inject (fun f _ => hwa f) (fun f _ => hwb f)]
    have hvm: v ∈ activeBits (2 ^ k) (bAbs p rows a).1:= mem_activeBits.mpr ⟨hpa v hv,testBit_toMask.mpr hv⟩
    have h1:= List.all_eq_true.mp hinj v hvm
    have hne: (v == 0) = false:= beq_eq_false_iff_ne.mpr hnz
    simp only [hne,Bool.false_or] at h1
    have h2:= List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
    rcases Bool.or_eq_true_iff.mp h2 with hsame | hmem
    · rw [beq_iff_eq.mp hsame]; exact ha
    · exact mem_flatten_of_bucketMem hmem
theorem step_hits_b_sound {k n t: Nat} {p: Nat → Nat} {rows: List Side}
    (hp: ∀ f,p f < 2 ^ k) {a b: State} {c: Nat} (pa: Path p n rows a c)
    (hst: Step p n rows a b) (hit: t ∈ pool p rows b.offers b.built) :
    hitsInOneB (2 ^ k) n t (rowSides rows) rows (bAbs p rows a) = true:= by
  have pb: Path p n rows b (c + 1):= .advance pa hst
  obtain ⟨hpa,hwa⟩:= path_bounded hp pa
  obtain ⟨_,hwb⟩:= path_bounded hp pb
  have ht: (bAbs p rows b).1.testBit t = true:= testBit_toMask.mpr hit
  unfold hitsInOneB
  dsimp only
  cases hst with
  | @combine x y op hx hy _ =>
    rw [bAbs_combine] at ht
    simp only [bCombine,Nat.testBit_or,Bool.or_eq_true,testBit_one_shl,decide_eq_true_eq] at ht
    rcases ht with hold | heqt
    · simp [hold]
    · subst heqt
      by_cases heq: x = y
      · subst heq
        have: (if op then x ||| x else x &&& x) = x:= by cases op <;> simp
        rw [this]
        simp only [Bool.or_eq_true]
        left; left; exact testBit_toMask.mpr hx
      simp only [Bool.or_eq_true]
      left; right
      have hxm: x ∈ activeBits (2 ^ k) (bAbs p rows a).1:= mem_activeBits.mpr ⟨hpa x hx,testBit_toMask.mpr hx⟩
      have hym: y ∈ activeBits (2 ^ k) (bAbs p rows a).1:= mem_activeBits.mpr ⟨hpa y hy,testBit_toMask.mpr hy⟩
      rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · refine List.any_eq_true.mpr ⟨x,hxm,List.any_eq_true.mpr ⟨y,hym,?_⟩⟩
        cases op <;> simp [hlt]
      · refine List.any_eq_true.mpr ⟨y,hym,List.any_eq_true.mpr ⟨x,hxm,?_⟩⟩
        cases op <;> simp [hgt,Nat.or_comm,Nat.and_comm]
  | @inject i v hv hnz hi _ =>
    rw [bAbs_inject (fun f _ => hwa f) (fun f _ => hwb f)] at ht
    simp only [Bool.or_eq_true]
    right
    have hvm: v ∈ activeBits (2 ^ k) (bAbs p rows a).1:= mem_activeBits.mpr ⟨hpa v hv,testBit_toMask.mpr hv⟩
    refine List.any_eq_true.mpr ⟨v,hvm,Bool.and_eq_true_iff.mpr ⟨by simpa using hnz,?_⟩⟩
    exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,ht⟩
theorem cert3_impossible {k n t: Nat} {p: Nat → Nat} {rows: List Side}
    (hp: ∀ f,p f < 2 ^ k) {B1 B2: List (List BState)}
    (ha0: bucketMem B1 (bAbs p rows ⟨[],[]⟩) = true)
    (h0: stepIntoB (2 ^ k) n (rowSides rows) rows (bAbs p rows ⟨[],[]⟩) B1 = true)
    (h1: B1.all (fun b => b.all fun a => bucketMem B2 a && stepIntoB (2 ^ k) n (rowSides rows) rows a B2) = true)
    (hno: B2.all (fun b => b.all fun a => !hitsInOneB (2 ^ k) n t (rowSides rows) rows a) = true)
    {s: State} {c: Nat} (path: Path p n rows s c) (hle: c ≤ 3)
    (hit: t ∈ pool p rows s.offers s.built): False:= by
  let a0:= bAbs p rows ⟨[],[]⟩
  have ma0: a0 ∈ B1.flatten:= mem_flatten_of_bucketMem ha0
  have sub12: ∀ a ∈ B1.flatten,a ∈ B2.flatten ∧ stepIntoB (2 ^ k) n (rowSides rows) rows a B2 = true:= by
    intro a ha
    rcases List.mem_flatten.mp ha with ⟨b,hb,hab⟩
    have hba:= List.all_eq_true.mp (List.all_eq_true.mp h1 b hb) a hab
    obtain ⟨hm2,hst2⟩:= Bool.and_eq_true_iff.mp hba
    exact ⟨mem_flatten_of_bucketMem hm2,hst2⟩
  have in1_of_step1: ∀ {u: State},Path p n rows u 1 → bAbs p rows u ∈ B1.flatten:= by
    intro u pu
    cases pu with
    | advance p0 st =>
      cases p0
      exact step_into_sound hp .start st ma0 h0
  have in2_of_step2: ∀ {u: State},Path p n rows u 2 → bAbs p rows u ∈ B2.flatten:= by
    intro u pu
    cases pu with
    | advance p1 st =>
      have hm1:= in1_of_step1 p1
      obtain ⟨hm2,hst2⟩:= sub12 _ hm1
      exact step_into_sound hp p1 st hm2 hst2
  have noHit (a: BState) (ha: a ∈ B2.flatten): hitsInOneB (2 ^ k) n t (rowSides rows) rows a = false:= by
    rcases List.mem_flatten.mp ha with ⟨b,hb,hab⟩
    simpa using List.all_eq_true.mp (List.all_eq_true.mp hno b hb) a hab
  cases path with
  | start =>
    have hbad:= noHit a0 (sub12 a0 ma0).1
    have hpos: hitsInOneB (2 ^ k) n t (rowSides rows) rows a0 = true:= by
      simp [hitsInOneB,a0,bAbs,testBit_toMask.mpr hit]
    rw [hpos] at hbad; exact Bool.false_ne_true hbad.symm
  | @advance u s r prior st =>
    have hr: r = 0 ∨ r = 1 ∨ r = 2:= by omega
    have hu: bAbs p rows u ∈ B2.flatten:= by
      rcases hr with rfl | rfl | rfl
      · cases prior; exact (sub12 a0 ma0).1
      · exact (sub12 _ (in1_of_step1 prior)).1
      · exact in2_of_step2 prior
    have hpos:= step_hits_b_sound hp prior st hit
    have hbad:= noHit _ hu
    rw [hpos] at hbad; exact Bool.false_ne_true hbad.symm
theorem pool_congr {p q: Nat → Nat} {rows: List Side}
    (same: ∀ r ∈ rows,p r.1 = q r.1 ∧ p r.2 = q r.2) (os: List Offer) (bs: List Nat) :
    pool p rows os bs = pool q rows os bs:= by
  unfold pool
  apply congrArg (fun xs: List Nat => (0 :: bs ++ xs).dedup)
  apply List.flatMap_congr
  rintro ⟨a,b⟩ m
  obtain ⟨hl,hr⟩:= same (a,b) m
  simp only [wideSide,hl,hr]
theorem path_congr {p q: Nat → Nat} {n: Nat} {rows: List Side}
    (same: ∀ r ∈ rows,p r.1 = q r.1 ∧ p r.2 = q r.2) {s: State} {c: Nat}
    (h: Path p n rows s c): Path q n rows s c:= by
  induction h with
  | start => exact .start
  | @advance a b r prior step ih =>
    apply Path.advance ih
    cases step with
    | @combine x y op hx hy fresh =>
      rw [pool_congr same] at hx hy fresh
      exact .combine op hx hy fresh
    | @inject i v hv hnz hi fresh =>
      rw [pool_congr same] at hv
      exact .inject hv hnz hi fresh
end EntryBudget
namespace EntryBudget
inductive WireRule {N: Nat} (p: Nat → Nat) (rows: List Side) (f v: Fin N → Nat)
    (paid: Finset (Fin N)) (w: Fin N): Prop where
  | input: v w = p (f w) → WireRule p rows f v paid w
  | join {a b}: a < w → b < w → f w = f a ||| f b → v w = v a ||| v b →
    ((f a ≠ 0 ∨ v a ≠ 0) → (f b ≠ 0 ∨ v b ≠ 0) → (f a = 0 ∨ f b = 0) → w ∈ paid) →
    WireRule p rows f v paid w
  | dark {a b}: a < w → b < w → f a = 0 → f b = 0 → f w = 0 → v w = v a &&& v b →
    (v a ≠ 0 → v b ≠ 0 → w ∈ paid) → WireRule p rows f v paid w
  | product {a b}: a < w → b < w → f a ≠ 0 → f b ≠ 0 → f w = 0 → v w = v a &&& v b →
    (f a,f b) ∈ rows → WireRule p rows f v paid w
theorem Update.imp {p n rows s s' a b} (h: Update p n rows s s' a) (go: a → b) :
    Update p n rows s s' b:= h.imp_right (fun ⟨m,k⟩ => ⟨go m,k⟩)
theorem from_rules {N n t fuel: Nat} {p: Nat → Nat} {rows: List Side}
    {f v: Fin N → Nat} {paid: Finset (Fin N)} (rules: ∀ w,WireRule p rows f v paid w)
    (pzero: p 0 = 0) (morph: ∀ a b,p (a ||| b) = p a ||| p b)
    (bit: ∀ w,f w ≠ 0 → ∃ i < n,(f w).testBit i = true)
    (bound: paid.card ≤ fuel) {out: Fin N} (fz: f out = 0) (vt: v out = t) :
    ∃ s c,Path p n rows s c ∧ c ≤ fuel ∧ t ∈ pool p rows s.offers s.built:= by
  have adv: ∀ w (s: State),(∀ j < w,Produced p rows s (f j) (v j)) →
      ∃ s',Update p n rows s s' (w ∈ paid) ∧ Produced p rows s' (f w) (v w):= by
    intro w s read
    cases rules w with
    | input hv =>
      refine ⟨s,Or.inl rfl,?_⟩
      by_cases z: f w = 0
      · simpa [Produced,z,hv,pzero] using pool_zero p rows s.offers s.built
      · simp only [Produced,z,ite_false,hv]
        exact List.mem_dedup.mpr (List.mem_map.mpr ⟨0,additions_zero _ _,by simp⟩)
    | @product a b la lb fa fb fw val row =>
      have va:= read a la
      have vb:= read b lb
      simp only [Produced,fa,fb,ite_false] at va vb
      exact ⟨s,Or.inl rfl,by simpa [Produced,fw,val] using pool_product (bs:=s.built) row va vb⟩
    | @dark a b la lb az bz fw val pay =>
      have va:= read a la
      have vb:= read b lb
      simp only [Produced,az,bz,ite_true] at va vb
      obtain ⟨s',up,mem⟩:= zeroJoin (n:=n) false va vb
      exact ⟨s',up.imp (fun ⟨x,y⟩ => pay x y),by simpa [Produced,fw,val] using mem⟩
    | @join a b la lb fw val pay =>
      have va:= read a la
      have vb:= read b lb
      by_cases az: f a = 0
      · by_cases bz: f b = 0
        · simp only [Produced,az,bz,ite_true] at va vb
          obtain ⟨s',up,mem⟩:= zeroJoin (n:=n) true va vb
          refine ⟨s',up.imp (fun ⟨x,y⟩ => pay (.inr x) (.inr y) (.inl az)),?_⟩
          simpa [Produced,fw,val,az,bz] using mem
        · obtain ⟨i,idx,hf⟩:= bit b bz
          simp only [Produced,az,ite_true] at va
          simp only [Produced,bz,ite_false] at vb
          obtain ⟨s',up,mem⟩:= mixedJoin idx hf vb va
          refine ⟨s',up.imp (fun x => pay (.inr x) (.inl bz) (.inl az)),?_⟩
          simpa [Produced,fw,val,az,bz,Nat.or_comm] using mem
      · by_cases bz: f b = 0
        · obtain ⟨i,idx,hf⟩:= bit a az
          simp only [Produced,bz,ite_true] at vb
          simp only [Produced,az,ite_false] at va
          obtain ⟨s',up,mem⟩:= mixedJoin idx hf va vb
          refine ⟨s',up.imp (fun y => pay (.inl az) (.inr y) (.inr bz)),?_⟩
          simpa [Produced,fw,val,az,bz] using mem
        · simp only [Produced,az,bz,ite_false] at va vb
          have non: f a ||| f b ≠ 0:= by
            intro z
            have u:= Nat.left_le_or (n:=f a) (m:=f b)
            rw [z] at u
            exact az (Nat.eq_zero_of_le_zero u)
          refine ⟨s,Or.inl rfl,?_⟩
          simpa [Produced,fw,val,non] using joinWide (s:=s) (morph _ _) va vb
  obtain ⟨s,c,path,cost,all⟩:= traverse p n rows f v paid adv
  exact ⟨s,c,path,cost.trans bound,by simpa [Produced,fz,vt] using all out⟩
end EntryBudget
namespace Group4.Fanout.OrderedCircuit.Sparse
open Finset
open scoped BigOperators
variable {N: Nat} {D: OrderedCircuit N} (S: D.Sparse)
def liveBinary (P: Finset (Fin N)): Finset (Fin N) :=
  univ.filter fun w => D.value P w = true ∧
    ((D.parents w).filter fun v => D.value P v = true).card = 2
theorem liveBinary_card (P: Finset (Fin N)) (hit: D.value P S.output = true) :
    (liveBinary (D:= D) P).card + 1 ≤ S.excess + P.card:= by
  classical
  let A:= univ.filter fun w => D.value P w = true
  let B:= liveBinary (D:= D) P
  let I:= D.input ∩ A
  let F:= fun w => (D.parents w ∩ A).card
  have act {w}: w ∈ A ↔ D.value P w = true:= by simp [A]
  have out: S.output ∈ A:= act.mpr hit
  have subI: I ⊆ P:= by
    intro w hw
    obtain ⟨wi,aw⟩:= mem_inter.mp hw
    simpa [D.inputValue P w wi] using act.mp aw
  have countB {w}: w ∈ B ↔ w ∈ A ∧ F w = 2:= by
    have e: (D.parents w).filter (fun v => D.value P v = true) = D.parents w ∩ A:= by
      ext v
      simp [A]
    simp [B,liveBinary,e,act,F]
  have one (w) (aw: w ∈ A) (ni: w ∉ D.input): 0 < F w:= by
    have h:= act.mp aw
    rw [D.gateValue P w ni] at h
    obtain ⟨p,hp,v⟩: ∃ p ∈ D.parents w,D.value P p = true:= by
      split at h
      · exact of_decide_eq_true h
      · obtain ⟨p,hp⟩:= card_pos.mp (by rw [D.parentsCard w ni]; decide)
        exact ⟨p,hp,of_decide_eq_true h p hp⟩
    exact card_pos.mpr ⟨p,mem_inter.mpr ⟨hp,act.mpr v⟩⟩
  have lower (w: Fin N): (if w ∈ A then 1 else 0) + (if w ∈ B then 1 else 0) ≤
      F w + (if w ∈ I then 1 else 0):= by
    by_cases aw: w ∈ A
    · by_cases wi: w ∈ D.input
      · have z: F w = 0:= by simp [F,D.inputParents w wi]
        simp [countB,aw,I,wi,z]
      · have h:= one w aw wi
        by_cases b: F w = 2 <;> simp [countB,aw,I,wi,b] <;> omega
    · simp [aw,countB]
  have total:= sum_le_sum (s:= (univ: Finset (Fin N))) (fun w _ => lower w)
  simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at total
  have incidence:= sum_uses D.parents A
  change (∑ v ∈ A,D.outdeg v) = ∑ w: Fin N,F w at incidence
  have zero: D.outdeg S.output = 0:= by simp [outdeg,S.outputNoUsers]
  have e:= sum_erase_add A D.outdeg out
  rw [zero,Nat.add_zero] at e
  have hi:= sum_le_sum (s:= A.erase S.output) (f:= D.outdeg)
    (g:= fun w => D.outdeg w - 1 + 1) (fun w _ => by omega)
  rw [sum_add_distrib] at hi
  simp only [sum_const_nat,mul_one] at hi
  have extra:= sum_le_sum_of_subset (f:= fun w => D.outdeg w - 1)
    (subset_univ (A.erase S.output))
  change _ ≤ S.excess at extra
  have size:= card_erase_add_one out
  have roots:= card_le_card subI
  change B.card + 1 ≤ S.excess + P.card
  omega
end Group4.Fanout.OrderedCircuit.Sparse
namespace Target.Producer
open Group4 Group4.Fanout Group4.Finite Group4.CutCheck Target Finset ProducerWire
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
noncomputable def repInputs: Finset (Fin N):= univ.image K.numbered.classWire
noncomputable def repPair (r: Fin 5) (c: Fin 6): Finset (Fin N) :=
  {K.numbered.classWire (K.classIndex (Fin.castAdd 6 r)),K.numbered.classWire (K.classIndex (Fin.natAdd 5 c))}
noncomputable def repWord (w: Fin N): Nat :=
  packed (fun r c => D.value (repPair K r c) w)
theorem rep_subset (r: Fin 5) (c: Fin 6): repPair K r c ⊆ repInputs K:= by
  simp [repPair,repInputs,insert_subset_iff]
theorem rep_active {w: Fin N} (nonnull: footprint K w ≠ 0 ∨ repWord K w ≠ 0) :
    D.value (repInputs K) w = true:= by
  rcases nonnull with singleton | pair
  · obtain ⟨j,on⟩:= (footprint_ne K w).mp singleton
    exact D.value_mono (by simp [repInputs]: {K.numbered.classWire j} ⊆ repInputs K) w on
  · obtain ⟨r,c,on⟩:= (packed_nonzero _).mp pair
    exact D.value_mono (rep_subset K r c) w on
theorem rep_out: repWord K S.output = 190290842:= by
  have eq: (fun r c => D.value (repPair K r c) S.output) = (fun r c => bitEdge r.val c.val):= by
    funext r c
    apply Bool.eq_iff_iff.mpr
    exact (K.class_adj_on_original (Fin.castAdd 6 r) (Fin.natAdd 5 c)).trans (K.table_agreement r c)
  rw [repWord,eq]
  decide +kernel
theorem rep_out_foot: footprint K S.output = 0:= by
  by_contra nz
  obtain ⟨j,on⟩:= (footprint_ne K _).mp nz
  rw [S.singletonFalse _ (K.numbered.classWire_raw j)] at on
  contradiction
theorem join_project (m: Matching) (a b: Nat) :
    knownRaw m (a ||| b) = knownRaw m a ||| knownRaw m b:= by
  simp only [← physical_eq_known,ProducerWire.physical,←packed_or]
  apply congrArg packed
  funext r c
  simp only [Nat.testBit_or]
  ac_rfl
theorem project_zero (m: Matching): knownRaw m 0 = 0:= by
  rw [←physical_eq_known,ProducerWire.physical]
  simpa using ProducerWire.packed_zero
theorem rep_input (w: Fin N) (wi: w ∈ D.input) :
    repWord K w = knownRaw K.matching (footprint K w):= by
  rw [←physical_eq_known,ProducerWire.physical,repWord]
  apply congrArg packed
  funext r c
  let i:= K.classIndex (Fin.castAdd 6 r)
  let j:= K.classIndex (Fin.natAdd 5 c)
  change D.value (repPair K r c) w = ((footprint K w).testBit i.val || (footprint K w).testBit j.val)
  rw [footprint_bit,footprint_bit]
  simp [D.inputValue _ _ wi,repPair,i,j]
theorem rep_gate {w: Fin N} (ni: w ∉ D.input) (o: Bool) :
    repWord K w = if D.isOr w then repWord K (chosen K w o) ||| repWord K (chosen K w (!o))
      else repWord K (chosen K w o) &&& repWord K (chosen K w (!o)):= by
  have pars:= (chosen_spec K ni o).2.2.2
  cases op: D.isOr w
  · simp only [Bool.false_eq_true,ite_false,repWord,←packed_and]
    apply congrArg packed
    funext r c
    simp [D.gateValue _ _ ni,pars,op]
  · simp only [ite_true,repWord,←packed_or]
    apply congrArg packed
    funext r c
    simp [D.gateValue _ _ ni,pars,op]
end Target.Producer
namespace Target.Producer
open Group4 Group4.Fanout Group4.Finite Group4.CutCheck Target Finset ProducerWire
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
noncomputable def paidGates: Finset (Fin N) :=
  OrderedCircuit.Sparse.liveBinary (D:=D) (repInputs K) \ (strictGates K ∪ producers K)
theorem charged_pair {w: Fin N} (ni: w ∉ D.input) (o: Bool)
    (ha: D.value (repInputs K) (chosen K w o) = true)
    (hb: D.value (repInputs K) (chosen K w (!o)) = true) :
    w ∈ OrderedCircuit.Sparse.liveBinary (D:=D) (repInputs K):= by
  have e:= chosen_spec K ni o
  have parents:= e.2.2.2
  have diff:= e.2.2.1.symm
  have on: D.value (repInputs K) w = true:= by
    rw [D.gateValue _ _ ni,parents]
    cases D.isOr w <;> simp [ha,hb]
  have filt: ({chosen K w o,chosen K w (!o)}: Finset (Fin N)).filter (fun v => D.value (repInputs K) v = true) = {chosen K w o,chosen K w (!o)}:= by
    apply Finset.filter_true_of_mem
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ha
    · rw [Finset.mem_singleton.mp hv]; exact hb
  simp only [OrderedCircuit.Sparse.liveBinary,mem_filter,mem_univ,true_and,on,parents,filt,Finset.card_pair diff]
theorem strict_is_live: strictGates K ⊆ OrderedCircuit.Sparse.liveBinary (D:=D) (repInputs K):= by
  intro w h
  obtain ⟨ni,op,left,right⟩:= (mem_filter.mp h).2
  have val:= footprint_gate K ni false
  simp only [op,ite_true] at val
  have x: (signals K (w,false)).1 ≠ 0:= by
    intro z
    exact right (by simpa [z] using val.symm)
  have y: (signals K (w,false)).2 ≠ 0:= by
    intro z
    exact left (by simpa [z] using val.symm)
  exact charged_pair K ni false (rep_active K (.inl x)) (rep_active K (.inl y))
theorem locate_producer (R: Roster K qs) {w: Fin N} (hw: w ∈ producers K) :
    ∃ o,signals K (w,o) ∈ maskRows (encode K (R.first ++ R.more)):= by
  have m:= R.sameGates.mem_iff.mpr (by simpa [reverseWires] using hw)
  obtain ⟨⟨g,o⟩,hg,eq⟩:= List.mem_map.mp m
  change g = w at eq
  subst g
  exact ⟨o,by rw [roster_masks]; exact List.mem_map_of_mem hg⟩
theorem paid_count (R: Roster K qs) (limit fuel cap: Nat) (bound: S.excess ≤ cap)
    (shape: (maskRows (encode K (R.first ++ R.more))).all twoLive = true)
    (floor: limit ≤ (strictGates K).card)
    (budget: cap + (classes K.matching).length <
      2 + fuel + limit + (maskRows (encode K (R.first ++ R.more))).length)
    (nonzero: repWord K S.output ≠ 0): (paidGates K).card ≤ fuel:= by
  classical
  let L:= OrderedCircuit.Sparse.liveBinary (D:=D) (repInputs K)
  let A:= strictGates K
  let B:= producers K
  have hb: B ⊆ L:= by
    intro w hw
    obtain ⟨o,inside⟩:= locate_producer K R hw
    have tw:= List.all_eq_true.mp shape _ inside
    have sides: (signals K (w,o)).1 ≠ 0 ∧ (signals K (w,o)).2 ≠ 0:= by
      have both:= (Bool.and_eq_true_iff.mp tw).1
      simpa [Bool.and_eq_true] using both
    exact charged_pair K (mem_filter.mp hw).2.1 o (rep_active K (.inl sides.1)) (rep_active K (.inl sides.2))
  have hab: A ∪ B ⊆ L:= union_subset (strict_is_live K) hb
  have ds: Disjoint A B:= Finset.disjoint_left.mpr (fun w ha hb => by
    have one:= (mem_filter.mp ha).2.2.1
    have no:= (mem_filter.mp hb).2.2.1
    rw [one] at no
    contradiction)
  have plus:= card_sdiff_add_card_eq_card hab
  rw [card_union_of_disjoint ds] at plus
  have total:= S.liveBinary_card (repInputs K) (rep_active K (.inr nonzero))
  have roots: (repInputs K).card ≤ (classes K.matching).length :=
    (Finset.card_image_le.trans (by simp))
  have sz:= projected_size K R
  change (paidGates K).card + (A.card+B.card) = L.card at plus
  change L.card + 1 ≤ _ at total
  change limit ≤ A.card at floor
  change _ = B.card at sz
  omega
end Target.Producer
namespace Target.Producer
open Group4 Group4.Fanout Group4.Finite Group4.CutCheck Target Finset ProducerWire
variable {N: Nat} {D: OrderedCircuit N} {S: D.Sparse} (K: Realization S)
theorem rep_rules_bits (R: Roster K qs) (cells: List Nat) (rows: List (Nat × Nat))
    (covers: ∀ r ∈ maskRows (encode K (R.first ++ R.more)),twoLive r = true ∧
      (r ∈ rows ∨ r.swap ∈ rows)) (w: Fin N) :
    EntryBudget.WireRule (fun f => EntryBudget.packBits cells (knownRaw K.matching f)) rows
      (footprint K) (fun v => EntryBudget.packBits cells (repWord K v)) (paidGates K) w:= by
  classical
  by_cases wi: w ∈ D.input
  · exact .input (congrArg (EntryBudget.packBits cells) (rep_input K w wi))
  have earlier (o: Bool): chosen K w o < w:= D.earlier (chosen_spec K wi o).1
  have live {j: Fin N} (h: footprint K j ≠ 0 ∨ EntryBudget.packBits cells (repWord K j) ≠ 0) :
      D.value (repInputs K) j = true:= by
    apply rep_active K
    exact h.imp_right (fun nz z => nz (by simp [z,EntryBudget.packBits_zero]))
  by_cases pr: w ∈ producers K
  · obtain ⟨o,slot⟩:= locate_producer K R pr
    obtain ⟨tw,mem⟩:= covers _ slot
    let a:= chosen K w o
    let b:= chosen K w (!o)
    have sides: (footprint K a ≠ 0 ∧ footprint K b ≠ 0) ∧
        footprint K a &&& footprint K b = 0:= by
      simpa [twoLive,signals,a,b,Bool.and_eq_true] using tw
    have op:= (mem_filter.mp pr).2.2.1
    have fw: footprint K w = 0:= by
      simpa [op,signals,a,b,sides.2] using footprint_gate K wi o
    have vw: EntryBudget.packBits cells (repWord K w) =
        EntryBudget.packBits cells (repWord K a) &&& EntryBudget.packBits cells (repWord K b):= by
      rw [rep_gate K wi o]
      simp [op,a,b,EntryBudget.packBits_and]
    rcases mem with ab | ba
    · exact .product (earlier o) (earlier (!o)) sides.1.1 sides.1.2 fw vw ab
    · exact .product (earlier (!o)) (earlier o) sides.1.2 sides.1.1 fw
        (vw.trans (Nat.and_comm ..)) ba
  let a:= chosen K w false
  let b:= chosen K w true
  cases op: D.isOr w
  · have both: footprint K a = 0 ∧ footprint K b = 0:= by
      simpa [op,signals,a,b] using (gate_membership K wi false).not.mp pr
    have fw: footprint K w = 0:= by simpa [op,signals,a,b,both.1,both.2] using footprint_gate K wi false
    have vw: EntryBudget.packBits cells (repWord K w) =
        EntryBudget.packBits cells (repWord K a) &&& EntryBudget.packBits cells (repWord K b):= by
      rw [rep_gate K wi false]
      simp [op,a,b,EntryBudget.packBits_and]
    apply EntryBudget.WireRule.dark (earlier false) (earlier true) both.1 both.2 fw vw
    intro nzx nzy
    exact mem_sdiff.mpr ⟨charged_pair K wi false (live (.inr nzx)) (live (.inr nzy)),
      by simp [strictGates,op,pr]⟩
  · have fw: footprint K w = footprint K a ||| footprint K b:= by
      simpa [op,signals,a,b] using footprint_gate K wi false
    have vw: EntryBudget.packBits cells (repWord K w) =
        EntryBudget.packBits cells (repWord K a) ||| EntryBudget.packBits cells (repWord K b):= by
      rw [rep_gate K wi false]
      simp [op,a,b,EntryBudget.packBits_or]
    apply EntryBudget.WireRule.join (earlier false) (earlier true) fw vw
    intro ha hb z
    refine mem_sdiff.mpr ⟨charged_pair K wi false (live ha) (live hb),?_⟩
    have notStrict: w ∉ strictGates K:= by
      intro inc
      have ne:= (mem_filter.mp inc).2.2.2
      change footprint K a ≠ footprint K w ∧ footprint K b ≠ footprint K w at ne
      rcases z with az | bz
      · exact ne.2 (by dsimp only [a,b] at fw ⊢; rw [az,Nat.zero_or] at fw; exact fw.symm)
      · exact ne.1 (by dsimp only [a,b] at fw ⊢; rw [bz,Nat.or_zero] at fw; exact fw.symm)
    simp [notStrict,pr]
theorem virtual_reaches_bits (R: Roster K qs) (cells: List Nat) (fuel: Nat) (rows: List (Nat × Nat))
    (covers: ∀ r ∈ maskRows (encode K (R.first ++ R.more)),twoLive r = true ∧
      (r ∈ rows ∨ r.swap ∈ rows)) (bound: (paidGates K).card ≤ fuel) :
    ∃ s c,EntryBudget.Path (fun f => EntryBudget.packBits cells (knownRaw K.matching f))
      (classes K.matching).length rows s c ∧ c ≤ fuel ∧
      EntryBudget.packBits cells 190290842 ∈
        EntryBudget.pool (fun f => EntryBudget.packBits cells (knownRaw K.matching f)) rows s.offers s.built:= by
  apply EntryBudget.from_rules (rep_rules_bits K R cells rows covers)
    (by simp [project_zero,EntryBudget.packBits_zero])
    (fun a b => by rw [join_project,EntryBudget.packBits_or]) _ bound (rep_out_foot K)
    (congrArg (EntryBudget.packBits cells) (rep_out K))
  intro w nz
  obtain ⟨q,yes⟩:= (footprint_ne K w).mp nz
  exact ⟨q.val,q.isLt,(footprint_bit K w q).trans yes⟩
end Target.Producer
namespace Target.Producer
open Group4 Group4.Finite Group4.CutCheck Group4.Fanout Target EntryBudget
def survivingMatrices (m: Finite.Matching) (u: Nat) (arcs: Arcs) (qs: List Cut): List (List (List Nat)) :=
  let n:= (classes m).length
  let tags:= qs.map (term n arcs)
  let caps:= (List.range n).map (fun v => (v,actualCap n u arcs v))
  if tags.any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
    caps.any (fun (v,c) => demand tags v > c) then []
  else
    let spare:= (caps.map (fun (v,c) => c - demand tags v)).sum
    ((completed caps arcs tags spare).filter (fun cols => (sharedColumns n u arcs cols && touchColumns n u arcs cols) && massReplay 6 n cols))
def setAt (j v: Nat): List Nat → List Nat
  | [] => []
  | x :: xs => match j with | 0 => v :: xs | k + 1 => x :: setAt k v xs
def applyD (wPal: List Nat): Nat → Nat → List Nat → List Nat
  | 0,_,ws => ws
  | k + 1,rem,ws =>
    if rem == 0 then ws
    else applyD wPal k (rem >>> 10) (setAt ((rem &&& 15) - 1) (wPal.getD ((rem >>> 4) &&& 63) 0) ws)
def insAt (h: Nat) (a: BState): List (List BState) → List (List BState)
  | [] => []
  | b :: bs => match h with | 0 => (a :: b) :: bs | k + 1 => b :: insAt k a bs
def decB (base wsPal wPal codes: List Nat): List (List BState) :=
  codes.foldl (fun bs c =>
    let a: BState:= (wsPal.getD (c &&& 63) 0,applyD wPal 6 (c >>> 6) base)
    insAt (hashB a) a bs) (List.replicate 31 [])
theorem all_split {α: Type} {p: α → Bool}: ∀ (n: Nat) {xs: List α},
    (xs.take n).all p = true → (xs.drop n).all p = true → xs.all p = true
  | 0,_,_,h2 => h2
  | _ + 1,[],_,_ => rfl
  | n + 1,x :: xs,h1,h2 => by
    simp only [List.take,List.drop,List.all_cons,Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨h1.1,all_split n h1.2 h2⟩
theorem all_split8 {α: Type} {p: α → Bool} {xs: List α}
    (h0: (((xs.take 16).take 8).take 4).all p = true)
    (h1: (((xs.take 16).take 8).drop 4).all p = true)
    (h2: (((xs.take 16).drop 8).take 4).all p = true)
    (h3: (((xs.take 16).drop 8).drop 4).all p = true)
    (h4: (((xs.drop 16).take 8).take 4).all p = true)
    (h5: (((xs.drop 16).take 8).drop 4).all p = true)
    (h6: (((xs.drop 16).drop 8).take 4).all p = true)
    (h7: (((xs.drop 16).drop 8).drop 4).all p = true): xs.all p = true :=
  all_split 16
    (all_split 8 (all_split 4 h0 h1) (all_split 4 h2 h3))
    (all_split 8 (all_split 4 h4 h5) (all_split 4 h6 h7))
structure EntryRecipe where
  matching: Matching
  rows: List (Nat × Nat)
  cache: List (Nat × Nat)
  cells: List Nat
  strictPred: Nat
  spare: Nat
  B1: List (List EntryBudget.BState)
  B2: List (List EntryBudget.BState)
def mkR (m: Matching) (rs: List (Nat × Nat)) (cs: List Nat)
    (sp1 sp: Nat) (b1 b2: List (List BState)): EntryRecipe :=
  ⟨m,rs,(EntryBudget.rowSides rs).map fun f => (f,EntryBudget.packBits cs (knownRaw m f)),cs,sp1,sp,b1,b2⟩
def EntryRecipe.project (e: EntryRecipe) (f: Nat): Nat :=
  ((e.cache.find? (fun x => x.1 == f)).map Prod.snd).getD 0
def EntryRecipe.Valid (e: EntryRecipe): Prop :=
  let n:= (classes e.matching).length
  let k:= e.cells.length
  let t:= EntryBudget.packBits e.cells table
  let sides:= EntryBudget.rowSides e.rows
  let a0:= EntryBudget.bAbs e.project e.rows ⟨[],[]⟩
  e.cache.all (fun x => decide (x.2 < 2 ^ k)) = true ∧
  (e.rows.all fun r =>
    EntryBudget.packBits e.cells (knownRaw e.matching r.1) == e.project r.1 &&
    EntryBudget.packBits e.cells (knownRaw e.matching r.2) == e.project r.2) = true ∧
  EntryBudget.bucketMem e.B1 a0 = true ∧
  EntryBudget.stepIntoB (2 ^ k) n sides e.rows a0 e.B1 = true ∧
  e.spare ≤ 3 ∧
  e.B1.all (fun b => b.all fun a => EntryBudget.bucketMem e.B2 a && EntryBudget.stepIntoB (2 ^ k) n sides e.rows a e.B2) = true ∧
  e.B2.all (fun b => b.all fun a => !EntryBudget.hitsInOneB (2 ^ k) n t sides e.rows a) = true
def ck30 (e: EntryRecipe): Bool :=
  let n:= (classes e.matching).length
  let w:= 2 ^ e.cells.length
  let sides:= EntryBudget.rowSides e.rows
  let a0:= EntryBudget.bAbs e.project e.rows ⟨[],[]⟩
  e.cache.all (fun x => decide (x.2 < w)) &&
  (e.rows.all fun r =>
    EntryBudget.packBits e.cells (knownRaw e.matching r.1) == e.project r.1 &&
    EntryBudget.packBits e.cells (knownRaw e.matching r.2) == e.project r.2) &&
  EntryBudget.bucketMem e.B1 a0 &&
  EntryBudget.stepIntoB w n sides e.rows a0 e.B1 &&
  decide (e.spare ≤ 3)
def pB1 (e: EntryRecipe) (b: List BState): Bool :=
  let n:= (classes e.matching).length
  b.all fun a => EntryBudget.bucketMem e.B2 a &&
    EntryBudget.stepIntoB (2 ^ e.cells.length) n (EntryBudget.rowSides e.rows) e.rows a e.B2
def pB2 (e: EntryRecipe) (b: List BState): Bool :=
  let n:= (classes e.matching).length
  b.all fun a => !EntryBudget.hitsInOneB (2 ^ e.cells.length) n
    (EntryBudget.packBits e.cells table) (EntryBudget.rowSides e.rows) e.rows a
def q1 (k: Nat) (e: EntryRecipe): Bool :=
  match k with
  | 0 => (e.B1.take 16).all (pB1 e)
  | _ => (e.B1.drop 16).all (pB1 e)
def q2 (k: Nat) (e: EntryRecipe): Bool :=
  match k with
  | 0 => (((e.B2.take 16).take 8).take 4).all (pB2 e)
  | 1 => (((e.B2.take 16).take 8).drop 4).all (pB2 e)
  | 2 => (((e.B2.take 16).drop 8).take 4).all (pB2 e)
  | 3 => (((e.B2.take 16).drop 8).drop 4).all (pB2 e)
  | 4 => (((e.B2.drop 16).take 8).take 4).all (pB2 e)
  | 5 => (((e.B2.drop 16).take 8).drop 4).all (pB2 e)
  | 6 => (((e.B2.drop 16).drop 8).take 4).all (pB2 e)
  | _ => (((e.B2.drop 16).drop 8).drop 4).all (pB2 e)
theorem valid_ck3 (e: EntryRecipe) (h0: ck30 e = true)
    (u0: q1 0 e = true) (u1: q1 1 e = true)
    (v0: q2 0 e = true) (v1: q2 1 e = true) (v2: q2 2 e = true) (v3: q2 3 e = true)
    (v4: q2 4 e = true) (v5: q2 5 e = true) (v6: q2 6 e = true) (v7: q2 7 e = true): e.Valid:= by
  unfold ck30 at h0; dsimp only at h0; simp only [Bool.and_eq_true] at h0
  exact ⟨h0.1.1.1.1,h0.1.1.1.2,h0.1.1.2,h0.1.2,of_decide_eq_true h0.2,
    all_split 16 u0 u1,all_split8 v0 v1 v2 v3 v4 v5 v6 v7⟩
def EntryRecipe.fits (e: EntryRecipe) (m: Matching) (rs: List (Nat × Nat)): Bool :=
  let n:= (classes m).length
  (e.matching == m && (rs.all twoLive)) &&
  ((rs.all fun r => e.rows.contains r || e.rows.contains r.swap) &&
  (decide (6+n < 2+e.spare+(e.strictPred+1)+rs.length) &&
    !(feasibleUnions (maskSeeds n rs) e.strictPred 4 (maskNeeds n rs))))
theorem entryImpossible {N: Nat} {D: OrderedCircuit N} {S: D.Sparse}
    (K: Realization S) (bound: S.excess ≤ 6) (R: Roster K qs) (e: EntryRecipe)
    (fit: e.fits K.matching (maskRows (encode K (R.first ++ R.more))) = true)
    (valid: e.Valid): False:= by
  let rs:= maskRows (encode K (R.first ++ R.more))
  let n:= (classes K.matching).length
  obtain ⟨⟨hm,tw⟩,cover,room,fail⟩:= (show
      ((e.matching = K.matching) ∧ rs.all twoLive = true) ∧
      (rs.all (fun r => e.rows.contains r || e.rows.contains r.swap) = true) ∧
      (6+n < 2+e.spare+(e.strictPred+1)+rs.length) ∧
      feasibleUnions (maskSeeds n rs) e.strictPred 4 (maskNeeds n rs) = false from by
    simpa [EntryRecipe.fits,rs,n,Bool.and_eq_true] using fit)
  have lb:= strict_floor K R bound e.strictPred 4 fail
  have nz: repWord K S.output ≠ 0:= by rw [rep_out]; decide
  have used:= paid_count K R (e.strictPred+1) e.spare 6 bound tw lb room nz
  have both (r) (h: r ∈ rs): twoLive r = true ∧ (r ∈ e.rows ∨ r.swap ∈ e.rows) :=
    ⟨List.all_eq_true.mp tw r h,by simpa using List.all_eq_true.mp cover r h⟩
  obtain ⟨s,c,path,hle,hit⟩:= virtual_reaches_bits K R e.cells e.spare e.rows both used
  obtain ⟨hlt,hcache,ha0,h0,hsp3,h1,hno2⟩:= valid
  have hp: ∀ f,e.project f < 2 ^ e.cells.length:= by
    intro f
    unfold EntryRecipe.project
    cases hfind: e.cache.find? (fun x => x.1 == f) with
    | none => exact Nat.two_pow_pos _
    | some x =>
      have hmem:= List.mem_of_find?_eq_some hfind
      simpa using List.all_eq_true.mp hlt x hmem
  have eq (r) (h: r ∈ e.rows) :
      EntryBudget.packBits e.cells (knownRaw K.matching r.1) = e.project r.1 ∧
      EntryBudget.packBits e.cells (knownRaw K.matching r.2) = e.project r.2:= by
    have observed:= List.all_eq_true.mp hcache r h
    simpa [hm,Bool.and_eq_true] using observed
  have path':= EntryBudget.path_congr
    (p:= fun f => EntryBudget.packBits e.cells (knownRaw K.matching f))
    (q:= e.project) eq path
  have hit': EntryBudget.packBits e.cells table ∈ EntryBudget.pool e.project e.rows s.offers s.built:= by
    rw [← EntryBudget.pool_congr
      (p:= fun f => EntryBudget.packBits e.cells (knownRaw K.matching f))
      (q:= e.project) eq]
    exact hit
  rw [← hm] at path'
  exact EntryBudget.cert3_impossible hp ha0 h0 h1 hno2 path' (Nat.le_trans hle hsp3) hit'
def mt0: Matching:= [(0,0),(3,3),(4,4)]
def bt0: List (List BState):= decB [4,16384,16,1,16384,2,32768,8192] [8197,8199,8213,12293,24583,40965] [5,10,80,8193,8194,8208,32772,40960,49152] [0,0x580,0x100,0x8c0,0x14c0,0x8514c1,0x852081,0xd02,0x1183,0x851844,5,0x1e05,0x7808c5]
def bt1: List (List BState):= decB [4,16384,16,1,16384,2,32768,8192] [8197,8199,8207,8213,8215,8277,12293,12295,12309,24583,24591,24599,28677,28679,40965,40967,40981,41045,45061,57349,57351] [3,5,10,12,34,48,68,80,4097,4112,8193,8194,8208,8209,8240,16385,16388,16400,32769,32770,32772,32780,32784,32848,40960,40965,40970,41040,49152,49156] [0,0x980,0x500,0x260500,0x1cc0,0x261cc0,0x141cc0,0x30c0,0x2630c0,0x1430c0,0x6cc0,0x1c530c1,0x7140430c1,0x7141430c1,0x1c538c1,0x1c56cc1,0x1c57081,0x714047081,0x714147081,0x714537081,0x714737081,0x714c37081,0x714c30c41,0x1c530c2,0x99c530c2,0x1c57082,0x99c57082,0x715c20c42,0x2903,0x262903,0x462903,0x3503,0x6503,0xa41cc3,0xa430c3,0x714a430c4,0x714a47084,0x2905,0xa41845,0x2d86,0xb60506,0xb61cc6,0xb624c6,0xb630c6,0x2d9c530c7,0x2d9c57087,0xb62108,0xb62908,0x1c55049,0x714045049,0x714145049,0x714535049,0x714735049,0x714c35049,0x715135049,0x1c55449,0x1c57449,0x1c5504a,0x99c5504a,0x714a4504b,0x714f4504b,0x2d8c,0x698c,0xb6404c,0x1c5504d,0x2d9c5504d,0xe,0x620e,0x98e,0x188098e,0x50e,0x188050e,0x1cce,0x1881cce,0x620261cce,0x620141cce,0x30ce,0x18830ce,0x18858ce,0x1885cce,0x1886cce,0x1c530cf,0x621c530cf,0x1c558cf,0x621c558cf,0x621c55ccf,0x621c56ccf,0x1c5708f,0x621c5708f,0x18871473708f,0x2910,0x1882910,0x4910,0x1884910,0x620a41cd0,0x621241cd1,0x2d92,0x1882d92,0x620b61cd2,0x4d93,0x1884d93,0x621361cd3,0x1c55054,0x621c55054,0x4d9c55054,0x188714735054,0x188715135054,0x715c25054]
def br0: EntryRecipe:= mkR mt0 [(1,4),(10,64),(13,48),(29,130)] [17,24,27,29] 5 3 bt0 bt1
def bt2: List (List BState):= decB [16,8192,8192,4,32768,2048,2,1] [2065,2067,2069,2577,10261,34833] [17,34,68,2049,2050,2052,32784,34816,40960] [0,0x200,0x5c0,0x11c0,0x900,0xe01,0x4720c2,0x832082,0x1503,0x831844,5,0x1d85,0x171d85]
def bt3: List (List BState):= decB [16,8192,8192,4,32768,2048,2,1] [2065,2067,2069,2071,2099,2133,2577,2579,2581,10261,10263,10325,10769,10773,34833,34835,34837,34867,35345,43025,43029] [5,10,12,17,34,48,68,80,513,514,2049,2050,2051,2052,2058,8193,8194,8208,32769,32770,32772,32784,32802,32848,34816,34833,34850,34884,40960,40976] [0,0xe00,0x11c0,0x3811c0,0x2dc0,0x382dc0,0x69c0,0x1900,0x381900,0x471900,0xb71900,0x2a01,0x3201,0x6601,0xa811c1,0xa82dc1,0xa80901,0xa81901,0xb770c2,0x20b770c2,0xe0b770c2,0xe770c2,0x1a770c2,0x1c37082,0x21c37082,0xe1c37082,0x5dc37082,0x11dc37082,0x2ddc37082,0x2ddc31c42,0x2a0b770c3,0x2a1c37083,0x2a04,0xa81444,0xb770c5,0x2dc6470c5,0x1c37085,0x191c37085,0x70dc21c45,0x3506,0x383506,0x473506,0x973506,0xb73506,0x883507,0xa83507,0x2dcd470c8,0x351c37088,0x1c35449,0x21c35449,0xe1c35449,0x5dc35449,0x11dc35449,0x2ddc35449,0x41dc35449,0x1c35c49,0x1c37449,0x2a1c3544a,0x3e1c3544a,0x1c3544b,0x191c3544b,0x350c,0x6d0c,0xd4444c,0x1c3544d,0x351c3544d,0xe,0xe0e,0x11ce,0x2dce,0x618e,0x38618e,0x47618e,0xe047618e,0xb7618e,0x137618e,0x167618e,0x1a7618e,0x190e,0x186190e,0x11d86190e,0x2a0f,0x4a0f,0xa8618f,0x128618f,0x2a047618f,0xb770d0,0x13770d0,0x2dd8670d0,0x4dd8670d0,0x59d8670d0,0x69d8670d0,0x1c37090,0x619c37090,0x47619c37090,0x4a0476191,0x3512,0x1863512,0x11d863512,0x5113,0x1865113,0x11d865113,0x1c35454,0x619c35454,0x47619c35454,0x107619c35454,0x511c35454,0x70dc25454]
def br1: EntryRecipe:= mkR mt0 [(1,4),(13,34),(15,80),(24,128)] [16,20,24,26] 5 3 bt2 bt3
def budgetRecipes: List EntryRecipe:= [br0,br1]
set_option maxHeartbeats 0 in
theorem ck30_0: ck30 br0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem u0_0: q1 0 br0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem u0_1: q1 1 br0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v0_0: q2 0 br0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v0_1: q2 1 br0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v0_2: q2 2 br0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v0_3: q2 3 br0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v0_4: q2 4 br0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v0_5: q2 5 br0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v0_6: q2 6 br0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v0_7: q2 7 br0 = true:= by decide +kernel
theorem br0_valid: br0.Valid:= valid_ck3 br0 ck30_0 u0_0 u0_1 v0_0 v0_1 v0_2 v0_3 v0_4 v0_5 v0_6 v0_7
set_option maxHeartbeats 0 in
theorem ck30_1: ck30 br1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem u1_0: q1 0 br1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem u1_1: q1 1 br1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v1_0: q2 0 br1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v1_1: q2 1 br1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v1_2: q2 2 br1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v1_3: q2 3 br1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v1_4: q2 4 br1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v1_5: q2 5 br1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v1_6: q2 6 br1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem v1_7: q2 7 br1 = true:= by decide +kernel
theorem br1_valid: br1.Valid:= valid_ck3 br1 ck30_1 u1_0 u1_1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
theorem budgetsValid: ∀ e ∈ budgetRecipes,e.Valid:= by
  intro e he
  simp only [budgetRecipes,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact br0_valid
  · exact br1_valid
def startsMask (rs: List ProducerOrder.Pair): Nat :=
  rs.foldl (fun acc ab => acc ||| (ab.1 &&& ab.2)) 0
def reachMask (init p: Nat) (rs: List ProducerOrder.Pair): Nat :=
  rs.foldl (fun acc ab =>
    let a1:= if ab.1.testBit p then acc &&& ab.1 else acc
    if ab.2.testBit p then a1 &&& ab.2 else a1) init
def posBits: List Nat:= [1,3,4,7,8,9,11,12,15,16,17,18,20,22,24,25,27]
theorem posBits_mem: ∀ p ∈ posBits,p < 30 ∧ table.testBit p = true:= by
  intro p hp
  have h: posBits.all (fun x => decide (x < 30) && table.testBit x) = true:= by decide +kernel
  simpa [Bool.and_eq_true] using List.all_eq_true.mp h p hp
theorem foldl_starts_tb (rs: List ProducerOrder.Pair) (init p: Nat) :
    (rs.foldl (fun acc ab => acc ||| (ab.1 &&& ab.2)) init).testBit p =
    (init.testBit p || rs.any (ProducerOrder.starts p)):= by
  induction rs generalizing init with
  | nil => simp
  | cons ab rest ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_or,Nat.testBit_and,List.any_cons,
      ProducerOrder.starts,Bool.or_assoc]
theorem foldl_reach_tb (rs: List ProducerOrder.Pair) (init p n: Nat) :
    (rs.foldl (fun acc ab =>
      let a1:= if ab.1.testBit p then acc &&& ab.1 else acc
      if ab.2.testBit p then a1 &&& ab.2 else a1) init).testBit n =
    (init.testBit n && !rs.any (ProducerOrder.distinguishes p n)):= by
  induction rs generalizing init with
  | nil => simp
  | cons ab rest ih =>
    simp only [List.foldl_cons,ih,List.any_cons,Bool.not_or,← Bool.and_assoc]
    congr 1
    simp only [ProducerOrder.distinguishes]
    cases h1: ab.1.testBit p <;> cases h2: ab.2.testBit p <;>
      cases h3: ab.1.testBit n <;> cases h4: ab.2.testBit n <;>
      simp [Nat.testBit_and,h1,h2,h3,h4]
theorem table_lt_pow: table < 2 ^ 30:= by decide +kernel
theorem negMask_tb (n: Nat) :
    (883450981: Nat).testBit n = (decide (n < 30) && !table.testBit n):= by
  have heq: (883450981: Nat) = ((1 <<< 30) - 1) &&& (((1 <<< 30) - 1) ^^^ table):= by decide +kernel
  rw [heq,Nat.testBit_and,Nat.testBit_xor]
  have hm: (1 <<< 30) - 1 = 2 ^ 30 - 1:= by simp [Nat.shiftLeft_eq]
  rw [hm,Nat.testBit_two_pow_sub_one]
  by_cases hn: n < 30
  · cases table.testBit n <;> simp [hn]
  · simp [hn]
def potentialBit (rs: List ProducerOrder.Pair): Bool :=
  (table &&& startsMask rs) == table &&
  posBits.all fun p => reachMask 883450981 p rs == 0
theorem potentialBit_of_potential {rs: List ProducerOrder.Pair}
    (h: ProducerOrder.potential rs = true): potentialBit rs = true:= by
  unfold potentialBit
  simp only [Bool.and_eq_true,beq_iff_eq]
  constructor
  · apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_and]
    cases hp: table.testBit p
    · rfl
    · have hlt: p < 30:= by
        by_contra hge
        have hf: table.testBit p = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le table_lt_pow (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
        rw [hf] at hp; cases hp
      have h1:= List.all_eq_true.mp h p (List.mem_range.mpr hlt)
      simp only [hp,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h1
      have hs: (startsMask rs).testBit p = true:= by
        unfold startsMask; rw [foldl_starts_tb]; simp [h1.1]
      simp [hs]
  · apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨hlt,htp⟩:= posBits_mem p hp
    have h1:= List.all_eq_true.mp h p (List.mem_range.mpr hlt)
    simp only [htp,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h1
    rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro n
    unfold reachMask
    rw [foldl_reach_tb,negMask_tb,Nat.zero_testBit]
    by_cases hn: n < 30
    · cases htn: table.testBit n
      · have h2:= List.all_eq_true.mp h1.2 n (List.mem_range.mpr hn)
        simp only [htn,Bool.false_or] at h2
        simp [hn,h2]
      · simp [hn,htn]
    · simp [hn]
theorem mem_countP_pos {α: Type} {p: α→Bool} {xs: List α} {a: α}
   (ha: a∈xs) (hp: p a=true): 1≤xs.countP p:= by
 induction xs with
 | nil=>cases ha
 | cons x xs ih =>
   rw [List.countP_cons]
   rcases List.mem_cons.mp ha with rfl | hr
   · simp [hp]
   · have h1:=ih hr;split <;> omega
theorem two_le_countP_nodup {α: Type} {p: α→Bool} {xs: List α} (hnd: xs.Nodup)
   {a b: α} (ha: a∈xs) (hb: b∈xs) (hne: a≠b) (hpa: p a=true) (hpb: p b=true) :
   2≤xs.countP p:= by
 induction xs with
 | nil=>cases ha
 | cons x xs ih =>
   rw [List.nodup_cons] at hnd
   rw [List.countP_cons]
   rcases List.mem_cons.mp ha with rfl | ha'
   · rcases List.mem_cons.mp hb with rfl | hb'
     · exact absurd rfl hne
     · have h1:=mem_countP_pos hb' hpb;simp only [hpa,ite_true];omega
   · rcases List.mem_cons.mp hb with rfl | hb'
     · have h1:=mem_countP_pos ha' hpa;simp only [hpb,ite_true];omega
     · have h1:=ih hnd.2 ha' hb';split <;> omega
def sharedColumnsFast (n u: Nat) (arcs: Arcs) (cols: List (List Nat)): Bool :=
 let rows:=(cols.head?.getD []).length
 (List.range (n+1)).all fun s =>
   let vs:=criticalGroup n u arcs cols s
   vs.isEmpty||Nat.ble 2 ((List.range rows).countP (paintsGroup vs cols))
theorem sharedColumns_imp_fast {n u: Nat} {arcs: Arcs} {cols: List (List Nat)}
   (h: sharedColumns n u arcs cols=true): sharedColumnsFast n u arcs cols=true:= by
 unfold sharedColumns at h;unfold sharedColumnsFast;dsimp only at h ⊢
 apply List.all_eq_true.mpr;intro s hs
 have h1:=List.all_eq_true.mp h s hs
 simp only [Bool.or_eq_true,decide_eq_true_eq] at h1 ⊢
 rcases h1 with hemp | ⟨i,j,hne,hi,hj⟩
 · exact Or.inl hemp
 · right;rw [Nat.ble_eq]
   exact two_le_countP_nodup List.nodup_range (List.mem_range.mpr i.isLt)
     (List.mem_range.mpr j.isLt) (Fin.val_ne_of_ne hne) hi hj
def touchColumnsFast (n u: Nat) (arcs: Arcs) (cols: List (List Nat)): Bool :=
 let rows:=(cols.head?.getD []).length
 (List.range (n+1)).all fun s =>
   let vs:=touchGroup n u arcs cols s
   vs.isEmpty||Nat.ble 2 (
     (List.range rows).countP (fun j=>paintsTouch vs cols j false) +
     (List.range rows).countP (fun j=>paintsTouch vs cols j true))
theorem touchColumns_imp_fast {n u: Nat} {arcs: Arcs} {cols: List (List Nat)}
   (h: touchColumns n u arcs cols=true): touchColumnsFast n u arcs cols=true:= by
 unfold touchColumns at h;unfold touchColumnsFast;dsimp only at h ⊢
 apply List.all_eq_true.mpr;intro s hs
 have h1:=List.all_eq_true.mp h s hs
 simp only [Bool.or_eq_true,decide_eq_true_eq] at h1 ⊢
 rcases h1 with hemp | ⟨i,a,j,b,hne,hi,hj⟩
 · exact Or.inl hemp
 · right;rw [Nat.ble_eq]
   cases a <;> cases b
   · have hij: i≠j:=hne.resolve_right (by decide)
     have:=two_le_countP_nodup (p:=fun k=>paintsTouch (touchGroup n u arcs cols s) cols k false)
       List.nodup_range (List.mem_range.mpr i.isLt) (List.mem_range.mpr j.isLt)
       (Fin.val_ne_of_ne hij) hi hj
     omega
   · have h1:=mem_countP_pos (p:=fun k=>paintsTouch (touchGroup n u arcs cols s) cols k false)
       (List.mem_range.mpr i.isLt) hi
     have h2:=mem_countP_pos (p:=fun k=>paintsTouch (touchGroup n u arcs cols s) cols k true)
       (List.mem_range.mpr j.isLt) hj
     omega
   · have h1:=mem_countP_pos (p:=fun k=>paintsTouch (touchGroup n u arcs cols s) cols k true)
       (List.mem_range.mpr i.isLt) hi
     have h2:=mem_countP_pos (p:=fun k=>paintsTouch (touchGroup n u arcs cols s) cols k false)
       (List.mem_range.mpr j.isLt) hj
     omega
   · have hij: i≠j:=hne.resolve_right (by decide)
     have:=two_le_countP_nodup (p:=fun k=>paintsTouch (touchGroup n u arcs cols s) cols k true)
       List.nodup_range (List.mem_range.mpr i.isLt) (List.mem_range.mpr j.isLt)
       (Fin.val_ne_of_ne hij) hi hj
     omega
def hasTwoBits: Nat→Bool
 | 0=>false
 | k+1=>((k+1)&&&k) != 0
def touchOk: Nat→Nat→Bool
 | 0,0=>false
 | 0,b+1=>((b+1)&&&b) != 0
 | a+1,0=>((a+1)&&&a) != 0
 | _+1,_+1=>true
theorem testBit_sub_one_of_lt {m i j: Nat} (hlt: i < j)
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
theorem hasTwoBits_of_two {m i j: Nat} (hij: i≠j)
   (hi: m.testBit i=true) (hj: m.testBit j=true): hasTwoBits m=true:= by
 cases m with
 | zero=>rw [Nat.zero_testBit] at hi;cases hi
 | succ k =>
   have haux: ∀ {a b: Nat},a < b→(k+1).testBit a=true→(k+1).testBit b=true→(k+1)&&&k≠0:= by
     intro a b hlt ha hb h0
     have hbit: ((k+1)&&&k).testBit b=true:= by
       have hsub: k=(k+1) - 1:= by omega
       rw [Nat.testBit_and,hb,hsub,testBit_sub_one_of_lt hlt ha hb];rfl
     rw [h0,Nat.zero_testBit] at hbit;cases hbit
   have hne: (k+1)&&&k≠0:= by
     rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
     · exact haux hlt hi hj
     · exact haux hlt hj hi
   simp [hasTwoBits,hne]
theorem touchOk_of_both {a b i j: Nat} (ha: a.testBit i=true) (hb: b.testBit j=true) :
   touchOk a b=true:= by
 cases a with
 | zero=>rw [Nat.zero_testBit] at ha;cases ha
 | succ a' =>
   cases b with
   | zero=>rw [Nat.zero_testBit] at hb;cases hb
   | succ b'=>rfl
theorem touchOk_of_left {a b i j: Nat} (hij: i≠j) (hi: a.testBit i=true) (hj: a.testBit j=true) :
   touchOk a b=true:= by
 have h2:=hasTwoBits_of_two hij hi hj
 cases a with
 | zero=>rw [Nat.zero_testBit] at hi;cases hi
 | succ a' =>
   cases b with
   | zero=>simpa [touchOk,hasTwoBits] using h2
   | succ b'=>rfl
theorem touchOk_of_right {a b i j: Nat} (hij: i≠j) (hi: b.testBit i=true) (hj: b.testBit j=true) :
   touchOk a b=true:= by
 have h2:=hasTwoBits_of_two hij hi hj
 cases a with
 | zero =>
   cases b with
   | zero=>rw [Nat.zero_testBit] at hi;cases hi
   | succ b'=>simpa [touchOk,hasTwoBits] using h2
 | succ a' =>
   cases b with
   | zero=>rw [Nat.zero_testBit] at hi;cases hi
   | succ b'=>rfl
def bitsOf (p: Nat→Bool): List Nat→Nat
 | []=>0
 | x::xs=>(if p x then 1 else 0)+2 * bitsOf p xs
theorem bitsOf_testBit (p: Nat→Bool) (xs: List Nat) (j: Nat) :
   (bitsOf p xs).testBit j=(if j < xs.length then p (xs.getD j 0) else false):= by
 induction xs generalizing j with
 | nil=>simp [bitsOf]
 | cons x xs ih =>
   cases j with
   | zero =>
     simp only [bitsOf,Nat.testBit_zero,List.length_cons,Nat.zero_lt_succ,ite_true,List.getD_cons_zero]
     cases p x <;> simp
   | succ k =>
     have hdiv: ((if p x then 1 else 0)+2 * bitsOf p xs) / 2=bitsOf p xs:= by
       cases p x <;> simp;omega
     simp only [bitsOf,Nat.testBit_succ,hdiv,ih,List.length_cons,Nat.succ_lt_succ_iff,List.getD_cons_succ]
theorem land_eq_of_imp {a b: Nat} (h: ∀ j,a.testBit j=true→b.testBit j=true) :
   a&&&b=a:= by
 apply Nat.eq_of_testBit_eq;intro j;rw [Nat.testBit_and]
 cases ha: a.testBit j
 · rfl
 · simp [h j ha]
theorem land_fullMask_eq {a R: Nat} (h: ∀ j < R,a.testBit j=true) :
   a&&&((1 <<< R) - 1)=(1 <<< R) - 1:= by
 have hm: (1 <<< R) - 1=2 ^ R - 1:= by simp [Nat.shiftLeft_eq]
 rw [hm];apply Nat.eq_of_testBit_eq;intro j
 rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
 by_cases hj: j < R
 · simp [hj,h j hj]
 · simp [hj]
theorem fullMask_testBit {R j: Nat} (hj: j < R): ((1 <<< R) - 1).testBit j=true:= by
 have hm: (1 <<< R) - 1=2 ^ R - 1:= by simp [Nat.shiftLeft_eq]
 rw [hm,Nat.testBit_two_pow_sub_one];simp [hj]
structure ColInfo where
 col : List Nat
 rmask: Nat
 p1  : Nat
 p2  : Nat
 b0  : Nat
 b1  : Nat
 crit: Bool
 sat : Bool
def mkColInfo (n u: Nat) (arcs: Arcs) (v: Nat) (col: List Nat): ColInfo :=
 let br:= !u.testBit v
 let cap:=actualCap n u arcs v
 { col:=col
   rmask:=bitsOf (· != 0) col
   p1:=bitsOf (·==1) col
   p2:=bitsOf (·==2) col
   b0:=bitsOf (fun x=>x.testBit 0) col
   b1:=bitsOf (fun x=>x.testBit 1) col
   crit:=br&&Nat.ble cap (pureCount col)
   sat:=br&&Nat.ble cap (used col) }
def domUnion (d: List ColInfo): Nat:=d.foldl (fun acc ci=>acc|||ci.rmask) 0
theorem foldl_lor_testBit (d: List ColInfo) (init j: Nat) :
   (d.foldl (fun acc ci=>acc|||ci.rmask) init).testBit j =
   (init.testBit j||d.any (fun ci=>ci.rmask.testBit j)):= by
 induction d generalizing init with
 | nil=>simp
 | cons ci rest ih =>
   simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def domsWithRem: List (List ColInfo)→List (List ColInfo×Nat)×Nat
 | []=>([],0)
 | d::rest =>
   match domsWithRem rest with
   | (pairs,r)=>((d,r)::pairs,domUnion d|||r)
theorem domsWithRem_snd_mem {cis: List ColInfo} {doms: List (List ColInfo)}
   (fit: List.Forall₂ (·∈·) cis doms) {ci: ColInfo} (hci: ci∈cis) (j: Nat)
   (hbit: ci.rmask.testBit j=true): (domsWithRem doms).2.testBit j=true:= by
 induction fit with
 | nil=>cases hci
 | @cons x d xs ds hx hfit ih =>
   simp only [domsWithRem,Nat.testBit_or,Bool.or_eq_true]
   rcases List.mem_cons.mp hci with rfl | hr
   · left;rw [domUnion,foldl_lor_testBit,Bool.or_eq_true];exact Or.inr (List.any_eq_true.mpr ⟨ci,hx,hbit⟩)
   · right;exact ih hr
def arcsBitOk (arcs: Arcs) (idx: Nat) (ci: ColInfo) (past: List ColInfo): Bool :=
 arcs.all fun (a,b) =>
   if a==idx&&decide (b < idx) then
     let cb:=past.getD (idx - 1 - b) ci
     (cb.b0&&&ci.b0==cb.b0)&&(cb.b1&&&ci.b1==cb.b1)
   else if b==idx&&decide (a < idx) then
     let ca:=past.getD (idx - 1 - a) ci
     (ci.b0&&&ca.b0==ci.b0)&&(ci.b1&&&ca.b1==ci.b1)
   else true
def fastWalk (arcs: Arcs) (useSp: Bool) (fullMask: Nat) (finish: List (List Nat)→Bool)
   (idx: Nat): List (List ColInfo×Nat)→List ColInfo→Nat→Nat→Nat→Nat→Nat→Bool
 | [],past,cov,_,_,_,_ =>
   if (cov&&&fullMask) != fullMask then true
   else finish (past.reverse.map ColInfo.col)
 | (dom,remAfter)::rest,past,cov,cp1,cp2,tb0,tb1 =>
   dom.all fun ci =>
     if !arcsBitOk arcs idx ci past then true
     else
       let ncov:=cov|||ci.rmask
       if ((ncov|||remAfter)&&&fullMask) != fullMask then true
       else if useSp&&ci.crit then
         let ncp1:=cp1&&&ci.p1
         let ncp2:=cp2&&&ci.p2
         if !hasTwoBits (ncp1|||ncp2) then true
         else if useSp&&ci.sat then
           let ntb0:=tb0&&&ci.b0
           let ntb1:=tb1&&&ci.b1
           if !touchOk ntb0 ntb1 then true
           else fastWalk arcs useSp fullMask finish (idx+1) rest (ci::past) ncov ncp1 ncp2 ntb0 ntb1
         else fastWalk arcs useSp fullMask finish (idx+1) rest (ci::past) ncov ncp1 ncp2 tb0 tb1
       else if useSp&&ci.sat then
         let ntb0:=tb0&&&ci.b0
         let ntb1:=tb1&&&ci.b1
         if !touchOk ntb0 ntb1 then true
         else fastWalk arcs useSp fullMask finish (idx+1) rest (ci::past) ncov cp1 cp2 ntb0 ntb1
       else fastWalk arcs useSp fullMask finish (idx+1) rest (ci::past) ncov cp1 cp2 tb0 tb1
theorem zip_land_imp_bits {cb ca: List Nat} {R: Nat}
   (hlb: cb.length=R) (hla: ca.length=R)
   (hzip: (cb.zip ca).all (fun (x,y)=>x&&&y==x)=true) (bit: Nat) :
   bitsOf (fun x=>x.testBit bit) cb&&&bitsOf (fun x=>x.testBit bit) ca =
   bitsOf (fun x=>x.testBit bit) cb:= by
 apply land_eq_of_imp;intro j hj
 rw [bitsOf_testBit] at hj ⊢
 split at hj
 · rename_i hlt
   have hlt': j < ca.length:= by omega
   rw [if_pos hlt']
   have hmem: (cb[j]'hlt,ca[j]'hlt')∈cb.zip ca:= by
     rw [List.mem_iff_getElem];exact ⟨j,by simp [hlt,hlt'],by simp⟩
   have heq:=beq_iff_eq.mp (List.all_eq_true.mp hzip _ hmem)
   rw [List.getD_eq_getElem _ _ hlt] at hj
   rw [List.getD_eq_getElem _ _ hlt']
   have htb: (cb[j]'hlt&&&ca[j]'hlt').testBit bit=(cb[j]'hlt).testBit bit:=congrArg (·.testBit bit) heq
   rw [Nat.testBit_and,hj,Bool.true_and] at htb;exact htb
 · cases hj
theorem reverse_getD_eq {α: Type} (xs: List α) (i: Nat) (hi: i < xs.length) (d: α) :
   xs.reverse.getD (xs.length - 1 - i) d=xs.getD i d:= by
 have ii: xs.length - 1 - i < xs.reverse.length:= by simp;omega
 rw [List.getD_eq_getElem _ _ ii,List.getD_eq_getElem _ _ hi,List.getElem_reverse]
 congr 1;omega
theorem fastWalk_sound_aux {n u R: Nat} {arcs: Arcs} {finish: List (List Nat)→Bool}
   {allCis: List ColInfo}
   (hall_len: allCis.length=n)
   (hall_mk: ∀ v (hv: v < n),allCis[v]'(hall_len▸hv)=mkColInfo n u arcs v (allCis[v]'(hall_len▸hv)).col)
   (hall_R: ∀ ci∈allCis,ci.col.length=R)
   (harcs: allowedArcs arcs (allCis.map ColInfo.col)=true)
   (hne: nonemptyRows R (allCis.map ColInfo.col)=true)
   (hsh: sharedColumns n u arcs (allCis.map ColInfo.col)=true)
   (htch: touchColumns n u arcs (allCis.map ColInfo.col)=true)
   {idx: Nat} {doms: List (List ColInfo)} {past: List ColInfo} {tail: List ColInfo}
   (hsplit: past.reverse++tail=allCis)
   (hidx: past.length=idx)
   (fit: List.Forall₂ (·∈·) tail doms)
   {cov cp1 cp2 tb0 tb1: Nat}
   (hcov: ∀ ci∈past,∀ j,ci.rmask.testBit j=true→cov.testBit j=true)
   (hcp1: ∀ j < R,(∀ ci∈past,(decide (0 < spare n u)&&ci.crit)=true→ci.p1.testBit j=true)→cp1.testBit j=true)
   (hcp2: ∀ j < R,(∀ ci∈past,(decide (0 < spare n u)&&ci.crit)=true→ci.p2.testBit j=true)→cp2.testBit j=true)
   (htb0: ∀ j < R,(∀ ci∈past,(decide (0 < spare n u)&&ci.sat)=true→ci.b0.testBit j=true)→tb0.testBit j=true)
   (htb1: ∀ j < R,(∀ ci∈past,(decide (0 < spare n u)&&ci.sat)=true→ci.b1.testBit j=true)→tb1.testBit j=true)
   (ok: fastWalk arcs (decide (0 < spare n u)) ((1 <<< R) - 1) finish idx (domsWithRem doms).1 past cov cp1 cp2 tb0 tb1=true) :
   finish (allCis.map ColInfo.col)=true:= by
 induction fit generalizing idx past cov cp1 cp2 tb0 tb1 with
 | nil =>
   rw [List.append_nil] at hsplit
   have hcov_full: (cov&&&((1 <<< R) - 1))=(1 <<< R) - 1:= by
     apply land_fullMask_eq;intro j hj
     have hrow:=List.all_eq_true.mp hne j (List.mem_range.mpr hj)
     obtain ⟨c,hc,hnz⟩:=List.any_eq_true.mp hrow
     rw [← hsplit,List.mem_map] at hc
     obtain ⟨ci,hci,rfl⟩:=hc
     have hci': ci∈past:=List.mem_reverse.mp hci
     have hlen: ci.col.length=R:=hall_R ci (hsplit▸hci)
     have hrm: ci.rmask=bitsOf (· != 0) ci.col:= by
       obtain ⟨k,hk,heq⟩:=List.getElem_of_mem (hsplit▸hci)
       have:=hall_mk k (hall_len▸hk);rw [heq] at this;exact congrArg ColInfo.rmask this
     apply hcov ci hci' j
     rw [hrm,bitsOf_testBit,if_pos (by omega)];exact hnz
   simp only [domsWithRem,fastWalk,hcov_full,bne_self_eq_false,Bool.false_eq_true,ite_false] at ok
   simpa [hsplit] using ok
 | @cons x d xs ds hx hfit ih =>
   simp only [domsWithRem,fastWalk] at ok
   have hstep:=List.all_eq_true.mp ok x hx
   have get_past: ∀ v (hv: v < idx),past.getD (idx - 1 - v) x=allCis.getD v x:= by
     intro v hv
     have hv': v < past.reverse.length:= by simp [hidx,hv]
     have h1: past.getD (idx - 1 - v) x=past.reverse.getD v x:= by
       have:=reverse_getD_eq past.reverse v hv' x
       simpa [List.length_reverse,hidx] using this
     rw [h1,← hsplit]
     have whole: v < (past.reverse++x::xs).length:= by simp;omega
     simp only [List.getD_eq_getElem _ _ whole,List.getD_eq_getElem _ _ hv',List.getElem_append_left hv']
   have get_x: x=allCis.getD idx x:= by
     have hi: idx < (past.reverse++x::xs).length:= by simp [hidx]
     rw [← hsplit,List.getD_eq_getElem _ _ hi,List.getElem_append_right (by simp [hidx])]
     simp [hidx]
   have hidx_lt: idx < n:= by
     have: (past.reverse++x::xs).length=n:= by rw [hsplit,hall_len]
     simp [hidx] at this;omega
   have harcs_step: arcsBitOk arcs idx x past=true:= by
     unfold arcsBitOk;apply List.all_eq_true.mpr;intro ⟨a,b⟩ hab;dsimp only
     have hpair:=List.all_eq_true.mp harcs (a,b) hab;dsimp only at hpair
     have get_col: ∀ k (hk: k < n),(allCis.map ColInfo.col).getD k []=(allCis.getD k x).col:= by
       intro k hk
       have hk1: k < allCis.length:=hall_len▸hk
       have hk2: k < (allCis.map ColInfo.col).length:= by simp [hk1]
       rw [List.getD_eq_getElem _ _ hk2,List.getD_eq_getElem _ _ hk1,List.getElem_map]
     split
     · rename_i h1
       simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h1
       rcases h1 with ⟨ha_eq,hblt⟩;rw [ha_eq] at hpair
       have hb_n: b < n:=Nat.lt_trans hblt hidx_lt
       have hcb: past.getD (idx - 1 - b) x=allCis[b]'(hall_len▸hb_n):= by
         rw [get_past b hblt,List.getD_eq_getElem _ _ (hall_len▸hb_n)]
       have hcx: x=allCis[idx]'(hall_len▸hidx_lt):= by
         have:=get_x;rw [List.getD_eq_getElem _ _ (hall_len▸hidx_lt)] at this;exact this
       rw [hcb,hcx]
       rw [get_col b hb_n,get_col idx hidx_lt,List.getD_eq_getElem _ _ (hall_len▸hb_n),
           List.getD_eq_getElem _ _ (hall_len▸hidx_lt)] at hpair
       have hb0:=congrArg ColInfo.b0 (hall_mk b hb_n)
       have ha0:=congrArg ColInfo.b0 (hall_mk idx hidx_lt)
       have hb1:=congrArg ColInfo.b1 (hall_mk b hb_n)
       have ha1:=congrArg ColInfo.b1 (hall_mk idx hidx_lt)
       rw [hb0,ha0,hb1,ha1,mkColInfo,mkColInfo];dsimp only
       have hlb: (allCis[b]'(hall_len▸hb_n)).col.length=R:=hall_R _ (List.getElem_mem _)
       have hla: (allCis[idx]'(hall_len▸hidx_lt)).col.length=R:=hall_R _ (List.getElem_mem _)
       rw [zip_land_imp_bits hlb hla hpair 0,zip_land_imp_bits hlb hla hpair 1];simp
     · split
       · rename_i _ h2
         simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h2
         rcases h2 with ⟨hb_eq,halt⟩;rw [hb_eq] at hpair
         have ha_n: a < n:=Nat.lt_trans halt hidx_lt
         have hca: past.getD (idx - 1 - a) x=allCis[a]'(hall_len▸ha_n):= by
           rw [get_past a halt,List.getD_eq_getElem _ _ (hall_len▸ha_n)]
         have hcx: x=allCis[idx]'(hall_len▸hidx_lt):= by
           have:=get_x;rw [List.getD_eq_getElem _ _ (hall_len▸hidx_lt)] at this;exact this
         rw [hca,hcx]
         rw [get_col idx hidx_lt,get_col a ha_n,List.getD_eq_getElem _ _ (hall_len▸hidx_lt),
             List.getD_eq_getElem _ _ (hall_len▸ha_n)] at hpair
         have hb0:=congrArg ColInfo.b0 (hall_mk idx hidx_lt)
         have ha0:=congrArg ColInfo.b0 (hall_mk a ha_n)
         have hb1:=congrArg ColInfo.b1 (hall_mk idx hidx_lt)
         have ha1:=congrArg ColInfo.b1 (hall_mk a ha_n)
         rw [hb0,ha0,hb1,ha1,mkColInfo,mkColInfo];dsimp only
         have hlb: (allCis[idx]'(hall_len▸hidx_lt)).col.length=R:=hall_R _ (List.getElem_mem _)
         have hla: (allCis[a]'(hall_len▸ha_n)).col.length=R:=hall_R _ (List.getElem_mem _)
         rw [zip_land_imp_bits hlb hla hpair 0,zip_land_imp_bits hlb hla hpair 1];simp
       · rfl
   simp only [harcs_step,Bool.not_true,Bool.false_eq_true,ite_false] at hstep
   have hncov: ∀ ci∈(x::past),∀ j,ci.rmask.testBit j=true→(cov|||x.rmask).testBit j=true:= by
     intro ci hci j hbit
     rw [Nat.testBit_or,Bool.or_eq_true]
     rcases List.mem_cons.mp hci with rfl | hp
     · exact Or.inr hbit
     · exact Or.inl (hcov ci hp j hbit)
   have hsplit': (x::past).reverse++xs=allCis:= by
     simpa [List.reverse_cons,List.append_assoc] using hsplit
   have hfull1: (((cov|||x.rmask)|||(domsWithRem ds).2)&&&((1 <<< R) - 1))=(1 <<< R) - 1:= by
     apply land_fullMask_eq;intro j hj
     rw [Nat.testBit_or,Bool.or_eq_true]
     have hrow:=List.all_eq_true.mp hne j (List.mem_range.mpr hj)
     obtain ⟨c,hc,hnz⟩:=List.any_eq_true.mp hrow
     rw [← hsplit',List.mem_map] at hc
     obtain ⟨ci,hci,rfl⟩:=hc
     have hlen: ci.col.length=R:=hall_R ci (hsplit'▸hci)
     have hrm: ci.rmask=bitsOf (· != 0) ci.col:= by
       obtain ⟨k,hk,heq⟩:=List.getElem_of_mem (hsplit'▸hci)
       have:=hall_mk k (hall_len▸hk);rw [heq] at this;exact congrArg ColInfo.rmask this
     have hbit: ci.rmask.testBit j=true:= by rw [hrm,bitsOf_testBit,if_pos (by omega)];exact hnz
     rcases List.mem_append.mp hci with hp | ht
     · left;exact hncov ci (List.mem_reverse.mp hp) j hbit
     · right;exact domsWithRem_snd_mem hfit ht j hbit
   simp only [hfull1,bne_self_eq_false,Bool.false_eq_true,ite_false] at hstep
   have hrows_eq: ((allCis.map ColInfo.col).head?.getD []).length=R:= by
     cases hc: allCis with
     | nil=>rw [hc] at hall_len;simp at hall_len;omega
     | cons c0 cs=>simp [hall_R c0 (hc▸List.mem_cons_self)]
   have mem_index: ∀ ci∈(x::past),∃ k,∃ hk: k < n,allCis[k]'(hall_len▸hk)=ci:= by
     intro ci hci
     have hmem: ci∈allCis:=hsplit'▸List.mem_append_left xs (List.mem_reverse.mpr hci)
     obtain ⟨k,hk,heq⟩:=List.getElem_of_mem hmem
     exact ⟨k,hall_len▸hk,heq⟩
   have hsat_branch: ∀ {cp1' cp2': Nat},
       (∀ j < R,(∀ ci∈(x::past),(decide (0 < spare n u)&&ci.crit)=true→ci.p1.testBit j=true)→cp1'.testBit j=true) →
       (∀ j < R,(∀ ci∈(x::past),(decide (0 < spare n u)&&ci.crit)=true→ci.p2.testBit j=true)→cp2'.testBit j=true) →
       (if (decide (0 < spare n u)&&x.sat)=true then
         if !touchOk (tb0&&&x.b0) (tb1&&&x.b1) then true
         else fastWalk arcs (decide (0 < spare n u)) ((1 <<< R) - 1) finish (idx+1) (domsWithRem ds).1 (x::past)
                (cov|||x.rmask) cp1' cp2' (tb0&&&x.b0) (tb1&&&x.b1)
        else fastWalk arcs (decide (0 < spare n u)) ((1 <<< R) - 1) finish (idx+1) (domsWithRem ds).1 (x::past)
               (cov|||x.rmask) cp1' cp2' tb0 tb1)=true →
       finish (allCis.map ColInfo.col)=true:= by
     intro cp1' cp2' hcp1' hcp2' hbr
     by_cases hxs: (decide (0 < spare n u)&&x.sat)=true
     · rw [if_pos hxs] at hbr
       have hntb0: ∀ j < R,(∀ ci∈(x::past),(decide (0 < spare n u)&&ci.sat)=true→ci.b0.testBit j=true) →
           (tb0&&&x.b0).testBit j=true:= by
         intro j hj hall
         rw [Nat.testBit_and,htb0 j hj (fun ci hci h=>hall ci (List.mem_cons_of_mem x hci) h),
             hall x List.mem_cons_self hxs];rfl
       have hntb1: ∀ j < R,(∀ ci∈(x::past),(decide (0 < spare n u)&&ci.sat)=true→ci.b1.testBit j=true) →
           (tb1&&&x.b1).testBit j=true:= by
         intro j hj hall
         rw [Nat.testBit_and,htb1 j hj (fun ci hci h=>hall ci (List.mem_cons_of_mem x hci) h),
             hall x List.mem_cons_self hxs];rfl
       have htok: touchOk (tb0&&&x.b0) (tb1&&&x.b1)=true:= by
         have hsp: decide (0 < spare n u)=true:=(Bool.and_eq_true _ _).mp hxs |>.1
         have hxsat: x.sat=true:=(Bool.and_eq_true _ _).mp hxs |>.2
         have htch_n:=List.all_eq_true.mp htch n (List.mem_range.mpr (Nat.lt_succ_self n))
         simp only [Bool.or_eq_true,decide_eq_true_eq] at htch_n
         have hx_in_tg: idx∈touchGroup n u arcs (allCis.map ColInfo.col) n:= by
           simp only [touchGroup,List.mem_filter,List.mem_range,Bool.and_eq_true]
           refine ⟨hidx_lt,?_,by simp [supportedSource,hsp]⟩
           have hmk:=hall_mk idx hidx_lt
           have hx_eq: allCis[idx]'(hall_len▸hidx_lt)=x:= by
             have:=get_x;rw [List.getD_eq_getElem _ _ (hall_len▸hidx_lt)] at this;exact this.symm
           rw [hx_eq] at hmk
           have hst:=congrArg ColInfo.sat hmk
           rw [hst,mkColInfo] at hxsat;dsimp only at hxsat
           rw [Bool.and_eq_true,Nat.ble_eq] at hxsat
           have hcol_eq: (allCis.map ColInfo.col).getD idx []=x.col:= by
             have h2: idx < (allCis.map ColInfo.col).length:= by simp [hall_len,hidx_lt]
             rw [List.getD_eq_getElem _ _ h2,List.getElem_map,hx_eq]
           rw [hcol_eq];simp [hxsat.1,hxsat.2]
         have hne_tg: (touchGroup n u arcs (allCis.map ColInfo.col) n).isEmpty=false :=
           List.isEmpty_eq_false_iff_exists_mem.mpr ⟨idx,hx_in_tg⟩
         rcases htch_n with hemp | ⟨i,a,j,b,hne_ij,hi,hj⟩
         · rw [hne_tg] at hemp;cases hemp
         · have hiR: i.val < R:=hrows_eq▸i.isLt
           have hjR: j.val < R:=hrows_eq▸j.isLt
           have ci_in_tg: ∀ ci∈(x::past),(decide (0 < spare n u)&&ci.sat)=true →
               ∃ k,∃ hk: k < n,allCis[k]'(hall_len▸hk)=ci∧k∈touchGroup n u arcs (allCis.map ColInfo.col) n:= by
             intro ci hci hcs
             obtain ⟨k,hk,heq⟩:=mem_index ci hci
             have hmk:=hall_mk k hk;rw [heq] at hmk
             have hst:=congrArg ColInfo.sat hmk
             have hcs2:=((Bool.and_eq_true _ _).mp hcs).2
             rw [hst,mkColInfo] at hcs2;dsimp only at hcs2
             rw [Bool.and_eq_true,Nat.ble_eq] at hcs2
             have hcol_eq: (allCis.map ColInfo.col).getD k []=ci.col:= by
               have h2: k < (allCis.map ColInfo.col).length:= by simp [hall_len,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             refine ⟨k,hk,heq,?_⟩
             simp only [touchGroup,List.mem_filter,List.mem_range,Bool.and_eq_true]
             refine ⟨hk,?_,by simp [supportedSource,hsp]⟩
             rw [hcol_eq];simp [hcs2.1,hcs2.2]
           have touch0: ∀ r (hr: r < R),
               paintsTouch (touchGroup n u arcs (allCis.map ColInfo.col) n) (allCis.map ColInfo.col) r false=true →
               (tb0&&&x.b0).testBit r=true:= by
             intro r hr hp;apply hntb0 r hr;intro ci hci hcs
             obtain ⟨k,hk,heq,hkg⟩:=ci_in_tg ci hci hcs
             have hmk:=hall_mk k hk;rw [heq] at hmk
             have hb0:=congrArg ColInfo.b0 hmk
             have hlen:=hall_R ci (heq▸List.getElem_mem (hall_len▸hk))
             have hcol_eq: (allCis.map ColInfo.col).getD k []=ci.col:= by
               have h2: k < (allCis.map ColInfo.col).length:= by simp [hall_len,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hb0,mkColInfo];dsimp only;rw [bitsOf_testBit,if_pos (by omega)]
             have:=List.all_eq_true.mp hp k hkg;rw [hcol_eq] at this;exact this
           have touch1: ∀ r (hr: r < R),
               paintsTouch (touchGroup n u arcs (allCis.map ColInfo.col) n) (allCis.map ColInfo.col) r true=true →
               (tb1&&&x.b1).testBit r=true:= by
             intro r hr hp;apply hntb1 r hr;intro ci hci hcs
             obtain ⟨k,hk,heq,hkg⟩:=ci_in_tg ci hci hcs
             have hmk:=hall_mk k hk;rw [heq] at hmk
             have hb1:=congrArg ColInfo.b1 hmk
             have hlen:=hall_R ci (heq▸List.getElem_mem (hall_len▸hk))
             have hcol_eq: (allCis.map ColInfo.col).getD k []=ci.col:= by
               have h2: k < (allCis.map ColInfo.col).length:= by simp [hall_len,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hb1,mkColInfo];dsimp only;rw [bitsOf_testBit,if_pos (by omega)]
             have:=List.all_eq_true.mp hp k hkg;rw [hcol_eq] at this;exact this
           cases a <;> cases b
           · exact touchOk_of_left (Fin.val_ne_of_ne (hne_ij.resolve_right (by decide))) (touch0 i.val hiR hi) (touch0 j.val hjR hj)
           · exact touchOk_of_both (touch0 i.val hiR hi) (touch1 j.val hjR hj)
           · exact touchOk_of_both (touch0 j.val hjR hj) (touch1 i.val hiR hi)
           · exact touchOk_of_right (Fin.val_ne_of_ne (hne_ij.resolve_right (by decide))) (touch1 i.val hiR hi) (touch1 j.val hjR hj)
       simp only [htok,Bool.not_true,Bool.false_eq_true,ite_false] at hbr
       exact ih hsplit' (by simp [hidx]) hncov hcp1' hcp2' hntb0 hntb1 hbr
     · rw [if_neg hxs] at hbr
       exact ih hsplit' (by simp [hidx]) hncov hcp1' hcp2'
         (fun j hj hall=>htb0 j hj (fun ci hci h=>hall ci (List.mem_cons_of_mem x hci) h))
         (fun j hj hall=>htb1 j hj (fun ci hci h=>hall ci (List.mem_cons_of_mem x hci) h))
         hbr
   by_cases hxc: (decide (0 < spare n u)&&x.crit)=true
   · rw [if_pos hxc] at hstep
     have hncp1: ∀ j < R,(∀ ci∈(x::past),(decide (0 < spare n u)&&ci.crit)=true→ci.p1.testBit j=true) →
         (cp1&&&x.p1).testBit j=true:= by
       intro j hj hall
       rw [Nat.testBit_and,hcp1 j hj (fun ci hci h=>hall ci (List.mem_cons_of_mem x hci) h),
           hall x List.mem_cons_self hxc];rfl
     have hncp2: ∀ j < R,(∀ ci∈(x::past),(decide (0 < spare n u)&&ci.crit)=true→ci.p2.testBit j=true) →
         (cp2&&&x.p2).testBit j=true:= by
       intro j hj hall
       rw [Nat.testBit_and,hcp2 j hj (fun ci hci h=>hall ci (List.mem_cons_of_mem x hci) h),
           hall x List.mem_cons_self hxc];rfl
     have htwo: hasTwoBits ((cp1&&&x.p1)|||(cp2&&&x.p2))=true:= by
       have hsp: decide (0 < spare n u)=true:=(Bool.and_eq_true _ _).mp hxc |>.1
       have hxcrit: x.crit=true:=(Bool.and_eq_true _ _).mp hxc |>.2
       have hsh_n:=List.all_eq_true.mp hsh n (List.mem_range.mpr (Nat.lt_succ_self n))
       simp only [Bool.or_eq_true,decide_eq_true_eq] at hsh_n
       have hx_in_cg: idx∈criticalGroup n u arcs (allCis.map ColInfo.col) n:= by
         simp only [criticalGroup,List.mem_filter,List.mem_range,Bool.and_eq_true]
         refine ⟨hidx_lt,?_,by simp [supportedSource,hsp]⟩
         have hmk:=hall_mk idx hidx_lt
         have hx_eq: allCis[idx]'(hall_len▸hidx_lt)=x:= by
           have:=get_x;rw [List.getD_eq_getElem _ _ (hall_len▸hidx_lt)] at this;exact this.symm
         rw [hx_eq] at hmk
         have hcr:=congrArg ColInfo.crit hmk
         rw [hcr,mkColInfo] at hxcrit;dsimp only at hxcrit
         rw [Bool.and_eq_true,Nat.ble_eq] at hxcrit
         have hcol_eq: (allCis.map ColInfo.col).getD idx []=x.col:= by
           have h2: idx < (allCis.map ColInfo.col).length:= by simp [hall_len,hidx_lt]
           rw [List.getD_eq_getElem _ _ h2,List.getElem_map,hx_eq]
         rw [critical,hcol_eq];simp [hxcrit.1,hxcrit.2]
       have hne_cg: (criticalGroup n u arcs (allCis.map ColInfo.col) n).isEmpty=false :=
         List.isEmpty_eq_false_iff_exists_mem.mpr ⟨idx,hx_in_cg⟩
       rcases hsh_n with hemp | ⟨i,j,hne_ij,hi,hj⟩
       · rw [hne_cg] at hemp;cases hemp
       · have hiR: i.val < R:=hrows_eq▸i.isLt
         have hjR: j.val < R:=hrows_eq▸j.isLt
         have paint_imp: ∀ r (hr: r < R),
             paintsGroup (criticalGroup n u arcs (allCis.map ColInfo.col) n) (allCis.map ColInfo.col) r=true →
             ((cp1&&&x.p1)|||(cp2&&&x.p2)).testBit r=true:= by
           intro r hr hp
           simp only [paintsGroup,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,List.all_eq_true] at hp
           rw [Nat.testBit_or,Bool.or_eq_true]
           have ci_in_cg: ∀ ci∈(x::past),(decide (0 < spare n u)&&ci.crit)=true →
               ∃ k,∃ hk: k < n,allCis[k]'(hall_len▸hk)=ci∧k∈criticalGroup n u arcs (allCis.map ColInfo.col) n:= by
             intro ci hci hcc
             obtain ⟨k,hk,heq⟩:=mem_index ci hci
             have hmk:=hall_mk k hk;rw [heq] at hmk
             have hcr:=congrArg ColInfo.crit hmk
             have hcc2:=((Bool.and_eq_true _ _).mp hcc).2
             rw [hcr,mkColInfo] at hcc2;dsimp only at hcc2
             rw [Bool.and_eq_true,Nat.ble_eq] at hcc2
             have hcol_eq: (allCis.map ColInfo.col).getD k []=ci.col:= by
               have h2: k < (allCis.map ColInfo.col).length:= by simp [hall_len,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             refine ⟨k,hk,heq,?_⟩
             simp only [criticalGroup,List.mem_filter,List.mem_range,Bool.and_eq_true]
             refine ⟨hk,?_,by simp [supportedSource,hsp]⟩
             rw [critical,hcol_eq];simp [hcc2.1,hcc2.2]
           rcases hp with h1 | h2
           · left;apply hncp1 r hr;intro ci hci hcc
             obtain ⟨k,hk,heq,hkg⟩:=ci_in_cg ci hci hcc
             have hmk:=hall_mk k hk;rw [heq] at hmk
             have hp1:=congrArg ColInfo.p1 hmk
             have hlen:=hall_R ci (heq▸List.getElem_mem (hall_len▸hk))
             have hcol_eq: (allCis.map ColInfo.col).getD k []=ci.col:= by
               have h2: k < (allCis.map ColInfo.col).length:= by simp [hall_len,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hp1,mkColInfo];dsimp only;rw [bitsOf_testBit,if_pos (by omega)]
             have:=h1 k hkg;rwa [hcol_eq] at this
           · right;apply hncp2 r hr;intro ci hci hcc
             obtain ⟨k,hk,heq,hkg⟩:=ci_in_cg ci hci hcc
             have hmk:=hall_mk k hk;rw [heq] at hmk
             have hp2:=congrArg ColInfo.p2 hmk
             have hlen:=hall_R ci (heq▸List.getElem_mem (hall_len▸hk))
             have hcol_eq: (allCis.map ColInfo.col).getD k []=ci.col:= by
               have h2: k < (allCis.map ColInfo.col).length:= by simp [hall_len,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hp2,mkColInfo];dsimp only;rw [bitsOf_testBit,if_pos (by omega)]
             have:=h2 k hkg;rwa [hcol_eq] at this
         exact hasTwoBits_of_two (Fin.val_ne_of_ne hne_ij) (paint_imp i.val hiR hi) (paint_imp j.val hjR hj)
     simp only [htwo,Bool.not_true,Bool.false_eq_true,ite_false] at hstep
     exact hsat_branch hncp1 hncp2 hstep
   · rw [if_neg hxc] at hstep
     exact hsat_branch
       (fun j hj hall=>hcp1 j hj (fun ci hci h=>hall ci (List.mem_cons_of_mem x hci) h))
       (fun j hj hall=>hcp2 j hj (fun ci hci h=>hall ci (List.mem_cons_of_mem x hci) h))
       hstep
theorem column_length_eq {v: Nat} {rows: List Constraint} {k: Nat} {c: List Nat}
   (hc: c∈column v rows k): c.length=rows.length:= by
 induction rows generalizing k c with
 | nil=>simp [column] at hc;subst hc;rfl
 | cons r more ih =>
   simp only [column,List.mem_flatMap] at hc
   obtain ⟨x,_,hx⟩:=hc
   split at hx
   · simp only [List.mem_map] at hx
     obtain ⟨c',hc',rfl⟩:=hx
     simp [ih hc']
   · cases hx
def colChoices (n u: Nat) (arcs: Arcs) (rows: List Constraint) (caps: List (Nat×Nat)): List (List ColInfo) :=
 caps.map fun vk=>(column vk.1 rows vk.2).map (mkColInfo n u arcs vk.1)
theorem allColumns_to_colInfo {n u: Nat} {arcs: Arcs} {rows: List Constraint}
   {caps: List (Nat×Nat)} {cols: List (List Nat)} (h: cols∈allColumns rows caps) :
   ∃ cis: List ColInfo,∃ hlen: cis.length=caps.length,
     cis.map ColInfo.col=cols ∧
     (∀ i (hi: i < caps.length),cis[i]'(hlen▸hi)=mkColInfo n u arcs (caps[i]'hi).1 (cis[i]'(hlen▸hi)).col) ∧
     (∀ ci∈cis,ci.col.length=rows.length) ∧
     List.Forall₂ (·∈·) cis (colChoices n u arcs rows caps):= by
 induction caps generalizing cols with
 | nil =>
   simp only [allColumns,List.mem_singleton] at h;subst h
   exact ⟨[],rfl,rfl,(fun _ hi=>by cases hi),(fun _ hc=>by cases hc),List.Forall₂.nil⟩
 | cons vk rest ih =>
   simp only [allColumns,List.mem_flatMap,List.mem_map] at h
   obtain ⟨col,hcol,cs,hcs,rfl⟩:=h
   obtain ⟨cis,hlen,hmap,hmk,hR,hfit⟩:=ih hcs
   let ci0:=mkColInfo n u arcs vk.1 col
   refine ⟨ci0::cis,by simp [hlen],?_,?_,?_,?_⟩
   · simp [ci0,mkColInfo,hmap]
   · intro i hi
     cases i with
     | zero=>simp [ci0,mkColInfo]
     | succ j =>
       have hj: j < rest.length:=Nat.lt_of_succ_lt_succ hi
       simpa using hmk j hj
   · intro ci hci
     rcases List.mem_cons.mp hci with rfl | hr
     · exact column_length_eq hcol
     · exact hR ci hr
   · exact List.Forall₂.cons (List.mem_map.mpr ⟨col,hcol,rfl⟩) hfit
def allSupportsBudget (m: Matching) (u: Nat) (arcs: Arcs) (qs: List Cut): Bool :=
 let n:=(classes m).length
 let tags:=qs.map (term n arcs)
 let caps:=(List.range n).map (fun v=>(v,actualCap n u arcs v))
 if tags.any (fun t=>t.posL&&&t.pureR != 0||t.posR&&&t.pureL != 0) ||
   caps.any (fun (v,c)=>demand tags v > c) then true
 else
   let sp:=(caps.map (fun (v,c)=>c - demand tags v)).sum
   let useSp:=decide (0 < spare n u)
   (List.range (sp+1)).all fun extra =>
     let rows:=tags++List.replicate extra Constraint.empty
     let R:=rows.length
     let fullMask:=(1 <<< R) - 1
     match domsWithRem (colChoices n u arcs rows caps) with
     | (pairs,totalRem) =>
       if (totalRem&&&fullMask) != fullMask then true
       else
         fastWalk arcs useSp fullMask (fun mat =>
           !(sharedColumnsFast n u arcs mat&&touchColumnsFast n u arcs mat &&
             massReplay 6 n mat) ||
           (!potentialBit (physical m mat) ||
             budgetRecipes.any (fun e=>e.fits m (maskRows mat))))
           0 pairs [] 0 fullMask fullMask fullMask fullMask
theorem walkWithRem_sound {arcs: Arcs} {useSp: Bool} {fullMask: Nat}
   {finish: List (List Nat)→Bool} {doms: List (List ColInfo)}
   (ok: (match domsWithRem doms with
         | (pairs,totalRem) =>
           if (totalRem&&&fullMask) != fullMask then true
           else fastWalk arcs useSp fullMask finish 0 pairs [] 0 fullMask fullMask fullMask fullMask)=true)
   (htot: ((domsWithRem doms).2&&&fullMask)=fullMask) :
   fastWalk arcs useSp fullMask finish 0 (domsWithRem doms).1 [] 0 fullMask fullMask fullMask fullMask=true:= by
 generalize hd: domsWithRem doms=dr at ok htot ⊢
 cases dr with
 | mk pairs totalRem =>
   dsimp only at ok htot ⊢
   rw [htot] at ok
   simpa using ok
theorem allSupportsBudget_sound {m: Matching} {u: Nat} {arcs: Arcs} {qs: List Cut}
   (ok: allSupportsBudget m u arcs qs=true) :
   (survivingMatrices m u arcs qs).all (fun cols =>
     !potentialBit (physical m cols) ||
     budgetRecipes.any (fun e=>e.fits m (maskRows cols)))=true:= by
 unfold allSupportsBudget at ok
 unfold survivingMatrices
 dsimp only at ok ⊢
 split at ok
 · rename_i hbad
   rw [if_pos hbad]
   rfl
 · rename_i hgood
   rw [if_neg hgood]
   apply List.all_eq_true.mpr
   intro cols hcols
   obtain ⟨hcols,hkeep⟩:=List.mem_filter.mp hcols
   simp only [completed,List.mem_flatMap,List.mem_range,List.mem_filter,Bool.and_eq_true] at hcols
   obtain ⟨extra,hextra,hmem,harcs,hne⟩:=hcols
   have walkOk:=List.all_eq_true.mp ok extra (List.mem_range.mpr hextra)
   let n:=(classes m).length
   let rows:=qs.map (term n arcs)++List.replicate extra Constraint.empty
   let caps:=(List.range n).map (fun v=>(v,actualCap n u arcs v))
   obtain ⟨cis,hlen,hmap,hmk,hR,hfit⟩:=allColumns_to_colInfo (n:=n) (u:=u) (arcs:=arcs) hmem
   have hlen_n: cis.length=n:= by simpa [caps] using hlen
   have hmk_n: ∀ v (hv: v < n),cis[v]'(hlen_n▸hv)=mkColInfo n u arcs v (cis[v]'(hlen_n▸hv)).col:= by
     intro v hv
     have hv': v < caps.length:= by simpa [caps] using hv
     have:=hmk v hv'
     have hfst: (caps[v]'hv').1=v:= by simp [caps]
     simpa [hfst] using this
   simp only [Bool.and_eq_true] at hkeep
   have harcs': allowedArcs arcs (cis.map ColInfo.col)=true:=hmap.symm▸harcs
   have hne': nonemptyRows rows.length (cis.map ColInfo.col)=true:=hmap.symm▸hne
   have hsh': sharedColumns n u arcs (cis.map ColInfo.col)=true:=hmap.symm▸hkeep.1.1
   have htch': touchColumns n u arcs (cis.map ColInfo.col)=true:=hmap.symm▸hkeep.1.2
   have htot_rem: ((domsWithRem (colChoices n u arcs rows caps)).2&&&((1 <<< rows.length) - 1))=(1 <<< rows.length) - 1:= by
     apply land_fullMask_eq;intro j hj
     have hrow:=List.all_eq_true.mp hne' j (List.mem_range.mpr hj)
     obtain ⟨c,hc,hnz⟩:=List.any_eq_true.mp hrow
     rw [List.mem_map] at hc
     obtain ⟨ci,hci,rfl⟩:=hc
     have hlen_ci: ci.col.length=rows.length:=hR ci hci
     have hrm: ci.rmask=bitsOf (· != 0) ci.col:= by
       obtain ⟨k,hk,heq⟩:=List.getElem_of_mem hci
       have:=hmk_n k (hlen_n▸hk);rw [heq] at this;exact congrArg ColInfo.rmask this
     have hbit: ci.rmask.testBit j=true:= by rw [hrm,bitsOf_testBit,if_pos (by omega)];exact hnz
     exact domsWithRem_snd_mem hfit hci j hbit
   have walkOk':=walkWithRem_sound walkOk htot_rem
   have hres:=fastWalk_sound_aux hlen_n hmk_n hR harcs' hne' hsh' htch'
     (idx:=0) (past:=[]) (tail:=cis) rfl rfl hfit
     (fun _ hc=>by cases hc)
     (fun j hj _=>fullMask_testBit hj)
     (fun j hj _=>fullMask_testBit hj)
     (fun j hj _=>fullMask_testBit hj)
     (fun j hj _=>fullMask_testBit hj)
     walkOk'
   rw [hmap] at hres
   have hsf:=sharedColumns_imp_fast hkeep.1.1
   have htf:=touchColumns_imp_fast hkeep.1.2
   simpa [hsf,htf,hkeep.2] using hres
def selectMask {α: Type}: Nat → List α → List α
  | _,[] => []
  | m,x :: xs => if m &&& 1 == 1 then x :: selectMask (m >>> 1) xs else selectMask (m >>> 1) xs
theorem selectMask_sub {α: Type} {m: Nat} {xs: List α} {x: α} (h: x ∈ selectMask m xs): x ∈ xs:= by
  induction xs generalizing m with
  | nil => simp [selectMask] at h
  | cons a rest ih =>
    simp only [selectMask] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hr)
    · exact List.mem_cons_of_mem a (ih h)
inductive BMap (α: Type) where
  | empty
  | node (val: Option α) (l r: BMap α)
def BMap.get {α: Type}: BMap α → Nat → Option α
  | .empty,_ => none
  | .node v l r,k =>
    if k == 0 then v
    else if k &&& 1 == 1 then l.get (k >>> 1) else r.get (k >>> 1)
def BMap.setAux {α: Type}: Nat → BMap α → Nat → α → BMap α
  | 0,m,_,_ => m
  | fuel + 1,.empty,k,x =>
    if k == 0 then .node (some x) .empty .empty
    else if k &&& 1 == 1 then .node none (BMap.setAux fuel .empty (k >>> 1) x) .empty
    else .node none .empty (BMap.setAux fuel .empty (k >>> 1) x)
  | fuel + 1,.node v l r,k,x =>
    if k == 0 then .node (some x) l r
    else if k &&& 1 == 1 then .node v (BMap.setAux fuel l (k >>> 1) x) r
    else .node v l (BMap.setAux fuel r (k >>> 1) x)
def BMap.All {α: Type} (P: α → Prop): BMap α → Prop
  | .empty => True
  | .node v l r => (∀ x,v = some x → P x) ∧ l.All P ∧ r.All P
theorem BMap.get_mem {α: Type} {P: α → Prop} {m: BMap α} (hm: m.All P) {k: Nat} {y: α}
    (h: m.get k = some y): P y:= by
  induction m generalizing k with
  | empty => simp [BMap.get] at h
  | node v l r ihl ihr =>
    simp only [BMap.get] at h
    split at h
    · exact hm.1 y h
    · split at h
      · exact ihl hm.2.1 h
      · exact ihr hm.2.2 h
theorem BMap.setAux_all {α: Type} {P: α → Prop} {fuel: Nat} {m: BMap α} {k: Nat} {x: α}
    (hm: m.All P) (hx: P x): (BMap.setAux fuel m k x).All P:= by
  induction fuel generalizing m k with
  | zero => exact hm
  | succ fuel ih =>
    cases m with
    | empty =>
      simp only [BMap.setAux]
      split
      · exact ⟨fun _ h => by injection h with e; exact e ▸ hx,trivial,trivial⟩
      · split
        · exact ⟨(fun _ h => by cases h),ih (m:= .empty) trivial,trivial⟩
        · exact ⟨(fun _ h => by cases h),trivial,ih (m:= .empty) trivial⟩
    | node v l r =>
      simp only [BMap.setAux]
      split
      · exact ⟨fun _ h => by injection h with e; exact e ▸ hx,hm.2.1,hm.2.2⟩
      · split
        · exact ⟨hm.1,ih hm.2.1,hm.2.2⟩
        · exact ⟨hm.1,hm.2.1,ih hm.2.2⟩
abbrev SeedBoard:= List Cut
abbrev SeedState:= List Nat × (Nat × BMap SeedBoard)
def replayWalk (step: SeedBoard → SeedState → Option SeedState) :
    List SeedBoard → SeedState → Option SeedState
  | [],input => some input
  | b :: more,input => (step b input).bind (replayWalk step more)
def replayDag (cap: List Nat) (leafCheck: SeedBoard → Bool) :
    Nat → SeedBoard → SeedState → Option SeedState
  | 0,_,_ => none
  | _,_,([],_) => none
  | fuel + 1,board,(v :: todo,(sz,known)) =>
    if v = 15 then
      if (closure board.length board).eraseDups.all leafCheck then
        let sz':= sz + 1
        some (todo,(sz',BMap.setAux 10 known sz' board))
      else none
    else if v < 15 then
      if excessAt cap board v = 0 then none
      else (replayWalk (replayDag cap leafCheck fuel) ((CutCheck.next v board).map canonical)
          (todo,(sz,known))).map (fun out =>
            let sz':= out.2.1 + 1
            (out.1,(sz',BMap.setAux 10 out.2.2 sz' board)))
    else
      if known.get (v - 15) == some board then some (todo,(sz,known)) else none
def replayDigits (width digits mask length: Nat) (limbs: List Nat): List Nat :=
  (limbs.flatMap fun w => (List.range digits).map fun i => (w >>> (width * i)) &&& mask).take length
def replayRefs: List Nat → List Nat → List Nat
  | [],_ => []
  | v :: tape,refs =>
    if v = 14 then (16 + refs.headD 0) :: replayRefs tape refs.tail
    else v :: replayRefs tape refs
def replayTrace (length: Nat) (limbs: List Nat) (refCount: Nat) (refs: List Nat): List Nat :=
  replayRefs (replayDigits 4 16 15 length limbs) (replayDigits 9 6 511 refCount refs)
theorem replayWalk_sound
    {Good: SeedBoard → Prop} {step: SeedBoard → SeedState → Option SeedState}
    (step_sound: ∀ {b before after},step b before = some after →
      before.2.2.All Good → Good b ∧ after.2.2.All Good)
    {boards: List SeedBoard} {input out: SeedState}
    (ok: replayWalk step boards input = some out)
    (previous: input.2.2.All Good) :
    (∀ b ∈ boards,Good b) ∧ out.2.2.All Good:= by
  induction boards generalizing input with
  | nil =>
    change some input = some out at ok
    have same:= Option.some.inj ok
    subst out
    exact ⟨by simp,previous⟩
  | cons first tail ih =>
    simp only [replayWalk] at ok
    cases h: step first input with
    | none => simp [h] at ok
    | some mid =>
      rw [h] at ok
      have head:= step_sound h previous
      have rest:= ih ok head.2
      exact ⟨fun b hb => (List.mem_cons.mp hb).elim (fun eq => eq ▸ head.1) (rest.1 b),rest.2⟩
def LeafCovered {cap: List Nat} (model: Model cap) (leafCheck: SeedBoard → Bool)
    (b: SeedBoard): Prop:= Feasible model b → ∃ q,leafCheck q = true ∧ Identified model q
theorem replayDag_sound {cap: List Nat} (M: Model cap) {leafCheck: SeedBoard → Bool}
    {fuel: Nat} {board: SeedBoard} {input out: SeedState}
    (accept: replayDag cap leafCheck fuel board input = some out)
    (previous: input.2.2.All (LeafCovered M leafCheck)) :
    LeafCovered M leafCheck board ∧ out.2.2.All (LeafCovered M leafCheck):= by
  induction fuel generalizing board input out with
  | zero => simp [replayDag] at accept
  | succ fuel ih =>
    obtain ⟨todo,sz,known⟩:= input
    cases todo with
    | nil => simp [replayDag] at accept
    | cons v stream =>
      simp only [replayDag] at accept
      split at accept
      · split at accept
        · rename_i leaf
          have localCover: LeafCovered M leafCheck board:= by
            intro feasible
            obtain ⟨q,hq,good⟩:= closure_identified feasible (le_refl board.length)
            exact ⟨q,List.all_eq_true.mp leaf q (List.mem_eraseDups.mpr hq),good⟩
          injection accept with e
          subst out
          exact ⟨localCover,BMap.setAux_all previous localCover⟩
        · contradiction
      · split at accept
        · split at accept
          · contradiction
          · rename_i nonzero
            cases h: replayWalk (replayDag cap leafCheck fuel) ((CutCheck.next v board).map canonical)
                (stream,(sz,known)) with
            | none => simp [h] at accept
            | some mid =>
              rw [h] at accept
              have stepGood:= replayWalk_sound (fun ok old => ih ok old) h previous
              have localCover: LeafCovered M leafCheck board:= by
                intro feasible
                obtain ⟨child,hc,hr⟩:= stepCovers M feasible (Nat.pos_of_ne_zero nonzero)
                exact stepGood.1 _ (List.mem_map_of_mem hc) (feasible_canonical hr)
              injection accept with e
              subst out
              exact ⟨localCover,BMap.setAux_all stepGood.2 localCover⟩
        · split at accept
          · rename_i present
            have heq: known.get (v - 15) = some board:= beq_iff_eq.mp present
            injection accept with e
            subst out
            exact ⟨BMap.get_mem previous heq,previous⟩
          · contradiction
def runDag (cap: List Nat) (leafCheck: SeedBoard → Bool) (board: SeedBoard) (trace: List Nat): Bool :=
  match replayDag cap leafCheck (board.length + 1) board (trace,(0,.empty)) with
  | some (rest,_) => rest.isEmpty
  | none => false
theorem runDag_sound {cap: List Nat} (M: Model cap) {leafCheck: SeedBoard → Bool}
    {board: SeedBoard} {trace: List Nat} (ok: runDag cap leafCheck board trace = true) :
    LeafCovered M leafCheck board:= by
  unfold runDag at ok
  generalize h: replayDag cap leafCheck (board.length + 1) board (trace,(0,.empty)) = out at ok
  cases out with
  | none => contradiction
  | some st => exact (replayDag_sound M h trivial).1
theorem stepSplit_sound {cap: List Nat} (M: Model cap) {leafCheck: SeedBoard → Bool}
    {b: SeedBoard} (v: Nat) (hex: excessAt cap b v ≠ 0)
    (hch: ∀ c ∈ (CutCheck.next v b).map canonical,LeafCovered M leafCheck c) :
    LeafCovered M leafCheck b:= by
  intro hfeas
  obtain ⟨child,hc,hr⟩:= stepCovers M hfeas (Nat.pos_of_ne_zero hex)
  exact hch (canonical child) (List.mem_map_of_mem hc) (feasible_canonical hr)
theorem stepSplit2_sound {cap: List Nat} (M: Model cap) {lf: SeedBoard → Bool}
    {b: SeedBoard} (v: Nat) (hex: excessAt cap b v ≠ 0)
    (hlen: ((CutCheck.next v b).map canonical).length = 2)
    (h0: LeafCovered M lf (((CutCheck.next v b).map canonical).getD 0 []))
    (h1: LeafCovered M lf (((CutCheck.next v b).map canonical).getD 1 [])) :
    LeafCovered M lf b:= by
  apply stepSplit_sound M v hex
  intro c hc
  obtain ⟨i,hi,rfl⟩:= List.getElem_of_mem hc
  rw [← List.getD_eq_getElem _ [] hi]
  have hi2: i = 0 ∨ i = 1:= by omega
  rcases hi2 with rfl | rfl
  · exact h0
  · exact h1
def checkChildBatch (cap: List Nat) (lf: SeedBoard → Bool) (ch: List SeedBoard) (ps: List (Nat × List Nat)): Bool :=
  ps.all fun p => runDag cap lf (ch.getD p.1 []) p.2
theorem checkChildBatch_at {cap: List Nat} (M: Model cap) {lf: SeedBoard → Bool}
    {ch: List SeedBoard} {ps: List (Nat × List Nat)}
    (ok: checkChildBatch cap lf ch ps = true) {k: Nat}
    (hmem: ps.any (fun p => p.1 == k) = true) :
    LeafCovered M lf (ch.getD k []):= by
  obtain ⟨p,hp,heq⟩:= List.any_eq_true.mp hmem
  have hk: p.1 = k:= beq_iff_eq.mp heq
  rw [← hk]
  exact runDag_sound M (List.all_eq_true.mp ok p hp)
theorem stepSplitBatches_sound {cap: List Nat} (M: Model cap) {lf: SeedBoard → Bool}
    {b: SeedBoard} (v: Nat) (hex: excessAt cap b v ≠ 0)
    {batches: List (List (Nat × List Nat))}
    (hcov: (List.range ((CutCheck.next v b).map canonical).length).all
      (fun k => batches.any (fun ps => ps.any (fun p => p.1 == k))) = true)
    (hall: ∀ ps ∈ batches,checkChildBatch cap lf ((CutCheck.next v b).map canonical) ps = true) :
    LeafCovered M lf b:= by
  apply stepSplit_sound M v hex
  intro c hc
  obtain ⟨j,hj,rfl⟩:= List.getElem_of_mem hc
  rw [← List.getD_eq_getElem _ [] hj]
  obtain ⟨ps,hps,hmem⟩:= List.any_eq_true.mp (List.all_eq_true.mp hcov j (List.mem_range.mpr hj))
  exact checkChildBatch_at M (hall ps hps) hmem
def uC (n mask: Nat): List Nat :=
  (List.range n).map fun v => (mask >>> (3 * v)) &&& 7
def uA (code: Nat): Arcs :=
  (List.range (code &&& 15)).map fun i =>
    let b:= (code >>> (4 + 8 * i)) &&& 255
    (b >>> 4,b &&& 15)
abbrev t1 (l w: Nat): List Nat:= replayTrace l [w] 0 []
abbrev z (l: Nat): List Nat:= replayTrace l [0] 0 []
abbrev t0 (l: Nat) (ls: List Nat): List Nat:= replayTrace l ls 0 []
abbrev rt:= replayTrace
inductive OptSpec where
  | cover (higherMask: Nat) (keepMask: Nat) (trace: List Nat)
  | dag (arcCode: Nat) (keepMask: Nat) (trace: List Nat)
abbrev oC:= OptSpec.cover
abbrev oD:= OptSpec.dag
def optCaps (m: Matching) (u: Nat) (a: Arcs): List Nat :=
  let n:= (classes m).length
  (List.range n).map (actualCap n u a)
def OptSpec.covers (m: Matching) (u: Nat) (a: Arcs): OptSpec → Bool
  | .cover hm _ _ =>
    let n:= (classes m).length
    let higher:= uC n hm
    (List.range n).all fun v =>
      decide ((optCaps m u a).getD v 0 ≤ higher.getD v 0)
  | .dag ac _ _ => decide (uA ac = a)
def OptSpec.check (m: Matching) (u: Nat) (root: SeedBoard): OptSpec → Bool
  | .cover hm km tr =>
    runDag (uC (classes m).length hm) (fun _ => false) (selectMask km root) tr
  | .dag ac km tr =>
    let a:= uA ac
    runDag (optCaps m u a) (fun q => allSupportsBudget m u a q && touched m q) (selectMask km root) tr
inductive CaseSpec where
  | relaxed (higherMask: Nat) (keepMask: Nat) (trace: List Nat)
  | perOpt (opts: List OptSpec)
abbrev cR:= CaseSpec.relaxed
abbrev cP:= CaseSpec.perOpt
def CaseSpec.check (c: Matching × Nat): CaseSpec → Bool
  | .relaxed hm km tr =>
    let m:= c.1; let u:= c.2; let n:= (classes m).length
    let higher:= uC n hm
    let root:= canonical (rootCuts n (forcedGraph m true) (forcedGraph m false) u)
    let sub:= selectMask km root
    (options m u).all (fun a => (List.range n).all fun v =>
      decide ((optCaps m u a).getD v 0 ≤ higher.getD v 0)) &&
    runDag higher (fun _ => false) sub tr
  | .perOpt os =>
    let m:= c.1; let u:= c.2; let n:= (classes m).length
    let root:= canonical (rootCuts n (forcedGraph m true) (forcedGraph m false) u)
    (options m u).all (fun a => os.any fun s => s.covers m u a) &&
    os.all (OptSpec.check m u root)
theorem cover_impossible {N: Nat} {D: OrderedCircuit N} {S: D.Sparse}
    (K: Realization S) (bound: S.excess ≤ 6) (hm km: Nat) (tr: List Nat)
    (hle: ((List.range (classes K.matching).length).all fun v =>
      decide ((optCaps K.matching K.numbered.unbranchMask (actualArcs K)).getD v 0 ≤ (uC (classes K.matching).length hm).getD v 0)) = true)
    (hok: runDag (uC (classes K.matching).length hm) (fun _ => false)
      (selectMask km (canonical (rootCuts (classes K.matching).length (forcedGraph K.matching true) (forcedGraph K.matching false) K.numbered.unbranchMask))) tr = true) :
    False:= by
  let n:= (classes K.matching).length
  let u:= K.numbered.unbranchMask
  let higher:= uC n hm
  let root:= canonical (rootCuts n (forcedGraph K.matching true) (forcedGraph K.matching false) u)
  have hroot: Feasible (exactModel K bound) root:= feasible_canonical (physical_feasible K bound)
  let M': Model higher:= {
    side:= (exactModel K bound).side
    opposite:= (exactModel K bound).opposite
    capacity:= fun v gates hnd hit => by
      by_cases hv: v < n
      · have c1:= (exactModel K bound).capacity v gates hnd hit
        have c2:= of_decide_eq_true (List.all_eq_true.mp hle v (List.mem_range.mpr hv))
        exact c1.trans c2
      · have c1:= (exactModel K bound).capacity v gates hnd hit
        have hcap: ((List.range n).map (actualCap n u (actualArcs K))).getD v 0 = 0:= by
          rw [List.getD_eq_default]; simp; omega
        change gates.length ≤ ((List.range n).map (actualCap n u (actualArcs K))).getD v 0 at c1
        rw [hcap] at c1
        omega
  }
  have hsub: Feasible M' (selectMask km root):= fun c hc => by
    obtain ⟨bare,code,p⟩:= hroot c (selectMask_sub hc)
    exact ⟨bare,code,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩
  obtain ⟨_,hf,_⟩:= runDag_sound M' hok hsub
  simp at hf
theorem OptSpec.excludes {N: Nat} {D: OrderedCircuit N} {S: D.Sparse}
    (K: Realization S) (bound: S.excess ≤ 6) {s: OptSpec}
    (hcov: s.covers K.matching K.numbered.unbranchMask (actualArcs K) = true)
    (hsok: s.check K.matching K.numbered.unbranchMask
      (canonical (rootCuts (classes K.matching).length (forcedGraph K.matching true) (forcedGraph K.matching false) K.numbered.unbranchMask)) = true) :
    False:= by
  let m:= K.matching
  let u:= K.numbered.unbranchMask
  let n:= (classes m).length
  let root:= canonical (rootCuts n (forcedGraph m true) (forcedGraph m false) u)
  have hroot: Feasible (exactModel K bound) root:= feasible_canonical (physical_feasible K bound)
  cases s with
  | cover hm km tr =>
    simp only [OptSpec.covers] at hcov
    simp only [OptSpec.check] at hsok
    exact cover_impossible K bound hm km tr hcov hsok
  | dag ac km tr =>
    simp only [OptSpec.covers] at hcov
    have ha: uA ac = actualArcs K:= of_decide_eq_true hcov
    simp only [OptSpec.check,ha] at hsok
    have hsub: Feasible (exactModel K bound) (selectMask km root):= fun c hc => hroot c (selectMask_sub hc)
    obtain ⟨qs,hq,ids⟩:= runDag_sound (exactModel K bound) hsok hsub
    simp only [Bool.and_eq_true] at hq
    obtain ⟨R⟩:= roster K ids (fun cut cutIn => by
      obtain ⟨v,hv,ht⟩:= List.any_eq_true.mp (List.all_eq_true.mp hq.2 cut cutIn)
      exact ⟨⟨v,List.mem_range.mp hv⟩,ht⟩)
    let arcs:= actualArcs K
    let rs:= R.first ++ R.more
    let cols:= encode K rs
    have clean: clear K qs:= by
      unfold clear rowTerms rowCaps
      rw [conflictsClear K ids,fullBudgetGuard K bound R]
      rfl
    have included: cols ∈ survivingMatrices K.matching K.numbered.unbranchMask arcs qs:= by
      unfold clear rowTerms rowCaps at clean
      unfold survivingMatrices
      dsimp only [arcs]
      simp only [clean,Bool.false_eq_true,ite_false]
      exact List.mem_filter.mpr ⟨roster_completed K R bound,Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨shared_columns_ok K R bound,touch_columns_ok K R bound⟩,mass_ok K R bound⟩⟩
    have order: (ProducerWire.chronological K).Perm (physical K.matching cols):= by
      have pr:= encodePhysical K rs R.producers
      have pg:= R.sameGates.map (ProducerWire.pairWord K)
      simp only [List.map_map] at pg
      exact ((List.reverse_perm _).trans pg.symm).trans pr.symm
    have hsound:= allSupportsBudget_sound hq.1
    have check:= List.all_eq_true.mp hsound cols included
    have hpot:= potentialBit_of_potential (ProducerOrder.potentialOfRealization K order)
    have keep: budgetRecipes.any (fun e => e.fits K.matching (maskRows cols)) = true:= by
      simpa [hpot] using check
    obtain ⟨e,inside,pass⟩:= List.any_eq_true.mp keep
    exact entryImpossible K bound R e pass (budgetsValid e inside)
theorem CaseSpec.excludes {N: Nat} {D: OrderedCircuit N} {S: D.Sparse}
    (K: Realization S) (bound: S.excess ≤ 6) {spec: CaseSpec}
    (ok: spec.check (K.matching,K.numbered.unbranchMask) = true): False:= by
  cases spec with
  | relaxed hm km tr =>
    simp only [CaseSpec.check,Bool.and_eq_true] at ok
    exact cover_impossible K bound hm km tr (List.all_eq_true.mp ok.1 (actualArcs K) (actual_option K)) ok.2
  | perOpt os =>
    simp only [CaseSpec.check,Bool.and_eq_true] at ok
    obtain ⟨s,hs,hcov⟩:= List.any_eq_true.mp (List.all_eq_true.mp ok.1 (actualArcs K) (actual_option K))
    exact OptSpec.excludes K bound hcov (List.all_eq_true.mp ok.2 s hs)
theorem caseWithSplitDag {N: Nat} {D: OrderedCircuit N} {S: D.Sparse}
    (K: Realization S) (bound: S.excess ≤ 6)
    {m: Matching} {u: Nat} (hm: K.matching = m) (hu: K.numbered.unbranchMask = u)
    {arcCode km: Nat} {rest: List OptSpec}
    (hcov_all: (options m u).all (fun a => decide (uA arcCode = a) || rest.any fun s => s.covers m u a) = true)
    (hrest: rest.all (OptSpec.check m u (canonical (rootCuts (classes m).length (forcedGraph m true) (forcedGraph m false) u))) = true)
    (hbig: ∀ M': Model (optCaps m u (uA arcCode)),
      LeafCovered M' (fun q => allSupportsBudget m u (uA arcCode) q && touched m q)
        (selectMask km (canonical (rootCuts (classes m).length (forcedGraph m true) (forcedGraph m false) u)))) :
    False:= by
  let n:= (classes m).length
  let root:= canonical (rootCuts n (forcedGraph m true) (forcedGraph m false) u)
  have hroot: Feasible (exactModel K bound) root:= by
    dsimp only [root,n]; rw [← hm,← hu]
    exact feasible_canonical (physical_feasible K bound)
  have hopt: actualArcs K ∈ options m u:= by
    rw [← hm,← hu]; exact actual_option K
  have hdisj:= List.all_eq_true.mp hcov_all (actualArcs K) hopt
  rcases Bool.or_eq_true_iff.mp hdisj with heq | hsome
  · have ha: uA arcCode = actualArcs K:= of_decide_eq_true heq
    let M': Model (optCaps m u (uA arcCode)):= {
      side:= (exactModel K bound).side
      opposite:= (exactModel K bound).opposite
      capacity:= fun v gates hnd hit => by
        have c1:= (exactModel K bound).capacity v gates hnd hit
        simpa only [capList,optCaps,hm,hu,ha] using c1
    }
    have hsub: Feasible M' (selectMask km root):= fun c hc => by
      obtain ⟨bare,code,p⟩:= hroot c (selectMask_sub hc)
      exact ⟨bare,code,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩
    obtain ⟨qs,hq,ids⟩:= hbig M' hsub
    simp only [Bool.and_eq_true] at hq
    rw [← hm,← hu,ha] at hq
    have ids': Identified (exactModel K bound) qs:= by
      rcases ids with ⟨code,hnd,hall⟩
      exact ⟨code,hnd,fun c hc => let ⟨hb,hp⟩:= hall c hc; ⟨hb,⟨hp.left,hp.right,hp.forbidsLeft,hp.forbidsRight⟩⟩⟩
    obtain ⟨R⟩:= roster K ids' (fun cut cutIn => by
      obtain ⟨v,hv,ht⟩:= List.any_eq_true.mp (List.all_eq_true.mp hq.2 cut cutIn)
      exact ⟨⟨v,List.mem_range.mp hv⟩,ht⟩)
    let arcs:= actualArcs K
    let rs:= R.first ++ R.more
    let cols:= encode K rs
    have clean: clear K qs:= by
      unfold clear rowTerms rowCaps
      rw [conflictsClear K ids',fullBudgetGuard K bound R]
      rfl
    have included: cols ∈ survivingMatrices K.matching K.numbered.unbranchMask arcs qs:= by
      unfold clear rowTerms rowCaps at clean
      unfold survivingMatrices
      dsimp only [arcs]
      simp only [clean,Bool.false_eq_true,ite_false]
      exact List.mem_filter.mpr ⟨roster_completed K R bound,Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨shared_columns_ok K R bound,touch_columns_ok K R bound⟩,mass_ok K R bound⟩⟩
    have order: (ProducerWire.chronological K).Perm (physical K.matching cols):= by
      have pr:= encodePhysical K rs R.producers
      have pg:= R.sameGates.map (ProducerWire.pairWord K)
      simp only [List.map_map] at pg
      exact ((List.reverse_perm _).trans pg.symm).trans pr.symm
    have hsound:= allSupportsBudget_sound hq.1
    have check:= List.all_eq_true.mp hsound cols included
    have hpot:= potentialBit_of_potential (ProducerOrder.potentialOfRealization K order)
    have keep: budgetRecipes.any (fun e => e.fits K.matching (maskRows cols)) = true:= by
      simpa [hpot] using check
    obtain ⟨e,inside,pass⟩:= List.any_eq_true.mp keep
    exact entryImpossible K bound R e pass (budgetsValid e inside)
  · obtain ⟨s,hs,hcov⟩:= List.any_eq_true.mp hsome
    have hsok:= List.all_eq_true.mp hrest s hs
    rw [← hm,← hu] at hcov hsok
    exact OptSpec.excludes K bound hcov hsok
def checkBlock (cases: List (Matching × Nat)) (specs: List CaseSpec): Bool :=
  cases.length == specs.length && (cases.zip specs).all (fun p => p.2.check p.1)
theorem checkBlock_sound {cases: List (Matching × Nat)} {specs: List CaseSpec}
    (ok: checkBlock cases specs = true) {c: Matching × Nat} (hc: c ∈ cases) :
    ∃ s: CaseSpec,s.check c = true:= by
  simp only [checkBlock,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨i,hi,rfl⟩:= List.getElem_of_mem hc
  have his: i < specs.length:= ok.1 ▸ hi
  refine ⟨specs[i]'his,?_⟩
  have hmem: (cases[i]'hi,specs[i]'his) ∈ cases.zip specs:= by
    rw [List.mem_iff_getElem]
    exact ⟨i,by simp [hi,his],by simp⟩
  exact List.all_eq_true.mp ok.2 _ hmem
theorem killBlk {N: Nat} {D: OrderedCircuit N} {S: D.Sparse}
    (K: Realization S) (bound: S.excess ≤ 6) {cs: List (Matching × Nat)} {ss: List CaseSpec}
    (ok: checkBlock cs ss = true) (hm: (K.matching,K.numbered.unbranchMask) ∈ cs): False:= by
  obtain ⟨s,hs⟩:= checkBlock_sound ok hm; exact CaseSpec.excludes K bound hs
def mL0: Matching:= [(3,3)]
def mL1: Matching:= [(3,3),(4,2)]
def mL2: Matching:= [(3,3),(4,4)]
def mL3: Matching:= [(2,2),(3,3)]
def mL4: Matching:= [(1,0),(3,1),(4,2)]
def mL5: Matching:= [(1,0),(3,3)]
def mL6: Matching:= [(1,0),(3,3),(4,2)]
def mL7: Matching:= [(1,0),(2,1),(4,5)]
def mL8: Matching:= [(1,0),(2,2),(3,3)]
def mL9: Matching:= [(1,0),(2,2),(3,5)]
def mL10: Matching:= [(1,4),(3,3)]
def mL11: Matching:= [(1,4),(2,2),(3,3)]
def mL12: Matching:= [(1,4),(2,2),(3,5)]
def mL13: Matching:= [(0,0),(3,1),(4,4)]
def mL14: Matching:= [(0,0),(3,3)]
def mL15: Matching:= [(0,0),(3,3),(4,4)]
def mL16: Matching:= [(0,0),(2,1),(4,4)]
def mL17: Matching:= [(0,2),(3,3)]
def mL18: Matching:= [(0,2),(1,4),(3,1)]
def mL19: Matching:= [(0,2),(1,4),(3,3)]
def mL20: Matching:= [(0,5),(1,4),(2,1)]
def cRoot (m: Matching) (u: Nat): SeedBoard:= canonical (rootCuts (classes m).length (forcedGraph m true) (forcedGraph m false) u)
def dLf (m: Matching) (u ac: Nat) (q: SeedBoard): Bool:= allSupportsBudget m u (uA ac) q && touched m q
def cl0:= [(mL0,992),(mL1,480),(mL2,420)]
def s0:= [cR 153401051 372 (t1 2 48),cP [oD 0 507 (rt 9 [60365410308] 2 [513])],cP [oC 19711579 418 (z 1),oC 19707484 941 (t1 3 1025),oD 286818 1022 (t1 8 4282381057)]]
set_option maxHeartbeats 0 in
theorem b0: checkBlock cl0 s0 = true:= by decide +kernel
def cl1:= [(mL2,480),(mL3,480)]
def s1:= [cP [oD 0 997 (t1 5 991024)],cP [oD 0 502 (t1 4 65281)]]
set_option maxHeartbeats 0 in
theorem b1: checkBlock cl1 s1 = true:= by decide +kernel
def cl2_0:= [(mL4,28)]
def s2_0:= [cP [oC 7180891 127 (t1 1 5),oD 1393 127 (rt 8 [3772837889] 2 [0]),oD 1297 127 (rt 8 [3772837889] 2 [0]),oD 357650 127 (rt 8 [3772837889] 2 [0])]]
set_option maxHeartbeats 0 in
theorem b2_0: checkBlock cl2_0 s2_0 = true:= by decide +kernel
def cl2_1:= [(mL4,140)]
def s2_1:= [cP [oD 0 511 (rt 8 [3759079505] 1 [0]),oD 1297 511 (rt 18 [0xe0effff40fff4001,224] 3 [2360835])]]
set_option maxHeartbeats 0 in
theorem b2_1: checkBlock cl2_1 s2_1 = true:= by decide +kernel
def cl3_0:= [(mL4,196),(mL4,136)]
def s3_0:= [cP [oD 0 507 (t1 5 1045520),oD 1297 511 (rt 18 [0xe0fe0f00e0f00041,224] 4 [940837377])],cR 2728594 1718 (t1 4 25616)]
set_option maxHeartbeats 0 in
theorem b3_0: checkBlock cl3_0 s3_0 = true:= by decide +kernel
def cl3_1:= [(mL5,480)]
def s3_1:= [cP [oD 0 979 (rt 9 [68186796081] 1 [0])]]
set_option maxHeartbeats 0 in
theorem b3_1: checkBlock cl3_1 s3_1 = true:= by decide +kernel
def cl4_0:= [(mL6,28)]
def s4_0:= [cP [oC 7180891 127 (t1 2 17),oD 369 127 (rt 8 [3772837889] 2 [0]),oD 337 127 (rt 8 [3772837889] 2 [0]),oD 94546 127 (rt 7 [235802368] 2 [0])]]
set_option maxHeartbeats 0 in
theorem b4_0: checkBlock cl4_0 s4_0 = true:= by decide +kernel
def cl4_1:= [(mL6,140)]
def s4_1:= [cP [oD 0 511 (rt 15 [0xe1e1f0e0f000411] 3 [1838593]),oD 337 510 (t1 6 16777024)]]
set_option maxHeartbeats 0 in
theorem b4_1: checkBlock cl4_1 s4_1 = true:= by decide +kernel
def cl5_0:= [(mL6,196),(mL6,68),(mL6,136)]
def s5_0:= [cP [oD 0 511 (rt 13 [0xe1e10f0111114] 2 [2051]),oD 337 510 (t1 4 65344)],cR 4531298 842 (t1 2 64),cR 2695834 1418 (t1 2 80)]
set_option maxHeartbeats 0 in
theorem b5_0: checkBlock cl5_0 s5_0 = true:= by decide +kernel
def cl5_1:= [(mL6,224),(mL6,96),(mL7,28)]
def s5_1:= [cP [oD 0 478 (t1 2 240)],cR 4498586 908 (t1 2 64),cR 7180891 109 (t1 2 97)]
set_option maxHeartbeats 0 in
theorem b5_1: checkBlock cl5_1 s5_1 = true:= by decide +kernel
def cl5_2:= [(mL7,44),(mL7,164),(mL7,40)]
def s5_2:= [cR 7385691 365 (t1 2 16),cR 3192411 437 (t1 2 16),cR 5022354 1900 (t1 4 29712)]
set_option maxHeartbeats 0 in
theorem b5_2: checkBlock cl5_2 s5_2 = true:= by decide +kernel
def cl5_3:= [(mL7,224)]
def s5_3:= [cR 2406107 235 (t1 2 16)]
set_option maxHeartbeats 0 in
theorem b5_3: checkBlock cl5_3 s5_3 = true:= by decide +kernel
def cl6_0:= [(mL8,26)]
def s6_0:= [cP [oC 7181003 127 (t1 2 34),oD 625 127 (rt 8 [3772837890] 2 [0]),oD 593 127 (rt 8 [3772837890] 2 [0]),oD 160338 127 (rt 7 [235802368] 2 [0])]]
set_option maxHeartbeats 0 in
theorem b6_0: checkBlock cl6_0 s6_0 = true:= by decide +kernel
def cl6_1:= [(mL8,152),(mL8,136)]
def s6_1:= [cP [oD 0 511 (rt 15 [0xe2e2f0e00f00122] 3 [1838592]),oD 593 509 (t1 6 16776976)],cR 2695890 1612 (t1 2 80)]
set_option maxHeartbeats 0 in
theorem b6_1: checkBlock cl6_1 s6_1 = true:= by decide +kernel
def cl7_0:= [(mL8,208),(mL8,80)]
def s7_0:= [cP [oD 0 511 (rt 13 [0xe2e02f2022221] 2 [3075]),oD 593 509 (t1 4 65296)],cR 4527378 809 (t1 2 16)]
set_option maxHeartbeats 0 in
theorem b7_0: checkBlock cl7_0 s7_0 = true:= by decide +kernel
def cl7_1:= [(mL8,224),(mL8,96)]
def s7_1:= [cP [oD 0 501 (t1 2 240)],cR 4498642 809 (t1 2 16)]
set_option maxHeartbeats 0 in
theorem b7_1: checkBlock cl7_1 s7_1 = true:= by decide +kernel
def cl8_0:= [(mL9,26)]
def s8_0:= [cP [oC 7181003 127 (t1 1 6),oD 1617 127 (rt 7 [235802368] 2 [0]),oD 1569 127 (rt 7 [235802368] 2 [0]),oD 415266 127 (rt 7 [235802368] 2 [0])]]
set_option maxHeartbeats 0 in
theorem b8_0: checkBlock cl8_0 s8_0 = true:= by decide +kernel
def cl8_1:= [(mL9,28),(mL9,144),(mL9,224)]
def s8_1:= [cP [oD 0 255 (rt 7 [234942470] 1 [0]),oD 1617 255 (rt 17 [0xe0e0ffff1fff100,14] 3 [2098691])],cR 3216530 809 (t1 2 16),cR 2406107 123 (t1 2 16)]
set_option maxHeartbeats 0 in
theorem b8_1: checkBlock cl8_1 s8_1 = true:= by decide +kernel
def cl8_2:= [(mL9,160)]
def s8_2:= [cR 2925714 147 (t1 2 33)]
set_option maxHeartbeats 0 in
theorem b8_2: checkBlock cl8_2 s8_2 = true:= by decide +kernel
def cl9_0:= [(mL10,480)]
def s9_0:= [cP [oD 0 981 (rt 9 [68186796081] 1 [0])]]
set_option maxHeartbeats 0 in
theorem b9_0: checkBlock cl9_0 s9_0 = true:= by decide +kernel
def cl9_1:= [(mL11,26)]
def s9_1:= [cP [oC 7181003 127 (t1 2 34),oD 625 127 (rt 8 [3772837890] 2 [0]),oD 609 127 (rt 8 [3772837890] 2 [0]),oD 160354 127 (rt 7 [235802368] 2 [0])]]
set_option maxHeartbeats 0 in
theorem b9_1: checkBlock cl9_1 s9_1 = true:= by decide +kernel
def cl10_0:= [(mL11,152)]
def s10_0:= [cP [oD 0 511 (rt 15 [0xe2e2f0e00f00122] 3 [1838592]),oD 609 509 (t1 6 16776976)]]
set_option maxHeartbeats 0 in
theorem b10_0: checkBlock cl10_0 s10_0 = true:= by decide +kernel
def cl10_1:= [(mL11,168),(mL11,40),(mL11,144)]
def s10_1:= [cP [oD 0 511 (rt 13 [0xe2e02f2022221] 2 [3075]),oD 609 509 (t1 4 65296)],cR 4760338 681 (t1 2 16),cR 2692306 1612 (t1 2 96)]
set_option maxHeartbeats 0 in
theorem b10_1: checkBlock cl10_1 s10_1 = true:= by decide +kernel
def cl11_0:= [(mL11,224),(mL11,96)]
def s11_0:= [cP [oD 0 501 (t1 2 240)],cR 4498642 809 (t1 2 16)]
set_option maxHeartbeats 0 in
theorem b11_0: checkBlock cl11_0 s11_0 = true:= by decide +kernel
def cl11_1:= [(mL12,26)]
def s11_1:= [cP [oC 7181003 127 (t1 1 7),oD 1889 127 (rt 7 [235802368] 2 [0]),oD 1825 127 (rt 7 [235802368] 2 [0]),oD 485154 127 (rt 7 [235802368] 2 [0])]]
set_option maxHeartbeats 0 in
theorem b11_1: checkBlock cl11_1 s11_1 = true:= by decide +kernel
def cl12_0:= [(mL12,28),(mL12,40),(mL12,224)]
def s12_0:= [cP [oD 0 255 (rt 7 [234942471] 1 [0]),oD 1889 255 (rt 17 [0xe0e0ffff1fff100,14] 3 [2098691])],cR 8954514 617 (t1 2 16),cR 2406107 123 (t1 2 16)]
set_option maxHeartbeats 0 in
theorem b12_0: checkBlock cl12_0 s12_0 = true:= by decide +kernel
def cl12_1:= [(mL12,96)]
def s12_1:= [cR 6595730 275 (t1 2 33)]
set_option maxHeartbeats 0 in
theorem b12_1: checkBlock cl12_1 s12_1 = true:= by decide +kernel
def cl12_2:= [(mL13,161)]
def s12_2:= [cP [oD 0 511 (rt 17 [0xef2f264f2f6f2431,15] 1 [2]),oD 1553 511 (rt 17 [0xef2ff24fff2f2431,15] 1 [4])]]
set_option maxHeartbeats 0 in
theorem b12_2: checkBlock cl12_2 s12_2 = true:= by decide +kernel
def cl13_0:= [(mL13,164)]
def s13_0:= [cP [oD 0 511 (rt 17 [0xff0f064f0f6f0431,14] 1 [2]),oD 1553 511 (rt 17 [0xff0ff04fff0f0431,14] 1 [4])]]
set_option maxHeartbeats 0 in
theorem b13_0: checkBlock cl13_0 s13_0 = true:= by decide +kernel
def cl13_1:= [(mL13,24),(mL13,48),(mL14,464)]
def s13_1:= [cR 5313170 166 (t1 2 32),cR 5280914 550 (t1 2 32),cP [oC 19241179 712 (t1 1 1),oC 19240675 979 (t1 3 784),oD 217426 1022 (t1 8 4281332240)]]
set_option maxHeartbeats 0 in
theorem b13_1: checkBlock cl13_1 s13_1 = true:= by decide +kernel
def cl14_0:= [(mL14,480)]
def s14_0:= [cP [oD 0 971 (t1 5 1044513)]]
set_option maxHeartbeats 0 in
theorem b14_0: checkBlock cl14_0 s14_0 = true:= by decide +kernel
def cl14_1:= [(mL15,193)]
def s14_1:= [cP [oD 0 507 (t1 7 254079553),oD 1105 509 (t1 7 267648817),oD 337 509 (t1 7 267714371),oD 282962 509 (t1 3 4083)]]
set_option maxHeartbeats 0 in
theorem b14_1: checkBlock cl14_1 s14_1 = true:= by decide +kernel
def cl15_0:= [(mL15,65)]
def s15_0:= [cP [oC 4535441 261 (t1 1 1),oC 4531361 1009 (t1 4 21554),oD 282994 1023 (rt 18 [0xe2333e11f3114225,226] 3 [2363905]),oD 282962 1023 (rt 18 [0xe2333e11f3114225,226] 3 [2363905]),oD 72446291 1007 (rt 9 [61173871442] 2 [0])]]
set_option maxHeartbeats 0 in
theorem b15_0: checkBlock cl15_0 s15_0 = true:= by decide +kernel
def cl15_1:= [(mL15,129)]
def s15_1:= [cP [oC 2704529 979 (t1 4 21281),oC 2696345 545 (t1 1 4),oD 287058 955 (t1 6 16716850),oD 282962 955 (t1 6 16716850),oD 73683283 1017 (t1 4 62770)]]
set_option maxHeartbeats 0 in
theorem b15_1: checkBlock cl15_1 s15_1 = true:= by decide +kernel
def cl16_0:= [(mL15,196)]
def s16_0:= [cP [oD 0 503 (t1 7 251981889),oD 1105 510 (t1 7 267648817),oD 337 510 (t1 7 267714371),oD 282962 510 (t1 3 4083)]]
set_option maxHeartbeats 0 in
theorem b16_0: checkBlock cl16_0 s16_0 = true:= by decide +kernel
def cl16_1:= [(mL15,68)]
def s16_1:= [cP [oC 4535378 296 (t1 1 1),oC 4531298 998 (t1 4 21552),oD 282994 1023 (rt 18 [0xe0333e11f3114005,224] 3 [2363905]),oD 282962 1023 (rt 18 [0xe0333e11f3114005,224] 3 [2363905]),oD 72446291 1021 (rt 9 [61173871440] 2 [0])]]
set_option maxHeartbeats 0 in
theorem b16_1: checkBlock cl16_1 s16_1 = true:= by decide +kernel
def cl17_0:= [(mL15,132)]
def s17_0:= [cP [oC 2704466 997 (t1 4 21264),oC 2696282 578 (t1 1 4),oD 287058 1014 (t1 6 16729392),oD 282962 1014 (t1 6 16729392),oD 73683283 1015 (rt 10 [965846564947] 2 [513])]]
set_option maxHeartbeats 0 in
theorem b17_0: checkBlock cl17_0 s17_0 = true:= by decide +kernel
def cl17_1:= [(mL15,24),(mL15,112),(mL15,80)]
def s17_1:= [cR 4788898 166 (t1 2 32),cP [oD 0 255 (t1 11 0xf1111211120),oD 369 255 (t1 14 0xff3ff312ff3120)],cR 4527266 550 (t1 2 32)]
set_option maxHeartbeats 0 in
theorem b17_1: checkBlock cl17_1 s17_1 = true:= by decide +kernel
def sc62_rt:= selectMask 958 (cRoot mL15 224)
def sc62_ch:= (CutCheck.next 3 sc62_rt).map canonical
def sc62_c0:= sc62_ch.getD 0 []
def sc62_c1:= sc62_ch.getD 1 []
def sc62_g0:= (CutCheck.next 1 sc62_c0).map canonical
def sc62_g1:= (CutCheck.next 1 sc62_c1).map canonical
set_option maxHeartbeats 0 in
theorem sc62_cv: (options mL15 224).all (fun a => decide (uA 0 = a) || ([]: List OptSpec).any fun s => s.covers mL15 224 a) = true:= by decide +kernel
theorem sc62_rk: ([]: List OptSpec).all (OptSpec.check mL15 224 (cRoot mL15 224)) = true:= rfl
theorem sc62_ex: excessAt (optCaps mL15 224 (uA 0)) sc62_rt 3 ≠ 0:= by decide +kernel
theorem sc62_len: sc62_ch.length = 2:= by decide +kernel
theorem sc62_c0_ex: excessAt (optCaps mL15 224 (uA 0)) sc62_c0 1 ≠ 0:= by decide +kernel
theorem sc62_c1_ex: excessAt (optCaps mL15 224 (uA 0)) sc62_c1 1 ≠ 0:= by decide +kernel
def sc62_q00: List (Nat × List Nat):= [(0,[15])]
def sc62_q01: List (Nat × List Nat):= [(1,[15])]
def sc62_q02: List (Nat × List Nat):= [(2,[15])]
def sc62_q03: List (Nat × List Nat):= [(3,[15])]
def sc62_q10: List (Nat × List Nat):= [(0,[15]),(1,[15])]
def sc62_q11: List (Nat × List Nat):= [(2,[15]),(3,[15])]
set_option maxHeartbeats 0 in
theorem sc62_b00: checkChildBatch (optCaps mL15 224 (uA 0)) (dLf mL15 224 0) sc62_g0 sc62_q00 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem sc62_b01: checkChildBatch (optCaps mL15 224 (uA 0)) (dLf mL15 224 0) sc62_g0 sc62_q01 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem sc62_b02: checkChildBatch (optCaps mL15 224 (uA 0)) (dLf mL15 224 0) sc62_g0 sc62_q02 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem sc62_b03: checkChildBatch (optCaps mL15 224 (uA 0)) (dLf mL15 224 0) sc62_g0 sc62_q03 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem sc62_b10: checkChildBatch (optCaps mL15 224 (uA 0)) (dLf mL15 224 0) sc62_g1 sc62_q10 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem sc62_b11: checkChildBatch (optCaps mL15 224 (uA 0)) (dLf mL15 224 0) sc62_g1 sc62_q11 = true:= by decide +kernel
theorem sc62_bc0: (List.range sc62_g0.length).all (fun k => [sc62_q00,sc62_q01,sc62_q02,sc62_q03].any (fun ps => ps.any (fun p => p.1 == k))) = true:= by decide +kernel
theorem sc62_bc1: (List.range sc62_g1.length).all (fun k => [sc62_q10,sc62_q11].any (fun ps => ps.any (fun p => p.1 == k))) = true:= by decide +kernel
theorem sc62_p0 (M: Model (optCaps mL15 224 (uA 0))): LeafCovered M (dLf mL15 224 0) sc62_c0:= by
  apply stepSplitBatches_sound M 1 sc62_c0_ex sc62_bc0
  intro ps hps
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hps
  rcases hps with rfl | rfl | rfl | rfl
  · exact sc62_b00
  · exact sc62_b01
  · exact sc62_b02
  · exact sc62_b03
theorem sc62_p1 (M: Model (optCaps mL15 224 (uA 0))): LeafCovered M (dLf mL15 224 0) sc62_c1:= by
  apply stepSplitBatches_sound M 1 sc62_c1_ex sc62_bc1
  intro ps hps
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hps
  rcases hps with rfl | rfl
  · exact sc62_b10
  · exact sc62_b11
theorem sc62_p (M: Model (optCaps mL15 224 (uA 0))): LeafCovered M (dLf mL15 224 0) sc62_rt :=
  stepSplit2_sound M 3 sc62_ex sc62_len (sc62_p0 M) (sc62_p1 M)
theorem sc62_kill {N: Nat} {D: OrderedCircuit N} {S: D.Sparse}
    (K: Realization S) (bound: S.excess ≤ 6) (hm: K.matching = mL15) (hu: K.numbered.unbranchMask = 224): False :=
  caseWithSplitDag K bound hm hu sc62_cv sc62_rk (fun M' => sc62_p M')
def clS62:= [(mL15,224)]
def cl18_0:= [(mL16,161)]
def s18_0:= [cP [oD 0 501 (t1 3 4083),oD 1601 509 (t1 6 16727857)]]
set_option maxHeartbeats 0 in
theorem b18_0: checkBlock cl18_0 s18_0 = true:= by decide +kernel
def cl18_1:= [(mL16,164),(mL16,24),(mL16,208)]
def s18_1:= [cP [oD 0 494 (t1 3 4083),oD 1601 510 (t1 6 16727857)],cR 5051026 267 (t1 2 32),cR 2463451 255 (t1 2 32)]
set_option maxHeartbeats 0 in
theorem b18_1: checkBlock cl18_1 s18_1 = true:= by decide +kernel
def cl18_2:= [(mL16,144)]
def s18_2:= [cR 2692242 1035 (t1 2 32)]
set_option maxHeartbeats 0 in
theorem b18_2: checkBlock cl18_2 s18_2 = true:= by decide +kernel
def cl19_0:= [(mL17,480)]
def s19_0:= [cP [oD 0 506 (t1 3 3889)]]
set_option maxHeartbeats 0 in
theorem b19_0: checkBlock cl19_0 s19_0 = true:= by decide +kernel
def cl19_1:= [(mL18,25)]
def s19_1:= [cP [oC 7181017 127 (t1 1 6),oD 1649 127 (rt 8 [3789680914] 2 [0]),oD 1569 127 (rt 8 [3789680914] 2 [0]),oD 423458 127 (rt 8 [3789680914] 2 [0])]]
set_option maxHeartbeats 0 in
theorem b19_1: checkBlock cl19_1 s19_1 = true:= by decide +kernel
def cl20_0:= [(mL18,145)]
def s20_0:= [cP [oD 0 511 (rt 8 [3776909666] 1 [0]),oD 1569 511 (rt 18 [0xe1effff31fff3112,225] 3 [2360835])]]
set_option maxHeartbeats 0 in
theorem b20_0: checkBlock cl20_0 s20_0 = true:= by decide +kernel
def cl20_1:= [(mL18,161),(mL18,144)]
def s20_1:= [cP [oD 0 503 (t1 5 1045281),oD 1569 511 (rt 18 [0xe1ef1f11e1f11132,225] 4 [940837377])],cR 2954386 1747 (t1 4 21281)]
set_option maxHeartbeats 0 in
theorem b20_1: checkBlock cl20_1 s20_1 = true:= by decide +kernel
def cl21_0:= [(mL19,25)]
def s21_0:= [cP [oC 7181017 127 (t1 2 34),oD 625 127 (rt 8 [3789680914] 2 [0]),oD 609 127 (rt 8 [3789680914] 2 [0]),oD 160354 127 (rt 7 [236855057] 2 [0])]]
set_option maxHeartbeats 0 in
theorem b21_0: checkBlock cl21_0 s21_0 = true:= by decide +kernel
def cl21_1:= [(mL19,145)]
def s21_1:= [cP [oD 0 511 (rt 15 [0xe2e2f1e1f111322] 3 [1838593]),oD 609 509 (t1 6 16777009)]]
set_option maxHeartbeats 0 in
theorem b21_1: checkBlock cl21_1 s21_1 = true:= by decide +kernel
def cl22_0:= [(mL19,161),(mL19,33),(mL19,144)]
def s22_0:= [cP [oD 0 511 (rt 13 [0xe2e21f1222223] 2 [2051]),oD 609 509 (t1 4 65329)],cR 4760849 661 (t1 2 49),cR 2692306 1573 (t1 2 97)]
set_option maxHeartbeats 0 in
theorem b22_0: checkBlock cl22_0 s22_0 = true:= by decide +kernel
def cl22_1:= [(mL19,224),(mL19,96),(mL20,25)]
def s22_1:= [cP [oD 0 491 (t1 2 241)],cR 4498642 920 (t1 2 49),cR 7181017 171 (t1 2 114)]
set_option maxHeartbeats 0 in
theorem b22_1: checkBlock cl22_1 s22_1 = true:= by decide +kernel
def cl22_2:= [(mL20,81),(mL20,97),(mL20,80)]
def s22_2:= [cR 8754905 427 (t1 2 33),cR 8697561 363 (t1 2 33),cR 6624402 2032 (t1 4 21281)]
set_option maxHeartbeats 0 in
theorem b22_2: checkBlock cl22_2 s22_2 = true:= by decide +kernel
def cl22_3:= [(mL20,224)]
def s22_3:= [cR 2406107 231 (t1 2 33)]
set_option maxHeartbeats 0 in
theorem b22_3: checkBlock cl22_3 s22_3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
theorem caseBlocksCover: producerCases18 = [cl0,cl1,cl2_0,cl2_1,cl3_0,cl3_1,cl4_0,cl4_1,cl5_0,cl5_1,cl5_2,cl5_3,cl6_0,cl6_1,cl7_0,cl7_1,cl8_0,cl8_1,cl8_2,cl9_0,cl9_1,cl10_0,cl10_1,cl11_0,cl11_1,cl12_0,cl12_1,cl12_2,cl13_0,cl13_1,cl14_0,cl14_1,cl15_0,cl15_1,cl16_0,cl16_1,cl17_0,cl17_1,clS62,cl18_0,cl18_1,cl18_2,cl19_0,cl19_1,cl20_0,cl20_1,cl21_0,cl21_1,cl22_0,cl22_1,cl22_2,cl22_3].flatten:= by decide +kernel
theorem noSmall {N: Nat} {D: OrderedCircuit N} {S: D.Sparse}
    (K: Realization S) (bound: S.excess ≤ 6)
    (mem: (K.matching,K.numbered.unbranchMask) ∈ producerCases18): False:= by
  rw [caseBlocksCover] at mem
  obtain ⟨blk,hblk,hmem⟩:= List.mem_flatten.mp mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hblk
  rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact killBlk K bound b0 hmem
  · exact killBlk K bound b1 hmem
  · exact killBlk K bound b2_0 hmem
  · exact killBlk K bound b2_1 hmem
  · exact killBlk K bound b3_0 hmem
  · exact killBlk K bound b3_1 hmem
  · exact killBlk K bound b4_0 hmem
  · exact killBlk K bound b4_1 hmem
  · exact killBlk K bound b5_0 hmem
  · exact killBlk K bound b5_1 hmem
  · exact killBlk K bound b5_2 hmem
  · exact killBlk K bound b5_3 hmem
  · exact killBlk K bound b6_0 hmem
  · exact killBlk K bound b6_1 hmem
  · exact killBlk K bound b7_0 hmem
  · exact killBlk K bound b7_1 hmem
  · exact killBlk K bound b8_0 hmem
  · exact killBlk K bound b8_1 hmem
  · exact killBlk K bound b8_2 hmem
  · exact killBlk K bound b9_0 hmem
  · exact killBlk K bound b9_1 hmem
  · exact killBlk K bound b10_0 hmem
  · exact killBlk K bound b10_1 hmem
  · exact killBlk K bound b11_0 hmem
  · exact killBlk K bound b11_1 hmem
  · exact killBlk K bound b12_0 hmem
  · exact killBlk K bound b12_1 hmem
  · exact killBlk K bound b12_2 hmem
  · exact killBlk K bound b13_0 hmem
  · exact killBlk K bound b13_1 hmem
  · exact killBlk K bound b14_0 hmem
  · exact killBlk K bound b14_1 hmem
  · exact killBlk K bound b15_0 hmem
  · exact killBlk K bound b15_1 hmem
  · exact killBlk K bound b16_0 hmem
  · exact killBlk K bound b16_1 hmem
  · exact killBlk K bound b17_0 hmem
  · exact killBlk K bound b17_1 hmem
  · simp only [clS62,List.mem_singleton,Prod.mk.injEq] at hmem
    exact sc62_kill K bound hmem.1 hmem.2
  · exact killBlk K bound b18_0 hmem
  · exact killBlk K bound b18_1 hmem
  · exact killBlk K bound b18_2 hmem
  · exact killBlk K bound b19_0 hmem
  · exact killBlk K bound b19_1 hmem
  · exact killBlk K bound b20_0 hmem
  · exact killBlk K bound b20_1 hmem
  · exact killBlk K bound b21_0 hmem
  · exact killBlk K bound b21_1 hmem
  · exact killBlk K bound b22_0 hmem
  · exact killBlk K bound b22_1 hmem
  · exact killBlk K bound b22_2 hmem
  · exact killBlk K bound b22_3 hmem
end Target.Producer
namespace Target
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout OrderedBridge Finset
abbrev Table (i j: Fin 6): Bool:= Nat.testBit 12180233114 (6 * i.val + j.val)
def targetWord: BitVec 36:= 12180233114
def dropTargetWord: BitVec 36:= 12163718042
def roots12: List (BitVec 36) :=
  [63,4032,258048,16515072,1056964608,67645734912,
    1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def roots11: List (BitVec 36) :=
  [63,4032,258048,1056964608,67645734912,
    1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def replayRoots12: List (BitVec 36) :=
  [63,4032,258048,0,1056964608,67645734912,
    1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def rowMap5 (i: Fin 5): Fin 6:= ([0,1,2,4,5]: List (Fin 6)).getD i.val 0
def atSample12 (p: Fin 36) (i: Fin 12): Bool :=
  decide (i.val = p.val / 6 ∨ i.val = 6 + p.val % 6)
def atSample11 (p: Fin 36) (i: Fin 11): Bool :=
  if h: i.val < 5 then decide ((rowMap5 ⟨i.val,h⟩).val = p.val / 6)
  else decide (i.val - 5 = p.val % 6)
def sample (r c: Fin 6): Fin 36 :=
  ⟨6*r.val+c.val,by omega⟩
theorem reprBit: ∀ (r c: Fin 6),
    Group4.Sized.readBit (sample r c).val targetWord = Table r c:= by decide +kernel
theorem dropBit_ne3: ∀ (r c: Fin 6),r.val ≠ 3 →
    Group4.Sized.readBit (sample r c).val dropTargetWord = Table r c:= by decide +kernel
theorem dropBit_eq3: ∀ (c: Fin 6),
    Group4.Sized.readBit (sample ⟨3,by decide⟩ c).val dropTargetWord = false:= by decide +kernel
theorem filters_at12: ∀ (r c: Fin 6),List.ofFn (atSample12 (sample r c)) = oneEach r c:= by
  decide +kernel
theorem rootsRead12: ∀ p: Fin 36,
    roots12.map (Group4.Sized.readBit p.val) = List.ofFn (atSample12 p):= by decide +kernel
theorem rootsRead11: ∀ p: Fin 36,
    roots11.map (Group4.Sized.readBit p.val) = List.ofFn (atSample11 p):= by decide +kernel
theorem sampleHits (p: Fin 36): ∃ (r c: Fin 6),sample r c = p:= by
  let r: Fin 6:= ⟨p.val / 6,by omega⟩
  let c: Fin 6:= ⟨p.val % 6,by omega⟩
  refine ⟨r,c,Fin.ext ?_⟩
  change 6*(p.val/6)+p.val % 6 = p.val
  omega
theorem exactSamples12 {C: Circuit} :
    Group4.Sized.represents atSample12 targetWord C ↔ Represents Table C:= by
  constructor
  · intro good r c
    have value:= good (sample r c)
    rwa [filters_at12,reprBit] at value
  · intro good p
    obtain ⟨r,c,rfl⟩:= sampleHits p
    rw [filters_at12,reprBit]
    exact good r c
theorem normal12 {C: Circuit} (h: Monotone2 C) (correct: Represents Table C) :
    ∃ D: Circuit,Monotone2 D ∧ Represents Table D ∧ D.size ≤ C.size ∧
      earlierBinary 12 D ∧ D.output + 1 = 12+D.size:= by
  obtain ⟨D,legal,answer,budget,binary,last,_⟩ :=
    Group4.Sized.normalizeSamples atSample12 roots12 (by decide +kernel) rootsRead12 targetWord
      (by decide +kernel) h (exactSamples12.mpr correct)
  exact ⟨D,legal,exactSamples12.mp answer,budget,binary,last⟩
theorem replay_ne3: ∀ (r c: Fin 6),r.val ≠ 3 →
    replayRoots12.map (Group4.Sized.readBit (sample r c).val) = oneEach r c:= by decide +kernel
theorem replay_eq3 (D: Circuit) (c: Fin 6) :
    replayRoots12.map (Group4.Sized.readBit (sample ⟨3,by decide⟩ c).val) =
      fromInputs 12 D {colLift D c}:= by
  have h1: fromInputs 12 D {colLift D c} = List.ofFn (fun i: Fin 12 => decide (i.val = 6 + c.val)):= by
    unfold fromInputs
    congr 1
    funext i
    apply decide_eq_decide.mpr
    simp [colLift,inputLift,Fin.ext_iff]
    omega
  rw [h1]
  clear h1 D
  revert c
  decide +kernel
theorem col6_has_zero: ∀ c: Fin 6,∃ r: Fin 6,Table r c = false:= by decide +kernel
theorem row5_has_zero: ∀ r: Fin 5,∃ c: Fin 6,Table (rowMap5 r) c = false:= by decide +kernel
theorem row5_has_one: ∀ r: Fin 5,∃ c: Fin 6,Table (rowMap5 r) c = true:= by decide +kernel
theorem col6_has_one: ∀ c: Fin 6,∃ r: Fin 5,Table (rowMap5 r) c = true:= by decide +kernel
theorem row3_read {D: Circuit} (legal: Monotone2 D) (binary: earlierBinary 12 D)
    (last: D.output + 1 = 12 + D.size) (answer: Represents Table D) :
    ∃ g ∈ D.gates,3 ∈ g.inputs:= by
  let O:= toOrdered 12 D legal binary
  let v: Wire 12 D:= rowLift D ⟨3,by decide⟩
  let o: Wire 12 D:= ⟨D.output,by omega⟩
  have ne: o ≠ v:= by
    intro eq
    have hv:= congrArg Fin.val eq
    change D.output = 3 at hv
    omega
  by_contra! hn
  have no: ∀ t,v ∉ O.parents t:= by
    intro t hit
    have ht: ¬ t.val < 12:= by
      intro h
      rw [O.inputParents _ (by change t ∈ univ.filter (fun x: Wire 12 D => x.val < 12); simp [h])] at hit
      simp at hit
    have hit': v.val ∈ (gateAt D (t.val - 12)).inputs:= by
      change v ∈ (if t.val < 12 then ∅
        else Finset.univ.filter (fun u: Wire 12 D => u.val ∈ (gateAt D (t.val - 12)).inputs)) at hit
      split at hit
      · simp at hit
      · simpa using hit
    have lim:= t.isLt
    change t.val < 12 + D.gates.length at lim
    have hj: t.val - 12 < D.gates.length:= by omega
    have hmem: gateAt D (t.val - 12) ∈ D.gates:= by
      unfold gateAt
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    exact hn _ hmem hit'
  have hcmp: O.value {v,colLift D 0} o = O.value {colLift D 0} o:= by
    apply NoDeadWire.value_ignore O no _ o ne
    intro u hu
    have ux: u ≠ v:= fun eq => hu (eq.trans rfl)
    simp [ux]
  have h1: O.value {v,colLift D 0} o = true:= by
    dsimp only [O,v,o]
    rw [output_on_pair legal binary (by omega),answer ⟨3,by decide⟩ 0]
    decide
  have h0: O.value {colLift D 0} o = false:= by
    by_contra hne
    have hon: O.value {colLift D 0} o = true:= by
      cases h: O.value {colLift D 0} o
      · exact False.elim (hne h)
      · rfl
    have hpair:= O.value_mono
      (by intro x hx; simp only [mem_singleton] at hx; simp [hx] :
        ({colLift D 0}: Finset (Wire 12 D)) ⊆ {rowLift D 0,colLift D 0}) o hon
    dsimp only [O,o] at hpair
    rw [output_on_pair legal binary (by omega),answer 0 0] at hpair
    have ht00: Table 0 0 = false:= by decide
    rw [ht00] at hpair
    exact Bool.false_ne_true hpair
  rw [h1,h0] at hcmp
  cases hcmp
theorem dropRow3 {C: Circuit} (hm: Monotone2 C) (hr: Represents Table C) :
    ∃ E: Circuit,Monotone2 E ∧ Group4.Sized.represents atSample11 dropTargetWord E ∧ E.size + 1 ≤ C.size:= by
  obtain ⟨D,legal,answer,dsz,binary,last⟩:= normal12 hm hr
  have input11: ∀ x ∈ replayRoots12,Group4.Sized.Available roots11 x:= by
    intro x hx
    simp only [replayRoots12,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold Group4.Sized.Available <;> decide +kernel
  have target: (Group4.Sized.wordRun D.gates replayRoots12).getD D.output 0 = dropTargetWord:= by
    apply BitVec.eq_of_getLsbD_eq
    intro p hp
    let i: Fin 36:= ⟨p,hp⟩
    obtain ⟨r,c,rc⟩:= sampleHits i
    change Group4.Sized.readBit i.val ((Group4.Sized.wordRun D.gates replayRoots12).getD D.output 0) =
      Group4.Sized.readBit i.val dropTargetWord
    rw [← rc,Group4.Sized.read_getD,Group4.Sized.wordRunBit D.gates (sample r c) replayRoots12 legal]
    by_cases hr3: r.val = 3
    · have hrr: r = ⟨3,by decide⟩:= Fin.ext hr3
      subst hrr
      rw [replay_eq3 D c,dropBit_eq3 c]
      change (toOrdered 12 D legal binary).value {colLift D c} ⟨D.output,by omega⟩ = false
      obtain ⟨r0,hzero⟩:= col6_has_zero c
      by_contra hne
      have hon: (toOrdered 12 D legal binary).value {colLift D c} ⟨D.output,by omega⟩ = true:= by
        cases h: (toOrdered 12 D legal binary).value {colLift D c} ⟨D.output,by omega⟩
        · exact False.elim (hne h)
        · rfl
      have hpair:= (toOrdered 12 D legal binary).value_mono
        (by intro x hx; simp only [mem_singleton] at hx; simp [hx] :
          ({colLift D c}: Finset (Wire 12 D)) ⊆ {rowLift D r0,colLift D c})
        ⟨D.output,by omega⟩ hon
      rw [output_on_pair legal binary (by omega),answer r0 c,hzero] at hpair
      exact Bool.false_ne_true hpair
    · rw [replay_ne3 r c hr3,dropBit_ne3 r c hr3]
      exact answer r c
  have hread:= row3_read legal binary last answer
  obtain ⟨k,ws,hk,build,available⟩ :=
    Group4.Sized.wordRun_available_drop (z:= 3) D.gates replayRoots12 roots11 0 .base input11
      legal hread (by decide +kernel) (by decide +kernel)
  have avail:= Group4.Sized.available_getD available D.output
  rw [target] at avail
  have proper: dropTargetWord ≠ 0 ∧ dropTargetWord ≠ Group4.Sized.oneWord:= by decide +kernel
  obtain ⟨idx,bound,hit⟩:= List.mem_iff_getElem.mp ((avail.resolve_left proper.1).resolve_left proper.2)
  obtain ⟨A,len,tab,mono,_⟩:= Group4.Sized.realizeBuilt build
  refine ⟨⟨A.gates,idx⟩,mono,?_,?_⟩
  · intro i
    have eq:= Group4.Sized.wordRunBit A.gates i roots11 mono
    rw [tab,rootsRead11 i] at eq
    have val:= congrArg (fun ls: List Bool => ls.getD idx false) eq
    have output: ws.getD idx 0 = dropTargetWord:= by
      rw [List.getD_eq_getElem _ _ bound,hit]
    rw [← Group4.Sized.read_getD,output] at val
    exact val.symm
  · change A.gates.length + 1 ≤ C.gates.length
    change D.gates.length ≤ C.gates.length at dsz
    omega
theorem normal11 {C: Circuit} (h: Monotone2 C)
    (correct: Group4.Sized.represents atSample11 dropTargetWord C) :
    ∃ D: Circuit,Monotone2 D ∧ Group4.Sized.represents atSample11 dropTargetWord D ∧ D.size ≤ C.size ∧
      earlierBinary 11 D ∧ D.output + 1 = 11+D.size ∧
      ∀ E: Circuit,Monotone2 E → Group4.Sized.represents atSample11 dropTargetWord E → D.size ≤ E.size:= by
  exact Group4.Sized.normalizeSamples atSample11 roots11 (by decide +kernel) rootsRead11 dropTargetWord
    (by decide +kernel) h correct
theorem raw_iff11 {C: Circuit} {mono: Monotone2 C} {binary: earlierBinary 11 C}
    {w: Wire 11 C}: w ∈ (toOrdered 11 C mono binary).input ↔ w.val < 11:= by
  change w ∈ univ.filter (fun x: Wire 11 C => x.val < 11) ↔ _
  simp
theorem lifted_input11 {C: Circuit} {mono: Monotone2 C} {binary: earlierBinary 11 C}
    (v: Fin 11): inputLift C v ∈ (toOrdered 11 C mono binary).input :=
  raw_iff11.mpr v.isLt
theorem raw_inputs_count11 {C: Circuit} {mono: Monotone2 C} {binary: earlierBinary 11 C} :
    (toOrdered 11 C mono binary).input.card = 11:= by
  have e: (toOrdered 11 C mono binary).input = (univ: Finset (Fin 11)).image (inputLift C):= by
    ext w
    rw [raw_iff11,mem_image]
    simp only [mem_univ,true_and]
    exact ⟨fun h => ⟨⟨w.val,h⟩,Fin.ext rfl⟩,fun ⟨v,eq⟩ => eq ▸ v.isLt⟩
  rw [e,card_image_of_injective]
  · simp
  · exact fun _ _ eq => Fin.ext (congrArg (fun w: Wire 11 C => w.val) eq)
theorem fromInputs11_pair (D: Circuit) (r: Fin 5) (c: Fin 6) :
    fromInputs 11 D {inputLift D (Fin.castAdd 6 r),inputLift D (Fin.natAdd 5 c)} =
      List.ofFn (atSample11 (sample (rowMap5 r) c)):= by
  have h1: fromInputs 11 D {inputLift D (Fin.castAdd 6 r),inputLift D (Fin.natAdd 5 c)} =
      List.ofFn (fun i: Fin 11 => decide (i = Fin.castAdd 6 r ∨ i = Fin.natAdd 5 c)):= by
    unfold fromInputs
    congr 1
    funext i
    simp [inputLift,Fin.ext_iff]
  rw [h1]
  clear h1 D
  revert r c
  decide +kernel
theorem fromInputs11_col_sing (D: Circuit) (c: Fin 6) :
    fromInputs 11 D {inputLift D (Fin.natAdd 5 c)} =
      List.ofFn (atSample11 (sample ⟨3,by decide⟩ c)):= by
  have h1: fromInputs 11 D {inputLift D (Fin.natAdd 5 c)} =
      List.ofFn (fun i: Fin 11 => decide (i = Fin.natAdd 5 c)):= by
    unfold fromInputs
    congr 1
    funext i
    simp [inputLift,Fin.ext_iff]
  rw [h1]
  clear h1 D
  revert c
  decide +kernel
theorem output_on_pair11 {D: Circuit} (hm: Monotone2 D) (hs: earlierBinary 11 D)
    (ho: D.output < 11 + D.size)
    (rep: Group4.Sized.represents atSample11 dropTargetWord D) (r: Fin 5) (c: Fin 6) :
    (toOrdered 11 D hm hs).value
      {inputLift D (Fin.castAdd 6 r),inputLift D (Fin.natAdd 5 c)} ⟨D.output,ho⟩ =
      Table (rowMap5 r) c:= by
  change (D.wires (fromInputs 11 D {inputLift D (Fin.castAdd 6 r),inputLift D (Fin.natAdd 5 c)})).getD D.output false = _
  have hne: (rowMap5 r).val ≠ 3:= by revert r; decide +kernel
  rw [fromInputs11_pair,← Circuit.eval,rep (sample (rowMap5 r) c),dropBit_ne3 (rowMap5 r) c hne]
theorem output_singleton_false11 {D: Circuit} (hm: Monotone2 D) (hs: earlierBinary 11 D)
    (ho: D.output < 11 + D.size) (rep: Group4.Sized.represents atSample11 dropTargetWord D) :
    ∀ v ∈ (toOrdered 11 D hm hs).input,
      (toOrdered 11 D hm hs).value {v} ⟨D.output,ho⟩ = false:= by
  intro v hv
  have hv11:= raw_iff11.mp hv
  by_cases hr: v.val < 5
  · let r: Fin 5:= ⟨v.val,hr⟩
    have hv_eq: v = inputLift D (Fin.castAdd 6 r):= Fin.ext rfl
    obtain ⟨c,hzero⟩:= row5_has_zero r
    by_contra hne
    have hon: (toOrdered 11 D hm hs).value {v} ⟨D.output,ho⟩ = true:= by
      cases h: (toOrdered 11 D hm hs).value {v} ⟨D.output,ho⟩
      · exact False.elim (hne h)
      · rfl
    have hpair:= (toOrdered 11 D hm hs).value_mono
      (by intro x hx; simp only [mem_singleton] at hx; rw [hx,hv_eq]; simp :
        ({v}: Finset (Wire 11 D)) ⊆ {inputLift D (Fin.castAdd 6 r),inputLift D (Fin.natAdd 5 c)})
      ⟨D.output,ho⟩ hon
    rw [output_on_pair11 hm hs ho rep r c,hzero] at hpair
    exact Bool.false_ne_true hpair
  · let c: Fin 6:= ⟨v.val - 5,by omega⟩
    have hv_eq: v = inputLift D (Fin.natAdd 5 c):= Fin.ext (by change v.val = 5 + (v.val - 5); omega)
    rw [hv_eq]
    change (D.wires (fromInputs 11 D {inputLift D (Fin.natAdd 5 c)})).getD D.output false = false
    rw [fromInputs11_col_sing,← Circuit.eval,rep (sample ⟨3,by decide⟩ c),dropBit_eq3 c]
theorem every_input11 {D: Circuit} (hm: Monotone2 D) (hs: earlierBinary 11 D)
    (ho: D.output < 11 + D.size) (rep: Group4.Sized.represents atSample11 dropTargetWord D)
    (w: ℕ) (small: w < 11) (wo: w ≠ D.output) :
    ∃ j < D.gates.length,w ∈ (gateAt D j).inputs:= by
  let O:= toOrdered 11 D hm hs
  let v: Wire 11 D:= ⟨w,by omega⟩
  let o: Wire 11 D:= ⟨D.output,ho⟩
  have ne: o ≠ v:= fun e => wo (congrArg Fin.val e).symm
  have one:= output_singleton_false11 hm hs ho rep
  by_contra! hn
  have no: ∀ t,v ∉ O.parents t:= by
    intro t hit
    have ht: ¬ t.val < 11:= by
      intro h
      rw [O.inputParents _ (raw_iff11.mpr h)] at hit
      simp at hit
    have hit': v.val ∈ (gateAt D (t.val - 11)).inputs:= by
      change v ∈ (if t.val < 11 then ∅
        else Finset.univ.filter (fun u: Wire 11 D => u.val ∈ (gateAt D (t.val - 11)).inputs)) at hit
      split at hit
      · simp at hit
      · simpa using hit
    have lim:= t.isLt
    change t.val < 11 + D.gates.length at lim
    exact hn _ (by omega) hit'
  have compare (a b: Wire 11 D) (h1: v = a): O.value {a,b} o = O.value {b} o:= by
    apply NoDeadWire.value_ignore O no _ o ne
    intro u hu
    have ux: u ≠ a:= fun eq => hu (eq.trans h1.symm)
    simp [ux]
  by_cases h: w < 5
  · let r: Fin 5:= ⟨w,h⟩
    obtain ⟨c,h1⟩:= row5_has_one r
    have e:= compare (inputLift D (Fin.castAdd 6 r)) (inputLift D (Fin.natAdd 5 c)) (Fin.ext rfl)
    rw [output_on_pair11 hm hs ho rep r c,h1,one _ (lifted_input11 (Fin.natAdd 5 c))] at e
    cases e
  · let c: Fin 6:= ⟨w - 5,by omega⟩
    obtain ⟨r,h1⟩:= col6_has_one c
    have e:= compare (inputLift D (Fin.natAdd 5 c)) (inputLift D (Fin.castAdd 6 r))
      (Fin.ext (by change w = 5 + (w - 5); omega))
    rw [Finset.pair_comm,output_on_pair11 hm hs ho rep r c,h1,
      one _ (lifted_input11 (Fin.castAdd 6 r))] at e
    cases e
def toSparse11 {D: Circuit} (hm: Monotone2 D) (hs: earlierBinary 11 D)
    (last: D.output + 1 = 11 + D.size)
    (used: ∀ w < 11 + D.size,w ≠ D.output →
      ∃ j < D.gates.length,w ∈ (gateAt D j).inputs)
    (rep: Group4.Sized.represents atSample11 dropTargetWord D) :
    (toOrdered 11 D hm hs).Sparse where
  output:= ⟨D.output,by omega⟩
  outputNoUsers:= by
    apply eq_empty_of_forall_notMem
    intro v hp
    have p:= (OrderedCircuit.mem_users _).mp hp
    have q:= (toOrdered 11 D hm hs).earlier p
    change D.output < v.val at q
    have w:= v.isLt
    omega
  everyWireUsed:= by
    intro v h
    have hne: v.val ≠ D.output:= fun eq => h (Fin.ext eq)
    obtain ⟨j,hj,hread⟩:= used v.val v.isLt hne
    let t: Wire 11 D:= ⟨11 + j,by simp [Circuit.size]; omega⟩
    apply card_pos.mpr
    refine ⟨t,(OrderedCircuit.mem_users _).mpr ?_⟩
    change v ∈ parents 11 D t
    simp [parents,actualGate,t,hread]
  singletonFalse:= output_singleton_false11 hm hs (by omega) rep
theorem projection11_agrees: ∀ (r: Fin 5) (c: Fin 6),
    Table (rowMap5 r) c = bitEdge r.val c.val:= by decide +kernel
set_option maxHeartbeats 800000 in
theorem lower {C: Circuit} (mono: Monotone2 C) (rep: Represents Table C): 18 ≤ C.size:= by
  obtain ⟨E,emono,erep,esz⟩:= dropRow3 mono rep
  obtain ⟨D,legal,answer,dsz,binary,last,minimal⟩:= normal11 emono erep
  have used: ∀ w < 11 + D.size,w ≠ D.output →
      ∃ j < D.gates.length,w ∈ (gateAt D j).inputs:= by
    refine NoDeadWire.all_used_of_minimal legal binary last
      (P:= Group4.Sized.represents atSample11 dropTargetWord) ?_ ?_ ?_
    · exact every_input11 legal binary (by omega) answer
    · intro F same p
      exact (same _ (by simp)).symm.trans (answer p)
    · intro F hm _ _ hF
      exact minimal F hm hF
  let S:= toSparse11 legal binary last used answer
  let K: Realization S:= {
    wire:= fun v => inputLift D v
    wire_input:= fun v => lifted_input11 v
    table_agreement:= by
      intro r c
      change (toOrdered 11 D legal binary).value
        {inputLift D (Fin.castAdd 6 r),inputLift D (Fin.natAdd 5 c)}
        ⟨D.output,by omega⟩ = true ↔ bitEdge r.val c.val = true
      rw [output_on_pair11 legal binary (by omega) answer r c,projection11_agrees]
  }
  have bound: ¬ S.excess ≤ 6:= fun h => Producer.noSmall K h (allProducerCases18 K h)
  have count:= S.excess_count (by omega: 0 < 11 + D.size)
  rw [raw_inputs_count11] at count
  omega
end Target
namespace Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def upperCircuit: Circuit:= ⟨[⟨.or,[6,0]⟩,⟨.or,[10,5]⟩,⟨.or,[1,11]⟩,⟨.and,[13,12]⟩,⟨.or,[2,15]⟩,⟨.or,[1,12]⟩,⟨.or,[9,4]⟩,⟨.or,[17,13]⟩,⟨.or,[18,14]⟩,⟨.or,[16,8]⟩,⟨.or,[7,16]⟩,⟨.and,[20,21]⟩,⟨.or,[18,22]⟩,⟨.and,[11,1]⟩,⟨.or,[25,24]⟩,⟨.and,[26,19]⟩,⟨.or,[27,23]⟩,⟨.or,[3,28]⟩],29⟩
set_option maxHeartbeats 0 in
theorem upper :
    ∃ C: Circuit,Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 18 ∧
      PEqualNP.Represents.Represents
        (fun (i: Fin 6) (j: Fin 6) => Nat.testBit 12180233114 (6 * i.val + j.val)) C:= by
  refine ⟨upperCircuit,?_,by decide +kernel,by decide,by decide +kernel⟩
  intro g hg
  simp only [upperCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end Witness
end PEqualNP.Outside.V_meta_124399__k18
theorem PEqualNP.Outside.V_meta_124399__k18 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12180233114 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12180233114 (6 * i.val + j.val)) C →
  18 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_124399__k18.Witness.upper,(fun _ mono _ rep => PEqualNP.Outside.V_meta_124399__k18.Target.lower mono rep)⟩
