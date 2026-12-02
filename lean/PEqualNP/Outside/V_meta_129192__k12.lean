import PEqualNP.Defs

-- Search engine adapted from open-goat/pequalnp-proofs V_meta_128516__k10.

namespace PEqualNP.Outside.V_meta_129192__k12

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

theorem bits_gate (f : Bool → Bool → Bool) (hf : ∀ x y, f x y = (x && y))
    (x y c : Bool) (h : f x c ≠ f y c) : f y c = y := by
  cases x <;> cases y <;> cases c <;> simp_all

theorem ops_left_sign {a b z : W} (hz : z ∈ basicOps a b) : ∃ flip : Bool,
    ∀ i : Fin 128, ¬ differs i b → differs i z →
      z.getLsbD i.val = Bool.xor (a.getLsbD i.val) flip := by
  have bounds (i : Fin 128) : (128 + i.val < 256) ∧ (i.val < 256) := by omega
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · refine ⟨false, fun i hb hd => ?_⟩
    simp only [differs, not_not] at hb
    simp only [differs, BitVec.getLsbD_and, hb] at hd
    simp only [BitVec.getLsbD_and, Bool.xor_false]
    exact bits_gate _ (fun _ _ => rfl) _ _ _ hd
  · refine ⟨false, fun i hb hd => ?_⟩
    simp only [differs, not_not] at hb
    simp only [differs, BitVec.getLsbD_or, hb] at hd
    simp only [BitVec.getLsbD_or, Bool.xor_false]
    apply (show ∀ x y c : Bool, (x || c) ≠ (y || c) → (y || c) = y by decide) _ _ _ hd
  · refine ⟨false, fun i hb hd => ?_⟩
    simp only [differs, not_not] at hb
    simp only [differs, BitVec.getLsbD_and, BitVec.getLsbD_not,
      (bounds i).1, (bounds i).2, decide_true, Bool.true_and, hb] at hd
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, (bounds i).2, decide_true,
      Bool.true_and, Bool.xor_false]
    exact bits_gate _ (fun _ _ => rfl) _ _ _ hd
  · refine ⟨true, fun i hb hd => ?_⟩
    simp only [differs, not_not] at hb
    simp only [differs, BitVec.getLsbD_and, BitVec.getLsbD_not,
      (bounds i).1, (bounds i).2, decide_true, Bool.true_and, hb] at hd
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, (bounds i).2, decide_true, Bool.true_and]
    apply (show ∀ x y c : Bool, (c && !x) ≠ (c && !y) →
      (c && !y) = Bool.xor y true by decide) _ _ _ hd

def twist (i j : Fin 128) (s : Finset W) : Prop :=
  ∃ w ∈ s, differs i w ∧ differs j w ∧ w.getLsbD i.val ≠ w.getLsbD j.val ∧
    ∀ v ∈ s, v ≠ w → ¬differs i v ∧ ¬differs j v

theorem no_twist {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) {s : Finset W}
    (h : live basicOps g n s) (hc : s.card = n + 1) (i j : Fin 128) : ¬twist i j s := by
  have hd : ∀ t, differs t g := by rcases hg with rfl | rfl <;> simp only [differs] <;> decide +kernel
  have di := hd i
  have dj := hd j
  induction n generalizing s with
  | zero =>
    change s = {g} at h
    subst s
    rintro ⟨w, hw, _, _, bad, _⟩
    rw [Finset.mem_singleton.mp hw] at bad
    have stable : ∀ p q : Fin 128, g.getLsbD p.val = g.getLsbD q.val := by
      rcases hg with rfl | rfl <;> decide +kernel
    exact bad (stable i j)
  | succ n ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hn, r, rfl, tail⟩
    · have small := live_card skip
      omega
    have haR : a ∉ r := by
      intro hh
      have hin : a ∈ insert b r := Finset.mem_insert_of_mem hh
      have hsize := Finset.card_insert_le b r
      rw [Finset.insert_eq_of_mem hin] at hc
      have ht := live_card tail
      rw [Finset.card_insert_of_notMem (fun hmem => hn (by simp [hmem]))] at ht
      omega
    have hbR : b ∉ r := by
      intro hh
      rw [Finset.insert_eq_of_mem hh] at hc
      have hsize := Finset.card_insert_le a r
      have ht := live_card tail
      rw [Finset.card_insert_of_notMem (fun hmem => hn (by simp [hmem]))] at ht
      omega
    have hzR : z ∉ r := fun hr => hn (by simp [hr])
    have hrc : (insert z r).card = n + 1 := by
      rw [Finset.card_insert_of_notMem hzR]
      rw [Finset.card_insert_of_notMem (show a ∉ insert b r by simp [hab, haR]),
        Finset.card_insert_of_notMem hbR] at hc
      omega
    have transport {x y : W} (hop : z ∈ basicOps x y)
        (hx : x ∉ r) (hy : x ≠ y) (wi : differs i x) (wj : differs j x)
        (sgn : x.getLsbD i.val ≠ x.getLsbD j.val)
        (other : ∀ w ∈ insert x (insert y r), w ≠ x → ¬differs i w ∧ ¬differs j w) :
        twist i j (insert z r) := by
      have hr : ∀ w ∈ r, ¬differs i w ∧ ¬differs j w := fun w hw =>
        other w (by simp [hw]) (fun eq => hx (eq ▸ hw))
      have oy := other y (by simp) hy.symm
      have zi : differs i z := by
        obtain ⟨w, hw, hd⟩ := live_separates (differs i) di (ops_differs i) tail
        rcases Finset.mem_insert.mp hw with eq | hrw
        · exact eq ▸ hd
        · exact ((hr w hrw).1 hd).elim
      have zj : differs j z := by
        obtain ⟨w, hw, hd⟩ := live_separates (differs j) dj (ops_differs j) tail
        rcases Finset.mem_insert.mp hw with eq | hrw
        · exact eq ▸ hd
        · exact ((hr w hrw).2 hd).elim
      obtain ⟨flip, uniform⟩ := ops_left_sign hop
      refine ⟨z, Finset.mem_insert_self _ _, zi, zj, ?_, fun w hw ne => hr w ((Finset.mem_insert.mp hw).resolve_left ne)⟩
      rw [uniform i oy.1 zi, uniform j oy.2 zj]
      cases flip <;> simpa using sgn
    intro bad
    apply ih tail hrc
    rcases bad with ⟨w, hw, wi, wj, sgn, other⟩
    rcases Finset.mem_insert.mp hw with eq | hw
    · subst w
      exact transport hz haR hab wi wj sgn other
    rcases Finset.mem_insert.mp hw with eq | hw
    · subst w
      exact transport (ops_swap a b ▸ hz) hbR hab.symm wi wj sgn (by simpa [Finset.insert_comm b a] using other)
    · refine ⟨w, Finset.mem_insert_of_mem hw, wi, wj, sgn, ?_⟩
      intro v hv hvw
      rcases Finset.mem_insert.mp hv with eq | hv
      · have oa := other a (by simp) (fun eq => haR (eq ▸ hw))
        have ob := other b (by simp) (fun eq => hbR (eq ▸ hw))
        subst v
        exact ⟨fun hi => (ops_differs i a b z hz hi).elim oa.1 ob.1,
          fun hj => (ops_differs j a b z hz hj).elim oa.2 ob.2⟩
      · exact other v (by simp [hv]) hvw

def agree (w : W) (other : BitVec 128) : Bool :=
  let unique := sep w &&& ~~~other
  let chosen := unique &&& w.setWidth 128
  chosen == 0 || chosen == unique

def consistent (ws : List W) : Bool :=
  (singles ws).all fun (w, rest) => agree w (cuts rest)

theorem singles_perm {α : Type} {ws : List α} {a : α} {rest : List α}
    (h : (a, rest) ∈ singles ws) : ws.Perm (a :: rest) := by
  induction ws generalizing rest with
  | nil => simp [singles] at h
  | cons w ws ih =>
    simp only [singles, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨b, bs⟩, hb, he⟩
    · exact .refl _
    · rcases he with ⟨rfl, rfl⟩
      exact (List.Perm.cons w (ih hb)).trans (.swap _ _ _)

theorem consistent_live {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W)
    (hn : ws.Nodup) (hc : ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    consistent ws = true := by
  apply List.all_eq_true.mpr
  rintro ⟨w, rest⟩ hm
  have hp := singles_perm hm
  have unique (i : Fin 128) : (sep w &&& ~~~cuts rest).getLsbD i.val = true ↔
      differs i w ∧ ∀ u ∈ rest, ¬differs i u := by
    have hx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    have hs : (sep w).getLsbD i.val = true ↔ differs i w := by
      simp [sep, i.isLt, differs, Nat.add_comm, hx]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and,
      Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true (b := (cuts rest).getLsbD i.val),
      cuts_spec, hs, not_exists, not_and]
  have hnt := no_twist hg n h ((List.toFinset_card_of_nodup hn).trans hc)
  let u := sep w &&& ~~~cuts rest
  let selected := u &&& w.setWidth 128
  change (selected == 0 || selected == u) = true
  by_contra! no
  have hn' : (selected == 0 || selected == u) = false := Bool.eq_false_iff.mpr no
  have nz : selected ≠ 0 := by simpa using (Bool.or_eq_false_iff.mp hn').1
  have nu : selected ≠ u := by simpa using (Bool.or_eq_false_iff.mp hn').2
  have getDiff {a b : BitVec 128} (hne : a ≠ b) : ∃ i : Fin 128, a.getLsbD i.val ≠ b.getLsbD i.val := by
    by_contra! all
    apply hne
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [BitVec.getLsbD_eq_getElem hi] using all ⟨i, hi⟩
  obtain ⟨i, hi⟩ := getDiff nz
  obtain ⟨j, hj⟩ := getDiff nu
  simp only [selected, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, i.isLt, j.isLt,
    decide_true, Bool.true_and] at hi hj
  have hi' : u.getLsbD i.val = true ∧ w.getLsbD i.val = true := by simpa using hi
  have hj' : u.getLsbD j.val = true ∧ w.getLsbD j.val = false := by
    cases h1 : u.getLsbD j.val <;> cases h2 : w.getLsbD j.val <;> simp_all
  obtain ⟨di, ri⟩ := (unique i).mp hi'.1
  obtain ⟨dj, rj⟩ := (unique j).mp hj'.1
  apply hnt i j
  refine ⟨w, List.mem_toFinset.mpr (hp.mem_iff.mpr (by simp)), di, dj, by simp [hi'.2, hj'.2], ?_⟩
  intro a ha ne
  have har := (List.mem_cons.mp (hp.mem_iff.mp (List.mem_toFinset.mp ha))).resolve_left ne
  exact ⟨ri a har, rj a har⟩


def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def tryOut (next : ℕ → List W → Bool) (a b w : W)
    (extra : ℕ) (kept : List W) : Bool :=
  !(w == a || w == b) && next extra (w :: kept)

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && tryOut next a b w extra (r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && tryOut next a b w (extra - 1) (a :: r)) ||
                       ((v ||| sep b == -1) && tryOut next a b w (extra - 1) (b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && tryOut next a b w (extra - 2) (a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    ((if extra = 0 ∧ 3 < k + 1 then consistent ws else true) &&
      (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r))

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (fresh : z ∉ a :: b :: r) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  have ha : (z == a) = false := by simp [show z ≠ a from fun h => fresh (by simp [h])]
  have hb : (z == b) = false := by simp [show z ≠ b from fun h => fresh (by simp [h])]
  simp only [tryOut, ha, hb, Bool.or_false, Bool.not_false, Bool.true_and]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        have fresh : z ∉ a :: b :: r := by
          intro hmem
          apply hout
          exact List.mem_toFinset.mpr (perm.mem_iff.mpr hmem)
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop fresh hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      have hguard : (if extra = 0 ∧ 3 < k + 1 then consistent ws else true) = true := by
        split
        next hh => exact consistent_live hg (k + 1) ws hn (by omega) h
        next => rfl
      simp only [optimized, hguard, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩


abbrev Z := ℕ × ℕ

def st (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def bor (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
def band (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false y x
def bnot (x : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false x
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := rfl
theorem bor_eq (x y : Bool) : bor x y = (x || y) := by cases x <;> rfl
theorem band_eq (x y : Bool) : band x y = (x && y) := by cases x <;> rfl
theorem bnot_eq (x : Bool) : bnot x = !x := by cases x <;> rfl

def sepN (P x : ℕ) : ℕ := Nat.mod (Nat.xor (Nat.shiftRight x 128) x) P
def enc (w : W) : Z := (w.toNat, (sep w).toNat)
def cutsZ (zs : List Z) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun z _ ih => Nat.lor z.2 ih) zs
def isGoalZ (G M : ℕ) (zs : List Z) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun z t _ => List.rec (motive := fun _ => Bool) (bor (Nat.beq z.1 G) (Nat.beq z.1 M)) (fun _ _ _ => false) t) zs
def revApp (pre t : List Z) : List Z :=
  List.rec (motive := fun _ => List Z → List Z) (fun acc => acc) (fun x _ ih acc => ih (x :: acc)) pre t
def stL (l : List Z) (k : List Z → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (k []) (fun x t _ => k (x :: t)) l
def forceL (l : List Z) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun z _ ih k => st z.1 fun a => st z.2 fun b => ih (fun r => k ((a, b) :: r))) l
abbrev Z3 := Z × ℕ
def stripK (t : List Z3) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun p _ ih k => Prod.rec (motive := fun _ => Bool) (fun z _ => ih (fun r => k (z :: r))) p) t
def mkR (pre : List Z) (t : List Z3) (k : List Z → Bool) : Bool :=
  stripK t fun s => stL (revApp pre s) k
def sufFin (k : List Z3 → ℕ → Bool) (z : Z) (ts : List Z3) (c c' : ℕ) : Bool := k ((z, c) :: ts) c'
def sufStep (k : List Z3 → ℕ → Bool) (z : Z) (ts : List Z3) (c : ℕ) : Bool := st (Nat.lor z.2 c) (sufFin k z ts c)
def sufK (zs : List Z) : (List Z3 → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z3 → ℕ → Bool) → Bool) (fun k => k [] 0) (fun z _ ih k => ih (sufStep k z)) zs
def stepB (f : Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (ih : List Z → ℕ → Bool) (pre : List Z) (cp : ℕ)
    (zb : Z) (suf : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ih (zb :: pre) (Nat.lor zb.2 cp)) true (f zb pre t (Nat.lor cp suf))
def loopB (f : Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (pre : List Z) (cp : ℕ) : Bool :=
  List.rec (motive := fun _ => List Z → ℕ → Bool) (fun _ _ => false)
    (fun b t ih pre cp => Prod.rec (motive := fun _ => Bool) (stepB f t ih pre cp) b) t pre cp
def stepA (f : Z → Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (ih : List Z → ℕ → Bool) (pre : List Z) (cp : ℕ)
    (za : Z) (_suf : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ih (za :: pre) (Nat.lor za.2 cp)) true (loopB (f za) t pre cp)
def loopA (f : Z → Z → List Z → List Z3 → ℕ → Bool) (ws : List Z3) (pre : List Z) (cp : ℕ) : Bool :=
  List.rec (motive := fun _ => List Z → ℕ → Bool) (fun _ _ => false)
    (fun a t ih pre cp => Prod.rec (motive := fun _ => Bool) (stepA f t ih pre cp) a) ws pre cp
def tryOutZ (next : ℕ → List Z → Bool) (a b : Z) (w sw e : ℕ) (kept : List Z) : Bool :=
  Bool.rec (motive := fun _ => Bool) (next e ((w, sw) :: kept)) false (bor (Nat.beq w a.1) (Nat.beq w b.1))

def tryZ (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) (w : ℕ) : Bool :=
  st (sepN P w) fun sw => st (Nat.lor sw base) fun v =>
    bor (band (Nat.beq v M) (tryOutZ next a b w sw extra (r)))
      (bor (band (bnot (Nat.beq extra 0)) (st (Nat.sub extra 1) fun e =>
              bor (band (Nat.beq (Nat.lor v a.2) M) (tryOutZ next a b w sw e (a :: r)))
                  (band (Nat.beq (Nat.lor v b.2) M) (tryOutZ next a b w sw e (b :: r)))))
           (band (Nat.ble 2 extra) (band (Nat.beq (Nat.lor (Nat.lor v a.2) b.2) M)
              (st (Nat.sub extra 2) fun e => tryOutZ next a b w sw e (a :: b :: r)))))
def tryR (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) : Bool :=
  st (sepN P w) fun sw => st (Nat.lor sw base) fun v =>
    bor (band (Nat.beq v M) (mkR pre t fun r => tryOutZ next a b w sw extra (r)))
      (bor (band (bnot (Nat.beq extra 0)) (st (Nat.sub extra 1) fun e =>
              bor (band (Nat.beq (Nat.lor v a.2) M) (mkR pre t fun r => tryOutZ next a b w sw e (a :: r)))
                  (band (Nat.beq (Nat.lor v b.2) M) (mkR pre t fun r => tryOutZ next a b w sw e (b :: r)))))
           (band (Nat.ble 2 extra) (band (Nat.beq (Nat.lor (Nat.lor v a.2) b.2) M)
              (st (Nat.sub extra 2) fun e => mkR pre t fun r => tryOutZ next a b w sw e (a :: b :: r)))))
def dispB (P M F extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryZ P M extra next base a b r))
    (bor (st (Nat.lor a.1 b.1) (tryZ P M extra next base a b r))
      (bor (st (Nat.land a.1 (Nat.sub F b.1)) (tryZ P M extra next base a b r))
           (st (Nat.land b.1 (Nat.sub F a.1)) (tryZ P M extra next base a b r))))
def dispR (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryR P M extra next base a b pre t))
    (bor (st (Nat.lor a.1 b.1) (tryR P M extra next base a b pre t))
      (bor (st (Nat.land a.1 (Nat.sub F b.1)) (tryR P M extra next base a b pre t))
           (st (Nat.land b.1 (Nat.sub F a.1)) (tryR P M extra next base a b pre t))))
def dispH (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  Bool.rec (motive := fun _ => Bool) (dispR P M F extra next a b base pre t)
    (mkR pre t fun r => dispB P M F extra next base a b r) (Nat.ble 2 extra)
def dispZ (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (r : List Z) : Bool :=
  st (cutsZ r) fun base => dispB P M F extra next base a b r
def dispHf (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  dispH P M F extra next a b base pre t
def try0d (nx : List Z → Bool) (a b : Z) (w sw : ℕ) (r : List Z) : Bool := tryOutZ (fun _ => nx) a b w sw 0 r
def try0e (nx : List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (w sw : ℕ) : Bool := mkR pre t (try0d nx a b w sw)
def try0c (P : ℕ) (nx : List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) : Bool :=
  st (sepN P w) (try0e nx a b pre t w)
def disp0 (P M F : ℕ) (nx : List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (st (Nat.land b.1 (Nat.sub F a.1)) (try0c P nx a b pre t))
          (Nat.beq (Nat.lor (sepN P (Nat.land b.1 (Nat.sub F a.1))) base) M))
        true
        (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 (Nat.sub F b.1)) (try0c P nx a b pre t))
          (Nat.beq (Nat.lor (sepN P (Nat.land a.1 (Nat.sub F b.1))) base) M)))
      true
      (Bool.rec (motive := fun _ => Bool) false (st (Nat.lor a.1 b.1) (try0c P nx a b pre t))
        (Nat.beq (Nat.lor (sepN P (Nat.lor a.1 b.1)) base) M)))
    true
    (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 b.1) (try0c P nx a b pre t))
      (Nat.beq (Nat.lor (sepN P (Nat.land a.1 b.1)) base) M))
def fastK (P M F : ℕ) (nx : List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool := loopA (disp0 P M F nx) ts [] 0
def genK (P M F extra : ℕ) (next : ℕ → List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool :=
  loopA (dispHf P M F extra next) ts [] 0
def agreeZ (M : ℕ) (w : Z) (other : ℕ) : Bool :=
  st (Nat.land w.2 (Nat.sub M other)) fun unique =>
    st (Nat.land unique w.1) fun chosen => bor (Nat.beq chosen 0) (Nat.beq chosen unique)

def agreeLoop (M : ℕ) (ts : List Z3) (pre : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun (w, rest) _ ih cp => band (agreeZ M w (Nat.lor cp rest))
      (st (Nat.lor cp w.2) ih)) ts pre

def consistentZ (M : ℕ) (zs : List Z) : Bool := sufK zs (fun ts _ => agreeLoop M ts 0)

def zeroK (P M F j : ℕ) (nx : List Z → Bool) (ts : List Z3) (c : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (band (agreeLoop M ts 0) (fastK P M F nx ts c))
    (fastK P M F nx ts c) (Nat.ble j 2)


def optimizedZ (P M F G k : ℕ) : ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → List Z → Bool) (fun _ zs => isGoalZ G M zs)
    (fun j ih extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra ih)) (sufK zs (zeroK P M F j (ih 0)))
        (Nat.beq extra 0))
      true (isGoalZ G M zs)) k
def zipK (P : ℕ) (ws : List ℕ) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun w _ ih k => st w fun w' => st (sepN P w') fun s => ih (fun r => k ((w', s) :: r))) ws
def searchZ (n : ℕ) (inputs : List ℕ) : Bool :=
  st (Nat.pow 2 128) fun P => st (Nat.sub P 1) fun M => st (Nat.sub (Nat.pow 2 256) 1) fun F => st (Nat.mul M P) fun G =>
    zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => optimizedZ P M F G n e s)

theorem revApp_eq (pre t : List Z) : revApp pre t = pre.reverse ++ t := by
  induction pre generalizing t with
  | nil => rfl
  | cons x pre ih => show revApp pre (x :: t) = _; rw [ih]; simp

theorem stL_eq (l : List Z) (k : List Z → Bool) : stL l k = k l := by
  cases l <;> rfl

theorem forceL_eq (l : List Z) (k : List Z → Bool) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons z t ih =>
    show st z.1 (fun a => st z.2 fun b => forceL t (fun r => k ((a, b) :: r))) = _
    rw [st_eq, st_eq, ih]

def triples : List Z → List Z3
  | [] => []
  | z :: t => (z, cutsZ t) :: triples t

theorem strip_triples (t : List Z) : (triples t).map Prod.fst = t := by
  induction t with
  | nil => rfl
  | cons z t ih => simp [triples, ih]

theorem stripK_eq (t : List Z3) (k : List Z → Bool) : stripK t k = k (t.map Prod.fst) := by
  induction t generalizing k with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨z, c⟩ := p
    show stripK t (fun r => k (z :: r)) = _
    rw [ih]; rfl

theorem mkR_eq (pre : List Z) (t : List Z3) (k : List Z → Bool) :
    mkR pre t k = k (pre.reverse ++ t.map Prod.fst) := by
  unfold mkR
  rw [stripK_eq, stL_eq, revApp_eq]

theorem rec_or (x y : Bool) : Bool.rec (motive := fun _ => Bool) y true x = (x || y) := by cases x <;> rfl
theorem rec_and (x y : Bool) : Bool.rec (motive := fun _ => Bool) false y x = (x && y) := by cases x <;> rfl

theorem sufK_eq (zs : List Z) (k : List Z3 → ℕ → Bool) : sufK zs k = k (triples zs) (cutsZ zs) := by
  induction zs generalizing k with
  | nil => rfl
  | cons z t ih =>
    show sufK t (sufStep k z) = _
    rw [ih]; rfl

theorem cutsZ_append (x y : List Z) : cutsZ (x ++ y) = Nat.lor (cutsZ x) (cutsZ y) := by
  induction x with
  | nil => show cutsZ y = Nat.lor 0 (cutsZ y); simp
  | cons z t ih =>
    show Nat.lor z.2 (cutsZ (t ++ y)) = Nat.lor (Nat.lor z.2 (cutsZ t)) (cutsZ y)
    rw [ih]; exact (Nat.lor_assoc _ _ _).symm

theorem cutsZ_reverse (x : List Z) : cutsZ x.reverse = cutsZ x := by
  induction x with
  | nil => rfl
  | cons z t ih =>
    rw [List.reverse_cons, cutsZ_append, ih]
    show Nat.lor (cutsZ t) (Nat.lor z.2 0) = Nat.lor z.2 (cutsZ t)
    rw [show Nat.lor z.2 0 = z.2 from Nat.or_zero _]; exact Nat.lor_comm _ _

theorem loopB_eq (f : Z → List Z → List Z3 → ℕ → Bool) (g : Z → ℕ → List Z → Bool)
    (hf : ∀ b pre t base, f b pre t base = g b base (pre.reverse ++ t.map Prod.fst)) (t pre : List Z) :
    loopB f (triples t) pre (cutsZ pre) =
      (singles t).any (fun p => g p.1 (cutsZ (pre.reverse ++ p.2)) (pre.reverse ++ p.2)) := by
  induction t generalizing pre with
  | nil => rfl
  | cons b t ih =>
    show Bool.rec (motive := fun _ => Bool) (loopB f (triples t) (b :: pre) (Nat.lor b.2 (cutsZ pre))) true
      (f b pre (triples t) (Nat.lor (cutsZ pre) (cutsZ t))) = _
    rw [rec_or, hf, strip_triples, show Nat.lor b.2 (cutsZ pre) = cutsZ (b :: pre) from rfl, ih,
      ← cutsZ_reverse pre, ← cutsZ_append]
    simp [singles, List.any_map, Function.comp_def]

theorem loopA_eq (f : Z → Z → List Z → List Z3 → ℕ → Bool) (g : Z → Z → ℕ → List Z → Bool)
    (hf : ∀ a b pre t base, f a b pre t base = g a b base (pre.reverse ++ t.map Prod.fst)) (ws pre : List Z) :
    loopA f (triples ws) pre (cutsZ pre) =
      (pairs ws).any (fun p => g p.1 p.2.1 (cutsZ (pre.reverse ++ p.2.2)) (pre.reverse ++ p.2.2)) := by
  induction ws generalizing pre with
  | nil => rfl
  | cons a t ih =>
    show Bool.rec (motive := fun _ => Bool) (loopA f (triples t) (a :: pre) (Nat.lor a.2 (cutsZ pre))) true
      (loopB (f a) (triples t) pre (cutsZ pre)) = _
    rw [rec_or, loopB_eq (f a) (g a) (hf a), show Nat.lor a.2 (cutsZ pre) = cutsZ (a :: pre) from rfl, ih]
    simp [pairs, List.any_map, List.any_append, Function.comp_def]

theorem tryR_eq (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) :
    tryR P M extra next base a b pre t w = tryZ P M extra next base a b (pre.reverse ++ t.map Prod.fst) w := by
  unfold tryR tryZ
  simp only [mkR_eq]

theorem dispR_eq (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    dispR P M F extra next a b base pre t = dispB P M F extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold dispR dispB
  simp only [st_eq, tryR_eq]

theorem dispH_eq (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    dispH P M F extra next a b base pre t = dispB P M F extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold dispH
  cases Nat.ble 2 extra with
  | false => exact dispR_eq P M F extra next a b base pre t
  | true => exact mkR_eq pre t _

theorem tryZ_zero (P M : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) (w : ℕ) :
    tryZ P M 0 next base a b r w = (Nat.beq (Nat.lor (sepN P w) base) M && tryOutZ next a b w (sepN P w) 0 r) := by
  unfold tryZ
  simp only [st_eq, bor_eq, band_eq, bnot_eq]
  simp [show Nat.ble 2 0 = false from rfl]

theorem disp0_eq (P M F : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) :
    disp0 P M F (next 0) a b pre t base = dispB P M F 0 next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold disp0 dispB try0c try0e try0d
  simp only [st_eq, rec_or, rec_and, bor_eq, mkR_eq, tryZ_zero, tryOutZ]

theorem agreeLoop_eq (M : ℕ) (zs pre : List Z) :
    agreeLoop M (triples zs) (cutsZ pre) = (singles zs).all (fun p =>
      agreeZ M p.1 (cutsZ (pre.reverse ++ p.2))) := by
  induction zs generalizing pre with
  | nil => rfl
  | cons w t ih =>
    show band (agreeZ M w (Nat.lor (cutsZ pre) (cutsZ t)))
      (st (Nat.lor (cutsZ pre) w.2) (agreeLoop M (triples t))) = _
    have comm : Nat.lor (cutsZ pre) w.2 = Nat.lor w.2 (cutsZ pre) := Nat.lor_comm _ _
    rw [band_eq, st_eq, comm,
      show Nat.lor w.2 (cutsZ pre) = cutsZ (w :: pre) from rfl, ih,
      ← cutsZ_reverse pre, ← cutsZ_append]
    simp [singles, List.all_map, Function.comp_def]


theorem optimizedZ_succ (P M F G k extra : ℕ) (zs : List Z) :
    optimizedZ P M F G (k + 1) extra zs =
      (isGoalZ G M zs || ((if extra = 0 ∧ 3 < k + 1 then consistentZ M zs else true) &&
        (pairs zs).any (fun p => dispZ P M F extra (optimizedZ P M F G k) p.1 p.2.1 p.2.2))) := by
  show Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra (optimizedZ P M F G k)))
        (sufK zs (zeroK P M F k (optimizedZ P M F G k 0))) (Nat.beq extra 0))
      true (isGoalZ G M zs) = _
  rw [rec_or]
  congr 1
  cases he : Nat.beq extra 0 with
  | true =>
    have e0 : extra = 0 := Nat.eq_of_beq_eq_true he
    subst e0
    show sufK zs (zeroK P M F k (optimizedZ P M F G k 0)) = _
    have h := loopA_eq (disp0 P M F (optimizedZ P M F G k 0))
      (fun a b base r => dispB P M F 0 (optimizedZ P M F G k) base a b r)
      (fun a b pre t base => disp0_eq P M F _ a b pre t base) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    unfold zeroK fastK consistentZ
    simp only [sufK_eq, h, dispZ, st_eq, true_and]
    cases hh : Nat.ble k 2 with
    | false =>
      have hlarge : 3 < k + 1 := by
        by_contra! hsmall
        have yes : Nat.ble k 2 = true := by simp [Nat.ble_eq, show k ≤ 2 by omega]
        simp [yes] at hh
      simp [hlarge, band_eq]
    | true =>
      have hsmall : ¬3 < k + 1 := by have := Nat.le_of_ble_eq_true hh; omega
      simp [hsmall]
  | false =>
    have e0 : extra ≠ 0 := by intro eq; simp [eq] at he
    show sufK zs (genK P M F extra (optimizedZ P M F G k)) = _
    rw [sufK_eq]
    have h := loopA_eq (dispHf P M F extra (optimizedZ P M F G k))
      (fun a b base r => dispB P M F extra (optimizedZ P M F G k) base a b r)
      (fun a b pre t base => dispH_eq P M F extra _ a b base pre t) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    show loopA (dispHf P M F extra (optimizedZ P M F G k)) (triples zs) [] 0 = _
    rw [h]
    simp [dispZ, st_eq, e0]

theorem singles_map {α β : Type} (g : α → β) (l : List α) :
    singles (l.map g) = (singles l).map (fun p => (g p.1, p.2.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [singles, ih, Function.comp_def]

theorem pairs_map {α β : Type} (g : α → β) (l : List α) :
    pairs (l.map g) = (pairs l).map (fun p => (g p.1, g p.2.1, p.2.2.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [pairs, ih, singles_map, Function.comp_def]

theorem sepN_enc (w : W) : sepN (2 ^ 128) w.toNat = (sep w).toNat := by
  show ((w.toNat >>> 128) ^^^ w.toNat) % 2 ^ 128 = _
  rw [Nat.xor_mod_two_pow]
  simp [sep]

theorem cutsZ_enc (ws : List W) : cutsZ (ws.map enc) = (cuts ws).toNat := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    show Nat.lor (sep w).toNat (cutsZ (t.map enc)) = _
    rw [ih]; simp [cuts]

theorem agreeZ_enc (w : W) (r : List W) :
    agreeZ (2 ^ 128 - 1) (enc w) (cutsZ (r.map enc)) = agree w (cuts r) := by
  have hc := cutsZ_enc r
  have hn : Nat.sub (2 ^ 128 - 1) (cuts r).toNat = (~~~cuts r).toNat := by simp
  rw [hc]
  unfold agreeZ agree
  simp only [st_eq, bor_eq, enc, hn]
  have hu : Nat.land (sep w).toNat (~~~cuts r).toNat = (sep w &&& ~~~cuts r).toNat := by simp
  rw [hu]
  have he (u : BitVec 128) : Nat.land u.toNat w.toNat = (u &&& w.setWidth 128).toNat := by
    have hm : (u.toNat &&& w.toNat) % 2 ^ 128 = (u.toNat % 2 ^ 128) &&& (w.toNat % 2 ^ 128) :=
      Nat.and_mod_two_pow
    simp only [Nat.mod_eq_of_lt u.isLt, BitVec.toNat_and, BitVec.toNat_setWidth] at hm ⊢
    rw [← hm]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.and_le_left ..) u.isLt)).symm
  rw [he]
  have cmp (a b : BitVec 128) : Nat.beq a.toNat b.toNat = (a == b) := by
    rw [Bool.eq_iff_iff]
    simp [← BitVec.toNat_inj]
  rw [show (0 : ℕ) = (0 : BitVec 128).toNat from rfl, cmp, cmp]

theorem consistentZ_enc (ws : List W) : consistentZ (2 ^ 128 - 1) (ws.map enc) = consistent ws := by
  unfold consistentZ consistent
  rw [sufK_eq, show (0 : ℕ) = cutsZ [] from rfl, agreeLoop_eq]
  simp only [singles_map, List.all_map, Function.comp_def, List.reverse_nil, List.nil_append]
  apply congrArg (fun f => List.all (singles ws) f)
  funext p
  rcases p with ⟨a, r⟩
  exact agreeZ_enc a r


theorem beq_full (x : BitVec 128) : Nat.beq x.toNat (2 ^ 128 - 1) = (x == -1) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem beq_word (x y : W) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem isGoalZ_enc (ws : List W) :
    isGoalZ goal.toNat (~~~goal).toNat (ws.map enc) = (ws == [goal] || ws == [~~~goal]) := by
  cases ws with
  | nil => rfl
  | cons w t =>
    cases t with
    | nil =>
      show bor (Nat.beq w.toNat goal.toNat) (Nat.beq w.toNat (~~~goal).toNat) = _
      rw [bor_eq, beq_word, beq_word]; simp
    | cons u t => simp [isGoalZ]

theorem sameZ_enc (w a : W) : Nat.beq w.toNat (enc a).1 = (w == a) := by
  apply Bool.eq_iff_iff.mpr
  simp [enc, BitVec.toNat_inj]

theorem tryZ_enc (extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b w : W) (r : List W) :
    tryZ (2 ^ 128) (2 ^ 128 - 1) extra nextN (cuts r).toNat (enc a) (enc b) (r.map enc) w.toNat =
      (((sep w ||| cuts r == -1) && tryOut next a b w extra (r)) ||
      ((extra != 0) && (((sep w ||| cuts r ||| sep a == -1) && tryOut next a b w (extra - 1) (a :: r)) ||
                         ((sep w ||| cuts r ||| sep b == -1) && tryOut next a b w (extra - 1) (b :: r)))) ||
      ((extra ≥ 2) && (sep w ||| cuts r ||| sep a ||| sep b == -1) && tryOut next a b w (extra - 2) (a :: b :: r))) := by
  have e1 : ((w.toNat, (sep w).toNat) :: r.map enc) = (w :: r).map enc := rfl
  have e2 : ((w.toNat, (sep w).toNat) :: enc a :: r.map enc) = (w :: a :: r).map enc := rfl
  have e3 : ((w.toNat, (sep w).toNat) :: enc b :: r.map enc) = (w :: b :: r).map enc := rfl
  have e4 : ((w.toNat, (sep w).toNat) :: enc a :: enc b :: r.map enc) = (w :: a :: b :: r).map enc := rfl
  have o1 : Nat.lor (sep w).toNat (cuts r).toNat = (sep w ||| cuts r).toNat := by simp
  have o2 : Nat.lor (sep w ||| cuts r).toNat (enc a).2 = (sep w ||| cuts r ||| sep a).toNat := by simp [enc]
  have o3 : Nat.lor (sep w ||| cuts r).toNat (enc b).2 = (sep w ||| cuts r ||| sep b).toNat := by simp [enc]
  have o4 : Nat.lor (sep w ||| cuts r ||| sep a).toNat (enc b).2 = (sep w ||| cuts r ||| sep a ||| sep b).toNat := by simp [enc]
  unfold tryZ tryOutZ tryOut
  simp only [st_eq, bor_eq, band_eq, bnot_eq, sameZ_enc]
  have red (x y : Bool) : Bool.rec (motive := fun _ => Bool) x false y = (!y && x) := by cases y <;> rfl
  simp only [red]
  rw [sepN_enc, o1, o2, o3, o4, e1, e2, e3, e4, hn, hn, hn, hn, beq_full, beq_full, beq_full, beq_full]
  have hb : ∀ m : ℕ, Nat.beq (m + 1) 0 = false := fun _ => rfl
  have hl1 : Nat.ble 2 1 = false := rfl
  have hl2 : ∀ m : ℕ, Nat.ble 2 (m + 1 + 1) = true := fun m => by simp [Nat.ble_eq]
  cases extra with
  | zero => simp
  | succ m => cases m <;> simp [hb, hl1, hl2, Bool.or_assoc]

theorem dispZ_enc (extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b : W) (r : List W) :
    dispZ (2 ^ 128) (2 ^ 128 - 1) (2 ^ 256 - 1) extra nextN (enc a) (enc b) (r.map enc) = dispatch extra next a b r := by
  have a1 : Nat.land (enc a).1 (enc b).1 = (a &&& b).toNat := by simp [enc]
  have a2 : Nat.lor (enc a).1 (enc b).1 = (a ||| b).toNat := by simp [enc]
  have a3 : Nat.land (enc a).1 (Nat.sub (2 ^ 256 - 1) (enc b).1) = (a &&& ~~~b).toNat := by simp [enc]
  have a4 : Nat.land (enc b).1 (Nat.sub (2 ^ 256 - 1) (enc a).1) = (b &&& ~~~a).toNat := by simp [enc]
  unfold dispZ dispB
  simp only [st_eq, bor_eq]
  rw [cutsZ_enc, a1, a2, a3, a4, tryZ_enc extra nextN next hn, tryZ_enc extra nextN next hn,
    tryZ_enc extra nextN next hn, tryZ_enc extra nextN next hn]
  simp [dispatch, ops, Bool.or_assoc, BitVec.or_comm]

theorem optimizedZ_enc (k : ℕ) : ∀ (extra : ℕ) (ws : List W),
    optimizedZ (2 ^ 128) (2 ^ 128 - 1) (2 ^ 256 - 1) goal.toNat k extra (ws.map enc) = optimized k extra ws := by
  have gm : (2 ^ 128 - 1 : ℕ) = (~~~goal).toNat := by decide +kernel
  induction k with
  | zero =>
    intro extra ws
    show isGoalZ goal.toNat (2 ^ 128 - 1) (ws.map enc) = _
    rw [gm, isGoalZ_enc]; simp [optimized]
  | succ k ih =>
    intro extra ws
    rw [optimizedZ_succ, gm, isGoalZ_enc, pairs_map, List.any_map, ← gm]
    simp only [optimized, consistentZ_enc]
    congr 1
    congr 1
    apply congrArg (fun f => List.any (pairs ws) f)
    funext p
    obtain ⟨a, b, r⟩ := p
    simpa using dispZ_enc extra _ _ ih a b r

theorem zipK_eq (P : ℕ) (ws : List ℕ) (k : List Z → Bool) :
    zipK P ws k = k (ws.map fun w => (w, sepN P w)) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w t ih =>
    show st w (fun w' => st (sepN P w') fun s => zipK P t (fun r => k ((w', s) :: r))) = _
    rw [st_eq, st_eq, ih]; rfl

theorem searchZ_enc (n : ℕ) (inputs : List W) : searchZ n (inputs.map BitVec.toNat) = search n inputs := by
  have gm : (Nat.mul (Nat.sub (Nat.pow 2 128) 1) (Nat.pow 2 128)) = goal.toNat := by decide +kernel
  have hz : ((inputs.map BitVec.toNat).map fun w => (w, sepN (2 ^ 128) w)) = inputs.map enc := by
    rw [List.map_map]; apply List.map_congr_left; intro w _
    show (w.toNat, sepN (2 ^ 128) w.toNat) = enc w
    rw [sepN_enc]; rfl
  unfold searchZ search
  simp only [st_eq]
  rw [zipK_eq, gm]
  show ((List.map (fun w => (w, sepN (2 ^ 128) w)) (List.map BitVec.toNat inputs)).sublists.any _) = _
  rw [hz, List.sublists_map, List.any_map]
  apply congrArg (fun f => List.any inputs.sublists f)
  funext s
  simp only [Function.comp, forceL_eq, List.length_map, cutsZ_enc]
  rw [show Nat.sub (Nat.pow 2 128) 1 = 2 ^ 128 - 1 from rfl, show Nat.sub (Nat.pow 2 256) 1 = 2 ^ 256 - 1 from rfl,
    show Nat.pow 2 128 = 2 ^ 128 from rfl, beq_full, optimizedZ_enc, Bool.and_assoc]

theorem search_of_fast (n : ℕ) (inputs : List W) (h : searchZ n (inputs.map BitVec.toNat) = false) :
    search n inputs = false := by
  rw [← searchZ_enc]; exact h

def cP : ℕ := Nat.pow 2 128
def cM : ℕ := Nat.sub cP 1
def cF : ℕ := Nat.sub (Nat.pow 2 256) 1
def cG : ℕ := Nat.mul cM cP

def eqL (x y : List Z) : Bool :=
  List.rec (motive := fun _ => List Z → Bool)
    (fun y => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) y)
    (fun a _ ih y => List.rec (motive := fun _ => Bool) false
      (fun b t _ => band (Nat.beq a.1 b.1) (band (Nat.beq a.2 b.2) (ih t))) y) x y
def lookup (e : ℕ) (zs : List Z) (memo : List (ℕ × List Z)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => bor (band (Nat.beq m.1 e) (eqL m.2 zs)) ih) memo
def optimizedM (P M F G : ℕ) (memo : List (ℕ × List Z)) (cut k : ℕ) : ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → List Z → Bool) (fun _ zs => isGoalZ G M zs)
    (fun j ih extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra ih)) (sufK zs (zeroK P M F j (ih 0)))
          (Nat.beq extra 0))
        true (isGoalZ G M zs))
      false (band (Nat.beq j cut) (lookup extra zs memo))) k
def zipMemo (P : ℕ) (mw : List (ℕ × List ℕ)) : (List (ℕ × List Z) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (ℕ × List Z) → Bool) → Bool) (fun k => k [])
    (fun m _ ih k => st m.1 fun e => zipK P m.2 fun zs => ih (fun r => k ((e, zs) :: r))) mw
def anyRec (f : ℕ × List Z → Bool) (l : List (ℕ × List Z)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => bor (f m) ih) l
def runG (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ)) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    zipMemo P mw fun memo => zipMemo P group fun grp =>
      anyRec (fun m => optimizedM P M F G memo cut k m.1 m.2) grp
def runS (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    zipMemo P mw fun memo => zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => optimizedM P M F G memo cut n e s)
def zl (ws : List ℕ) : List Z := ws.map fun w => (w, sepN cP w)
def Dead (k e : ℕ) (ws : List ℕ) : Prop := optimizedZ cP cM cF cG k e (zl ws) = false

theorem eqL_eq : ∀ (x y : List Z), eqL x y = true → x = y := by
  intro x
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => rfl
    | cons b t => exact absurd (show false = true from h) (by decide)
  | cons a s ih =>
    intro y h
    cases y with
    | nil => exact absurd (show false = true from h) (by decide)
    | cons b t =>
      have h' : band (Nat.beq a.1 b.1) (band (Nat.beq a.2 b.2) (eqL s t)) = true := h
      rw [band_eq, band_eq] at h'
      simp only [Bool.and_eq_true] at h'
      obtain ⟨h1, h2, h3⟩ := h'
      rw [ih t h3, Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)]

theorem lookup_mem (e : ℕ) (zs : List Z) : ∀ memo : List (ℕ × List Z), lookup e zs memo = true → (e, zs) ∈ memo := by
  intro memo
  induction memo with
  | nil => intro h; exact absurd (show false = true from h) (by decide)
  | cons m t ih =>
    intro h
    have h' : bor (band (Nat.beq m.1 e) (eqL m.2 zs)) (lookup e zs t) = true := h
    rw [bor_eq, band_eq] at h'
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
    rcases h' with ⟨h1, h2⟩ | h3
    · have hme : m = (e, zs) := Prod.ext (Nat.eq_of_beq_eq_true h1) (eqL_eq _ _ h2)
      rw [hme]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h3)

theorem optimizedM_eq (P M F G : ℕ) (memo : List (ℕ × List Z)) (cut : ℕ)
    (hm : ∀ m ∈ memo, optimizedZ P M F G (cut + 1) m.1 m.2 = false) :
    ∀ (k e : ℕ) (zs : List Z), optimizedM P M F G memo cut k e zs = optimizedZ P M F G k e zs := by
  intro k
  induction k with
  | zero => intro e zs; rfl
  | succ j ih =>
    intro e zs
    have hfun : optimizedM P M F G memo cut j = optimizedZ P M F G j := funext fun e => funext fun zs => ih e zs
    show Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F e (optimizedM P M F G memo cut j)))
            (sufK zs (zeroK P M F j (optimizedM P M F G memo cut j 0))) (Nat.beq e 0))
          true (isGoalZ G M zs))
        false (band (Nat.beq j cut) (lookup e zs memo)) = optimizedZ P M F G (j + 1) e zs
    rw [hfun]
    cases hc : band (Nat.beq j cut) (lookup e zs memo) with
    | false => rfl
    | true =>
      rw [band_eq] at hc
      simp only [Bool.and_eq_true] at hc
      have hj := Nat.eq_of_beq_eq_true hc.1
      have hd := hm _ (lookup_mem e zs memo hc.2)
      subst hj
      exact hd.symm

theorem zipMemo_eq (P : ℕ) (mw : List (ℕ × List ℕ)) (k : List (ℕ × List Z) → Bool) :
    zipMemo P mw k = k (mw.map fun m => (m.1, m.2.map fun w => (w, sepN P w))) := by
  induction mw generalizing k with
  | nil => rfl
  | cons m t ih =>
    show st m.1 (fun e => zipK P m.2 fun zs => zipMemo P t (fun r => k ((e, zs) :: r))) = _
    rw [st_eq, zipK_eq, ih]; rfl

theorem anyRec_false (f : ℕ × List Z → Bool) : ∀ l : List (ℕ × List Z), anyRec f l = false → ∀ m ∈ l, f m = false := by
  intro l
  induction l with
  | nil => intro _ m hm; cases hm
  | cons a t ih =>
    intro h m hm
    have h' : bor (f a) (anyRec f t) = false := h
    rw [bor_eq] at h'
    simp only [Bool.or_eq_false_iff] at h'
    rcases List.mem_cons.mp hm with rfl | ht
    · exact h'.1
    · exact ih h'.2 m ht

theorem memo_dead (mw : List (ℕ × List ℕ)) (k : ℕ) (hm : ∀ m ∈ mw, Dead k m.1 m.2) :
    ∀ x ∈ (mw.map fun m => (m.1, m.2.map fun w => (w, sepN cP w))), optimizedZ cP cM cF cG k x.1 x.2 = false := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hm y hy

theorem dead_group (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ))
    (hm : ∀ m ∈ mw, Dead (cut + 1) m.1 m.2) (h : runG mw cut k group = false) : ∀ m ∈ group, Dead k m.1 m.2 := by
  unfold runG at h
  simp only [st_eq, zipMemo_eq] at h
  intro m hmem
  have hd := anyRec_false _ _ h (m.1, m.2.map fun w => (w, sepN cP w)) (List.mem_map.mpr ⟨m, hmem, rfl⟩)
  rw [optimizedM_eq _ _ _ _ _ _ (memo_dead mw (cut + 1) hm)] at hd
  exact hd

theorem searchZ_c (n : ℕ) (inputs : List ℕ) : searchZ n inputs = ((zl inputs).sublists.any fun s =>
    decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) cM && optimizedZ cP cM cF cG n (n + 1 - s.length) s)) := by
  unfold searchZ
  simp only [st_eq, zipK_eq, forceL_eq]
  rfl

theorem search_of_run (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ)
    (hm : ∀ m ∈ mw, Dead (cut + 1) m.1 m.2) (h : runS mw cut n inputs = false) : searchZ n inputs = false := by
  rw [searchZ_c]
  unfold runS at h
  simp only [st_eq, zipMemo_eq, zipK_eq, forceL_eq, optimizedM_eq _ _ _ _ _ _ (memo_dead mw (cut + 1) hm)] at h
  exact h

theorem all_nil {p : ℕ × List ℕ → Prop} : ∀ m ∈ ([] : List (ℕ × List ℕ)), p m := by
  intro m hm; cases hm

theorem all_append {p : ℕ × List ℕ → Prop} {l1 l2 : List (ℕ × List ℕ)} (h1 : ∀ m ∈ l1, p m) (h2 : ∀ m ∈ l2, p m) :
    ∀ m ∈ l1 ++ l2, p m := by
  intro m hm
  rcases List.mem_append.mp hm with h | h
  · exact h1 m h
  · exact h2 m h

def tbl : ℕ := 219628877600575436

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit tbl (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 9 inputs = false)
    (sample : ∀ k : Fin 256,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    9 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 256) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 9 inputs nd (lift low run)))

def rows : List W := [
  (0xc9ded89baef81ca1#64 ++ 0x2ccc4e5e525b3b6c#64 ++ 0xc896f8cc46d43ad1#64 ++ 0x2ccc061e565b3b6c#64 : BitVec 256),
  (0xa4bc830e0e4c400#64 ++ 0x35f0dad863602240#64 ++ 0x9f5f5f11cbece533#64 ++ 0x90f5f8faeb6d6e75#64 : BitVec 256),
  (0x3ee572f858b8ed9a#64 ++ 0xca50e5e87cfc3df0#64 ++ 0x5e0c31004828ec92#64 ++ 0xe0e07c7c3c70#64 : BitVec 256),
  (0x188ef8e8f854a198#64 ++ 0xbfa0ff107f803f80#64 ++ 0x72bcb0eefc533bde#64 ++ 0xff0aff057f92bf8a#64 : BitVec 256),
  (0x6603707de6a7e941#64 ++ 0x7fff90807fffc000#64 ++ 0xf2827cfde645a9cc#64 ++ 0x4fff00007fffd000#64 : BitVec 256),
  (0x8e6ffebfe3ecdcad#64 ++ 0x7ffffffff3602240#64 ++ 0x84694eb734bd002d#64 ++ 0x6fffffff80000000#64 : BitVec 256)]

def rowsN : List ℕ := [
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc9ded89baef81ca1 64) 0x2ccc4e5e525b3b6c) 64) 0xc896f8cc46d43ad1) 64) 0x2ccc061e565b3b6c,
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa4bc830e0e4c400 64) 0x35f0dad863602240) 64) 0x9f5f5f11cbece533) 64) 0x90f5f8faeb6d6e75,
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ee572f858b8ed9a 64) 0xca50e5e87cfc3df0) 64) 0x5e0c31004828ec92) 64) 0xe0e07c7c3c70,
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x188ef8e8f854a198 64) 0xbfa0ff107f803f80) 64) 0x72bcb0eefc533bde) 64) 0xff0aff057f92bf8a,
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6603707de6a7e941 64) 0x7fff90807fffc000) 64) 0xf2827cfde645a9cc) 64) 0x4fff00007fffd000,
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8e6ffebfe3ecdcad 64) 0x7ffffffff3602240) 64) 0x84694eb734bd002d) 64) 0x6fffffff80000000]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rows_nat : rows.map BitVec.toNat = rowsN := by decide +kernel

def wireWords : Array ℕ := #[0,
  0x84ac810a0e0040024c04a58424022408816580042c4201100c4001a42492a64,
  0xc9ded89baef81ca12ccc4e5e525b3b6cc896f8cc46d43ad12ccc061e565b3b6c,
  0xa4bc830e0e4c40035f0dad8636022409f5f5f11cbece53390f5f8faeb6d6e75,
  0x3ee572f858b8ed9aca50e5e87cfc3df05e0c31004828ec920000e0e07c7c3c70,
  0x188ef8e8f854a198bfa0ff107f803f8072bcb0eefc533bdeff0aff057f92bf8a,
  0x6603707de6a7e9417fff90807fffc000f2827cfde645a9cc4fff00007fffd000,
  0x8e6ffebfe3ecdcad7ffffffff360224084694eb734bd002d6fffffff80000000,
  0xcbdfd8bbeefcdca13dfcdede737b3b6cdfdfffddcffcfff3bcfdfefeff7f7f7d,
  0xc194108b0e1818a1080c0406101b192c4080a0cc04101ac02c08060414121108,
  0x20100204004c0001130908021200000174907118928c5229031f8e0a9244411,
  0x8c4509808b80c80084044485058396048043000400028900000000054583860,
  0xfffffafbfef8fdbbeedceffe7eff3ffcde9ef9cc4efcfed32ccce6fe7e7f3f7c,
  0xc11a8803a6401021248c0a160203020c8092c8cc06d412412ccc061e0203030c,
  0x362122605000e11ac210a1a02ca40490160801000828c4020000e0e028240410,
  0x88ed888a85000802c804e1052003b004094b0cc44503ad02c08060456123b08,
  0xd9def8fbfefcbdb9bfecff5e7fdb3fecfabef8eefed73bdfffceff1f7fdbbfee,
  0xc150001306a81c21004c004e005b006c880248000284000100c4001a00490064,
  0x100020605004a1189320b1002d80048032280022b803010ed302f90129808482,
  0x40025019a6a008012ccc0000525b0000c08278cc464428c00ccc0000565b1000,
  0xefdff8ffeefffde17fffdede7ffffb6cfa96fcfde6d5bbdd6fff061e7ffffb6c,
  0x89dc8882085814a000004e5e00003b6c08148000009012112000061e00002b6c,
  0x260120644007e140533390802da4c00032000431a001810c4333000029a4c000,
  0x884ed89ba2e81ca12ccc4e5e5240224080004884049400012ccc061e00000000,
  0xcffffebfeffcdcad7ffffffff37b3b6cccfffeff76fd3afd6fffffffd65b3b6c,
  0x419000000c10000000000000001b192c4896b04842403ad000000000565b3b6c,
  0x62126244104c00c5333b1a1a1200000046906333029002c4333f9e180000000,
  0xa41403040a0c4000050c0c8606020401e0c11004828e4120000e0e0686c2c70,
  0x3eeffaf8f8fced9afff0fff87ffc3ff0df5f7f11cbecedb390f5f8faff7d7e75,
  0xa8800a044000035a01a100300020081534e1183c4012190f5181a83014205,
  0x34a432c81818299aca0025201c9c1db040002000000008800000000014101000,
  0x80ac820e044800035a0da1063002200121c1000c84021129000f8006b002e00,
  0x1acff8f8f8f4e598bff0ffd87fe03fc0ffffffffffffffffffffffffffffffff,
  0x241001000a04400005000c8006000408d434f1103acc42100f500fa806d4075,
  0x108430c8181021988a0025001c801d8060a0a0ee34131acc6f0a07051492918a,
  0x2034030e0a4c00035f090806360000092025c11c244a10000f500006b6d4000,
  0x6e4bf87de6e7ed417fffdad87fffe240ffdf7ffdefededffdffff8fafffffe75,
  0x84888000040040000004a58000022400d5d030009a844339000f8fa80002e75,
  0x6400304d060329414a0f00001c9fc000608020ec240108cc4f0a000014929000,
  0xa4bc830e0e4c40035f0dad86360224084494e1100ac002100f5f8fa80000000,
  0x8e6ffebfe3ecdcad7ffffffff36022409f7f5fb7fffde53fffffffffeb6d6e75,
  0x1b161100cb40e512900000006b6d6e75,
  0x8424368f030818ad4a0f252790000000002000a63411000c6f0a070500000000,
  0x188470e85810a1988a00e5007c803d80520c3000480028920000e0007c103c00,
  0x3eeffaf8f8fced9afff0fff87ffc3ff07ebcb1eefc7bffdeff0affe57ffebffa,
  0x2661021000a84c02405000e8007c00700c0001000028c400000000e0006c0070,
  0xa8800a044000035a01a100300020020b080eeb453134cff0a1f050382838a,
  0x2601707840a0e9004a5080807cfc0000520030004000a880000000007c7c1000,
  0x7ee772fdfebfeddbfffff5e87ffffdf0fe8e7dfdee6dedde4fffe0e07ffffc70,
  0x18e402801818049a8000656800003df00c0c0100082844120000e0e000002c70,
  0x40020005a607004135af10000303c000a0824cfda645014c4fff00000383c000,
  0xe6572b840a8cc884a50e5e87060204004080000002800000000e0e000000000,
  0xbeeffefffbfcfdbffffffffffffc3ff0de6d7fb77cbdecbf6ffffffffc7c3c70,
  0x3080004018102112800000000c9c1db05a0431004800ec92000000007c7c3c70,
  0x800a8c07a344102535af1a178300020080614eb73495002d6fff1f1f80000000,
  0x27068e004a1003fa090007f800000728030ece44129cc4f0a00007f929000,
  0x7e8ff8fdfef7e9d9ffffff907fffff80f2befcfffe57bbdeffffff057fffff8a,
  0x188c88801850009880006f1000003f80003c800218121212b000ff0500002f8a,
  0x6601001506a34841405f0080007fc00080024c110204800000f50000006d4000,
  0x80ef8a8e04480883fa0ff1073002200002800a63411000c6f0aff0500000000,
  0x9eeffefffbfcfdbdffffffffffe03fc0f6fdfefffcff3bffffffffffff92bf8a,
  0x1080004018102110800000000c801d807294b048c8423bd2900000007f92bf8a,
  0x8661061703a85c25405f00ef8060004084414e1100ac002100f500fa80000000,
  0x603703de2a4c8017fff90807360000080004cb52405000c4fff000000000000,
  0xee6ffeffe7effded7fffffffffffe240f6eb7efff6fda9ed6fffffffffffd000,
  0x6000004004032140000000000c9fc00072823048c240a9c0000000007fffd000,
  0x886c8e82014814ac00006f7f800022400469020210b800212000ffff80000000,
  0x0,
  0x840401000a00400004040484040204008041000400020100000000040482860,
  0x3eeffaf8f8f8ed9aeed0eff87efc3ff0de1e79004aecec9300c4e0fa7e7d3e74,
  0xa8800a040000024800a10020002008012480002c4000100c4001a02010204,
  0x36a532e85818e99aca10a5a03cbc1db0560821000828cc820000e0e03c341410,
  0x80ac800a040000024804a104200220000141000404020100000000042002a00,
  0x18cef8f8f8f4a598bfe0ff587fc03fc0fabef8eefed73bdfffceff1f7fdbbfee,
  0x40001000a004000040004800400040880248000284000100c4001a00490064,
  0x108430e85814a1989b20b5003d801d8072a8a0eebc131bceff0aff053d92958a,
  0x24010a0a0000024c0000042400000800258004244200000c4000042490000,
  0x6e4bf87de6e7ed417fffdad87fffe240fa967cfde6c5a9dd4fff001a7ffffa64,
  0x84888000040040000004a580000224008140000008000110000001a00002a64,
  0x6601306d4607e9415b3f90803dbfc000728024fda40189cc4f3b00003db6d000,
  0x84ac810a0e0040024c04a5842402240800048000084000100c4001a00000000,
  0x8e6ffebfe3ecdcad7ffffffff36022408c7f5eb776fd203d6fffffffc2492a64,
  0x8161000424020100000000042492a64,
  0x862536af430cd8ad5b3fb5a7b1200000046906b73439002c6f3bffe580000000,
  0xac550b848b8cc800850c4c8707839605e0c31004828ec920000e0e07c7c3c70,
  0xfffffafbfefcfdbbfffcfffe7fff3ffcdfdfffddcffcfff3bcfdfefeff7f7f7d,
  0xc11a8803a644102135ac1a160303020c81d3cedd87d41361bcfd1e1e8303430d,
  0x342022401000211ac20021200c84049000000000000000000000000000000000,
  0x88ed8a8e85480803da0de1073003b00529cb0cccc503bd2bc08fe047f123f08,
  0xdbdff8fbfefcfdb9bffcffde7ffb3fecffffffffffffffffffffffffffffffff,
  0xc351001306a85c21005c00ce007b006c8d434f1103acc42100f500fa806d4075,
  0x1000204010002118820021000c800480202000223003000c4302010100808082,
  0x42035039e6a4c8013dfc9080737b0000d2827cddc644a9c00cfd00007f7f5000,
  0xefdff8ffeefffde17fffdede7ffffb6cffdffffdeffdfffffffffefeffffff7d,
  0x89dc8882085814a000004e5e00003b6c0d5d830009b85633b000fefe80002f7d,
  0x2400204400032140420300000c84c000200000202001000c4302000000808000,
  0x8a4fd8bbe2ecdca13dfcdede7360224084494e9504bc00212cfdfefe80000000,
  0xcffffebfeffcdcad7ffffffff37b3b6cdffffffffffdffffffffffffff7f7f7d,
  0x419000000c10000000000000001b192c5b96b148cb40ffd2900000007f7f7f7d,
  0x42026040100000c4203212180000000002000223001000c4302010100000000,
  0x84108808180880080004001018192040002000000008800000000014101000,
  0xfff572fb5eb8fdbbca5ce5ee7cff3dfc5e8cb1cc4c38fed22c08e6e47c7e3d78,
  0xc110000306001021000c00060003000c008080cc041012402c08060400020108,
  0x3e61627050a0e51ac250e1e86ce424d01e0c11004828e4120000e0e0686c2c70,
  0x8410880810008008000400100019004080a0cc04101ac02c08060414121108,
  0xd99ef8ebfe5cb9b9bfacff167f9b3fac72bcb0eefc533bdeff0aff057f92bf8a,
  0xc110000306081821000c0006001b002c00000000000000000000000000000000,
  0x180ae860f044a118b7a0fb106f802680323c1022f843211ed302f9016b80ae82,
  0x4000100906000801080c0000101b0000408020cc040008c00c08000014121000,
  0xe79770ffeebff9e17fff94867fffd92cf282fcfde655bbcc6fff06047fffd108,
  0x81940082081810a0000004060000192c00008000001012002000060400000108,
  0x26036074e0a7e14077f390806fe4c000b2025c31e245a10c43f700006bedc000,
  0x8004108b020818a1080c04061000000000000084041000002c08060400000000,
  0xcffffebfeffcdcad7ffffffff37b3b6cc4e9eeff34bd1aed6fffffff94121108,
  0x419000000c10000000000000001b192c4080a04800001ac00000000014121108,
  0xe6bee34e1e4c40c77f3fbf9e360224084694e3330ad002d43f7f9fb80000000,
  0x20100204000c0000010808020200000160801000828c4020000e0e028240410,
  0x3ee572f858bced9adb70f5e87dfc3df05f4d3711c928edb29031f8e0fd7c7c71,
  0x40000112010000100000001410611810001209031180081004001,
  0x3ce472d818b82d9aca4065685cdc3df048043000400028900000000054583860,
  0x2040048000112090002100000012080000880001029000f80029000400,
  0x1a8ff8e8f854e198bfb0ff907fa03f8077fdb7fffd7bfffeff3bffe5ffb6ff9b,
  0x2010000000040000010008000200000054107110128c420003100e080244011,
  0x188ef8c8b8502198ae806f105e803f8060b4b0ee74533adc6f0a07055692bb8a,
  0x20100204004c000113090802120000012000411800081000031000029244000,
  0x6603707de6a7e9417fff90807fffc000f7cb7ffdef6dedeedffff8e0ffffd411,
  0x5490300092844229000f8e080000411,
  0x6402705da6a329416ecf00005edfc000e08278ec664528cc4fce000056db9000,
  0x20100204004c000113090802120000004490611002800200031f8e080000000,
  0x8e6ffebfe3ecdcad7ffffffff360224097694fb7bdbdc52fffffffffa9244411,
  0x130001008900c5029000000029244411,
  0x8c6efe9fa3e81cad6ecf6f7fd2402240802048a63495000d6fce071f00000000,
  0xacfd8b8e8fccc803df0ded873783b60df5f7f11cbecedb390f5f8faff7d7e75,
  0x20b8820e044c00035b09a9023200200975b4f118becc52390f5f8faab254615,
  0x884508808100080080044005000390040043000400028900000000054103800,
  0x18cef8f8f8fcad98bfe0ff587fd83fe07abcb0eefc533bdeff0aff057fdabfea,
  0x40001000a80c00004000480058006008000000000000000000000000480060,
  0x100aa860f044a118b7a0bb102f80068032b880eebc53134eff0aff052b82878a,
  0x501800a00800084000005058000040003000400028800000000054581000,
  0x6ec770fdeebfedc17fffd4c87ffff960fa867cfde645a9dc4fff00007ffff860,
  0x8c4008008180480000044480000396008040000000000100000000000002860,
  0x66032065e607e14177bf90802fa7c000b2824cfda645814c4fff00002ba7c000,
  0x844509800a80c80084044485040204000000000000000000000000000000000,
  0x8eeffebfebfcdcad7ffffffff3783b60cc6d7eb774bd28bd6fffffffd4583860,
  0x80000008100000000000000018192048043000400028900000000054583860,
  0x862bae27e344d02d77bfbbb7a320020084694eb734bd002d6fffffff80000000,
  0xa4bc830e0e0c40024d0cad8626022409e1e59004aece41300c4e0fa6a6d2e74,
  0xf5b432cb1e1839bbca0c25261c9f1dbc4080a0cc04101ac02c08060414121108,
  0x188ef8e8f850a198ae80ef107e803f80529cb0cc4c503ad22c08e6047e123f08,
  0xfffffafbfefcfdbbfffcfffe7fff3ffcfebef9eefeffffdfffceffff7fffbffe,
  0xe771021306a85c23405c00ee007f007c8c02490002acc40100c400fa006d0074,
  0x40000112010000100000020200022b003010cd302190101808082,
  0x66037079e6a0e9016edc80807eff0000d28278cc4644a8c00ccc00007e7f1000,
  0xfffffafffefffdfbfffffffe7ffffffcfe9efdfdeefdffdf6fffe6fe7fffff7c,
  0x99fc8a82185814ba80006f7e00003ffc0c1c810008b856132000e6fe00002f7c,
  0x400070040112310000100c00020000431a001010c433300000180c000,
  0x8e6ffabbe2e8dca96edceffe726022408408488404bc00012ccce6fe00000000,
  0xfffffefffffcfdbfffffffffffff3ffcdeffffff7efdfeff6ffffffffe7f3f7c,
  0x719000401c102112800000000c9f1dbc5a96b1484a40fed2000000007e7f3f7c,
  0x404010400041123100181000000006106333001002c4333190180000000,
  0xcb5bc833e6e4d42135fcdade6363224c9fdfdfddcffcf773bcfdfefeeb6f6f7d,
  0xa41403040a4c4001170d0c8616020401f4d1711c928e5329031f8e0e96c6c71,
  0xa8800a040000024800a1002000200009080cc045012402c08060402020308,
  0xd99ef8ebfe54b1b9bfacff167f833f8cf2bef8eefed73bdfffceff1f7f93bf8e,
  0xc110000306001021000c00060003000c800248000284000100c4001a00010004,
  0x188470e85814a1989b20f5007d803d80722c3022f803299ed302f9017d90bc82,
  0x40020001a6000001248c000002030000808248cc064400400ccc000002030000,
  0xe71bf87fe6e7f9617fff9a967fffc20cf292fcfde6d5bbcd6fff061e7fffd30c,
  0x811888020040102000000a160000020c00108000009012012000061e0000030c,
  0x2601707c40a7e9405b7390807dfcc00072003431e001a98c433300007dfcd000,
  0x800a8803a2401021248c0a160200020080004884049400012ccc061e00000000,
  0xcf7ffebfe7ecdcad7ffffffff363224c84fbceff36fd126d6fffffff8203030c,
  0x4110000004000000000000000003000c0092804802401240000000000203030c,
  0xe6576bc41accc8c5b73f5e9f1602040046906333029002c4333f9e180000000,
  0x3e6bea70f0e4e51af7f0fbf86fe426d09f5f5f11cbece53390f5f8faeb6d6e75,
  0x84ac810a0e4040035e05a584340224089575e11c3c4213190f5181ac3496a65,
  0x100020605000a1188200a1002c80048012080000080000020000e00028000400,
  0x3eaffae8f854e19affb0ffb07fa43f9076bcb1eefc7bffdeff0affe57fb6bf9a,
  0x2621020000004002401000a000240010040001000028c400000000e000240010,
  0x88ed888a85400803da05e1053003b0060b4b0eef4533bdcff0a1f055792bb8a,
  0x260120604000e100421080802ca4000012000000000080000000000028240000,
  0x7623727df6a7e95bffffb1a07fffc490f68a7dfdee6dedce4fffe0e07fffd410,
  0x102002001000001a800021200000049004080100082844020000e0e000000410,
  0x4002501da6a708413def1000535bc000e0827cfde64529cc4fff000057dbd000,
  0x62122204000c0084210a1a02020000004080000002800000000e0e000000000,
  0xbe6ffefff3ecfdbfffffffffffe426d096694fb73cbdc42f6fffffffa8240410,
  0x3000004010002112800000000c840490120001000800c4020000000028240410,
  0x884edc9fa3ec1ca53def5e5fd340224080614eb73495002d6fff1f1f80000000,
  0xacfd8b8e8f4c4803df0ded873603b40dfdfffddcffcfff3bcfdfefeff7f7f7d,
  0x241003040a4c400117090c8216000409f4b4f118bacc52390f5f8faa96d4475,
  0x3eeffaf8f8f8ed9aeed0eff87efc3ff05e9cb1cc4c78fed22c08e6e47e7e3f78,
  0x3661227050a8ed1ac250a1e82cfc04f01e0801000828c4020000e0e0286c0470,
  0x25008a00000002c80000052000000408030cc444028c00c08000056121000,
  0x6e8ff8fdeef7e9c17fffde907ffffb00f296fcfde655bbdc6fff06047ffffb08,
  0x88c88800850008000004e1000003b0000148000001012102000060400002b08,
  0x6601207546a7e941537f90802dffc000b2024c31a205810c43f7000029edc000,
  0x80ed888a04000802c804e105200220000000084041000002c08060400000000,
  0x8eeffebfebfcdcad7ffffffff3603b40c4fdfeff74fd3afd6fffffffd6123b08,
  0x8000000810000000000000000019004094b04840403ad00000000056123b08,
  0x8661263743acdc2d537fb1efa160004084694e3330ad002d43f7f9fb80000000,
  0x84ac830e0e4840035e0da58634022409a1e5800cac4211390c4f81a6b492e64,
  0xd19430cb1e1839b98a0c25061c9b1dac60a0a0ee34131acc6f0a07051492918a,
  0x18c470f858b8ad988a40e5487cd83de05a0c3000480028920000e0007c583c60,
  0xc11a8803a644102135ac1a160303020ca0b2c8eeb6d7134dffce1f1f0383838e,
  0x40027079e6a4a9013fec90007fdb0000f28278ece64529cc4fce00007fdb9000,
  0xffdff8fffefffdf9ffffffde7fffffecfabefcfffed7bbdfffffff1f7fffffee,
  0x99dc8882185814b880006f5e00003fec083c800218921213b000ff1f00002fee,
  0x2601000400034040401300800024c00000000411000080000031000000244000,
  0x884ef8bbe2ec9ca93fecff5e73402240802848a63495000d6fceff1f00000000,
  0xdffffefffffcfdbdfffffffffffb3fecfefffefffeff3bffffffffffffdbbfee,
  0x519000401c102110800000000c9b1dac7a96b048ca423bd2900000007fdbbfee,
  0x621060401004004401300a1802000000441061100280020003100e080000000,
  0xcb5bc833e6ecdc2135fcdade637b226c9f5f5f11cbece53390f5f8faeb6d6e75,
  0xa0bc820e044c00035b0da9063202200175d1711c968e5329031f8e0eb246e11,
  0xfff572fb5eb8fdbbca5ce5ee7cff3dfcde0e79004aacec9300c4e0fa7c7d3c74,
  0x3ea572e85810e19aca10e5a07ca43d90560c31004828ec920000e0e07c343c10,
  0x4000001106a00801004c0000005b0000800248000204000000c4000000490000,
  0xe753707fe6affd617fff90ce7fffc06cfa827cfde6c5a9cd4fff001a7fffd064,
  0x81500002000814200000004e0000006c08000000008000010000001a00000064,
  0x2603706ce007e1407fb390807fa4c000728034fde441a9cc4f3b00007fb6d000,
  0x8040001302a81c21004c004e00400040800048000084000100c4001a00000000,
  0xcf7ffebfe7ecdcad7ffffffff37b226c8c6b4eb736bd002d6fffffff80490064,
  0x411000000400000000000000001b002c08020000020000000000000000490064,
  0xe2ffeace144c08c7fb3ffb1f3202200046906b73439002c6f3bffe580000000,
  0x1a4be870f0e4e518b7f0fbd86fe026c0bf7f5f33fbefe53fd3f7f9fbebedeef7,
  0xa4bc810a0e0440024d04ad8426022408d575f1143ece43100f500fac26d6a75,
  0x3ee572f858bced9adb70f5e87dfc3df07e2c3122f82bed9ed302f9e17dfcbcf2,
  0x2ee5529808b84c82485044e8507c39704c0431004028ec90000000e0547c3870,
  0x20604004a100132090002d80000032000020a001010c4302000029808000,
  0x7603707df6a7e959ffffb1807fffc480f2aa7cfffe47a9cedffff9017fffd482,
  0x1000000010000018800021000000048000280002180200029000f90100000482,
  0x6603501da6a348416cdf0080527fc000c0827cdd4644a8c00cfd0000567f5000,
  0x2020400480081320b10021000000002800223001000c4302f90100000000,
  0x9e6ffefff3ecfdbdffffffffffe026c0b6694eb7bcbf012fffffffffa9808482,
  0x1000004010002110800000000c80048032000000880201029000000029808482,
  0x8e6fde9fa3e85ca56cdf4effd260224084414e9504bc00212cfd06fe80000000,
  0x4a4bd839e6e4cc013dfcdad8737b2240dfdf7fddcfecedf39cfdf8faff7f7e75,
  0xa4988204044c4001130dad8212022401f5d071189a8c5339031f8faa9246e75,
  0x7ee772f9feb8ed9beedce5e87eff3df0de8e79cc4e6cecd20ccce0e07e7f3c70,
  0x3ee522e05818e59ac210e5e82ca43df01e0c01000828c4120000e0e028242c70,
  0x588ef8f9fef4a999bfecff107fdb3f80f2bef8eefe573bdeffceff057fdbbf8a,
  0x188ca8e05854a1989320ff102d803f80323c8022b813131ef302ff052980af8a,
  0x25019a2a008012ccc00005240000080004884040400000ccc000000000000,
  0xce6ffebfe7ecdcad7ffffffff37b2240c4eb7eff76fd28ed6fffffffd65b1000,
  0x400000000400000000000000001b000040823048424028c000000000565b1000,
  0x8e6daea6414cd4ac5333ffffa12022400469063330b9002d6333ffff80000000,
  0xa4bc830e0e4c40035f0dad8636022409a165c11c2c4a11100f5001a6b6d6a64,
  0xe59430cf0e1b39e14a0f04061c9fd92c6080a0ec24111acc6f0a060414929108,
  0x2ec570f848b8ed804a50c4c87cfc39605a0430004000a890000000007c7c3860,
  0xc11a8807a647106135af1a160303c20ca092ccfda6d5134d6fff061e0383c30c,
  0x88ef8e8e854a1803fa0de107f803b007294b0ece4513bdc6f0a06047f92bb08,
  0xe751001706ab5c61405f00ce007fc06c88024c110284800100f5001a006d4064,
  0x8e4ff8bfe2ecdca17fffdede7360224080004cb52495000d6fff061e00000000,
  0xeffffeffeffffded7ffffffffffffb6cfefffefff6fdbbfd6ffffffffffffb6c,
  0x619000400c132140000000000c9fd92c7a96b048c240bbd0000000007ffffb6c,
  0x2006000100000c000021218000000004690202102800200000f9e180000000,
  0x8bdfc8b2e8fcd4a035f0dede63603b6c9f5fdf11cbfcf733b0f5fefeeb6d6f7d,
  0x2034030e0a4c00035f0908063600000974b5f11cb6ce52290f5f8e0eb6d4411,
  0xbffdfafa58f8fdbaca50effe7cfc3ffc5e1cb10048b8fe932000e6fe7c7c3f7c,
  0x3621727850a0e91aca50a1a07cfc0490560831004828ec820000e0e07c7c1410,
  0x99def8eaf85cb5b8bfa0ff5e7f803fec7abcb0eefcd33bdfff0aff1f7f92bfee,
  0x10027068f004a118bfa0b1007f80048072a830eefc4329cedf0af9017f929482,
  0x884c8882004814a000004e5e0000224000000000009000012000061e00000000,
  0x8ffffebfebfcdcad7ffffffff3603b6c8c7dceb734bd123d6fffffff80002b6c,
  0x190000008100000000000000000192c08148000000012100000000000002b6c,
  0x623763de3a4c80d7fffb1a1f360000084694eb7342d002c4ffff9e180000000,
  0x2e4be874e0e7e54077f3dad86fe4e240bf5f5f31ebede53fd3f7f8faebedee75,
  0x84ac810a0e0040024c04a58424022408d5f5b004bec643390c4f8fac2492e75,
  0x3ee572fc58bfeddadb73f5e87dfcfdf07e0c3531e829ed9e4333e0e07dfcfc70,
  0x18e4529818b80c9a8840656850583df04c0c310048286c920000e0e054583c70,
  0x3e8ff8ecf857e1d8ffb3ff907fa4ff8072bcb4fffc53bbdeff3bff057fb6ff8a,
  0x188ed888b8500098ac806f1052003f8040bcb0ce5c523ad2bc08ff0556123f8a,
  0x60120244004c0005333908021200000000004312001000c4333000000000000,
  0xae6ffeffe3effded7fffffffffe4e240b6694eb7b4bd812d6fffffffa9a4c000,
  0x2000004000032140000000000c84c00032000000800081000000000029a4c000,
  0x886ede9ba3e81cad2ccc6f7fd240224084694a8614bc00212cccffff80000000,
  0x8a4fd8bbe2ecdca13dfcdede736022409f5f5f95cffce533bcfdfefeeb6d6e75,
  0x20100204004c00011309080212000001f5f1711cb68e5329031f8e0eb6d6e75,
  0xbeeffafbfaf8fdbbeedceffe7efc3ff0de0c79844cbcec932ccce6fe7c7c3c70,
  0x36a122605810e11ac210a1a02cbc1db05e0c31004828ec920000e0e07c7c3c70,
  0x98cef8fbfafcbdb9bfecff5e7fc03fc0f2bcf8eefcd73bdfffceff1f7f92bf8a,
  0x108020605814a1189320b1002d801d8072bcb06af8433bded302f9017f92bf8a,
  0xee4ff8ffe6effde17fffdede7fffe240f2827cfde6d5a9cd6fff061e7fffd000,
  0x660120644407e140533390802dbfc00072823479e241a9cc433300007fffd000,
  0xa4bc830e0e4c40035f0dad8636022408c5f5e1142ec203100f5f8fac2492a64,
  0xc5b4368f0f1818ad4a0f2527901b192c40a0a0ee34111acc6f0a070514121108,
  0xee572b848b8cc884a50e5e8707839604c0c3000402828900000e0e054583860,
  0xc11a8c07a744102535af1a178303020c80f3ceff36d5126d6fff1f1f8203030c,
  0x88ef8a8e85480883fa0ff1073003b0040bcb0ee74513adc6f0aff0556123b08,
  0xc771061707a85c25405f00ef807b006c8c434e1102ac002100f500fa80490064,
  0x4603703de6a4c8017fff9080737b0000c0827cfd664528cc4fff0000565b1000,
  0x89fc8e82095814ac00006f7f80003b6c0c7d820210b812312000ffff80002b6c,
  0x4bdbc830ecf4c40035f0dad8637b3b6cdfdfff59cbecfff390f5f8faff7f7f7d,
  0xa4bc830e0e4c40035f0dad86360224097494f1189acc52390f5f8faa9244411,
  0x7ff572f85cb8ed9aca50e5e87cff3dfc5e9eb1484a68fed20000e0e07e7f3f7c,
  0x3e6572f850a8ed9aca50e5e87ce424d0160801000828c4020000e0e028240410,
  0x599ef8e8fc54a198bfa0ff107f9b3fac7abeb0eefe533bdeff0aff057fdbbfee,
  0x180ef8e8f044a198bfa0ff107f802680322800a6bc13010eff0aff0529808482,
  0x6793707deeb7e9417fff90807fffd92cfa96fcfde645bbdc4fff00007ffffb6c,
  0x2603707de2a7e9417fff90807fe4c000b2004cb5a405810c4fff000029a4c000,
  0xe6bee34e1e4c40c77f3fbf9e36022409f7f5f33fbede53fd3f7f9fbeb6d6e75,
  0x84ac810a0e0040024c04a58424022409b165900cbc4e51390c4001a6b6d6e75,
  0x3ee576fc59bced9edb73f5e9fdfc3df05e6d37337829ecbe4333f9e1fc7c3c70,
  0x38c450d818b82d92884044485cdc3df05a0431004800ec92000000007c7c3c70,
  0x1eaffeecf954e19cffb3ffb1ffa03f8076fdb6fffc7b3bfeff3bffe5ff92bf8a,
  0x188ed8c8b8502190ac804e105e803f807294b0cccc523bd2bc0806047f92bf8a,
  0x6623767de7a7e94d7fffb1a1ffffc000f6eb7efff66da9ec4ffff9e1ffffd000,
  0x60025059a6a329412ccc00005edfc000f28278ccc644a9c00ccc00007fffd000,
  0xcbdfd8bbeef8dca12cdccede727b3b6cde9ef9cc4efcfed32ccce6fe7e7f3f7c,
  0xc19e988bae5818a12c8c0e16121b1b2cc092e8cc06d41ac12ccc061e1613130c,
  0x8004020400080000000c00060002000120c1000480020120000e00068002c00,
  0x1acff8f8f8f4e598bff0ffd87fe03fc07ebcb1eefc7bffdeff0affe57ffebffa,
  0x241001000a04400005000c8006000400c0001000028c400000000e0006c0070,
  0x108eb8c8b8542198bfa03f101f801f8060b0a0eeb4531bccff0a1f051792938a,
  0x201403040a0c0000050808060600000120010004000a00000000000686c0000,
  0x6e43707de6a7ed417fffd0c87fffe040fe8e7dfdee6dedde4fffe0e07ffffc70,
  0x84000000000040000004048000020400c0c0100082844120000e0e000002c70,
  0x6402304da60729417faf10001f9fc000e0826cfda64509cc4fff00001793d000,
  0xa41403040a0c4000050c0c86060204004080000002800000000e0e000000000,
  0x8e6ffebfe3ecdcad7ffffffff36022409e6d5fb77cbde43f6fffffffe86c2c70,
  0x1a0411004800e41200000000686c2c70,
  0x842ebe8fa34c18ad7faf3f379300020080614eb73495002d6fff1f1f80000000,
  0x8ced898a8f80c802cc04e5852583b60c816780042c4289100c4001a56593a64,
  0x362122605004e11ad330b1a02da40490174907118928c5229031f8e0a9244411,
  0x188ef8e8f854a198bfa0ff107f803f80521c3000c84029929000f8007f103e00,
  0x3eeffaf8f8fced9afff0fff87ffc3ff0ffffffffffffffffffffffffffffffff,
  0x2661021000a84c02405000e8007c00708d434f1103acc42100f500fa806d4075,
  0x20a080ee3413124c6f0a07050082818a,
  0x26037078e0a4e9007ff090807ffc0000d2027c11c244a98000f500007f7d5000,
  0x7eeffafdfeffeddbfffffff87ffffff0ffdf7ffdefededffdffff8fafffffe75,
  0x18ec8a801858049a80006f7800003ff00d5d030009a844339000f8fa80002e75,
  0x4000000506030041000f00000003c000208000ec2401004c4f0a000000828000,
  0xe6ffab8e0eccc887ff0fff87360224084494e1100ac002100f5f8fa80000000,
  0xbeeffefffbfcfdbffffffffffffc3ff0df7f7fb7fffdedbfffffffffff7d7e75,
  0x3080004018102112800000000c9c1db05b163100cb40ed92900000007f7d7e75,
  0x8000040703001025000f000780000000002000a63411000c6f0a070500000000,
  0xc9ded89baefc1ca13dec5e5e535b3b6cc9d7feddc7d43bf1bcfd1e1ed75b7b6d,
  0xc9d4509b0eb81ca1084c444e505b396c4884b0cc44103ad02c080604545a3968,
  0xa8800a044000035a01a100300020000100000804001009000180003000200,
  0x188ef8e8f854a198bfa0ff107f803f80f3fffeffffd73bffffffff1fff93ff8f,
  0x81434e110384002100f5001a80014005,
  0x188470e85810a1988a00e5007c803d8072acb0ee7c133ade6f0ae7057c92bd8a,
  0x20000a004000035a010000300000080024c118244010000f5000003014000,
  0x660bf87de6e7e9417fff9a907fffc200f3d37efde7c5a9eddfff181affffd205,
  0x888000040000000000a100000020001510200018000219000181a80000205,
  0x6601707d46a3e9414a5f80807cffc000728030ec6401a8cc4f0a00007cfe9000,
  0xa8800a044000035a01a100300020080414e110084002100f5181a80000000,
  0x8e6ffebfe3ecdcad7ffffffff3602240857b4eb7b7fd012dffffffff83014205,
  0x1120000834001009000000003014205,
  0x8e6576bf43a8dcad4a5fe5eff0602040042800a63439000c6f0ae7e500000000,
  0xfdfefadbbef83dbbeecc6f7e5edf3ffcc896f8cc46d43ad12ccc061e565b3b6c,
  0xc95ac813a6e0142124cc4a5e4243224c8896d8cc46d432512ccc061e424b2b6c,
  0x108430c8181021988a0025001c801d8040002000000008800000000014101000,
  0x3caefae8f85ca99affa0ff307f9c3fb072bcb0eefc533bdeff0aff057f92bf8a,
  0x242002000008080240000020001c003000000000000000000000000000000000,
  0x80ac820e044800035a0da106300220032bc90eefc53335eff0aff056b82af8a,
  0x24003048000029004a0000001c9c000040002000000008800000000014101000,
  0x76a772fdfebfe9dbffffb5a07fffddb0f2827cfde645a9cc4fff00007fffd000,
  0x10a402801818009a8000252000001db000000000000000000000000000000000,
  0x42034035e6a7c04135ff90806363c000b2825cfde645a14c4fff00006befc000,
  0x4243288000808884a0025201000000000000000000000000000000000000000,
  0xbeeffefffbfcfdbffffffffffffc3ff0c4696eb734bd08ad6fffffff94101000,
  0x3080004018102112800000000c9c1db040002000000008800000000014101000,
  0x8a4bcc37e3e4d42535ffdadfe360224084694eb734bd002d6fffffff80000000,
  0xc9ded8bbeefc9ca13decde5e735b3b6cda9ef8ccced43bd3bcccfe1e7f5b3f6c,
  0xc1d4109b0eb81ca1084c044e105b196cc882e8cc06941ac12ccc061e145b116c,
  0x3eeffaf8f8fced9afff0fff87ffc3ff05e1c3100c868ed929000f8e07f7c3e70,
  0x36e532d818b86d9aca5025e81cfc1df04c0021000028cc80000000e0147c1070,
  0x24020e004800035a090006300000012001000c0402100000000006b000000,
  0x6e0bf87de6e7e9417fffda907fffe200f29e7cfdee45a9dedffff8007ffffe00,
  0x80888000040000000004a1000002200001c0000080000129000f80000002e00,
  0x6601305d06a369414a5f00801cffc000e0826cfd260588cc4fff000014ffd000,
  0x80ac820e044800035a0da106300220000080000000000000000f80000000000,
  0x8e6ffebfe3ecdcad7ffffffff3602240967d5eb7fcfd213fffffffffeb002e00,
  0x12141000c8402112900000006b002e00,
  0x8665369f03a85cad4a5f25ef9060004084614eb734bd002d6fff07ff80000000,
  0x8ced898a8f004802cc04e5852403b40c896f8cc46d43ad12ccc061e565b3b6c,
  0x120120605004e1189330b1802da0048037690733b92bc52ed333f9e1a9a4c493,
  0x1ac570f858b0e5988a50e5c87ce03dc05e0c31004828ec920000e0e07c7c3c70,
  0xa8800a044000035a01a1003000200a1f3ceffb7d7136dffff1f1f8383c38f,
  0x2037078e0a4e1003ff090807fe00000f2827cfde645a9cc4fff00007fffd000,
  0x7ecff8fdfef7edd9ffffffd87fffffc0ffffffffffffffffffffffffffffffff,
  0x18cc88801850049880006f5800003fc00d7d830219ba5633b000ffff80002fff,
  0x6400000506030841400f0000001fc00000000000000000000000000000000000,
  0xa4ff8b8e0e4c4883ff0ffd87360224084694eb734bd002d6fffffff80000000,
  0x9eeffefffbfcfdbdffffffffffe03fc0ffffffffffffffffffffffffffffffff,
  0x1080004018102110800000000c801d807b96b148cb42ffd2900000007fffffff,
  0x8420060703081825400f00278000000000000000000000000000000000000000,
  0xcbdfd89baef85ca12cdc4ede527b3b6ccdd7ffdd47fcfef12cfd06fed67f7b7d,
  0xc99ed88bae5818a12c8c4e16521b3b2c4094b0cc44503ad02c08060456123b08,
  0x3ee572f858b8ed9aca50e5e87cfc3df0df4f7f114bacecb300f5e0fafc7d7c75,
  0x3ca472e85818a99aca00e5207c9c3db0520c3000480028920000e0007c103c00,
  0x201001000a04000005000800060000080024c110204800000f50000006d4000,
  0x6643707de6a7ed417fff90c87fffc040ffc37ffde7ededed4fff00faffffd075,
  0x4000000000040000000048000000400d41030001a84421000000fa80000075,
  0x6402706de607a9417faf90007f9fc000728030ece44129cc4f0a00007f929000,
  0x241001000a04400005000c80060004084414e1100ac002100f500fa80000000,
  0x8e6ffebfe3ecdcad7ffffffff36022408d6b4fb737bdc42d6fffffff806d4075,
  0x90201000300c40000000000006d4075,
  0x8c2efeafe34c98ad7fafff37f3002200002800a63411000c6f0aff0500000000,
  0xd9def8dbbef83db9aecc6f5e5edb3fece8b6f8ee76d73add6fce071f56dbbbee,
  0xc95ac813a6e81c2124cc4a5e425b226c8816580042c4201100c4001a42492a64,
  0x3ee572f858b8ed9aca50e5e87cfc3df07eacb1ee7c3bfede6f0ae7e57cfebdfa,
  0x2e61423040a8cc024050c0e8607c20701e0c11004828e4120000e0e0686c2c70,
  0x3048000021000a0000001c800000608020ec240108cc4f0a000014929000,
  0x768770fdfeb7e9d9ffffb5807fffdd80f2a2fcfff657bbcc6fff07057fffd18a,
  0x10840080181000988000250000001d800020800210121200200007050000018a,
  0x66034035e6a7c84175ff9080637fc00092025c11c244a10000f500006b6d4000,
  0x43088000000880a00250010000000002000a63411000c6f0a070500000000,
  0x9eeffefffbfcfdbdffffffffffe03fc0e4e9eeff34bf1aed6fffffff9492918a,
  0x1080004018102110800000000c801d806080a04800021ac0000000001492918a,
  0x8e6bce37e3ecdc2575ffdaffe360224084494e1100ac002100f5f8fa80000000,
  0xcbdfd8bbeefcdca13dfcdede737b3b6cda96fcddc6d4bbd12cfd061e7f7f7b6c,
  0xc9dc988b0e581ca1080c4e5e101b3b6c4894a0cc04901ad12c08061e14123b6c,
  0x3ee772f8f8bced9afff0f5e87ffc3df0de0e7d11ca6ced9200f5e0e07f7d7c70,
  0x3ce432c818182d9aca0065681c9c3df04c0c210008284c920000e0e014103c70,
  0x1a8ff8f8f8f4e198bff0ff907fe03f80f2befcfffe57bbdeffffff057fffff8a,
  0x188cb8c8185021988a006f101c803f8060bca0ee3c131adeff0aff051492bf8a,
  0x2034030e0a4c00035f090806360000080004c110004000000f5000000000000,
  0x8e6ffebfe3ecdcad7ffffffff3602240966b5eb7f6fda12d6fffffffeb6d4000,
  0x12021000c240a100000000006b6d4000,
  0x8c6cbe8f03481cad4a0f6f7f90002240046902a634b9002d6f0affff80000000,
  0x484ad819a6e00c012ccc4a58525b2240c89678cc46c428d10ccc001a565b3a64,
  0x260120644007e140533390802da4c00037490731a929c52ed333f8e0a9a4c411,
  0x2e41707840a0ed004a50c0c87cfc20405e0c31004828ec920000e0e07c7c3c70,
  0x400a8805a647004135af1a100303c200a1d34efda7c5016ddfff181a8383c205,
  0x80af868e044a1003fa0da107f802200729c30ecec4129dedf0af8007f92be00,
  0x6641001506a34c41405f00c8007fc0408d434f1103acc42100f500fa806d4075,
  0xe4bf83de2e4cc017fffdad87360224084494eb524ad002d4ffff8fa80000000,
  0xee6ffeffe7effded7fffffffffffe240ffff7ffffffdedfffffffffffffffe75,
  0x6000004004032140000000000c9fc0007b963148cb40edd2900000007ffffe75,
  0x80240682010810ac000025278000000000200002101000002000070500000000,
  0xc9ded89baef81ca12ccc4e5e525b3b6ccddffbcc4ffc7ef3bcccfefed65b3f7d,
  0xc196509baeb818a12ccc0406525b192cc082f8cc46543ac02ccc0604565b1108,
  0x3eedfaf858f8ed9aca50eff87cfc3ff05f5d330049a8ecb39000f8fafc7c3e75,
  0x36a572f858b8e99aca50a5a07cfc1db0520030004000a880000000007c7c1000,
  0x18cef8e8f854a598bfa0ff587f803fc07ffdb3eefdfb7fffff0affffff92bfff,
  0x108670e8f814a198bfa0b5007f801d8072a0b0eef4533bcc6f0a07057f92918a,
  0x84888000040040000004a58000022400449020000a800210000f8fa80000000,
  0x8e6ffebfe3ecdcad7ffffffff36022408d7d4fb73dbd443fffffffff80002e75,
  0x9140100090044129000000000002e75,
  0x862776bfe3acd8ad7fffb5a7f360000080204cb73415000c6fff070500000000,
  0xeddef8dfaefb3de16ecf4e5e5edffb6ce896f8ec66d53add6fce061e56dbbb6c,
  0x89dec892a8f814a024c04e5e42403b6c8816d80042d4321120c4061e42492b6c,
  0x7ee572fd5ebbeddbca5fe5e87cfffdf07e8c31ec6c29ecde4f0ae0e07cfebc70,
  0x1ae542b058b8c49a8050e5e860603df01e0c11004828e4120000e0e0686c2c70,
  0x7c8ef8edfe57a9d9ffafff107f9fff8072bcb0eefc533bdeff0aff057f92bf8a,
  0x188ec8a0f8548098b5a0ff1063003f80123c9002d8523312b000ff056b002f8a,
  0x400300d020008014a0f000010000000000000a42401000c4f0a000000000000,
  0xee6ffeffe7effded7fffffffffffe240e4e96eff34bd08ed6fffffff94929000,
  0x6000004004032140000000000c9fc00060802048000008c00000000014929000,
  0x8a6fceb2e1ecd4ac35f0ffffe360224084694e1310bc002120f5ffff80000000,
  0xcbdfd8bbeefcdca13dfcdede737b3b6cccdffedd46fc3af12cfdfefed65b3b6c,
  0xc194108b0e1818a1080c0406101b192c4896b0cc46503ad02c080604565b3b6c,
  0x3eeffaf8f8fced9afff0fff87ffc3ff0de4d7f1148acecb300f5f8fafc7c3c70,
  0x34a432c81818299aca0025201c9c1db05a0431004800ec92000000007c7c3c70,
  0x1acff8f8f8f4e598bff0ffd87fe03fc0f6fdfefffcff3bffffffffffff92bf8a,
  0x108430c8181021988a0025001c801d8072b4b0eefc533bdeff0a07057f92bf8a,
  0x6e4bf87de6e7ed417fffdad87fffe240f6cb7efde6eda9ed4ffff8faffffd000,
  0x6400304d060329414a0f00001c9fc000728230ece641a9cc4f0a00007fffd000,
  0x884ed89ba2e81ca12ccc4e5e524022408816588446d420112ccc061e42492a64,
  0x62126244104c00c5333b1a1a120000017690733b929c52ed333f9e1a9244411,
  0xe6572b840a8cc884a50e5e8706020401e0c11004828e4120000e0e0686c2c70,
  0x800a8c07a344102535af1a178300020081734eb7b7d5012dffff1f1f83014205,
  0x80ef8a8e04480883fa0ff1073002200123c10a6fc51211eff0aff056b002e00,
  0x8661061703a85c25405f00ef806000408d434f1103acc42100f500fa806d4075,
  0x603703de2a4c8017fff90807360000092025cb5e645a10c4fff00006b6d4000,
  0x886c8e82014814ac00006f7f800022400d7d030219b84433b000ffff80002e75,
  0xc9ded89baef81ca12ccc4e5e525b3b6cdb96f9cccfd4ffd3bccc061e7f7f7f7d,
  0xc9ded89baef81ca12ccc4e5e525b3b6cc080e8cc04941ac12ccc061e14121108,
  0x3ee572f858b8ed9aca50e5e87cfc3df05f1e3100cb68ed929000e0e07f7d7e75,
  0x3ee572f858b8ed9aca50e5e87cfc3df044082000002808800000e0e014101000,
  0x188ef8e8f854a198bfa0ff107f803f807bbeb1eeff53ffdeff0aff057fffffff,
  0x188ef8e8f854a198bfa0ff107f803f8060a8a0ee34131acc6f0aff051492918a,
  0x6603707de6a7e9417fff90807fffc000fb967dfdef45eddedfff00007ffffe75,
  0x6603707de6a7e9417fff90807fffc000e0806cfd240508cc4fff000014929000,
  0xcdfefe9faff81cad6ecf6f7fd25b3b6cc8b6f8ee76d53add6fce071f565b3b6c,
  0x49dac810acf0040024c04a58425b3b6cc896f84842c43ad100c4001a565b3b6c,
  0xbee576ff5bb8fdbfca5fe5effcfc3df05e2c31a67c39ec9e6f0ae7e57c7c3c70,
  0x3ac1407058b0e5128050c0c86cfc3df05e0c31004828ec920000e0e07c7c3c70,
  0x9caefeeffb5cb9bdffafff37ff803f8072bcb0eefc533bdeff0aff057f92bf8a,
  0x188ac860f854a110b5a0da106f803f80729cb048c8423bd29000f8007f92bf8a,
  0xe62776ffe7aff9ed7fffb5a7ffffc000f2a27cfff655a9cc6fff07057fffd000,
  0x62034070e4a7e14035f090806fffc000f2827c59c244a9c000f500007fffd000,
  0xd9def8fbfef8bdb9aeccef5e7edb3fecda9ef8cc4ed43ad32ccce61e7e5b3f6c,
  0xc15a8813a6e81c2124cc0a5e025b026c8892c8cc06d412412ccc061e024b036c,
  0x1acff8f8f8f4e598bff0ffd87fe03fc0df5f7f11cbecedb390f5f8faff7d7e75,
  0x24b8810a0e4440035f01ad8036002408d534f1183ecc52190f518fa836d4275,
  0x70684000a1000a0080007c8000005200300040002880000000007c101000,
  0x7e8770fdfeb7e9d9fffff5807ffffd80f28e7cfdee45a9de4fffe0007ffffc00,
  0x18840080181000988000650000003d80000c0000080000120000e00000002c00,
  0x66030015a6a7484175ff1080037fc000a0824cfda645814c4fff000003efc000,
  0x80470a8400080880a00e5007000200000080000000000000000e00000000000,
  0x9eeffefffbfcfdbdffffffffffe03fc0d66d7eb77cbd28bf6ffffffffc103c00,
  0x1080004018102110800000000c801d805204300048002892000000007c103c00,
  0x866b8e17a3ec5c2575ff1aff8360024084614eb734bd002d6fff1fff80000000,
  0x8ced898a8f80c802cc04e5852583b604894b0cc44503ad02c080604565a3b68,
  0x362122605004e11ad330b1a02da4049036280122b82bc50ed302f9e129a48492,
  0xa4bc830e0e4c40035f0dad8636022401e1c1100c868e5129000f8e06b6c2e70,
  0x34a432c81818299aca0025201c9c1db060a0a0ee34131acc6f0a07051492918a,
  0x26037078e0a4e9007ff090807ffc0000728030ece441a9cc4f0a00007ffe9000,
  0x7eeffafdfeffeddbfffffff87ffffff0febefdfffe7fffdeffffffe57ffffffa,
  0x18ec8a801858049a80006f7800003ff00c3c8102183a5612b000ffe500002ffa,
  0x4000000506030041000f00000003c00080024c110204000000f5000000014000,
  0xe6ffab8e0eccc887ff0fff873602240042800a63439000c6f0affe500000000,
  0xbeeffefffbfcfdbffffffffffffc3ff0fefdfffffcfffffffffffffffffebffa,
  0x3080004018102112800000000c9c1db07a94b148c842ffd2900000007ffebffa,
  0x8000040703001025000f00078000000080414e110084002100f5001a80000000,
  0xefffda9baef85ca36cdc4efe527f3b7ccc96f9cc46fcfed12ccc06fe567f3b7c,
  0xc99ed88bae5010a12c8c4e1652033b0cc096f8cc46d43ad12ccc061e56133b0c,
  0x2e6bca30e0eccc0275f0daf8637c22709f5f5f11cbece53390f5f8faeb6d6e75,
  0x80ac820e044800035a0da1063002200935f5e11cbc4213390f5f81aeb016e05,
  0x2601001000a0480040500080007c0000000000000000800000000000006c0000,
  0x6663727de6afed437fff90e87fffc070fe827dfde66dedcc4fff00e07fffd070,
  0x6002000008040200000068000000700c00010000284400000000e000000070,
  0x4002706de607a1413faf90007f83c000f2827cfde64529cc4fff00007f93d000,
  0x661021000a84c00405000e8006000400400000000280000000000e000000000,
  0xae6ffebfe3ecdcaf7ffffffff37c22708c694fb734bdc42d6fffffff806c0070,
  0x200000000000000200000000001c0030080001000000c40000000000006c0070,
  0x880efcafe34490ad3fafff17f300220080694eb73495002d6fffff1f80000000,
  0xc9ded89baefc1ca13dec5e5e535b3b6ce8b6f8eef6d73bddffce1f1f57dbbbee,
  0xc9d4509b0eb81ca1084c444e505b396cc80678004284289100c4001a54593864,
  0xa4bc830e0e4c40035f0dad863602240bfffdffffffff77fffffffffebefefff,
  0xa41403040a0c4000050c0c8606020409f4f5f114bace43300f5e0fae86d6c75,
  0x20000a004000035a0100003000000208000eca441014c4f0a000003828000,
  0x660bf87de6e7e9417fff9a907fffc200f2b2fcfff657bbccffff1f057fffd38a,
  0x888000040000000000a10000002000030800210121200b0001f050000038a,
  0x6601707d46a3e9414a5f80807cffc000d2027c114204a88000f500007c7d5000,
  0xa8800a044000035a01a1003000200002000a63411000c6f0a1f0500000000,
  0x8e6ffebfe3ecdcad7ffffffff3602240a4f9ceffb4ff136dffffffff8382838a,
  0x2090804880421340900000000382838a,
  0x8e6576bf43a8dcad4a5fe5eff060204084494e1100ac002100f5e0fa80000000,
  0xefdff8fbeef8fda16edccede7eff3b6cda96f8cc46d4bad12ccc061e7e7f3b6c,
  0xc9de8883ae5814a1248c4e5e02033b6c8896c8cc06d412512ccc061e02032b6c,
  0x2e4bf878e0e4ed007ff0dad87ffc2240df5f7f11cbecedb390f5f8faff7d7e75,
  0x84a8800a044040035a05a58030022408d5f4f118bec453390f5f8fa83016e75,
  0x3e8ff8f8f8f4e998fff0ff907ffc3f8072bcb0eefc53bbdeff0aff057ffebf8a,
  0x188e8880b8540098b5a07f1003003f8020bc80eebc53135eff0aff050382af8a,
  0x601703840a0c8004a5080807060000000000000000000000000000000000000,
  0xae6ffeffe3ecfdad7ffffffffffc2240d6697eb774bda8ad6ffffffffc7c1000,
  0x2000004000002100000000000c9c0000520030004000a880000000007c7c1000,
  0x886e8e87a34c14ad35af7f7f8300224084694eb734bd002d6fffffff80000000,
  0x48c65099aeb80c812ccc4448525b3960c88678cc464428d00ccc0000565b3860,
  0x362122645007e15ad333b1a02da4c49036080531a829c50e4333e0e029a4c410,
  0xa434030e0a4c40035f0d0c8636020409e0e5d11ca6ce51200f5e0e06b6d6c70,
  0x74a432cd1e1b29dbca0f25201c9fddb0608020ec240108cc4f0a000014929000,
  0x188670e8f814a198bfa0f5007f803d80728c30ecec4129de4f0ae0007f92bc00,
  0x6661021506ab4c43405f00e8007fc0708c024d11022cc40000f500e0006d4070,
  0xe6772bde2accc897ffff5e87360204084084cb5242d000c4fffe0e000000000,
  0xfeeffefffffffdfffffffffffffffff0feef7ffffefdedff6ffffffffffffc70,
  0x708000401c132152800000000c9fddb07a863148ca40edd2000000007ffffc70,
  0x80088c020140102400000a1780000200006102021090002120001f1f80000000,
  0xd9feda9bbef81cbbaccc6f7e525b3ffccc9ef9cc4efc7ed32ccce6fe565b3f7c,
  0xc11ad81ba6e018212ccc0a16525b020cc092f8cc46d43ac12ccc061e565b130c,
  0x1aefcab0f8fcc49ab5f0fff863603ff09f5f5f11cbece53390f5f8faeb6d6e75,
  0x20bc830e0e4c00035f09a906360020093535e11c3c4a12190f5181aeb6d4205,
  0x18eefae8f85ca59abfa0ff787f803ff07ebcb1eefc7b7fdeff0affe57f92bffa,
  0xaf868e044a1003fa09a107f80020072b0b0eef4533bccff0a1f057f92938a,
  0x864028000080488000065680000204004080000002800000000e0e000000000,
  0x9eeffebffbfcdcbffffffffff3603ff08c6d4fb73cbd443f6fffffff80002c70,
  0x10800000181000128000000000001db008040100080044120000000000002c70,
  0x860bfc3fe3e4d8257fff9a97f360020080614eb73495002d6fff1f1f80000000,
  0xc9ded89faeff1ce13def5e5e535bfb6ce896fcfde6d53bdd6fff061e57dbfb6c,
  0x89dcd89a08f81ca008404e5e50583b6c4814b00040903a912000061e54583b6c,
  0x4a4bc835e6e7c44135ffdad86363e240bfdf5ffdefede57fdffff8faebefee75,
  0xa49c83040e0c4000050cad8606022401f5d130049a8e4339000f8fae86c2e75,
  0x588ef8edfe57a1d9bfafff107f83ff80f2befcfffe573bdeffffff057f93ff8a,
  0x188cf8e85850a1988a00ef107c803f80523cb00258123a92b000ff057c103f8a,
  0x20005a204000135af10000300000080004cb52405000c4fff000000000000,
  0xce6ffebfe7efdced7ffffffff363e240a4eb4effb6fd016d6fffffff8383c000,
  0x4000000004030040000000000003c0002082004882400140000000000383c000,
  0x8e6dfeba41e8dcac4a50effff06022400469020210b800212000ffff80000000,
  0xcffffabbeef8dca96edceffe727b3b6ccc9ef8cc46fc3ad12ccce6fe565b3b6c,
  0xc19a8803ae501021248c0a16021b1b2cc896f8cc46d43ad12ccc061e565b3b6c,
  0xe6ffab8e0eccc887ff0fff8736022409f5f5f11cbece53390f5f8faeb6d6e75,
  0xa8800a044000035a01a10030002009b575f11cbc4e53390f5181aeb6d6e75,
  0x1eeffaf8f8fced98fff0fff87fe03fc076bcb0eefc7b3bdeff0affe57f92bf8a,
  0x108a8840b8542110b5a01a100f801f8072b4b0eefc533bdeff0a1f057f92bf8a,
  0x6e6772fde6afedc97ffff5e87fffe040f68a7cfde66da9cc4fffe0e07fffd000,
  0x60020045a607214135af10000f9fc000f2827cfde645a9cc4fff00007fffd000,
  0x88ced89baaf81ca12ccc4e5e52583b60c8047884449428912ccc061e54583860,
  0x362126645104e11ed333b1a1ada40490166907333829c42e4333f9e1a8240410,
  0xa4bc830e0e4c40035f0dad8636022409e4d5f1148ace43300f5f8fae86c2c70,
  0xb4a436cf1b1839bfca0f25279c9c1db0402020a63411088c6f0a070514101000,
  0x188ef8e8f854a198bfa0ff107f803f80522c30a67c11289e6f0aff057c103c00,
  0xa661061703a85c27405f00ef807c00708c414f1100acc42100f500fa806c0070,
  0x2603707de2a4e9017fff90807ffc0000d2007cb56405a88c4fff00007c7c1000,
  0x98ec8e82195814be80006f7f80003ff00c6d030218b844332000ffff80002c70,
  0xf9ded8dbbef83db3accc4e5e5edf3ffcda96f9cc4ed4fed32ccc061e7e7f3f7c,
  0xc95ed89ba6e81ca12ccc4e5e5243224c8092c8cc06d412412ccc061e0203030c,
  0x3acbc870f8f4e512b5f0dad86ffc3ff0df5f7f11cbecedb390f5f8faff7d7e75,
  0xa4bc830e0e4c40035f0dad863602240855b4e1183ec012190f5f8fa83014205,
  0x388ef8e8f854a19abfa0ff107f9c3fb07abcb1eefc53ffdeff0aff057ffebffa,
  0x80ef8a8e04480883fa0ff107300220020b880eeb453134cff0aff050382838a,
  0x7683707dfeb7e953ffff90807fffddb0fa867dfdee45edde4fff00007ffffc70,
  0x4603703de6a7c8417fff90807363c000a0824cfda645014c4fff00000383c000,
  0xc9dedc9faffc1ca53def5e5fd35b3b6cc8f7feff76d53afd6fff1f1fd65b3b6c,
  0x49d450980cb80c8008404448505b396c4896b04842403ad000000000565b3b6c,
  0x8a4bcc37e3e4d42535ffdadfe36022409f7f5fb7fffde53fffffffffeb6d6e75,
  0xa41403040a0c4000050c0c8606020401f1e1100cb68e5129000e0e06b6d6e75,
  0x988efceffb54b1bdbfafff17ff803f80f2fdfefffcd73bffffffff1fff92bf8a,
  0x188470e85810a1988a00e5007c803d80729cb048c8423bd29000e0007f92bf8a,
  0xe60bfc7fe7e7f9657fff9a97ffffc200f2e37efff6d5a9ed6fff1f1fffffd000,
  0x6601707844a3e9404a5080807cffc00072823048c240a9c0000000007fffd000,
  0xc9def8fbeefcbda13fecde5e7fdb3b6cfa96f8ece6d53bdd6fce061e7fdbbb6c,
  0xc9dc88930ef81ca1004c4e5e005b3b6c8816c8000294121120c4061e00492b6c,
  0xa4bf878e0e4e5003ff0dad87fe02240ffdf7ffdefededffdffff8fafffffe75,
  0xa49881000e0440000504ad8006022408d5f4f110bacc43390f5f8fa806d6e75,
  0x3ee772f8f8bced9afff0f5e87ffc3df07e8c31ecec69edde4f0ae0e07ffebc70,
  0x3ee5029018b84c9ac05065e8007c3df00c0c01000828c4120000e0e0006c2c70,
  0x27028e00480003fa0900073000000000000a42401000c4f0a000000000000,
  0x8e6ffeffe3ecfdad7fffffffffe02240f6e97efff4fd29ed6fffffffff929000,
  0x4000002100000000000c80000072803048c04029c0000000007f929000,
  0x8e6d8e9703e85cad405f6fff8060224084694e1310bc002120f5ffff80000000,
  0x488ed899aef008812ccc4e10525b3b00c096f8cc46543ad02ccc0604565b3b08,
  0x360120645007e158d333b1802da4c48032280433b803810ed333f90129a4c482,
  0xa0bc830e0e4c00035f0da9063602200921e5c11ca44a11290f5f8006b6d6e00,
  0x748430cd1e1329d9ca0f25001c9fdd8060a0a0ee34131acc6f0a07051492918a,
  0x3e8570f858b0e998ca50e5807cfc3d80520c30004800a8920000e0007c7c3c00,
  0x400a8805a647004135af1a100303c200a0b2ccffb657134cffff1f050383c38a,
  0xe0ff8bde2e4c8897fffff907360220080284cb73415000c6fffff0500000000,
  0xfeeffefffffffdfdffffffffffffffc0f6fffefffeffbbffffffffffffffff8a,
  0x708000401c132150800000000c9fdd807296b048ca42bbd2900000007fffff8a,
  0x80600602010814240000006f800000400441020000a80021000000fa80000000,
  0xd9ded89bbef81cb9accc6f5e525b3fecc8bef8ce5ed63ad3bcccff1f565b3fee,
  0xc152501ba6a81c212ccc004e525b006cc88278cc46c428c10ccc001a565b1064,
  0x1acfc8b0f8f4c498b5f0ffd863603fc09f7fdf13dbfef733b0f5ffffeb6d6fff,
  0x2434030e0a4c40035f090c8636000409f435f11c3ece52100f500faeb6d4075,
  0x3eedfaf858f8ed9aca50eff87cfc3ff05e3cb102583afe92b000ffe57c7c3ffa,
  0x2661727840a8ed024a5080e87cfc00705e0031004028ec80000000e07c7c1070,
  0x80c88800040008800006f100000220000280002101000002000ff0500000000,
  0x9eeffebffbfcdcbdfffffffff3603fc0847dceb73cbf123fffffffff80002f8a,
  0x10800000181000108000000000001d8000148000080212129000000000002f8a,
  0x8663763fe3acdc257fff90eff360004084414eb524ad002d4fff00fa80000000,
  0xefdfd89faefb5ce16cdf4ede527ffb6cc896fcdd46d4bad12cfd061e567f7b6c,
  0x89ded88aa85814a02c804e5e52003b6c4894b0cc44d03ad12c08061e56123b6c,
  0x6e4bc835e6e7cc4175ffdad8637fe2409f5f5f11cbece53390f5f8faeb6d6e75,
  0x84ac820e044840035a0da58630022401f5d1300c9e865339000f8faeb002e75,
  0x7ee572fd5ebbeddbca5fe5e87cfffdf0de0e7d114a2cec9200f5e0e07c7d7c70,
  0x18e472e85818a59a8a00e5687c803df05e0c310048286c920000e0e07c103c70,
  0x601001502a04801405f00800060000080004c110004000000f5000000000000,
  0xee6ffebfe7efdced7ffffffff37fe240846b4eb736bd802d6fffffff806d4000,
  0x600000000403004000000000001fc000000200000200800000000000006d4000,
  0x886efeaae14c94ac3fa0ff7ff3002240046902a634b9002d6f0affff80000000,
  0xc9def8bbeefc9ca93fecff5e735b3b6cc8bef8ee76d53add6fceff1f565b3b6c,
  0xc1d000130eb81c21004c004e005b196cc896f84842c43ad100c4001a565b3b6c,
  0xa4ff8b8e0e4c4883ff0ffd8736022409f7f5fb7fffde53fffffffffeb6d6e75,
  0x241001000a04400005000c8006000409f575f11cbece53390f500faeb6d6e75,
  0x3eeffaf8f8fced9afff0fff87ffc3ff05e2c31a67c39ec9e6f0affe57c7c3c70,
  0x36e1025018b86d12c05000e80cfc1df05e0431004828ec92000000e07c7c3c70,
  0x6e0ff8fde6e7e9c97fffff907fffe200f2aa7cfff655a9cc6fffff057fffd000,
  0x6601005506a36941405f00800cffc000f2827c59c244a9c000f500007fffd000,
  0x88ced89baaf81ca12ccc4e5e52403b40c094f8cc44d43ad12ccc061e56123b08,
  0x162126645104e11cd333b1a1ada0048036690633b82b012ed333f9e1a9808482,
  0xa4bc830e0e4c40035f0dad863602240965d5e11c8ec213390f5f8faeb002e00,
  0x94a436cf1b1839bdca0f25279c801d8060a0a0ee34131acc6f0a07051492918a,
  0x1ee572f858b8ed98ca50e5e87ce03dc0560c3000482828920000e0e07c103c00,
  0x800a8c07a344102535af1a1783000200a0f1ceffb4d7136dffff1f1f8382838a,
  0x603707de2a4e9017fff90807fe00000f2807cfde44529cc4fff00007f929000,
  0x98ec8e82195814bc80006f7f80003fc0047d820218ba1233b000ffff80002f8a,
  0xd9ded8dbbef83db1accc4e5e5edb3fecfa96f8ccced63bd3bccc061e7fdbbfee,
  0xc95ed89ba6e81ca12ccc4e5e525b226c88024884069400012ccc061e00490064,
  0x1acbc870f8f4e510b5f0dad86fe03fc0ffdfff59cbeefff390f5f8faffffffff,
  0xa4bc830e0e4c40035f0dad8636022408d4b4f1103acc42100f5f8fa806d4075,
  0x3ee572f858b8ed9aca50e5e87cfc3df07e9cb148c86affd29000e0e07ffebffa,
  0x2e6572b840a8cc8a4a50e5e8707c20700c0801000028c4000000e0e0006c0070,
  0x7683707dfeb7e951ffff90807fffdd80f296fcfdee47bbdedfff00007fffff8a,
  0x6603703de6a7c8417fff9080737fc00080024cb52605800c4fff0000006d4000,
  0xcfffde9faff85ca56cdf4effd27b3b6cccd7fedd46fc3af12cfd06fed65b3b6c,
  0x499ed888ac5000802c804e10521b3b2c4896b0cc46503ad02c080604565b3b6c,
  0x8e6bce37e3ecdc2575ffdaffe36022409f5f5f11cbece53390f5f8faeb6d6e75,
  0x80ac820e044800035a0da10630022001b1e1100cb40e5129000f8006b6d6e75,
  0xbee576ff5bb8fdbfca5fe5effcfc3df0de4d7f1148acecb300f5e0fafc7c3c70,
  0x388470e85810a19a8a00e5007c9c3db05a0c31004800ec920000e0007c7c3c70,
  0xe663767fe7affd657fff90efffffc040f6c37efde6eda9ed4fff00faffffd000,
  0x60027068e407a1403fa090007f9fc000728230ece641a9cc4f0a00007fffd000,
  0xcfdff8bfeefcdca17fffdede737b3b6cc896fcfd66d53add6fff061e565b3b6c,
  0xc9dc88820c5814a000004e5e001b3b6c4896b04842d03ad12000061e565b3b6c,
  0xe4bf83de2e4cc017fffdad8736022409f5f5fb5efede53fdffff8faeb6d6e75,
  0x84888000040040000004a58000022401f5f1300cbe8e5339000f8faeb6d6e75,
  0x3ee772fdfabced9bfffff5e87ffc3df0de0c7db56c2dec9e4fffe0e07c7c3c70,
  0x38e402c01818259a800065680c9c3df05e0c31004828ec920000e0e07c7c3c70,
  0x1e8ff8fdfaf4e999ffffff907fe03f80f2bcfcfffc573bdeffffff057f92bf8a,
  0x188c88c01850219880006f100c803f8072bcb04ad8523bd2b000ff057f92bf8a,
  0xc84ed89ba6e81ca12ccc4e5e525b2240c08278cc46d428c12ccc061e565b1000,
  0x262126644107e14c5333b1a1ada4c00036690633b029812c4333f9e1a9a4c000,
  0xa4bc830e0e4c40035f0dad863602240964b5e11c2eca12100f5f8faeb6d4000,
  0xe42436cf070b39ed4a0f25279c9fc00060a020ee341108cc6f0a070514929000,
  0x2e6572f840a8ed884a50e5e87cfc2040560830004028a8800000e0e07c7c1000,
  0xc00a8c07a747106535af1a178303c200a0e34effb6d5016d6fff1f1f8383c000,
  0x80ef8e8e044a1883fa0ff107f80220072a830eef45129cc6f0aff057f929000,
  0xe661061707ab5c65405f00ef807fc04084434e1102ac802100f500fa806d4000,
  0xe9ded8dbaefb3de12ccc4e5e5edffb6cfa96f8ccc6d4bbd12ccc061e7ffffb6c,
  0x89ded89baaf81ca12ccc4e5e52403b6c8814c884049412112ccc061e00002b6c,
  0x6a4bc870e4e7e54035f0dad86fffe240ffdf7f59cbecedf390f5f8fafffffe75,
  0xa4bc830e0e4c40035f0dad8636022408d5d4f1109ac443390f5f8fa80002e75,
  0x7ee572f85cbbeddaca50e5e87cfffdf07e8e3148ca68edd20000e0e07ffffc70,
  0x1ee572b858b8cc9aca50e5e870603df00c0c0100082844120000e0e000002c70,
  0x788ef8e8fc57a1d8bfa0ff107f9fff8072beb0eefe53bbdeff0aff057fffff8a,
  0x188ef8a8f8548098bfa0ff1073003f80003c80a63c13121eff0aff0500002f8a,
  0xc9fede9baff81cad2ccc6f7fd25b3b6cccffface56fc3af12cccffffd65b3b6c,
  0x41925019aeb008012ccc0000525b192cc896f8cc46443ad00ccc0000565b3b6c,
  0x8a6fceb2e1ecd4ac35f0ffffe36022409f7f5f13dbfce533b0f5ffffeb6d6e75,
  0x2034030e0a4c00035f09080636000009b165d11cb44e51290f500006b6d6e75,
  0xbeedfefa59f8fdbeca50effffcfc3ff05e6d330258b8ecb32000fffffc7c3c70,
  0x3681707858b0e912ca5080807cfc1db05a0431004800ec92000000007c7c3c70,
  0x98eefeeaf95cb5bcbfa0ff7fff803fc076fdb2eefcfb3bffff0affffff92bf8a,
  0x10827068f814a110bfa090007f801d807294b0ecec433bdedf0a00007f92bf8a]

def decodeW : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => if v == 0 then [] else wireWords[v % 1024]?.getD 0 :: decodeW n (v / 1024)

def decodeGroup (packedStates : List ℕ) : List (ℕ × List ℕ) :=
  packedStates.map fun v => (v % 16, decodeW 12 (v / 16))


def g1_1 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008431, 0x1c060140400c02004430, 0x70180501003004091, 0x70180501003008091, 0x1c060140400c02004090, 0x7018050100200c431, 0x1c060140400803004430, 0x701805010020040a1, 0x7018050100200c0a1, 0x1c0601404008030040a0, 0x70180500c02010441, 0x1c060140300804004440]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_1 : ∀ m ∈ g1_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_1 all_nil (by decide +kernel)

def g1_2 : List (ℕ × List ℕ) := decodeGroup [0x70180500c02010451, 0x1c060140300804004450, 0x70180500c02010461, 0x1c060140300804004460, 0x70180500c02010471, 0x1c060140300804004470, 0x70180400c02014481, 0x1c060100300805004480, 0x70180400c02014491, 0x1c060100300805004490, 0x70180400c020144a1, 0x1c0601003008050044a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_2 : ∀ m ∈ g1_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_2 all_nil (by decide +kernel)

def g1_3 : List (ℕ × List ℕ) := decodeGroup [0x70180400c020144b1, 0x1c0601003008050044b0, 0x70140400c020184c1, 0x1c0501003008060044c0, 0x1c05010030084d2, 0x70140400c020044d1, 0x70140400c020184d1, 0x1c0501003008060044d0, 0x70140400c020184e1, 0x1c0501003008060044e0, 0x1c05010030084f2, 0x70140400c020044f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_3 : ∀ m ∈ g1_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_3 all_nil (by decide +kernel)

def g1_4 : List (ℕ × List ℕ) := decodeGroup [0x70140400c020184f1, 0x1c0501003008060044f0, 0x60140400c0201c501, 0x18050100300807004500, 0x60140400c0201c511, 0x18050100300807004510, 0x60140400c0201c521, 0x18050100300807004520, 0x60140400c0201c531, 0x18050100300807004530, 0x1c060140400403008010, 0x70180501001008081]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_4 : ∀ m ∈ g1_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_4 all_nil (by decide +kernel)

def g1_5 : List (ℕ × List ℕ) := decodeGroup [0x7018050100100c081, 0x1c060140400403008080, 0x7018050100100c091, 0x1c060140400403008090, 0x701805010010080a1, 0x1c0601404004030080a0, 0x70180500c010100b1, 0x1c0601403004040080b0, 0x1c0601403004040080c0, 0x1c0601403004040080d0, 0x70180500c010100e1, 0x1c0601403004040080e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_5 : ∀ m ∈ g1_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_5 all_nil (by decide +kernel)

def g1_6 : List (ℕ × List ℕ) := decodeGroup [0x70180400c010140f1, 0x1c0601003004050080f0, 0x1c060100300405008100, 0x1c060100300405008110, 0x70180400c01014121, 0x1c060100300405008120, 0x70140400c01018131, 0x1c050100300406008130, 0x1c050100300406008140, 0x1c050100300406008150, 0x70140400c01018161, 0x1c050100300406008160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_6 : ∀ m ∈ g1_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_6 all_nil (by decide +kernel)

def g1_7 : List (ℕ × List ℕ) := decodeGroup [0x18050100300407008170, 0x60140400c0101c181, 0x18050100300407008180, 0x60140400c0101c191, 0x18050100300407008190, 0x180501003004070081a0, 0x1c06014020040400c1b0, 0x1c06014020040400c1c0, 0x1c06014020040400c1d0, 0x1c06014020040400c1e0, 0x1c06010020040500c1f0, 0x1c06010020040500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_7 : ∀ m ∈ g1_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_7 all_nil (by decide +kernel)

def g1_8 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020040500c210, 0x1c06010020040500c220, 0x1c05010020040600c230, 0x1c05010020040600c240, 0x1c05010020040600c250, 0x1c05010020040600c260, 0x1805010020040700c270, 0x1805010020040700c280, 0x1805010020040700c290, 0x1805010020040700c2a0, 0x1c0600c02004050102b0, 0x1c0600c02004050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_8 : ∀ m ∈ g1_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_8 all_nil (by decide +kernel)

def g1_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c02004050102d0, 0x1c0600c02004050102e0, 0x1c0500c02004060102f0, 0x1c0500c0200406010300, 0x1c0500c0200406010310, 0x1c0500c0200406010320, 0x180500c0200407010330, 0x180500c0200407010340, 0x180500c0200407010350, 0x180500c0200407010360, 0x1c0400c0200406014370, 0x1c0400c0200406014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_9 : ∀ m ∈ g1_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_9 all_nil (by decide +kernel)

def g1_10 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0200406014390, 0x1c0400c02004060143a0, 0x180400c02004070143b0, 0x180400c02004070143c0, 0x180400c02004070143d0, 0x180400c02004070143e0, 0x140400c02004070183f0, 0x140400c0200407018400, 0x140400c0200407018410, 0x140400c0200407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_10 : ∀ m ∈ g1_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_10 all_nil (by decide +kernel)

def g1 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008012]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1 : ∀ m ∈ g1, Dead 8 m.1 m.2 :=
  dead_group (g1_1 ++ (g1_2 ++ (g1_3 ++ (g1_4 ++ (g1_5 ++ (g1_6 ++ (g1_7 ++ (g1_8 ++ (g1_9 ++ g1_10))))))))) 6 8 g1 (all_append d1_1 (all_append d1_2 (all_append d1_3 (all_append d1_4 (all_append d1_5 (all_append d1_6 (all_append d1_7 (all_append d1_8 (all_append d1_9 d1_10))))))))) (by decide +kernel)

def g2_1 : List (ℕ × List ℕ) := decodeGroup [0x701805010030200a1, 0x701805010030080a1, 0x1c060140400c020200a0, 0x70180501003008431, 0x1c060140400c02020430, 0x70180501002020091, 0x7018050100200c091, 0x1c060140400803020090, 0x7018050100200c431, 0x1c060140400803020430, 0x70180500c02010541, 0x1c060140300804020540]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_1 : ∀ m ∈ g2_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_1 all_nil (by decide +kernel)

def g2_2 : List (ℕ × List ℕ) := decodeGroup [0x70180500c02010551, 0x1c060140300804020550, 0x70180500c02010561, 0x1c060140300804020560, 0x70180500c02010571, 0x1c060140300804020570, 0x70180400c02014581, 0x1c060100300805020580, 0x70180400c02014591, 0x1c060100300805020590, 0x70180400c020145a1, 0x1c0601003008050205a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_2 : ∀ m ∈ g2_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_2 all_nil (by decide +kernel)

def g2_3 : List (ℕ × List ℕ) := decodeGroup [0x70180400c020145b1, 0x1c0601003008050205b0, 0x1c05010030085c2, 0x70140400c020205c1, 0x70140400c020185c1, 0x1c0501003008060205c0, 0x70140400c020185d1, 0x1c0501003008060205d0, 0x1c05010030085e2, 0x70140400c020205e1, 0x70140400c020185e1, 0x1c0501003008060205e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_3 : ∀ m ∈ g2_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_3 all_nil (by decide +kernel)

def g2_4 : List (ℕ × List ℕ) := decodeGroup [0x70140400c020185f1, 0x1c0501003008060205f0, 0x180501003008602, 0x60140400c02020601, 0x60140400c0201c601, 0x18050100300807020600, 0x60140400c0201c611, 0x18050100300807020610, 0x180501003008622, 0x60140400c02020621, 0x60140400c0201c621, 0x18050100300807020620]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_4 : ∀ m ∈ g2_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_4 all_nil (by decide +kernel)

def g2_5 : List (ℕ × List ℕ) := decodeGroup [0x60140400c0201c631, 0x18050100300807020630, 0x70180501008008011, 0x7018050100800c011, 0x1c060140402003008010, 0x1c060140402003008080, 0x70180501008008091, 0x1c060140402003008090, 0x7018050100800c0a1, 0x1c0601404020030080a0, 0x1c0601403020040080b0, 0x1c0601403020040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_5 : ∀ m ∈ g2_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_5 all_nil (by decide +kernel)

def g2_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0601403020040080d0, 0x1c0601403020040080e0, 0x1c0601003020050080f0, 0x1c060100302005008100, 0x1c060100302005008110, 0x1c060100302005008120, 0x1c050100302006008130, 0x70140400c08018141, 0x1c050100302006008140, 0x70140400c08018151, 0x1c050100302006008150, 0x1c050100302006008160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_6 : ∀ m ∈ g2_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_6 all_nil (by decide +kernel)

def g2_7 : List (ℕ × List ℕ) := decodeGroup [0x60140400c0801c171, 0x18050100302007008170, 0x18050100302007008180, 0x18050100302007008190, 0x60140400c0801c1a1, 0x180501003020070081a0, 0x1c06014020200400c1b0, 0x1c06014020200400c1c0, 0x1c06014020200400c1d0, 0x1c06014020200400c1e0, 0x1c06010020200500c1f0, 0x1c06010020200500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_7 : ∀ m ∈ g2_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_7 all_nil (by decide +kernel)

def g2_8 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020200500c210, 0x1c06010020200500c220, 0x1c05010020200600c230, 0x1c05010020200600c240, 0x1c05010020200600c250, 0x1c05010020200600c260, 0x1805010020200700c270, 0x1805010020200700c280, 0x1805010020200700c290, 0x1805010020200700c2a0, 0x1c0600c02020050102b0, 0x1c0600c02020050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_8 : ∀ m ∈ g2_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_8 all_nil (by decide +kernel)

def g2_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c02020050102d0, 0x1c0600c02020050102e0, 0x1c0500c02020060102f0, 0x1c0500c0202006010300, 0x1c0500c0202006010310, 0x1c0500c0202006010320, 0x180500c0202007010330, 0x180500c0202007010340, 0x180500c0202007010350, 0x180500c0202007010360, 0x1c0400c0202006014370, 0x1c0400c0202006014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_9 : ∀ m ∈ g2_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_9 all_nil (by decide +kernel)

def g2_10 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0202006014390, 0x1c0400c02020060143a0, 0x180400c02020070143b0, 0x180400c02020070143c0, 0x180400c02020070143d0, 0x180400c02020070143e0, 0x140400c02020070183f0, 0x140400c0202007018400, 0x140400c0202007018410, 0x140400c0202007018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_10 : ∀ m ∈ g2_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_10 all_nil (by decide +kernel)

def g2 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008082]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2 : ∀ m ∈ g2, Dead 8 m.1 m.2 :=
  dead_group (g2_1 ++ (g2_2 ++ (g2_3 ++ (g2_4 ++ (g2_5 ++ (g2_6 ++ (g2_7 ++ (g2_8 ++ (g2_9 ++ g2_10))))))))) 6 8 g2 (all_append d2_1 (all_append d2_2 (all_append d2_3 (all_append d2_4 (all_append d2_5 (all_append d2_6 (all_append d2_7 (all_append d2_8 (all_append d2_9 d2_10))))))))) (by decide +kernel)

def g3_1 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008431, 0x1c060140400c02024430, 0x70180501003024011, 0x70180501003008011, 0x1c060140400c02024010, 0x7018050100200c431, 0x1c060140400803024430, 0x70180501002024081, 0x7018050100200c081, 0x1c060140400803024080, 0x70180500c02010641, 0x1c060140300804024640]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_1 : ∀ m ∈ g3_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_1 all_nil (by decide +kernel)

def g3_2 : List (ℕ × List ℕ) := decodeGroup [0x70180500c02010651, 0x1c060140300804024650, 0x70180500c02010661, 0x1c060140300804024660, 0x70180500c02010671, 0x1c060140300804024670, 0x70180400c02014681, 0x1c060100300805024680, 0x70180400c02014691, 0x1c060100300805024690, 0x70180400c020146a1, 0x1c0601003008050246a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_2 : ∀ m ∈ g3_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_2 all_nil (by decide +kernel)

def g3_3 : List (ℕ × List ℕ) := decodeGroup [0x70180400c020146b1, 0x1c0601003008050246b0, 0x70140400c020186c1, 0x1c0501003008060246c0, 0x70140400c020186d1, 0x1c0501003008060246d0, 0x70140400c020186e1, 0x1c0501003008060246e0, 0x70140400c020186f1, 0x1c0501003008060246f0, 0x60140400c0201c701, 0x18050100300807024700]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_3 : ∀ m ∈ g3_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_3 all_nil (by decide +kernel)

def g3_4 : List (ℕ × List ℕ) := decodeGroup [0x60140400c0201c711, 0x18050100300807024710, 0x60140400c0201c721, 0x18050100300807024720, 0x60140400c0201c731, 0x18050100300807024730, 0x7018050100900c011, 0x1c060140402403008010, 0x70180501009008081, 0x1c060140402403008080, 0x1c060140402403008090, 0x701805010090080a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_4 : ∀ m ∈ g3_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_4 all_nil (by decide +kernel)

def g3_5 : List (ℕ × List ℕ) := decodeGroup [0x7018050100900c0a1, 0x1c0601404024030080a0, 0x1c0601403024040080b0, 0x1c0601403024040080c0, 0x1c0601403024040080d0, 0x1c0601403024040080e0, 0x1c0601003024050080f0, 0x1c060100302405008100, 0x1c060100302405008110, 0x1c060100302405008120, 0x1c050100302406008130, 0x70140400c09018141]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_5 : ∀ m ∈ g3_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_5 all_nil (by decide +kernel)

def g3_6 : List (ℕ × List ℕ) := decodeGroup [0x1c050100302406008140, 0x70140400c09018151, 0x1c050100302406008150, 0x1c050100302406008160, 0x60140400c0901c171, 0x18050100302407008170, 0x18050100302407008180, 0x18050100302407008190, 0x60140400c0901c1a1, 0x180501003024070081a0, 0x1c06014020240400c1b0, 0x1c06014020240400c1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_6 : ∀ m ∈ g3_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_6 all_nil (by decide +kernel)

def g3_7 : List (ℕ × List ℕ) := decodeGroup [0x1c06014020240400c1d0, 0x1c06014020240400c1e0, 0x1c06010020240500c1f0, 0x1c06010020240500c200, 0x1c06010020240500c210, 0x1c06010020240500c220, 0x1c05010020240600c230, 0x1c05010020240600c240, 0x1c05010020240600c250, 0x1c05010020240600c260, 0x1805010020240700c270, 0x1805010020240700c280]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_7 : ∀ m ∈ g3_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_7 all_nil (by decide +kernel)

def g3_8 : List (ℕ × List ℕ) := decodeGroup [0x1805010020240700c290, 0x1805010020240700c2a0, 0x1c0600c02024050102b0, 0x1c0600c02024050102c0, 0x1c0600c02024050102d0, 0x1c0600c02024050102e0, 0x1c0500c02024060102f0, 0x1c0500c0202406010300, 0x1c0500c0202406010310, 0x1c0500c0202406010320, 0x180500c0202407010330, 0x180500c0202407010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_8 : ∀ m ∈ g3_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_8 all_nil (by decide +kernel)

def g3_9 : List (ℕ × List ℕ) := decodeGroup [0x180500c0202407010350, 0x180500c0202407010360, 0x1c0400c0202406014370, 0x1c0400c0202406014380, 0x1c0400c0202406014390, 0x1c0400c02024060143a0, 0x180400c02024070143b0, 0x180400c02024070143c0, 0x180400c02024070143d0, 0x180400c02024070143e0, 0x140400c02024070183f0, 0x140400c0202407018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_9 : ∀ m ∈ g3_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_9 all_nil (by decide +kernel)

def g3_10 : List (ℕ × List ℕ) := decodeGroup [0x140400c0202407018410, 0x140400c0202407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_10 : ∀ m ∈ g3_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_10 all_nil (by decide +kernel)

def g3 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008092]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3 : ∀ m ∈ g3, Dead 8 m.1 m.2 :=
  dead_group (g3_1 ++ (g3_2 ++ (g3_3 ++ (g3_4 ++ (g3_5 ++ (g3_6 ++ (g3_7 ++ (g3_8 ++ (g3_9 ++ g3_10))))))))) 6 8 g3 (all_append d3_1 (all_append d3_2 (all_append d3_3 (all_append d3_4 (all_append d3_5 (all_append d3_6 (all_append d3_7 (all_append d3_8 (all_append d3_9 d3_10))))))))) (by decide +kernel)

def g4_1 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008431, 0x1c060140400c02028430, 0x70180501003028081, 0x70180501003008081, 0x1c060140400c02028080, 0x7018050100200c431, 0x1c060140400803028430, 0x70180501002028011, 0x7018050100200c011, 0x1c060140400803028010, 0x70180500c02010741, 0x1c060140300804028740]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_1 : ∀ m ∈ g4_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_1 all_nil (by decide +kernel)

def g4_2 : List (ℕ × List ℕ) := decodeGroup [0x70180500c02010751, 0x1c060140300804028750, 0x70180500c02010761, 0x1c060140300804028760, 0x70180500c02010771, 0x1c060140300804028770, 0x70180400c02014781, 0x1c060100300805028780, 0x70180400c02014791, 0x1c060100300805028790, 0x70180400c020147a1, 0x1c0601003008050287a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_2 : ∀ m ∈ g4_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_2 all_nil (by decide +kernel)

def g4_3 : List (ℕ × List ℕ) := decodeGroup [0x70180400c020147b1, 0x1c0601003008050287b0, 0x70140400c020187c1, 0x1c0501003008060287c0, 0x70140400c020187d1, 0x1c0501003008060287d0, 0x70140400c020187e1, 0x1c0501003008060287e0, 0x70140400c020187f1, 0x1c0501003008060287f0, 0x60140400c0201c801, 0x18050100300807028800]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_3 : ∀ m ∈ g4_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_3 all_nil (by decide +kernel)

def g4_4 : List (ℕ × List ℕ) := decodeGroup [0x60140400c0201c811, 0x18050100300807028810, 0x60140400c0201c821, 0x18050100300807028820, 0x60140400c0201c831, 0x18050100300807028830, 0x7018050100a008011, 0x1c060140402803008010, 0x7018050100a00c081, 0x1c060140402803008080, 0x7018050100a008091, 0x7018050100a00c091]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_4 : ∀ m ∈ g4_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_4 all_nil (by decide +kernel)

def g4_5 : List (ℕ × List ℕ) := decodeGroup [0x1c060140402803008090, 0x1c0601404028030080a0, 0x70180500c0a0100b1, 0x1c0601403028040080b0, 0x1c0601403028040080c0, 0x1c0601403028040080d0, 0x70180500c0a0100e1, 0x1c0601403028040080e0, 0x70180400c0a0140f1, 0x1c0601003028050080f0, 0x1c060100302805008100, 0x1c060100302805008110]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_5 : ∀ m ∈ g4_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_5 all_nil (by decide +kernel)

def g4_6 : List (ℕ × List ℕ) := decodeGroup [0x70180400c0a014121, 0x1c060100302805008120, 0x70140400c0a018131, 0x1c050100302806008130, 0x1c050100302806008140, 0x1c050100302806008150, 0x70140400c0a018161, 0x1c050100302806008160, 0x18050100302807008170, 0x60140400c0a01c181, 0x18050100302807008180, 0x60140400c0a01c191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_6 : ∀ m ∈ g4_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_6 all_nil (by decide +kernel)

def g4_7 : List (ℕ × List ℕ) := decodeGroup [0x18050100302807008190, 0x180501003028070081a0, 0x1c06014020280400c1b0, 0x1c06014020280400c1c0, 0x1c06014020280400c1d0, 0x1c06014020280400c1e0, 0x1c06010020280500c1f0, 0x1c06010020280500c200, 0x1c06010020280500c210, 0x1c06010020280500c220, 0x1c05010020280600c230, 0x1c05010020280600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_7 : ∀ m ∈ g4_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_7 all_nil (by decide +kernel)

def g4_8 : List (ℕ × List ℕ) := decodeGroup [0x1c05010020280600c250, 0x1c05010020280600c260, 0x1805010020280700c270, 0x1805010020280700c280, 0x1805010020280700c290, 0x1805010020280700c2a0, 0x1c0600c02028050102b0, 0x1c0600c02028050102c0, 0x1c0600c02028050102d0, 0x1c0600c02028050102e0, 0x1c0500c02028060102f0, 0x1c0500c0202806010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_8 : ∀ m ∈ g4_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_8 all_nil (by decide +kernel)

def g4_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0202806010310, 0x1c0500c0202806010320, 0x180500c0202807010330, 0x180500c0202807010340, 0x180500c0202807010350, 0x180500c0202807010360, 0x1c0400c0202806014370, 0x1c0400c0202806014380, 0x1c0400c0202806014390, 0x1c0400c02028060143a0, 0x180400c02028070143b0, 0x180400c02028070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_9 : ∀ m ∈ g4_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_9 all_nil (by decide +kernel)

def g4_10 : List (ℕ × List ℕ) := decodeGroup [0x180400c02028070143d0, 0x180400c02028070143e0, 0x140400c02028070183f0, 0x140400c0202807018400, 0x140400c0202807018410, 0x140400c0202807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_10 : ∀ m ∈ g4_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_10 all_nil (by decide +kernel)

def g4 : List (ℕ × List ℕ) := decodeGroup [0x701805010030080a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4 : ∀ m ∈ g4, Dead 8 m.1 m.2 :=
  dead_group (g4_1 ++ (g4_2 ++ (g4_3 ++ (g4_4 ++ (g4_5 ++ (g4_6 ++ (g4_7 ++ (g4_8 ++ (g4_9 ++ g4_10))))))))) 6 8 g4 (all_append d4_1 (all_append d4_2 (all_append d4_3 (all_append d4_4 (all_append d4_5 (all_append d4_6 (all_append d4_7 (all_append d4_8 (all_append d4_9 d4_10))))))))) (by decide +kernel)

def g5_1 : List (ℕ × List ℕ) := decodeGroup [0x70180500c04008431, 0x1c06014030100202c430, 0x70180500c0402c0d1, 0x70180500c040080d1, 0x1c06014030100202c0d0, 0x70180500c02010431, 0x1c06014030080402c430, 0x70180500c0202c0e1, 0x70180500c020100e1, 0x1c06014030080402c0e0, 0x7018050100200c441, 0x1c06014040080302c440]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_1 : ∀ m ∈ g5_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_1 all_nil (by decide +kernel)

def g5_2 : List (ℕ × List ℕ) := decodeGroup [0x7018050100200c841, 0x1c06014040080302c840, 0x7018050100200c641, 0x1c06014040080302c640, 0x7018050100200c851, 0x1c06014040080302c850, 0x70180301002014861, 0x1c0600c040080502c860, 0x70180301002014871, 0x1c0600c040080502c870, 0x70180301002014881, 0x1c0600c040080502c880]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_2 : ∀ m ∈ g5_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_2 all_nil (by decide +kernel)

def g5_3 : List (ℕ × List ℕ) := decodeGroup [0x70180301002014891, 0x1c0600c040080502c890, 0x701403010020188a1, 0x1c0500c040080602c8a0, 0x701403010020188b1, 0x1c0500c040080602c8b0, 0x701403010020188c1, 0x1c0500c040080602c8c0, 0x701403010020188d1, 0x1c0500c040080602c8d0, 0x6014030100201c8e1, 0x180500c040080702c8e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_3 : ∀ m ∈ g5_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_3 all_nil (by decide +kernel)

def g5_4 : List (ℕ × List ℕ) := decodeGroup [0x6014030100201c8f1, 0x180500c040080702c8f0, 0x6014030100201c901, 0x180500c040080702c900, 0x6014030100201c911, 0x180500c040080702c910, 0x1c060140302c040080b0, 0x70180500c0b0080c1, 0x70180500c0b0100c1, 0x1c060140302c040080c0, 0x70180500c0b0100d1, 0x1c060140302c040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_4 : ∀ m ∈ g5_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_4 all_nil (by decide +kernel)

def g5_5 : List (ℕ × List ℕ) := decodeGroup [0x70180500c0b0080e1, 0x1c060140302c040080e0, 0x7018050100b00c011, 0x1c060140402c03008010, 0x1c060140402c03008080, 0x1c060140402c03008090, 0x7018050100b00c0a1, 0x1c060140402c030080a0, 0x7018030100b0140f1, 0x1c0600c0402c050080f0, 0x1c0600c0402c05008100, 0x1c0600c0402c05008110]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_5 : ∀ m ∈ g5_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_5 all_nil (by decide +kernel)

def g5_6 : List (ℕ × List ℕ) := decodeGroup [0x7018030100b014121, 0x1c0600c0402c05008120, 0x1c0500c0402c06008130, 0x7014030100b018141, 0x1c0500c0402c06008140, 0x7014030100b018151, 0x1c0500c0402c06008150, 0x1c0500c0402c06008160, 0x6014030100b01c171, 0x180500c0402c07008170, 0x180500c0402c07008180, 0x180500c0402c07008190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_6 : ∀ m ∈ g5_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_6 all_nil (by decide +kernel)

def g5_7 : List (ℕ × List ℕ) := decodeGroup [0x6014030100b01c1a1, 0x180500c0402c070081a0, 0x1c060140202c030101b0, 0x1c060140202c030101c0, 0x1c060140202c030101e0, 0x1c060140202c030101d0, 0x1c0600c0202c050102b0, 0x1c0600c0202c050102c0, 0x1c0600c0202c050102d0, 0x1c0600c0202c050102e0, 0x1c0500c0202c060102f0, 0x1c0500c0202c06010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_7 : ∀ m ∈ g5_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_7 all_nil (by decide +kernel)

def g5_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0202c06010310, 0x1c0500c0202c06010320, 0x180500c0202c07010330, 0x180500c0202c07010340, 0x180500c0202c07010350, 0x180500c0202c07010360, 0x1c060100202c0500c1f0, 0x1c060100202c0500c200, 0x1c060100202c0500c210, 0x1c060100202c0500c220, 0x1c050100202c0600c230, 0x1c050100202c0600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_8 : ∀ m ∈ g5_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_8 all_nil (by decide +kernel)

def g5_9 : List (ℕ × List ℕ) := decodeGroup [0x1c050100202c0600c250, 0x1c050100202c0600c260, 0x18050100202c0700c270, 0x18050100202c0700c280, 0x18050100202c0700c290, 0x18050100202c0700c2a0, 0x1c030100202c06014370, 0x1c030100202c06014380, 0x1c030100202c06014390, 0x1c030100202c060143a0, 0x18030100202c070143b0, 0x18030100202c070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_9 : ∀ m ∈ g5_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_9 all_nil (by decide +kernel)

def g5_10 : List (ℕ × List ℕ) := decodeGroup [0x18030100202c070143d0, 0x18030100202c070143e0, 0x14030100202c070183f0, 0x14030100202c07018400, 0x14030100202c07018410, 0x14030100202c07018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_10 : ∀ m ∈ g5_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_10 all_nil (by decide +kernel)

def g5 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040080b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5 : ∀ m ∈ g5, Dead 8 m.1 m.2 :=
  dead_group (g5_1 ++ (g5_2 ++ (g5_3 ++ (g5_4 ++ (g5_5 ++ (g5_6 ++ (g5_7 ++ (g5_8 ++ (g5_9 ++ g5_10))))))))) 6 8 g5 (all_append d5_1 (all_append d5_2 (all_append d5_3 (all_append d5_4 (all_append d5_5 (all_append d5_6 (all_append d5_7 (all_append d5_8 (all_append d5_9 d5_10))))))))) (by decide +kernel)

def g6_1 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040300e1, 0x70180500c040080e1, 0x1c0601403010020300e0, 0x70180500c04008431, 0x1c060140301002030430, 0x70180500c020300d1, 0x70180500c020100d1, 0x1c0601403008040300d0, 0x70180500c02010431, 0x1c060140300804030430, 0x7018050100200c921, 0x1c060140400803030920]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_1 : ∀ m ∈ g6_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_1 all_nil (by decide +kernel)

def g6_2 : List (ℕ × List ℕ) := decodeGroup [0x7018050100200c551, 0x1c060140400803030550, 0x7018050100200c931, 0x1c060140400803030930, 0x7018050100200c761, 0x1c060140400803030760, 0x70180301002014941, 0x1c0600c0400805030940, 0x70180301002014951, 0x1c0600c0400805030950, 0x70180301002014961, 0x1c0600c0400805030960]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_2 : ∀ m ∈ g6_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_2 all_nil (by decide +kernel)

def g6_3 : List (ℕ × List ℕ) := decodeGroup [0x70180301002014971, 0x1c0600c0400805030970, 0x70140301002018981, 0x1c0500c0400806030980, 0x70140301002018991, 0x1c0500c0400806030990, 0x701403010020189a1, 0x1c0500c04008060309a0, 0x701403010020189b1, 0x1c0500c04008060309b0, 0x6014030100201c9c1, 0x180500c04008070309c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_3 : ∀ m ∈ g6_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_3 all_nil (by decide +kernel)

def g6_4 : List (ℕ × List ℕ) := decodeGroup [0x6014030100201c9d1, 0x180500c04008070309d0, 0x6014030100201c9e1, 0x180500c04008070309e0, 0x6014030100201c9f1, 0x180500c04008070309f0, 0x70180500c0c0080b1, 0x70180500c0c0100b1, 0x1c0601403030040080b0, 0x1c0601403030040080c0, 0x70180500c0c0080d1, 0x1c0601403030040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_4 : ∀ m ∈ g6_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_4 all_nil (by decide +kernel)

def g6_5 : List (ℕ × List ℕ) := decodeGroup [0x70180500c0c0100e1, 0x1c0601403030040080e0, 0x1c060140403003008010, 0x1c060140403003008080, 0x1c060140403003008090, 0x1c0601404030030080a0, 0x1c0600c04030050080f0, 0x1c0600c0403005008100, 0x1c0600c0403005008110, 0x1c0600c0403005008120, 0x1c0500c0403006008130, 0x1c0500c0403006008140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_5 : ∀ m ∈ g6_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_5 all_nil (by decide +kernel)

def g6_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0403006008150, 0x1c0500c0403006008160, 0x180500c0403007008170, 0x180500c0403007008180, 0x180500c0403007008190, 0x180500c04030070081a0, 0x1c0601402030030101b0, 0x1c0601402030030101c0, 0x1c0601402030030101e0, 0x1c0601402030030101d0, 0x1c0600c02030050102b0, 0x1c0600c02030050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_6 : ∀ m ∈ g6_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_6 all_nil (by decide +kernel)

def g6_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c02030050102d0, 0x1c0600c02030050102e0, 0x1c0500c02030060102f0, 0x1c0500c0203006010300, 0x1c0500c0203006010310, 0x1c0500c0203006010320, 0x180500c0203007010330, 0x180500c0203007010340, 0x180500c0203007010350, 0x180500c0203007010360, 0x1c06010020300500c1f0, 0x1c06010020300500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_7 : ∀ m ∈ g6_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_7 all_nil (by decide +kernel)

def g6_8 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020300500c210, 0x1c06010020300500c220, 0x1c05010020300600c230, 0x1c05010020300600c240, 0x1c05010020300600c250, 0x1c05010020300600c260, 0x1805010020300700c270, 0x1805010020300700c280, 0x1805010020300700c290, 0x1805010020300700c2a0, 0x1c030100203006014370, 0x1c030100203006014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_8 : ∀ m ∈ g6_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_8 all_nil (by decide +kernel)

def g6_9 : List (ℕ × List ℕ) := decodeGroup [0x1c030100203006014390, 0x1c0301002030060143a0, 0x180301002030070143b0, 0x180301002030070143c0, 0x180301002030070143d0, 0x180301002030070143e0, 0x140301002030070183f0, 0x14030100203007018400, 0x14030100203007018410, 0x14030100203007018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_9 : ∀ m ∈ g6_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_9 all_nil (by decide +kernel)

def g6 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040080c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6 : ∀ m ∈ g6, Dead 8 m.1 m.2 :=
  dead_group (g6_1 ++ (g6_2 ++ (g6_3 ++ (g6_4 ++ (g6_5 ++ (g6_6 ++ (g6_7 ++ (g6_8 ++ g6_9)))))))) 6 8 g6 (all_append d6_1 (all_append d6_2 (all_append d6_3 (all_append d6_4 (all_append d6_5 (all_append d6_6 (all_append d6_7 (all_append d6_8 d6_9)))))))) (by decide +kernel)

def g7_1 : List (ℕ × List ℕ) := decodeGroup [0x70180500c04008431, 0x1c060140301002034430, 0x70180500c040340b1, 0x70180500c040080b1, 0x1c0601403010020340b0, 0x70180500c02010431, 0x1c060140300804034430, 0x70180500c020340c1, 0x70180500c020100c1, 0x1c0601403008040340c0, 0x7018050100200c461, 0x1c060140400803034460]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_1 : ∀ m ∈ g7_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_1 all_nil (by decide +kernel)

def g7_2 : List (ℕ × List ℕ) := decodeGroup [0x7018050100200ca01, 0x1c060140400803034a00, 0x7018050100200c661, 0x1c060140400803034660, 0x7018050100200ca11, 0x1c060140400803034a10, 0x70180301002014a21, 0x1c0600c0400805034a20, 0x70180301002014a31, 0x1c0600c0400805034a30, 0x70180301002014a41, 0x1c0600c0400805034a40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_2 : ∀ m ∈ g7_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_2 all_nil (by decide +kernel)

def g7_3 : List (ℕ × List ℕ) := decodeGroup [0x70180301002014a51, 0x1c0600c0400805034a50, 0x70140301002018a61, 0x1c0500c0400806034a60, 0x1c0500c04008a72, 0x70140301002034a71, 0x70140301002018a71, 0x1c0500c0400806034a70, 0x70140301002018a81, 0x1c0500c0400806034a80, 0x1c0500c04008a92, 0x70140301002034a91]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_3 : ∀ m ∈ g7_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_3 all_nil (by decide +kernel)

def g7_4 : List (ℕ × List ℕ) := decodeGroup [0x70140301002018a91, 0x1c0500c0400806034a90, 0x6014030100201caa1, 0x180500c0400807034aa0, 0x6014030100201cab1, 0x180500c0400807034ab0, 0x6014030100201cac1, 0x180500c0400807034ac0, 0x6014030100201cad1, 0x180500c0400807034ad0, 0x70180500c0d0100b1, 0x1c0601403034040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_4 : ∀ m ∈ g7_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_4 all_nil (by decide +kernel)

def g7_5 : List (ℕ × List ℕ) := decodeGroup [0x70180500c0d0080c1, 0x1c0601403034040080c0, 0x1c0601403034040080d0, 0x70180500c0d0080e1, 0x70180500c0d0100e1, 0x1c0601403034040080e0, 0x1c060140403403008010, 0x1c060140403403008080, 0x1c060140403403008090, 0x1c0601404034030080a0, 0x1c0600c04034050080f0, 0x1c0600c0403405008100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_5 : ∀ m ∈ g7_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_5 all_nil (by decide +kernel)

def g7_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c0403405008110, 0x1c0600c0403405008120, 0x1c0500c0403406008130, 0x1c0500c0403406008140, 0x1c0500c0403406008150, 0x1c0500c0403406008160, 0x180500c0403407008170, 0x180500c0403407008180, 0x180500c0403407008190, 0x180500c04034070081a0, 0x1c0601402034030101b0, 0x1c0601402034030101c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_6 : ∀ m ∈ g7_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_6 all_nil (by decide +kernel)

def g7_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0601402034030101e0, 0x1c0601402034030101d0, 0x1c0600c02034050102b0, 0x1c0600c02034050102c0, 0x1c0600c02034050102d0, 0x1c0600c02034050102e0, 0x1c0500c02034060102f0, 0x1c0500c0203406010300, 0x1c0500c0203406010310, 0x1c0500c0203406010320, 0x180500c0203407010330, 0x180500c0203407010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_7 : ∀ m ∈ g7_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_7 all_nil (by decide +kernel)

def g7_8 : List (ℕ × List ℕ) := decodeGroup [0x180500c0203407010350, 0x180500c0203407010360, 0x1c06010020340500c1f0, 0x1c06010020340500c200, 0x1c06010020340500c210, 0x1c06010020340500c220, 0x1c05010020340600c230, 0x1c05010020340600c240, 0x1c05010020340600c250, 0x1c05010020340600c260, 0x1805010020340700c270, 0x1805010020340700c280]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_8 : ∀ m ∈ g7_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_8 all_nil (by decide +kernel)

def g7_9 : List (ℕ × List ℕ) := decodeGroup [0x1805010020340700c290, 0x1805010020340700c2a0, 0x1c030100203406014370, 0x1c030100203406014380, 0x1c030100203406014390, 0x1c0301002034060143a0, 0x180301002034070143b0, 0x180301002034070143c0, 0x180301002034070143d0, 0x180301002034070143e0, 0x140301002034070183f0, 0x14030100203407018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_9 : ∀ m ∈ g7_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_9 all_nil (by decide +kernel)

def g7_10 : List (ℕ × List ℕ) := decodeGroup [0x14030100203407018410, 0x14030100203407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_10 : ∀ m ∈ g7_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_10 all_nil (by decide +kernel)

def g7 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040080d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7 : ∀ m ∈ g7, Dead 8 m.1 m.2 :=
  dead_group (g7_1 ++ (g7_2 ++ (g7_3 ++ (g7_4 ++ (g7_5 ++ (g7_6 ++ (g7_7 ++ (g7_8 ++ (g7_9 ++ g7_10))))))))) 6 8 g7 (all_append d7_1 (all_append d7_2 (all_append d7_3 (all_append d7_4 (all_append d7_5 (all_append d7_6 (all_append d7_7 (all_append d7_8 (all_append d7_9 d7_10))))))))) (by decide +kernel)

def g8_1 : List (ℕ × List ℕ) := decodeGroup [0x70180500c04008431, 0x1c060140301002038430, 0x70180500c040380c1, 0x70180500c040080c1, 0x1c0601403010020380c0, 0x70180500c02010431, 0x1c060140300804038430, 0x70180500c020380b1, 0x70180500c020100b1, 0x1c0601403008040380b0, 0x7018050100200c741, 0x1c060140400803038740]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_1 : ∀ m ∈ g8_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_1 all_nil (by decide +kernel)

def g8_2 : List (ℕ × List ℕ) := decodeGroup [0x7018050100200cae1, 0x1c060140400803038ae0, 0x7018050100200c571, 0x1c060140400803038570, 0x7018050100200caf1, 0x1c060140400803038af0, 0x70180301002014b01, 0x1c0600c0400805038b00, 0x1c0600c04008b12, 0x70180301002038b11, 0x70180301002014b11, 0x1c0600c0400805038b10]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_2 : ∀ m ∈ g8_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_2 all_nil (by decide +kernel)

def g8_3 : List (ℕ × List ℕ) := decodeGroup [0x70180301002014b21, 0x1c0600c0400805038b20, 0x1c0600c04008b32, 0x70180301002038b31, 0x70180301002014b31, 0x1c0600c0400805038b30, 0x70140301002018b41, 0x1c0500c0400806038b40, 0x70140301002018b51, 0x1c0500c0400806038b50, 0x70140301002018b61, 0x1c0500c0400806038b60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_3 : ∀ m ∈ g8_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_3 all_nil (by decide +kernel)

def g8_4 : List (ℕ × List ℕ) := decodeGroup [0x70140301002018b71, 0x1c0500c0400806038b70, 0x6014030100201cb81, 0x180500c0400807038b80, 0x6014030100201cb91, 0x180500c0400807038b90, 0x6014030100201cba1, 0x180500c0400807038ba0, 0x6014030100201cbb1, 0x180500c0400807038bb0, 0x70180500c0e0080b1, 0x1c0601403038040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_4 : ∀ m ∈ g8_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_4 all_nil (by decide +kernel)

def g8_5 : List (ℕ × List ℕ) := decodeGroup [0x70180500c0e0100c1, 0x1c0601403038040080c0, 0x70180500c0e0080d1, 0x70180500c0e0100d1, 0x1c0601403038040080d0, 0x1c0601403038040080e0, 0x7018050100e00c011, 0x1c060140403803008010, 0x1c060140403803008080, 0x1c060140403803008090, 0x7018050100e00c0a1, 0x1c0601404038030080a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_5 : ∀ m ∈ g8_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_5 all_nil (by decide +kernel)

def g8_6 : List (ℕ × List ℕ) := decodeGroup [0x7018030100e0140f1, 0x1c0600c04038050080f0, 0x1c0600c0403805008100, 0x1c0600c0403805008110, 0x7018030100e014121, 0x1c0600c0403805008120, 0x1c0500c0403806008130, 0x7014030100e018141, 0x1c0500c0403806008140, 0x7014030100e018151, 0x1c0500c0403806008150, 0x1c0500c0403806008160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_6 : ∀ m ∈ g8_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_6 all_nil (by decide +kernel)

def g8_7 : List (ℕ × List ℕ) := decodeGroup [0x6014030100e01c171, 0x180500c0403807008170, 0x180500c0403807008180, 0x180500c0403807008190, 0x6014030100e01c1a1, 0x180500c04038070081a0, 0x1c0601402038030101b0, 0x1c0601402038030101c0, 0x1c0601402038030101e0, 0x1c0601402038030101d0, 0x1c0600c02038050102b0, 0x1c0600c02038050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_7 : ∀ m ∈ g8_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_7 all_nil (by decide +kernel)

def g8_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c02038050102d0, 0x1c0600c02038050102e0, 0x1c0500c02038060102f0, 0x1c0500c0203806010300, 0x1c0500c0203806010310, 0x1c0500c0203806010320, 0x180500c0203807010330, 0x180500c0203807010340, 0x180500c0203807010350, 0x180500c0203807010360, 0x1c06010020380500c1f0, 0x1c06010020380500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_8 : ∀ m ∈ g8_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_8 all_nil (by decide +kernel)

def g8_9 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020380500c210, 0x1c06010020380500c220, 0x1c05010020380600c230, 0x1c05010020380600c240, 0x1c05010020380600c250, 0x1c05010020380600c260, 0x1805010020380700c270, 0x1805010020380700c280, 0x1805010020380700c290, 0x1805010020380700c2a0, 0x1c030100203806014370, 0x1c030100203806014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_9 : ∀ m ∈ g8_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_9 all_nil (by decide +kernel)

def g8_10 : List (ℕ × List ℕ) := decodeGroup [0x1c030100203806014390, 0x1c0301002038060143a0, 0x180301002038070143b0, 0x180301002038070143c0, 0x180301002038070143d0, 0x180301002038070143e0, 0x140301002038070183f0, 0x14030100203807018400, 0x14030100203807018410, 0x14030100203807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_10 : ∀ m ∈ g8_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_10 all_nil (by decide +kernel)

def g8 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040080e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8 : ∀ m ∈ g8, Dead 8 m.1 m.2 :=
  dead_group (g8_1 ++ (g8_2 ++ (g8_3 ++ (g8_4 ++ (g8_5 ++ (g8_6 ++ (g8_7 ++ (g8_8 ++ (g8_9 ++ g8_10))))))))) 6 8 g8 (all_append d8_1 (all_append d8_2 (all_append d8_3 (all_append d8_4 (all_append d8_5 (all_append d8_6 (all_append d8_7 (all_append d8_8 (all_append d8_9 d8_10))))))))) (by decide +kernel)

def g9_1 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008431, 0x1c06010030140203c430, 0x70180400c0503c111, 0x70180400c05008111, 0x1c06010030140203c110, 0x70180400c02014431, 0x1c06010030080503c430, 0x70180400c0203c121, 0x70180400c02014121, 0x1c06010030080503c120, 0x7018040140200c481, 0x1c06010050080303c480]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_1 : ∀ m ∈ g9_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_1 all_nil (by decide +kernel)

def g9_2 : List (ℕ × List ℕ) := decodeGroup [0x7018040140200cbc1, 0x1c06010050080303cbc0, 0x7018040140200c681, 0x1c06010050080303c680, 0x7018040140200cbd1, 0x1c06010050080303cbd0, 0x70180301402010861, 0x1c0600c050080403c860, 0x70180301402010be1, 0x1c0600c050080403cbe0, 0x70180301402010a21, 0x1c0600c050080403ca20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_2 : ∀ m ∈ g9_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_2 all_nil (by decide +kernel)

def g9_3 : List (ℕ × List ℕ) := decodeGroup [0x70180301402010bf1, 0x1c0600c050080403cbf0, 0x70100301402018c01, 0x1c0400c050080603cc00, 0x70100301402018c11, 0x1c0400c050080603cc10, 0x70100301402018c21, 0x1c0400c050080603cc20, 0x70100301402018c31, 0x1c0400c050080603cc30, 0x6010030140201cc41, 0x180400c050080703cc40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_3 : ∀ m ∈ g9_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_3 all_nil (by decide +kernel)

def g9_4 : List (ℕ × List ℕ) := decodeGroup [0x6010030140201cc51, 0x180400c050080703cc50, 0x6010030140201cc61, 0x180400c050080703cc60, 0x6010030140201cc71, 0x180400c050080703cc70, 0x1c060100303c050080f0, 0x70180400c0f008101, 0x70180400c0f014101, 0x1c060100303c05008100, 0x70180400c0f014111, 0x1c060100303c05008110]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_4 : ∀ m ∈ g9_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_4 all_nil (by decide +kernel)

def g9_5 : List (ℕ × List ℕ) := decodeGroup [0x70180400c0f008121, 0x1c060100303c05008120, 0x7018040140f00c011, 0x1c060100503c03008010, 0x1c060100503c03008080, 0x1c060100503c03008090, 0x7018040140f00c0a1, 0x1c060100503c030080a0, 0x7018030140f0100b1, 0x1c0600c0503c040080b0, 0x1c0600c0503c040080c0, 0x1c0600c0503c040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_5 : ∀ m ∈ g9_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_5 all_nil (by decide +kernel)

def g9_6 : List (ℕ × List ℕ) := decodeGroup [0x7018030140f0100e1, 0x1c0600c0503c040080e0, 0x1c0400c0503c06008130, 0x7010030140f018141, 0x1c0400c0503c06008140, 0x7010030140f018151, 0x1c0400c0503c06008150, 0x1c0400c0503c06008160, 0x6010030140f01c171, 0x180400c0503c07008170, 0x180400c0503c07008180, 0x180400c0503c07008190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_6 : ∀ m ∈ g9_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_6 all_nil (by decide +kernel)

def g9_7 : List (ℕ × List ℕ) := decodeGroup [0x6010030140f01c1a1, 0x180400c0503c070081a0, 0x1c060100203c030141f0, 0x1c060100203c03014200, 0x1c060100203c03014220, 0x1c060100203c03014210, 0x1c0600c0203c040142b0, 0x7018030080f0102c1, 0x1c0600c0203c040142c0, 0x7018030080f0102e1, 0x1c0600c0203c040142e0, 0x1c0600c0203c040142d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_7 : ∀ m ∈ g9_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_7 all_nil (by decide +kernel)

def g9_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0203c06014370, 0x1c0400c0203c06014380, 0x1c0400c0203c06014390, 0x1c0400c0203c060143a0, 0x180400c0203c070143b0, 0x180400c0203c070143c0, 0x180400c0203c070143d0, 0x180400c0203c070143e0, 0x1c060140203c0400c1b0, 0x1c060140203c0400c1c0, 0x1c060140203c0400c1d0, 0x1c060140203c0400c1e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_8 : ∀ m ∈ g9_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_8 all_nil (by decide +kernel)

def g9_9 : List (ℕ × List ℕ) := decodeGroup [0x1c040140203c0600c230, 0x1c040140203c0600c240, 0x1c040140203c0600c250, 0x1c040140203c0600c260, 0x18040140203c0700c270, 0x18040140203c0700c280, 0x18040140203c0700c290, 0x18040140203c0700c2a0, 0x1c030140203c060102f0, 0x1c030140203c06010300, 0x1c030140203c06010310, 0x1c030140203c06010320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_9 : ∀ m ∈ g9_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_9 all_nil (by decide +kernel)

def g9_10 : List (ℕ × List ℕ) := decodeGroup [0x18030140203c07010330, 0x18030140203c07010340, 0x18030140203c07010350, 0x18030140203c07010360, 0x10030140203c070183f0, 0x10030140203c07018400, 0x10030140203c07018410, 0x10030140203c07018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_10 : ∀ m ∈ g9_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_10 all_nil (by decide +kernel)

def g9 : List (ℕ × List ℕ) := decodeGroup [0x70180400c050080f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9 : ∀ m ∈ g9, Dead 8 m.1 m.2 :=
  dead_group (g9_1 ++ (g9_2 ++ (g9_3 ++ (g9_4 ++ (g9_5 ++ (g9_6 ++ (g9_7 ++ (g9_8 ++ (g9_9 ++ g9_10))))))))) 6 8 g9 (all_append d9_1 (all_append d9_2 (all_append d9_3 (all_append d9_4 (all_append d9_5 (all_append d9_6 (all_append d9_7 (all_append d9_8 (all_append d9_9 d9_10))))))))) (by decide +kernel)

def g10_1 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05040121, 0x70180400c05008121, 0x1c060100301402040120, 0x70180400c05008431, 0x1c060100301402040430, 0x70180400c02040111, 0x70180400c02014111, 0x1c060100300805040110, 0x70180400c02014431, 0x1c060100300805040430, 0x7018040140200cc81, 0x1c060100500803040c80]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_1 : ∀ m ∈ g10_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_1 all_nil (by decide +kernel)

def g10_2 : List (ℕ × List ℕ) := decodeGroup [0x7018040140200c591, 0x1c060100500803040590, 0x7018040140200cc91, 0x1c060100500803040c90, 0x7018040140200c7a1, 0x1c0601005008030407a0, 0x70180301402010ca1, 0x1c0600c0500804040ca0, 0x70180301402010951, 0x1c0600c0500804040950, 0x70180301402010cb1, 0x1c0600c0500804040cb0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_2 : ∀ m ∈ g10_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_2 all_nil (by decide +kernel)

def g10_3 : List (ℕ × List ℕ) := decodeGroup [0x70180301402010b21, 0x1c0600c0500804040b20, 0x70100301402018cc1, 0x1c0400c0500806040cc0, 0x70100301402018cd1, 0x1c0400c0500806040cd0, 0x70100301402018ce1, 0x1c0400c0500806040ce0, 0x70100301402018cf1, 0x1c0400c0500806040cf0, 0x6010030140201cd01, 0x180400c0500807040d00]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_3 : ∀ m ∈ g10_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_3 all_nil (by decide +kernel)

def g10_4 : List (ℕ × List ℕ) := decodeGroup [0x6010030140201cd11, 0x180400c0500807040d10, 0x6010030140201cd21, 0x180400c0500807040d20, 0x6010030140201cd31, 0x180400c0500807040d30, 0x70180400c100080f1, 0x70180400c100140f1, 0x1c0601003040050080f0, 0x1c060100304005008100, 0x70180400c10008111, 0x1c060100304005008110]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_4 : ∀ m ∈ g10_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_4 all_nil (by decide +kernel)

def g10_5 : List (ℕ × List ℕ) := decodeGroup [0x70180400c10014121, 0x1c060100304005008120, 0x1c060100504003008010, 0x1c060100504003008080, 0x1c060100504003008090, 0x1c0601005040030080a0, 0x1c0600c05040040080b0, 0x1c0600c05040040080c0, 0x1c0600c05040040080d0, 0x1c0600c05040040080e0, 0x1c0400c0504006008130, 0x1c0400c0504006008140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_5 : ∀ m ∈ g10_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_5 all_nil (by decide +kernel)

def g10_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0504006008150, 0x1c0400c0504006008160, 0x180400c0504007008170, 0x180400c0504007008180, 0x180400c0504007008190, 0x180400c05040070081a0, 0x1c0601002040030141f0, 0x1c060100204003014200, 0x1c060100204003014220, 0x1c060100204003014210, 0x1c0600c02040040142b0, 0x1c0600c02040040142c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_6 : ∀ m ∈ g10_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_6 all_nil (by decide +kernel)

def g10_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c02040040142e0, 0x1c0600c02040040142d0, 0x1c0400c0204006014370, 0x1c0400c0204006014380, 0x1c0400c0204006014390, 0x1c0400c02040060143a0, 0x180400c02040070143b0, 0x180400c02040070143c0, 0x180400c02040070143d0, 0x180400c02040070143e0, 0x1c06014020400400c1b0, 0x1c06014020400400c1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_7 : ∀ m ∈ g10_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_7 all_nil (by decide +kernel)

def g10_8 : List (ℕ × List ℕ) := decodeGroup [0x1c06014020400400c1d0, 0x1c06014020400400c1e0, 0x1c04014020400600c230, 0x1c04014020400600c240, 0x1c04014020400600c250, 0x1c04014020400600c260, 0x1804014020400700c270, 0x1804014020400700c280, 0x1804014020400700c290, 0x1804014020400700c2a0, 0x1c0301402040060102f0, 0x1c030140204006010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_8 : ∀ m ∈ g10_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_8 all_nil (by decide +kernel)

def g10_9 : List (ℕ × List ℕ) := decodeGroup [0x1c030140204006010310, 0x1c030140204006010320, 0x18030140204007010330, 0x18030140204007010340, 0x18030140204007010350, 0x18030140204007010360, 0x100301402040070183f0, 0x10030140204007018400, 0x10030140204007018410, 0x10030140204007018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_9 : ∀ m ∈ g10_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_9 all_nil (by decide +kernel)

def g10 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008102]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10 : ∀ m ∈ g10, Dead 8 m.1 m.2 :=
  dead_group (g10_1 ++ (g10_2 ++ (g10_3 ++ (g10_4 ++ (g10_5 ++ (g10_6 ++ (g10_7 ++ (g10_8 ++ g10_9)))))))) 6 8 g10 (all_append d10_1 (all_append d10_2 (all_append d10_3 (all_append d10_4 (all_append d10_5 (all_append d10_6 (all_append d10_7 (all_append d10_8 d10_9)))))))) (by decide +kernel)

def g11_1 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008431, 0x1c060100301402044430, 0x70180400c050440f1, 0x70180400c050080f1, 0x1c0601003014020440f0, 0x70180400c02014431, 0x1c060100300805044430, 0x70180400c02044101, 0x70180400c02014101, 0x1c060100300805044100, 0x7018040140200c4a1, 0x1c0601005008030444a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_1 : ∀ m ∈ g11_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_1 all_nil (by decide +kernel)

def g11_2 : List (ℕ × List ℕ) := decodeGroup [0x7018040140200cd41, 0x1c060100500803044d40, 0x7018040140200c6a1, 0x1c0601005008030446a0, 0x7018040140200cd51, 0x1c060100500803044d50, 0x70180301402010881, 0x1c0600c0500804044880, 0x70180301402010d61, 0x1c0600c0500804044d60, 0x70180301402010a41, 0x1c0600c0500804044a40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_2 : ∀ m ∈ g11_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_2 all_nil (by decide +kernel)

def g11_3 : List (ℕ × List ℕ) := decodeGroup [0x70180301402010d71, 0x1c0600c0500804044d70, 0x70100301402018d81, 0x1c0400c0500806044d80, 0x1c0400c05008d92, 0x70100301402044d91, 0x70100301402018d91, 0x1c0400c0500806044d90, 0x70100301402018da1, 0x1c0400c0500806044da0, 0x1c0400c05008db2, 0x70100301402044db1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_3 : ∀ m ∈ g11_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_3 all_nil (by decide +kernel)

def g11_4 : List (ℕ × List ℕ) := decodeGroup [0x70100301402018db1, 0x1c0400c0500806044db0, 0x6010030140201cdc1, 0x180400c0500807044dc0, 0x6010030140201cdd1, 0x180400c0500807044dd0, 0x6010030140201cde1, 0x180400c0500807044de0, 0x6010030140201cdf1, 0x180400c0500807044df0, 0x70180400c110140f1, 0x1c0601003044050080f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_4 : ∀ m ∈ g11_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_4 all_nil (by decide +kernel)

def g11_5 : List (ℕ × List ℕ) := decodeGroup [0x70180400c11008101, 0x1c060100304405008100, 0x1c060100304405008110, 0x70180400c11008121, 0x70180400c11014121, 0x1c060100304405008120, 0x1c060100504403008010, 0x1c060100504403008080, 0x1c060100504403008090, 0x1c0601005044030080a0, 0x1c0600c05044040080b0, 0x1c0600c05044040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_5 : ∀ m ∈ g11_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_5 all_nil (by decide +kernel)

def g11_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c05044040080d0, 0x1c0600c05044040080e0, 0x1c0400c0504406008130, 0x1c0400c0504406008140, 0x1c0400c0504406008150, 0x1c0400c0504406008160, 0x180400c0504407008170, 0x180400c0504407008180, 0x180400c0504407008190, 0x180400c05044070081a0, 0x1c0601002044030141f0, 0x1c060100204403014200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_6 : ∀ m ∈ g11_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_6 all_nil (by decide +kernel)

def g11_7 : List (ℕ × List ℕ) := decodeGroup [0x1c060100204403014220, 0x1c060100204403014210, 0x1c0600c02044040142b0, 0x701803008110102c1, 0x1c0600c02044040142c0, 0x701803008110102e1, 0x1c0600c02044040142e0, 0x1c0600c02044040142d0, 0x1c0400c0204406014370, 0x1c0400c0204406014380, 0x1c0400c0204406014390, 0x1c0400c02044060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_7 : ∀ m ∈ g11_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_7 all_nil (by decide +kernel)

def g11_8 : List (ℕ × List ℕ) := decodeGroup [0x180400c02044070143b0, 0x180400c02044070143c0, 0x180400c02044070143d0, 0x180400c02044070143e0, 0x1c06014020440400c1b0, 0x1c06014020440400c1c0, 0x1c06014020440400c1d0, 0x1c06014020440400c1e0, 0x1c04014020440600c230, 0x1c04014020440600c240, 0x1c04014020440600c250, 0x1c04014020440600c260]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_8 : ∀ m ∈ g11_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_8 all_nil (by decide +kernel)

def g11_9 : List (ℕ × List ℕ) := decodeGroup [0x1804014020440700c270, 0x1804014020440700c280, 0x1804014020440700c290, 0x1804014020440700c2a0, 0x1c0301402044060102f0, 0x1c030140204406010300, 0x1c030140204406010310, 0x1c030140204406010320, 0x18030140204407010330, 0x18030140204407010340, 0x18030140204407010350, 0x18030140204407010360]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_9 : ∀ m ∈ g11_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_9 all_nil (by decide +kernel)

def g11_10 : List (ℕ × List ℕ) := decodeGroup [0x100301402044070183f0, 0x10030140204407018400, 0x10030140204407018410, 0x10030140204407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_10 : ∀ m ∈ g11_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_10 all_nil (by decide +kernel)

def g11 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008112]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11 : ∀ m ∈ g11, Dead 8 m.1 m.2 :=
  dead_group (g11_1 ++ (g11_2 ++ (g11_3 ++ (g11_4 ++ (g11_5 ++ (g11_6 ++ (g11_7 ++ (g11_8 ++ (g11_9 ++ g11_10))))))))) 6 8 g11 (all_append d11_1 (all_append d11_2 (all_append d11_3 (all_append d11_4 (all_append d11_5 (all_append d11_6 (all_append d11_7 (all_append d11_8 (all_append d11_9 d11_10))))))))) (by decide +kernel)

def g12_1 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008431, 0x1c060100301402048430, 0x70180400c05048101, 0x70180400c05008101, 0x1c060100301402048100, 0x70180400c02014431, 0x1c060100300805048430, 0x70180400c020480f1, 0x70180400c020140f1, 0x1c0601003008050480f0, 0x7018040140200c781, 0x1c060100500803048780]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_1 : ∀ m ∈ g12_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_1 all_nil (by decide +kernel)

def g12_2 : List (ℕ × List ℕ) := decodeGroup [0x7018040140200ce01, 0x1c060100500803048e00, 0x7018040140200c5b1, 0x1c0601005008030485b0, 0x7018040140200ce11, 0x1c060100500803048e10, 0x70180301402010b01, 0x1c0600c0500804048b00, 0x70180301402010e21, 0x1c0600c0500804048e20, 0x70180301402010971, 0x1c0600c0500804048970]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_2 : ∀ m ∈ g12_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_2 all_nil (by decide +kernel)

def g12_3 : List (ℕ × List ℕ) := decodeGroup [0x70180301402010e31, 0x1c0600c0500804048e30, 0x70100301402018e41, 0x1c0400c0500806048e40, 0x70100301402018e51, 0x1c0400c0500806048e50, 0x70100301402018e61, 0x1c0400c0500806048e60, 0x70100301402018e71, 0x1c0400c0500806048e70, 0x6010030140201ce81, 0x180400c0500807048e80]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_3 : ∀ m ∈ g12_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_3 all_nil (by decide +kernel)

def g12_4 : List (ℕ × List ℕ) := decodeGroup [0x6010030140201ce91, 0x180400c0500807048e90, 0x6010030140201cea1, 0x180400c0500807048ea0, 0x6010030140201ceb1, 0x180400c0500807048eb0, 0x70180400c120080f1, 0x1c0601003048050080f0, 0x70180400c12014101, 0x1c060100304805008100, 0x70180400c12008111, 0x70180400c12014111]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_4 : ∀ m ∈ g12_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_4 all_nil (by decide +kernel)

def g12_5 : List (ℕ × List ℕ) := decodeGroup [0x1c060100304805008110, 0x1c060100304805008120, 0x7018040141200c011, 0x1c060100504803008010, 0x1c060100504803008080, 0x1c060100504803008090, 0x7018040141200c0a1, 0x1c0601005048030080a0, 0x701803014120100b1, 0x1c0600c05048040080b0, 0x1c0600c05048040080c0, 0x1c0600c05048040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_5 : ∀ m ∈ g12_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_5 all_nil (by decide +kernel)

def g12_6 : List (ℕ × List ℕ) := decodeGroup [0x701803014120100e1, 0x1c0600c05048040080e0, 0x1c0400c0504806008130, 0x70100301412018141, 0x1c0400c0504806008140, 0x70100301412018151, 0x1c0400c0504806008150, 0x1c0400c0504806008160, 0x6010030141201c171, 0x180400c0504807008170, 0x180400c0504807008180, 0x180400c0504807008190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_6 : ∀ m ∈ g12_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_6 all_nil (by decide +kernel)

def g12_7 : List (ℕ × List ℕ) := decodeGroup [0x6010030141201c1a1, 0x180400c05048070081a0, 0x1c0601002048030141f0, 0x1c060100204803014200, 0x1c060100204803014220, 0x1c060100204803014210, 0x1c0600c02048040142b0, 0x1c0600c02048040142c0, 0x1c0600c02048040142e0, 0x1c0600c02048040142d0, 0x1c0400c0204806014370, 0x1c0400c0204806014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_7 : ∀ m ∈ g12_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_7 all_nil (by decide +kernel)

def g12_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0204806014390, 0x1c0400c02048060143a0, 0x180400c02048070143b0, 0x180400c02048070143c0, 0x180400c02048070143d0, 0x180400c02048070143e0, 0x1c06014020480400c1b0, 0x1c06014020480400c1c0, 0x1c06014020480400c1d0, 0x1c06014020480400c1e0, 0x1c04014020480600c230, 0x1c04014020480600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_8 : ∀ m ∈ g12_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_8 all_nil (by decide +kernel)

def g12_9 : List (ℕ × List ℕ) := decodeGroup [0x1c04014020480600c250, 0x1c04014020480600c260, 0x1804014020480700c270, 0x1804014020480700c280, 0x1804014020480700c290, 0x1804014020480700c2a0, 0x1c0301402048060102f0, 0x1c030140204806010300, 0x1c030140204806010310, 0x1c030140204806010320, 0x18030140204807010330, 0x18030140204807010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_9 : ∀ m ∈ g12_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_9 all_nil (by decide +kernel)

def g12_10 : List (ℕ × List ℕ) := decodeGroup [0x18030140204807010350, 0x18030140204807010360, 0x100301402048070183f0, 0x10030140204807018400, 0x10030140204807018410, 0x10030140204807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_10 : ∀ m ∈ g12_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_10 all_nil (by decide +kernel)

def g12 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008122]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12 : ∀ m ∈ g12, Dead 8 m.1 m.2 :=
  dead_group (g12_1 ++ (g12_2 ++ (g12_3 ++ (g12_4 ++ (g12_5 ++ (g12_6 ++ (g12_7 ++ (g12_8 ++ (g12_9 ++ g12_10))))))))) 6 8 g12 (all_append d12_1 (all_append d12_2 (all_append d12_3 (all_append d12_4 (all_append d12_5 (all_append d12_6 (all_append d12_7 (all_append d12_8 (all_append d12_9 d12_10))))))))) (by decide +kernel)

def g13_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008431, 0x1c05010030180204c430, 0x70140400c0604c151, 0x70140400c06008151, 0x1c05010030180204c150, 0x70140400c02018431, 0x1c05010030080604c430, 0x70140400c0204c161, 0x70140400c02018161, 0x1c05010030080604c160, 0x7014040180200c4c1, 0x1c05010060080304c4c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_1 : ∀ m ∈ g13_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_1 all_nil (by decide +kernel)

def g13_2 : List (ℕ × List ℕ) := decodeGroup [0x7014040180200cec1, 0x1c05010060080304cec0, 0x7014040180200c6c1, 0x1c05010060080304c6c0, 0x7014040180200ced1, 0x1c05010060080304ced0, 0x701403018020108a1, 0x1c0500c060080404c8a0, 0x70140301802010ee1, 0x1c0500c060080404cee0, 0x70140301802010a61, 0x1c0500c060080404ca60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_2 : ∀ m ∈ g13_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_2 all_nil (by decide +kernel)

def g13_3 : List (ℕ × List ℕ) := decodeGroup [0x70140301802010ef1, 0x1c0500c060080404cef0, 0x70100301802014c01, 0x1c0400c060080504cc00, 0x70100301802014f01, 0x1c0400c060080504cf00, 0x70100301802014d81, 0x1c0400c060080504cd80, 0x70100301802014f11, 0x1c0400c060080504cf10, 0x5010030180201cf21, 0x140400c060080704cf20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_3 : ∀ m ∈ g13_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_3 all_nil (by decide +kernel)

def g13_4 : List (ℕ × List ℕ) := decodeGroup [0x5010030180201cf31, 0x140400c060080704cf30, 0x5010030180201cf41, 0x140400c060080704cf40, 0x5010030180201cf51, 0x140400c060080704cf50, 0x1c050100304c06008130, 0x1c050100304c142, 0x70140400c13008141, 0x70140400c13018141, 0x1c050100304c06008140, 0x70140400c13018151]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_4 : ∀ m ∈ g13_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_4 all_nil (by decide +kernel)

def g13_5 : List (ℕ × List ℕ) := decodeGroup [0x1c050100304c06008150, 0x70140400c13008161, 0x1c050100304c06008160, 0x7014040181300c011, 0x1c050100604c03008010, 0x1c050100604c03008080, 0x1c050100604c03008090, 0x7014040181300c0a1, 0x1c050100604c030080a0, 0x1c0500c0604c040080b0, 0x1c0500c0604c040080c0, 0x1c0500c0604c040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_5 : ∀ m ∈ g13_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_5 all_nil (by decide +kernel)

def g13_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0604c040080e0, 0x1c0400c0604c050080f0, 0x1c0400c0604c05008100, 0x1c0400c0604c05008110, 0x1c0400c0604c05008120, 0x5010030181301c171, 0x140400c0604c07008170, 0x140400c0604c07008180, 0x140400c0604c07008190, 0x5010030181301c1a1, 0x140400c0604c070081a0, 0x7014040081300c231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_6 : ∀ m ∈ g13_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_6 all_nil (by decide +kernel)

def g13_7 : List (ℕ × List ℕ) := decodeGroup [0x1c050100204c03018230, 0x1c050100204c03018240, 0x1c050100204c03018260, 0x7014040081300c251, 0x1c050100204c03018250, 0x1c0500c0204c040182f0, 0x1c0500c0204c04018300, 0x1c0500c0204c04018320, 0x1c0500c0204c04018310, 0x1c0400c0204c05018370, 0x1c0400c0204c05018380, 0x1c0400c0204c050183a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_7 : ∀ m ∈ g13_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_7 all_nil (by decide +kernel)

def g13_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0204c05018390, 0x5010030081301c3f1, 0x140400c0204c070183f0, 0x140400c0204c07018400, 0x140400c0204c07018410, 0x5010030081301c421, 0x140400c0204c07018420, 0x1c050180204c0400c1b0, 0x1c050180204c0400c1c0, 0x1c050180204c0400c1d0, 0x1c050180204c0400c1e0, 0x1c040180204c0500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_8 : ∀ m ∈ g13_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_8 all_nil (by decide +kernel)

def g13_9 : List (ℕ × List ℕ) := decodeGroup [0x1c040180204c0500c200, 0x1c040180204c0500c210, 0x1c040180204c0500c220, 0x14040180204c0700c270, 0x14040180204c0700c280, 0x14040180204c0700c290, 0x14040180204c0700c2a0, 0x1c030180204c050102b0, 0x1c030180204c050102c0, 0x1c030180204c050102d0, 0x1c030180204c050102e0, 0x14030180204c07010330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_9 : ∀ m ∈ g13_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_9 all_nil (by decide +kernel)

def g13_10 : List (ℕ × List ℕ) := decodeGroup [0x14030180204c07010340, 0x14030180204c07010350, 0x14030180204c07010360, 0x10030180204c070143b0, 0x10030180204c070143c0, 0x10030180204c070143d0, 0x10030180204c070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_10 : ∀ m ∈ g13_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_10 all_nil (by decide +kernel)

def g13 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008132]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13 : ∀ m ∈ g13, Dead 8 m.1 m.2 :=
  dead_group (g13_1 ++ (g13_2 ++ (g13_3 ++ (g13_4 ++ (g13_5 ++ (g13_6 ++ (g13_7 ++ (g13_8 ++ (g13_9 ++ g13_10))))))))) 6 8 g13 (all_append d13_1 (all_append d13_2 (all_append d13_3 (all_append d13_4 (all_append d13_5 (all_append d13_6 (all_append d13_7 (all_append d13_8 (all_append d13_9 d13_10))))))))) (by decide +kernel)

def g14_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06050161, 0x70140400c06008161, 0x1c050100301802050160, 0x70140400c06008431, 0x1c050100301802050430, 0x70140400c02050151, 0x70140400c02018151, 0x1c050100300806050150, 0x70140400c02018431, 0x1c050100300806050430, 0x7014040180200cf61, 0x1c050100600803050f60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_1 : ∀ m ∈ g14_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_1 all_nil (by decide +kernel)

def g14_2 : List (ℕ × List ℕ) := decodeGroup [0x7014040180200c5d1, 0x1c0501006008030505d0, 0x7014040180200cf71, 0x1c050100600803050f70, 0x7014040180200c7e1, 0x1c0501006008030507e0, 0x70140301802010f81, 0x1c0500c0600804050f80, 0x70140301802010991, 0x1c0500c0600804050990, 0x70140301802010f91, 0x1c0500c0600804050f90]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_2 : ∀ m ∈ g14_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_2 all_nil (by decide +kernel)

def g14_3 : List (ℕ × List ℕ) := decodeGroup [0x70140301802010b61, 0x1c0500c0600804050b60, 0x70100301802014fa1, 0x1c0400c0600805050fa0, 0x70100301802014cd1, 0x1c0400c0600805050cd0, 0x70100301802014fb1, 0x1c0400c0600805050fb0, 0x70100301802014e61, 0x1c0400c0600805050e60, 0x140400c06008fc2, 0x50100301802050fc1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_3 : ∀ m ∈ g14_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_3 all_nil (by decide +kernel)

def g14_4 : List (ℕ × List ℕ) := decodeGroup [0x5010030180201cfc1, 0x140400c0600807050fc0, 0x5010030180201cfd1, 0x140400c0600807050fd0, 0x140400c06008fe2, 0x50100301802050fe1, 0x5010030180201cfe1, 0x140400c0600807050fe0, 0x5010030180201cff1, 0x140400c0600807050ff0, 0x1c0501003050132, 0x70140400c14008131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_4 : ∀ m ∈ g14_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_4 all_nil (by decide +kernel)

def g14_5 : List (ℕ × List ℕ) := decodeGroup [0x70140400c14018131, 0x1c050100305006008130, 0x1c050100305006008140, 0x70140400c14008151, 0x1c050100305006008150, 0x70140400c14018161, 0x1c050100305006008160, 0x1c050100605003008010, 0x7014040181400c081, 0x1c050100605003008080, 0x7014040181400c091, 0x1c050100605003008090]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_5 : ∀ m ∈ g14_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_5 all_nil (by decide +kernel)

def g14_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0501006050030080a0, 0x701403018140100b1, 0x1c0500c06050040080b0, 0x1c0500c06050040080c0, 0x1c0500c06050040080d0, 0x701403018140100e1, 0x1c0500c06050040080e0, 0x701003018140140f1, 0x1c0400c06050050080f0, 0x1c0400c0605005008100, 0x1c0400c0605005008110, 0x70100301814014121]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_6 : ∀ m ∈ g14_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_6 all_nil (by decide +kernel)

def g14_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0605005008120, 0x140400c0605007008170, 0x5010030181401c181, 0x140400c0605007008180, 0x5010030181401c191, 0x140400c0605007008190, 0x140400c06050070081a0, 0x1c050100205003018230, 0x7014040081400c241, 0x1c050100205003018240, 0x7014040081400c261, 0x1c050100205003018260]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_7 : ∀ m ∈ g14_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_7 all_nil (by decide +kernel)

def g14_8 : List (ℕ × List ℕ) := decodeGroup [0x1c050100205003018250, 0x701403008140102f1, 0x1c0500c02050040182f0, 0x1c0500c0205004018300, 0x1c0500c0205004018320, 0x70140300814010311, 0x1c0500c0205004018310, 0x70100300814014371, 0x1c0400c0205005018370, 0x1c0400c0205005018380, 0x1c0400c02050050183a0, 0x70100300814014391]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_8 : ∀ m ∈ g14_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_8 all_nil (by decide +kernel)

def g14_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0205005018390, 0x140400c02050070183f0, 0x5010030081401c401, 0x140400c0205007018400, 0x5010030081401c411, 0x140400c0205007018410, 0x140400c0205007018420, 0x1c05018020500400c1b0, 0x1c05018020500400c1c0, 0x1c05018020500400c1d0, 0x1c05018020500400c1e0, 0x1c04018020500500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_9 : ∀ m ∈ g14_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_9 all_nil (by decide +kernel)

def g14_10 : List (ℕ × List ℕ) := decodeGroup [0x1c04018020500500c200, 0x1c04018020500500c210, 0x1c04018020500500c220, 0x1404018020500700c270, 0x1404018020500700c280, 0x1404018020500700c290, 0x1404018020500700c2a0, 0x1c0301802050050102b0, 0x1c0301802050050102c0, 0x1c0301802050050102d0, 0x1c0301802050050102e0, 0x14030180205007010330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_10 : ∀ m ∈ g14_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_10 all_nil (by decide +kernel)

def g14_11 : List (ℕ × List ℕ) := decodeGroup [0x14030180205007010340, 0x14030180205007010350, 0x14030180205007010360, 0x100301802050070143b0, 0x100301802050070143c0, 0x100301802050070143d0, 0x100301802050070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_11 : ∀ m ∈ g14_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_11 all_nil (by decide +kernel)

def g14 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008142]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14 : ∀ m ∈ g14, Dead 8 m.1 m.2 :=
  dead_group (g14_1 ++ (g14_2 ++ (g14_3 ++ (g14_4 ++ (g14_5 ++ (g14_6 ++ (g14_7 ++ (g14_8 ++ (g14_9 ++ (g14_10 ++ g14_11)))))))))) 6 8 g14 (all_append d14_1 (all_append d14_2 (all_append d14_3 (all_append d14_4 (all_append d14_5 (all_append d14_6 (all_append d14_7 (all_append d14_8 (all_append d14_9 (all_append d14_10 d14_11)))))))))) (by decide +kernel)

def g15_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008431, 0x1c050100301802054430, 0x70140400c06054131, 0x70140400c06008131, 0x1c050100301802054130, 0x70140400c02018431, 0x1c050100300806054430, 0x70140400c02054141, 0x70140400c02018141, 0x1c050100300806054140, 0x7014040180200c4e1, 0x1c0501006008030544e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_1 : ∀ m ∈ g15_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_1 all_nil (by decide +kernel)

def g15_2 : List (ℕ × List ℕ) := decodeGroup [0x7014040180200d001, 0x1c050100600803055000, 0x7014040180200c6e1, 0x1c0501006008030546e0, 0x7014040180200d011, 0x1c050100600803055010, 0x701403018020108c1, 0x1c0500c06008040548c0, 0x70140301802011021, 0x1c0500c0600804055020, 0x70140301802010a81, 0x1c0500c0600804054a80]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_2 : ∀ m ∈ g15_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_2 all_nil (by decide +kernel)

def g15_3 : List (ℕ × List ℕ) := decodeGroup [0x70140301802011031, 0x1c0500c0600804055030, 0x70100301802014c21, 0x1c0400c0600805054c20, 0x70100301802015041, 0x1c0400c0600805055040, 0x70100301802014da1, 0x1c0400c0600805054da0, 0x70100301802015051, 0x1c0400c0600805055050, 0x5010030180201d061, 0x140400c0600807055060]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_3 : ∀ m ∈ g15_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_3 all_nil (by decide +kernel)

def g15_4 : List (ℕ × List ℕ) := decodeGroup [0x5010030180201d071, 0x140400c0600807055070, 0x5010030180201d081, 0x140400c0600807055080, 0x5010030180201d091, 0x140400c0600807055090, 0x70140400c15018131, 0x1c050100305406008130, 0x70140400c15008141, 0x1c050100305406008140, 0x1c050100305406008150, 0x70140400c15008161]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_4 : ∀ m ∈ g15_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_4 all_nil (by decide +kernel)

def g15_5 : List (ℕ × List ℕ) := decodeGroup [0x70140400c15018161, 0x1c050100305406008160, 0x1c050100605403008010, 0x7014040181500c081, 0x1c050100605403008080, 0x7014040181500c091, 0x1c050100605403008090, 0x1c0501006054030080a0, 0x701403018150100b1, 0x1c0500c06054040080b0, 0x1c0500c06054040080c0, 0x1c0500c06054040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_5 : ∀ m ∈ g15_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_5 all_nil (by decide +kernel)

def g15_6 : List (ℕ × List ℕ) := decodeGroup [0x701403018150100e1, 0x1c0500c06054040080e0, 0x701003018150140f1, 0x1c0400c06054050080f0, 0x1c0400c0605405008100, 0x1c0400c0605405008110, 0x70100301815014121, 0x1c0400c0605405008120, 0x140400c0605407008170, 0x5010030181501c181, 0x140400c0605407008180, 0x5010030181501c191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_6 : ∀ m ∈ g15_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_6 all_nil (by decide +kernel)

def g15_7 : List (ℕ × List ℕ) := decodeGroup [0x140400c0605407008190, 0x140400c06054070081a0, 0x7014040081500c231, 0x1c050100205403018230, 0x1c050100205403018240, 0x1c050100205403018260, 0x7014040081500c251, 0x1c050100205403018250, 0x1c0500c02054040182f0, 0x1c0500c0205404018300, 0x1c0500c0205404018320, 0x1c0500c0205404018310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_7 : ∀ m ∈ g15_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_7 all_nil (by decide +kernel)

def g15_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0205405018370, 0x1c0400c0205405018380, 0x1c0400c02054050183a0, 0x1c0400c0205405018390, 0x5010030081501c3f1, 0x140400c02054070183f0, 0x140400c0205407018400, 0x140400c0205407018410, 0x5010030081501c421, 0x140400c0205407018420, 0x1c05018020540400c1b0, 0x1c05018020540400c1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_8 : ∀ m ∈ g15_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_8 all_nil (by decide +kernel)

def g15_9 : List (ℕ × List ℕ) := decodeGroup [0x1c05018020540400c1d0, 0x1c05018020540400c1e0, 0x1c04018020540500c1f0, 0x1c04018020540500c200, 0x1c04018020540500c210, 0x1c04018020540500c220, 0x1404018020540700c270, 0x1404018020540700c280, 0x1404018020540700c290, 0x1404018020540700c2a0, 0x1c0301802054050102b0, 0x1c0301802054050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_9 : ∀ m ∈ g15_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_9 all_nil (by decide +kernel)

def g15_10 : List (ℕ × List ℕ) := decodeGroup [0x1c0301802054050102d0, 0x1c0301802054050102e0, 0x14030180205407010330, 0x14030180205407010340, 0x14030180205407010350, 0x14030180205407010360, 0x100301802054070143b0, 0x100301802054070143c0, 0x100301802054070143d0, 0x100301802054070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_10 : ∀ m ∈ g15_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_10 all_nil (by decide +kernel)

def g15 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008152]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15 : ∀ m ∈ g15, Dead 8 m.1 m.2 :=
  dead_group (g15_1 ++ (g15_2 ++ (g15_3 ++ (g15_4 ++ (g15_5 ++ (g15_6 ++ (g15_7 ++ (g15_8 ++ (g15_9 ++ g15_10))))))))) 6 8 g15 (all_append d15_1 (all_append d15_2 (all_append d15_3 (all_append d15_4 (all_append d15_5 (all_append d15_6 (all_append d15_7 (all_append d15_8 (all_append d15_9 d15_10))))))))) (by decide +kernel)

def g16_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008431, 0x1c050100301802058430, 0x70140400c06058141, 0x70140400c06008141, 0x1c050100301802058140, 0x70140400c02018431, 0x1c050100300806058430, 0x70140400c02058131, 0x70140400c02018131, 0x1c050100300806058130, 0x7014040180200c7c1, 0x1c0501006008030587c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_1 : ∀ m ∈ g16_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_1 all_nil (by decide +kernel)

def g16_2 : List (ℕ × List ℕ) := decodeGroup [0x7014040180200d0a1, 0x1c0501006008030590a0, 0x7014040180200c5f1, 0x1c0501006008030585f0, 0x7014040180200d0b1, 0x1c0501006008030590b0, 0x70140301802010b41, 0x1c0500c0600804058b40, 0x701403018020110c1, 0x1c0500c06008040590c0, 0x701403018020109b1, 0x1c0500c06008040589b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_2 : ∀ m ∈ g16_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_2 all_nil (by decide +kernel)

def g16_3 : List (ℕ × List ℕ) := decodeGroup [0x701403018020110d1, 0x1c0500c06008040590d0, 0x70100301802014e41, 0x1c0400c0600805058e40, 0x701003018020150e1, 0x1c0400c06008050590e0, 0x70100301802014cf1, 0x1c0400c0600805058cf0, 0x701003018020150f1, 0x1c0400c06008050590f0, 0x5010030180201d101, 0x140400c0600807059100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_3 : ∀ m ∈ g16_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_3 all_nil (by decide +kernel)

def g16_4 : List (ℕ × List ℕ) := decodeGroup [0x5010030180201d111, 0x140400c0600807059110, 0x5010030180201d121, 0x140400c0600807059120, 0x5010030180201d131, 0x140400c0600807059130, 0x70140400c16008131, 0x1c050100305806008130, 0x70140400c16018141, 0x1c050100305806008140, 0x70140400c16008151, 0x70140400c16018151]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_4 : ∀ m ∈ g16_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_4 all_nil (by decide +kernel)

def g16_5 : List (ℕ × List ℕ) := decodeGroup [0x1c050100305806008150, 0x1c050100305806008160, 0x7014040181600c011, 0x1c050100605803008010, 0x1c050100605803008080, 0x1c050100605803008090, 0x7014040181600c0a1, 0x1c0501006058030080a0, 0x1c0500c06058040080b0, 0x1c0500c06058040080c0, 0x1c0500c06058040080d0, 0x1c0500c06058040080e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_5 : ∀ m ∈ g16_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_5 all_nil (by decide +kernel)

def g16_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c06058050080f0, 0x1c0400c0605805008100, 0x1c0400c0605805008110, 0x1c0400c0605805008120, 0x5010030181601c171, 0x140400c0605807008170, 0x140400c0605807008180, 0x140400c0605807008190, 0x5010030181601c1a1, 0x140400c06058070081a0, 0x1c050100205803018230, 0x7014040081600c241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_6 : ∀ m ∈ g16_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_6 all_nil (by decide +kernel)

def g16_7 : List (ℕ × List ℕ) := decodeGroup [0x1c050100205803018240, 0x7014040081600c261, 0x1c050100205803018260, 0x1c050100205803018250, 0x701403008160102f1, 0x1c0500c02058040182f0, 0x1c0500c0205804018300, 0x1c0500c0205804018320, 0x70140300816010311, 0x1c0500c0205804018310, 0x70100300816014371, 0x1c0400c0205805018370]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_7 : ∀ m ∈ g16_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_7 all_nil (by decide +kernel)

def g16_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0205805018380, 0x1c0400c02058050183a0, 0x70100300816014391, 0x1c0400c0205805018390, 0x140400c02058070183f0, 0x5010030081601c401, 0x140400c0205807018400, 0x5010030081601c411, 0x140400c0205807018410, 0x140400c0205807018420, 0x1c05018020580400c1b0, 0x1c05018020580400c1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_8 : ∀ m ∈ g16_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_8 all_nil (by decide +kernel)

def g16_9 : List (ℕ × List ℕ) := decodeGroup [0x1c05018020580400c1d0, 0x1c05018020580400c1e0, 0x1c04018020580500c1f0, 0x1c04018020580500c200, 0x1c04018020580500c210, 0x1c04018020580500c220, 0x1404018020580700c270, 0x1404018020580700c280, 0x1404018020580700c290, 0x1404018020580700c2a0, 0x1c0301802058050102b0, 0x1c0301802058050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_9 : ∀ m ∈ g16_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_9 all_nil (by decide +kernel)

def g16_10 : List (ℕ × List ℕ) := decodeGroup [0x1c0301802058050102d0, 0x1c0301802058050102e0, 0x14030180205807010330, 0x14030180205807010340, 0x14030180205807010350, 0x14030180205807010360, 0x100301802058070143b0, 0x100301802058070143c0, 0x100301802058070143d0, 0x100301802058070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_10 : ∀ m ∈ g16_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_10 all_nil (by decide +kernel)

def g16 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008162]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16 : ∀ m ∈ g16, Dead 8 m.1 m.2 :=
  dead_group (g16_1 ++ (g16_2 ++ (g16_3 ++ (g16_4 ++ (g16_5 ++ (g16_6 ++ (g16_7 ++ (g16_8 ++ (g16_9 ++ g16_10))))))))) 6 8 g16 (all_append d16_1 (all_append d16_2 (all_append d16_3 (all_append d16_4 (all_append d16_5 (all_append d16_6 (all_append d16_7 (all_append d16_8 (all_append d16_9 d16_10))))))))) (by decide +kernel)

def g17_1 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008431, 0x18050100301c0205c430, 0x60140400c0705c191, 0x60140400c07008191, 0x18050100301c0205c190, 0x60140400c0201c431, 0x1805010030080705c430, 0x60140400c0205c1a1, 0x60140400c0201c1a1, 0x1805010030080705c1a0, 0x60140401c0200c501, 0x1805010070080305c500]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_1 : ∀ m ∈ g17_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_1 all_nil (by decide +kernel)

def g17_2 : List (ℕ × List ℕ) := decodeGroup [0x60140401c0200d141, 0x1805010070080305d140, 0x60140401c0200c701, 0x1805010070080305c700, 0x60140401c0200d151, 0x1805010070080305d150, 0x60140301c020108e1, 0x180500c070080405c8e0, 0x60140301c02011161, 0x180500c070080405d160, 0x60140301c02010aa1, 0x180500c070080405caa0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_2 : ∀ m ∈ g17_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_2 all_nil (by decide +kernel)

def g17_3 : List (ℕ × List ℕ) := decodeGroup [0x60140301c02011171, 0x180500c070080405d170, 0x60100301c02014c41, 0x180400c070080505cc40, 0x60100301c02015181, 0x180400c070080505d180, 0x60100301c02014dc1, 0x180400c070080505cdc0, 0x60100301c02015191, 0x180400c070080505d190, 0x50100301c02018f21, 0x140400c070080605cf20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_3 : ∀ m ∈ g17_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_3 all_nil (by decide +kernel)

def g17_4 : List (ℕ × List ℕ) := decodeGroup [0x140400c070091a2, 0x50100301c0205d1a1, 0x50100301c020191a1, 0x140400c070080605d1a0, 0x50100301c02019061, 0x140400c070080605d060, 0x140400c070091b2, 0x50100301c0205d1b1, 0x50100301c020191b1, 0x140400c070080605d1b0, 0x18050100305c07008170, 0x60140400c17008181]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_4 : ∀ m ∈ g17_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_4 all_nil (by decide +kernel)

def g17_5 : List (ℕ × List ℕ) := decodeGroup [0x60140400c1701c181, 0x18050100305c07008180, 0x60140400c1701c191, 0x18050100305c07008190, 0x60140400c170081a1, 0x18050100305c070081a0, 0x18050100705c03008010, 0x60140401c1700c081, 0x18050100705c03008080, 0x60140401c1700c091, 0x18050100705c03008090, 0x18050100705c030080a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_5 : ∀ m ∈ g17_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_5 all_nil (by decide +kernel)

def g17_6 : List (ℕ × List ℕ) := decodeGroup [0x60140301c170100b1, 0x180500c0705c040080b0, 0x180500c0705c040080c0, 0x180500c0705c040080d0, 0x60140301c170100e1, 0x180500c0705c040080e0, 0x60100301c170140f1, 0x180400c0705c050080f0, 0x180400c0705c05008100, 0x180400c0705c05008110, 0x60100301c17014121, 0x180400c0705c05008120]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_6 : ∀ m ∈ g17_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_6 all_nil (by decide +kernel)

def g17_7 : List (ℕ × List ℕ) := decodeGroup [0x50100301c17018131, 0x140400c0705c06008130, 0x140400c0705c06008140, 0x140400c0705c06008150, 0x50100301c17018161, 0x140400c0705c06008160, 0x6014040081700c271, 0x18050100205c0301c270, 0x18050100205c0301c280, 0x18050100205c0301c2a0, 0x6014040081700c291, 0x18050100205c0301c290]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_7 : ∀ m ∈ g17_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_7 all_nil (by decide +kernel)

def g17_8 : List (ℕ × List ℕ) := decodeGroup [0x180500c0205c0401c330, 0x180500c0205c0401c340, 0x180500c0205c0401c360, 0x180500c0205c0401c350, 0x180400c0205c0501c3b0, 0x180400c0205c0501c3c0, 0x180400c0205c0501c3e0, 0x180400c0205c0501c3d0, 0x501003008170183f1, 0x140400c0205c0601c3f0, 0x140400c0205c0601c400, 0x140400c0205c0601c420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_8 : ∀ m ∈ g17_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_8 all_nil (by decide +kernel)

def g17_9 : List (ℕ × List ℕ) := decodeGroup [0x50100300817018411, 0x140400c0205c0601c410, 0x180501c0205c0400c1b0, 0x180501c0205c0400c1c0, 0x180501c0205c0400c1d0, 0x180501c0205c0400c1e0, 0x180401c0205c0500c1f0, 0x180401c0205c0500c200, 0x180401c0205c0500c210, 0x180401c0205c0500c220, 0x140401c0205c0600c230, 0x140401c0205c0600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_9 : ∀ m ∈ g17_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_9 all_nil (by decide +kernel)

def g17_10 : List (ℕ × List ℕ) := decodeGroup [0x140401c0205c0600c250, 0x140401c0205c0600c260, 0x180301c0205c050102b0, 0x180301c0205c050102c0, 0x180301c0205c050102d0, 0x180301c0205c050102e0, 0x140301c0205c060102f0, 0x140301c0205c06010300, 0x140301c0205c06010310, 0x140301c0205c06010320, 0x100301c0205c06014370, 0x100301c0205c06014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_10 : ∀ m ∈ g17_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_10 all_nil (by decide +kernel)

def g17_11 : List (ℕ × List ℕ) := decodeGroup [0x100301c0205c06014390, 0x100301c0205c060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_11 : ∀ m ∈ g17_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_11 all_nil (by decide +kernel)

def g17 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008172]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17 : ∀ m ∈ g17, Dead 8 m.1 m.2 :=
  dead_group (g17_1 ++ (g17_2 ++ (g17_3 ++ (g17_4 ++ (g17_5 ++ (g17_6 ++ (g17_7 ++ (g17_8 ++ (g17_9 ++ (g17_10 ++ g17_11)))))))))) 6 8 g17 (all_append d17_1 (all_append d17_2 (all_append d17_3 (all_append d17_4 (all_append d17_5 (all_append d17_6 (all_append d17_7 (all_append d17_8 (all_append d17_9 (all_append d17_10 d17_11)))))))))) (by decide +kernel)

def g18_1 : List (ℕ × List ℕ) := decodeGroup [0x60140400c070601a1, 0x60140400c070081a1, 0x18050100301c020601a0, 0x60140400c07008431, 0x18050100301c02060430, 0x60140400c02060191, 0x60140400c0201c191, 0x18050100300807060190, 0x60140400c0201c431, 0x18050100300807060430, 0x60140401c0200d1c1, 0x180501007008030611c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_1 : ∀ m ∈ g18_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_1 all_nil (by decide +kernel)

def g18_2 : List (ℕ × List ℕ) := decodeGroup [0x60140401c0200c611, 0x18050100700803060610, 0x60140401c0200d1d1, 0x180501007008030611d0, 0x60140401c0200c821, 0x18050100700803060820, 0x60140301c020111e1, 0x180500c07008040611e0, 0x60140301c020109d1, 0x180500c07008040609d0, 0x60140301c020111f1, 0x180500c07008040611f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_2 : ∀ m ∈ g18_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_2 all_nil (by decide +kernel)

def g18_3 : List (ℕ × List ℕ) := decodeGroup [0x60140301c02010ba1, 0x180500c0700804060ba0, 0x60100301c02015201, 0x180400c0700805061200, 0x60100301c02014d11, 0x180400c0700805060d10, 0x60100301c02015211, 0x180400c0700805061210, 0x60100301c02014ea1, 0x180400c0700805060ea0, 0x140400c07009222, 0x50100301c02061221]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_3 : ∀ m ∈ g18_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_3 all_nil (by decide +kernel)

def g18_4 : List (ℕ × List ℕ) := decodeGroup [0x50100301c02019221, 0x140400c0700806061220, 0x50100301c02018fd1, 0x140400c0700806060fd0, 0x140400c07009232, 0x50100301c02061231, 0x50100301c02019231, 0x140400c0700806061230, 0x50100301c02019121, 0x140400c0700806061120, 0x60140400c18008171, 0x60140400c1801c171]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_4 : ∀ m ∈ g18_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_4 all_nil (by decide +kernel)

def g18_5 : List (ℕ × List ℕ) := decodeGroup [0x18050100306007008170, 0x18050100306007008180, 0x60140400c18008191, 0x18050100306007008190, 0x60140400c1801c1a1, 0x180501003060070081a0, 0x60140401c1800c011, 0x18050100706003008010, 0x18050100706003008080, 0x18050100706003008090, 0x60140401c1800c0a1, 0x180501007060030080a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_5 : ∀ m ∈ g18_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_5 all_nil (by decide +kernel)

def g18_6 : List (ℕ × List ℕ) := decodeGroup [0x180500c07060040080b0, 0x180500c07060040080c0, 0x180500c07060040080d0, 0x180500c07060040080e0, 0x180400c07060050080f0, 0x180400c0706005008100, 0x180400c0706005008110, 0x180400c0706005008120, 0x140400c0706006008130, 0x50100301c18018141, 0x140400c0706006008140, 0x50100301c18018151]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_6 : ∀ m ∈ g18_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_6 all_nil (by decide +kernel)

def g18_7 : List (ℕ × List ℕ) := decodeGroup [0x140400c0706006008150, 0x140400c0706006008160, 0x1805010020600301c270, 0x1805010020600301c280, 0x1805010020600301c2a0, 0x1805010020600301c290, 0x180500c020600401c330, 0x180500c020600401c340, 0x180500c020600401c360, 0x180500c020600401c350, 0x180400c020600501c3b0, 0x180400c020600501c3c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_7 : ∀ m ∈ g18_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_7 all_nil (by decide +kernel)

def g18_8 : List (ℕ × List ℕ) := decodeGroup [0x180400c020600501c3e0, 0x180400c020600501c3d0, 0x140400c020600601c3f0, 0x140400c020600601c400, 0x140400c020600601c420, 0x140400c020600601c410, 0x180501c020600400c1b0, 0x180501c020600400c1c0, 0x180501c020600400c1d0, 0x180501c020600400c1e0, 0x180401c020600500c1f0, 0x180401c020600500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_8 : ∀ m ∈ g18_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_8 all_nil (by decide +kernel)

def g18_9 : List (ℕ × List ℕ) := decodeGroup [0x180401c020600500c210, 0x180401c020600500c220, 0x140401c020600600c230, 0x140401c020600600c240, 0x140401c020600600c250, 0x140401c020600600c260, 0x180301c02060050102b0, 0x180301c02060050102c0, 0x180301c02060050102d0, 0x180301c02060050102e0, 0x140301c02060060102f0, 0x140301c0206006010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_9 : ∀ m ∈ g18_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_9 all_nil (by decide +kernel)

def g18_10 : List (ℕ × List ℕ) := decodeGroup [0x140301c0206006010310, 0x140301c0206006010320, 0x100301c0206006014370, 0x100301c0206006014380, 0x100301c0206006014390, 0x100301c02060060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_10 : ∀ m ∈ g18_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_10 all_nil (by decide +kernel)

def g18 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008182]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18 : ∀ m ∈ g18, Dead 8 m.1 m.2 :=
  dead_group (g18_1 ++ (g18_2 ++ (g18_3 ++ (g18_4 ++ (g18_5 ++ (g18_6 ++ (g18_7 ++ (g18_8 ++ (g18_9 ++ g18_10))))))))) 6 8 g18 (all_append d18_1 (all_append d18_2 (all_append d18_3 (all_append d18_4 (all_append d18_5 (all_append d18_6 (all_append d18_7 (all_append d18_8 (all_append d18_9 d18_10))))))))) (by decide +kernel)

def g19_1 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008431, 0x18050100301c02064430, 0x60140400c07064171, 0x60140400c07008171, 0x18050100301c02064170, 0x60140400c0201c431, 0x18050100300807064430, 0x60140400c02064181, 0x60140400c0201c181, 0x18050100300807064180, 0x60140401c0200c521, 0x18050100700803064520]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_1 : ∀ m ∈ g19_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_1 all_nil (by decide +kernel)

def g19_2 : List (ℕ × List ℕ) := decodeGroup [0x60140401c0200d241, 0x18050100700803065240, 0x60140401c0200c721, 0x18050100700803064720, 0x60140401c0200d251, 0x18050100700803065250, 0x60140301c02010901, 0x180500c0700804064900, 0x60140301c02011261, 0x180500c0700804065260, 0x60140301c02010ac1, 0x180500c0700804064ac0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_2 : ∀ m ∈ g19_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_2 all_nil (by decide +kernel)

def g19_3 : List (ℕ × List ℕ) := decodeGroup [0x60140301c02011271, 0x180500c0700804065270, 0x60100301c02014c61, 0x180400c0700805064c60, 0x60100301c02015281, 0x180400c0700805065280, 0x60100301c02014de1, 0x180400c0700805064de0, 0x60100301c02015291, 0x180400c0700805065290, 0x50100301c02018f41, 0x140400c0700806064f40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_3 : ∀ m ∈ g19_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_3 all_nil (by decide +kernel)

def g19_4 : List (ℕ × List ℕ) := decodeGroup [0x50100301c020192a1, 0x140400c07008060652a0, 0x50100301c02019081, 0x140400c0700806065080, 0x50100301c020192b1, 0x140400c07008060652b0, 0x60140400c1901c171, 0x18050100306407008170, 0x60140400c19008181, 0x18050100306407008180, 0x18050100306407008190, 0x60140400c190081a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_4 : ∀ m ∈ g19_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_4 all_nil (by decide +kernel)

def g19_5 : List (ℕ × List ℕ) := decodeGroup [0x60140400c1901c1a1, 0x180501003064070081a0, 0x60140401c1900c011, 0x18050100706403008010, 0x18050100706403008080, 0x18050100706403008090, 0x60140401c1900c0a1, 0x180501007064030080a0, 0x180500c07064040080b0, 0x180500c07064040080c0, 0x180500c07064040080d0, 0x180500c07064040080e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_5 : ∀ m ∈ g19_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_5 all_nil (by decide +kernel)

def g19_6 : List (ℕ × List ℕ) := decodeGroup [0x180400c07064050080f0, 0x180400c0706405008100, 0x180400c0706405008110, 0x180400c0706405008120, 0x140400c0706406008130, 0x50100301c19018141, 0x140400c0706406008140, 0x50100301c19018151, 0x140400c0706406008150, 0x140400c0706406008160, 0x6014040081900c271, 0x1805010020640301c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_6 : ∀ m ∈ g19_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_6 all_nil (by decide +kernel)

def g19_7 : List (ℕ × List ℕ) := decodeGroup [0x1805010020640301c280, 0x1805010020640301c2a0, 0x6014040081900c291, 0x1805010020640301c290, 0x180500c020640401c330, 0x180500c020640401c340, 0x180500c020640401c360, 0x180500c020640401c350, 0x180400c020640501c3b0, 0x180400c020640501c3c0, 0x180400c020640501c3e0, 0x180400c020640501c3d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_7 : ∀ m ∈ g19_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_7 all_nil (by decide +kernel)

def g19_8 : List (ℕ × List ℕ) := decodeGroup [0x501003008190183f1, 0x140400c020640601c3f0, 0x140400c020640601c400, 0x140400c020640601c420, 0x50100300819018411, 0x140400c020640601c410, 0x180501c020640400c1b0, 0x180501c020640400c1c0, 0x180501c020640400c1d0, 0x180501c020640400c1e0, 0x180401c020640500c1f0, 0x180401c020640500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_8 : ∀ m ∈ g19_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_8 all_nil (by decide +kernel)

def g19_9 : List (ℕ × List ℕ) := decodeGroup [0x180401c020640500c210, 0x180401c020640500c220, 0x140401c020640600c230, 0x140401c020640600c240, 0x140401c020640600c250, 0x140401c020640600c260, 0x180301c02064050102b0, 0x180301c02064050102c0, 0x180301c02064050102d0, 0x180301c02064050102e0, 0x140301c02064060102f0, 0x140301c0206406010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_9 : ∀ m ∈ g19_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_9 all_nil (by decide +kernel)

def g19_10 : List (ℕ × List ℕ) := decodeGroup [0x140301c0206406010310, 0x140301c0206406010320, 0x100301c0206406014370, 0x100301c0206406014380, 0x100301c0206406014390, 0x100301c02064060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_10 : ∀ m ∈ g19_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_10 all_nil (by decide +kernel)

def g19 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008192]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19 : ∀ m ∈ g19, Dead 8 m.1 m.2 :=
  dead_group (g19_1 ++ (g19_2 ++ (g19_3 ++ (g19_4 ++ (g19_5 ++ (g19_6 ++ (g19_7 ++ (g19_8 ++ (g19_9 ++ g19_10))))))))) 6 8 g19 (all_append d19_1 (all_append d19_2 (all_append d19_3 (all_append d19_4 (all_append d19_5 (all_append d19_6 (all_append d19_7 (all_append d19_8 (all_append d19_9 d19_10))))))))) (by decide +kernel)

def g20_1 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008431, 0x18050100301c02068430, 0x60140400c07068181, 0x60140400c07008181, 0x18050100301c02068180, 0x60140400c0201c431, 0x18050100300807068430, 0x60140400c02068171, 0x60140400c0201c171, 0x18050100300807068170, 0x60140401c0200c801, 0x18050100700803068800]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_1 : ∀ m ∈ g20_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_1 all_nil (by decide +kernel)

def g20_2 : List (ℕ × List ℕ) := decodeGroup [0x60140401c0200d2c1, 0x180501007008030692c0, 0x60140401c0200c631, 0x18050100700803068630, 0x60140401c0200d2d1, 0x180501007008030692d0, 0x60140301c02010b81, 0x180500c0700804068b80, 0x60140301c020112e1, 0x180500c07008040692e0, 0x60140301c020109f1, 0x180500c07008040689f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_2 : ∀ m ∈ g20_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_2 all_nil (by decide +kernel)

def g20_3 : List (ℕ × List ℕ) := decodeGroup [0x60140301c020112f1, 0x180500c07008040692f0, 0x60100301c02014e81, 0x180400c0700805068e80, 0x60100301c02015301, 0x180400c0700805069300, 0x60100301c02014d31, 0x180400c0700805068d30, 0x60100301c02015311, 0x180400c0700805069310, 0x50100301c02019101, 0x140400c0700806069100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_3 : ∀ m ∈ g20_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_3 all_nil (by decide +kernel)

def g20_4 : List (ℕ × List ℕ) := decodeGroup [0x50100301c02019321, 0x140400c0700806069320, 0x50100301c02018ff1, 0x140400c0700806068ff0, 0x50100301c02019331, 0x140400c0700806069330, 0x60140400c1a008171, 0x18050100306807008170, 0x60140400c1a01c181, 0x18050100306807008180, 0x60140400c1a008191, 0x60140400c1a01c191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_4 : ∀ m ∈ g20_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_4 all_nil (by decide +kernel)

def g20_5 : List (ℕ × List ℕ) := decodeGroup [0x18050100306807008190, 0x180501003068070081a0, 0x18050100706803008010, 0x60140401c1a00c081, 0x18050100706803008080, 0x60140401c1a00c091, 0x18050100706803008090, 0x180501007068030080a0, 0x60140301c1a0100b1, 0x180500c07068040080b0, 0x180500c07068040080c0, 0x180500c07068040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_5 : ∀ m ∈ g20_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_5 all_nil (by decide +kernel)

def g20_6 : List (ℕ × List ℕ) := decodeGroup [0x60140301c1a0100e1, 0x180500c07068040080e0, 0x60100301c1a0140f1, 0x180400c07068050080f0, 0x180400c0706805008100, 0x180400c0706805008110, 0x60100301c1a014121, 0x180400c0706805008120, 0x50100301c1a018131, 0x140400c0706806008130, 0x140400c0706806008140, 0x140400c0706806008150]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_6 : ∀ m ∈ g20_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_6 all_nil (by decide +kernel)

def g20_7 : List (ℕ × List ℕ) := decodeGroup [0x50100301c1a018161, 0x140400c0706806008160, 0x1805010020680301c270, 0x1805010020680301c280, 0x1805010020680301c2a0, 0x1805010020680301c290, 0x180500c020680401c330, 0x180500c020680401c340, 0x180500c020680401c360, 0x180500c020680401c350, 0x180400c020680501c3b0, 0x180400c020680501c3c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_7 : ∀ m ∈ g20_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_7 all_nil (by decide +kernel)

def g20_8 : List (ℕ × List ℕ) := decodeGroup [0x180400c020680501c3e0, 0x180400c020680501c3d0, 0x140400c020680601c3f0, 0x140400c020680601c400, 0x140400c020680601c420, 0x140400c020680601c410, 0x180501c020680400c1b0, 0x180501c020680400c1c0, 0x180501c020680400c1d0, 0x180501c020680400c1e0, 0x180401c020680500c1f0, 0x180401c020680500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_8 : ∀ m ∈ g20_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_8 all_nil (by decide +kernel)

def g20_9 : List (ℕ × List ℕ) := decodeGroup [0x180401c020680500c210, 0x180401c020680500c220, 0x140401c020680600c230, 0x140401c020680600c240, 0x140401c020680600c250, 0x140401c020680600c260, 0x180301c02068050102b0, 0x180301c02068050102c0, 0x180301c02068050102d0, 0x180301c02068050102e0, 0x140301c02068060102f0, 0x140301c0206806010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_9 : ∀ m ∈ g20_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_9 all_nil (by decide +kernel)

def g20_10 : List (ℕ × List ℕ) := decodeGroup [0x140301c0206806010310, 0x140301c0206806010320, 0x100301c0206806014370, 0x100301c0206806014380, 0x100301c0206806014390, 0x100301c02068060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_10 : ∀ m ∈ g20_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_10 all_nil (by decide +kernel)

def g20 : List (ℕ × List ℕ) := decodeGroup [0x60140400c070081a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20 : ∀ m ∈ g20, Dead 8 m.1 m.2 :=
  dead_group (g20_1 ++ (g20_2 ++ (g20_3 ++ (g20_4 ++ (g20_5 ++ (g20_6 ++ (g20_7 ++ (g20_8 ++ (g20_9 ++ g20_10))))))))) 6 8 g20 (all_append d20_1 (all_append d20_2 (all_append d20_3 (all_append d20_4 (all_append d20_5 (all_append d20_6 (all_append d20_7 (all_append d20_8 (all_append d20_9 d20_10))))))))) (by decide +kernel)

def g21_1 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c431, 0x1c06014020100306c430, 0x7018050080406c1d1, 0x7018050080400c1d1, 0x1c06014020100306c1d0, 0x70180500803010431, 0x1c060140200c0406c430, 0x7018050080306c1e1, 0x701805008030101e1, 0x1c060140200c0406c1e0, 0x70180501003008441, 0x1c060140400c0206c440]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_1 : ∀ m ∈ g21_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_1 all_nil (by decide +kernel)

def g21_2 : List (ℕ × List ℕ) := decodeGroup [0x70180501003009341, 0x1c060140400c0206d340, 0x70180501003008741, 0x1c060140400c0206c740, 0x70180501003009351, 0x1c060140400c0206d350, 0x70180201003015361, 0x1c060080400c0506d360, 0x1c060080400d372, 0x7018020100306d371, 0x70180201003015371, 0x1c060080400c0506d370]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_2 : ∀ m ∈ g21_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_2 all_nil (by decide +kernel)

def g21_3 : List (ℕ × List ℕ) := decodeGroup [0x70180201003015381, 0x1c060080400c0506d380, 0x1c060080400d392, 0x7018020100306d391, 0x70180201003015391, 0x1c060080400c0506d390, 0x701402010030193a1, 0x1c050080400c0606d3a0, 0x701402010030193b1, 0x1c050080400c0606d3b0, 0x701402010030193c1, 0x1c050080400c0606d3c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_3 : ∀ m ∈ g21_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_3 all_nil (by decide +kernel)

def g21_4 : List (ℕ × List ℕ) := decodeGroup [0x701402010030193d1, 0x1c050080400c0606d3d0, 0x6014020100301d3e1, 0x18050080400c0706d3e0, 0x6014020100301d3f1, 0x18050080400c0706d3f0, 0x6014020100301d401, 0x18050080400c0706d400, 0x6014020100301d411, 0x18050080400c0706d410, 0x1c060140206c0400c1b0, 0x7018050081b00c1c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_4 : ∀ m ∈ g21_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_4 all_nil (by decide +kernel)

def g21_5 : List (ℕ × List ℕ) := decodeGroup [0x7018050081b0101c1, 0x1c060140206c0400c1c0, 0x7018050081b0101d1, 0x1c060140206c0400c1d0, 0x7018050081b00c1e1, 0x1c060140206c0400c1e0, 0x1c060140406c0200c010, 0x1c060140406c0200c080, 0x1c060140406c0200c0a0, 0x1c060140406c0200c090, 0x1c060080406c0500c1f0, 0x1c060080406c0500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_5 : ∀ m ∈ g21_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_5 all_nil (by decide +kernel)

def g21_6 : List (ℕ × List ℕ) := decodeGroup [0x1c060080406c0500c210, 0x1c060080406c0500c220, 0x1c050080406c0600c230, 0x1c050080406c0600c240, 0x1c050080406c0600c250, 0x1c050080406c0600c260, 0x18050080406c0700c270, 0x18050080406c0700c280, 0x18050080406c0700c290, 0x18050080406c0700c2a0, 0x1c060140306c020100b0, 0x1c060140306c020100c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_6 : ∀ m ∈ g21_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_6 all_nil (by decide +kernel)

def g21_7 : List (ℕ × List ℕ) := decodeGroup [0x1c060140306c020100e0, 0x1c060140306c020100d0, 0x70180200c1b0142b1, 0x1c060080306c050102b0, 0x1c060080306c050102c0, 0x1c060080306c050102d0, 0x70180200c1b0142e1, 0x1c060080306c050102e0, 0x1c050080306c060102f0, 0x1c050080306c06010300, 0x1c050080306c06010310, 0x1c050080306c06010320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_7 : ∀ m ∈ g21_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_7 all_nil (by decide +kernel)

def g21_8 : List (ℕ × List ℕ) := decodeGroup [0x18050080306c07010330, 0x18050080306c07010340, 0x18050080306c07010350, 0x18050080306c07010360, 0x1c060100306c050080f0, 0x1c060100306c05008100, 0x1c060100306c05008110, 0x1c060100306c05008120, 0x1c050100306c06008130, 0x1c050100306c06008140, 0x1c050100306c06008150, 0x1c050100306c06008160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_8 : ∀ m ∈ g21_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_8 all_nil (by decide +kernel)

def g21_9 : List (ℕ × List ℕ) := decodeGroup [0x18050100306c07008170, 0x18050100306c07008180, 0x18050100306c07008190, 0x18050100306c070081a0, 0x1c020100306c06014370, 0x1c020100306c06014380, 0x1c020100306c06014390, 0x1c020100306c060143a0, 0x18020100306c070143b0, 0x18020100306c070143c0, 0x18020100306c070143d0, 0x18020100306c070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_9 : ∀ m ∈ g21_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_9 all_nil (by decide +kernel)

def g21_10 : List (ℕ × List ℕ) := decodeGroup [0x14020100306c070183f0, 0x14020100306c07018400, 0x14020100306c07018410, 0x14020100306c07018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_10 : ∀ m ∈ g21_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_10 all_nil (by decide +kernel)

def g21 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c1b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21 : ∀ m ∈ g21, Dead 8 m.1 m.2 :=
  dead_group (g21_1 ++ (g21_2 ++ (g21_3 ++ (g21_4 ++ (g21_5 ++ (g21_6 ++ (g21_7 ++ (g21_8 ++ (g21_9 ++ g21_10))))))))) 6 8 g21 (all_append d21_1 (all_append d21_2 (all_append d21_3 (all_append d21_4 (all_append d21_5 (all_append d21_6 (all_append d21_7 (all_append d21_8 (all_append d21_9 d21_10))))))))) (by decide +kernel)

def g22_1 : List (ℕ × List ℕ) := decodeGroup [0x701805008040701e1, 0x7018050080400c1e1, 0x1c0601402010030701e0, 0x7018050080400c431, 0x1c060140201003070430, 0x701805008030701d1, 0x701805008030101d1, 0x1c060140200c040701d0, 0x70180500803010431, 0x1c060140200c04070430, 0x1c060140400d422, 0x70180501003071421]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_1 : ∀ m ∈ g22_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_1 all_nil (by decide +kernel)

def g22_2 : List (ℕ × List ℕ) := decodeGroup [0x70180501003009421, 0x1c060140400c02071420, 0x70180501003008551, 0x1c060140400c02070550, 0x1c060140400d432, 0x70180501003071431, 0x70180501003009431, 0x1c060140400c02071430, 0x70180501003008661, 0x1c060140400c02070660, 0x70180201003015441, 0x1c060080400c05071440]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_2 : ∀ m ∈ g22_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_2 all_nil (by decide +kernel)

def g22_3 : List (ℕ × List ℕ) := decodeGroup [0x70180201003015451, 0x1c060080400c05071450, 0x70180201003015461, 0x1c060080400c05071460, 0x70180201003015471, 0x1c060080400c05071470, 0x1c050080400d482, 0x70140201003071481, 0x70140201003019481, 0x1c050080400c06071480, 0x70140201003019491, 0x1c050080400c06071490]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_3 : ∀ m ∈ g22_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_3 all_nil (by decide +kernel)

def g22_4 : List (ℕ × List ℕ) := decodeGroup [0x1c050080400d4a2, 0x701402010030714a1, 0x701402010030194a1, 0x1c050080400c060714a0, 0x701402010030194b1, 0x1c050080400c060714b0, 0x18050080400d4c2, 0x601402010030714c1, 0x6014020100301d4c1, 0x18050080400c070714c0, 0x6014020100301d4d1, 0x18050080400c070714d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_4 : ∀ m ∈ g22_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_4 all_nil (by decide +kernel)

def g22_5 : List (ℕ × List ℕ) := decodeGroup [0x18050080400d4e2, 0x601402010030714e1, 0x6014020100301d4e1, 0x18050080400c070714e0, 0x6014020100301d4f1, 0x18050080400c070714f0, 0x7018050081c00c1b1, 0x7018050081c0101b1, 0x1c06014020700400c1b0, 0x1c06014020700400c1c0, 0x7018050081c00c1d1, 0x1c06014020700400c1d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_5 : ∀ m ∈ g22_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_5 all_nil (by decide +kernel)

def g22_6 : List (ℕ × List ℕ) := decodeGroup [0x7018050081c0101e1, 0x1c06014020700400c1e0, 0x1c06014040700200c010, 0x1c06014040700200c080, 0x1c06014040700200c0a0, 0x1c06014040700200c090, 0x1c06008040700500c1f0, 0x1c06008040700500c200, 0x1c06008040700500c210, 0x1c06008040700500c220, 0x1c05008040700600c230, 0x1c05008040700600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_6 : ∀ m ∈ g22_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_6 all_nil (by decide +kernel)

def g22_7 : List (ℕ × List ℕ) := decodeGroup [0x1c05008040700600c250, 0x1c05008040700600c260, 0x1805008040700700c270, 0x1805008040700700c280, 0x1805008040700700c290, 0x1805008040700700c2a0, 0x1c0601403070020100b0, 0x1c0601403070020100c0, 0x1c0601403070020100e0, 0x1c0601403070020100d0, 0x1c0600803070050102b0, 0x70180200c1c0142c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_7 : ∀ m ∈ g22_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_7 all_nil (by decide +kernel)

def g22_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0600803070050102c0, 0x70180200c1c0142d1, 0x1c0600803070050102d0, 0x1c0600803070050102e0, 0x1c0500803070060102f0, 0x1c050080307006010300, 0x1c050080307006010310, 0x1c050080307006010320, 0x60140200c1c01c331, 0x18050080307007010330, 0x18050080307007010340, 0x18050080307007010350]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_8 : ∀ m ∈ g22_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_8 all_nil (by decide +kernel)

def g22_9 : List (ℕ × List ℕ) := decodeGroup [0x60140200c1c01c361, 0x18050080307007010360, 0x1c0601003070050080f0, 0x1c060100307005008100, 0x1c060100307005008110, 0x1c060100307005008120, 0x1c050100307006008130, 0x1c050100307006008140, 0x1c050100307006008150, 0x1c050100307006008160, 0x18050100307007008170, 0x18050100307007008180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_9 : ∀ m ∈ g22_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_9 all_nil (by decide +kernel)

def g22_10 : List (ℕ × List ℕ) := decodeGroup [0x18050100307007008190, 0x180501003070070081a0, 0x1c020100307006014370, 0x1c020100307006014380, 0x1c020100307006014390, 0x1c0201003070060143a0, 0x180201003070070143b0, 0x180201003070070143c0, 0x180201003070070143d0, 0x180201003070070143e0, 0x140201003070070183f0, 0x14020100307007018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_10 : ∀ m ∈ g22_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_10 all_nil (by decide +kernel)

def g22_11 : List (ℕ × List ℕ) := decodeGroup [0x14020100307007018410, 0x14020100307007018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_11 : ∀ m ∈ g22_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_11 all_nil (by decide +kernel)

def g22 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c1c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22 : ∀ m ∈ g22, Dead 8 m.1 m.2 :=
  dead_group (g22_1 ++ (g22_2 ++ (g22_3 ++ (g22_4 ++ (g22_5 ++ (g22_6 ++ (g22_7 ++ (g22_8 ++ (g22_9 ++ (g22_10 ++ g22_11)))))))))) 6 8 g22 (all_append d22_1 (all_append d22_2 (all_append d22_3 (all_append d22_4 (all_append d22_5 (all_append d22_6 (all_append d22_7 (all_append d22_8 (all_append d22_9 (all_append d22_10 d22_11)))))))))) (by decide +kernel)

def g23_1 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c431, 0x1c060140201003074430, 0x701805008040741b1, 0x7018050080400c1b1, 0x1c0601402010030741b0, 0x70180500803010431, 0x1c060140200c04074430, 0x701805008030741c1, 0x701805008030101c1, 0x1c060140200c040741c0, 0x70180501003008461, 0x1c060140400c02074460]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_1 : ∀ m ∈ g23_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_1 all_nil (by decide +kernel)

def g23_2 : List (ℕ × List ℕ) := decodeGroup [0x70180501003009501, 0x1c060140400c02075500, 0x70180501003008761, 0x1c060140400c02074760, 0x70180501003009511, 0x1c060140400c02075510, 0x70180201003015521, 0x1c060080400c05075520, 0x70180201003015531, 0x1c060080400c05075530, 0x70180201003015541, 0x1c060080400c05075540]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_2 : ∀ m ∈ g23_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_2 all_nil (by decide +kernel)

def g23_3 : List (ℕ × List ℕ) := decodeGroup [0x70180201003015551, 0x1c060080400c05075550, 0x70140201003019561, 0x1c050080400c06075560, 0x70140201003019571, 0x1c050080400c06075570, 0x70140201003019581, 0x1c050080400c06075580, 0x70140201003019591, 0x1c050080400c06075590, 0x6014020100301d5a1, 0x18050080400c070755a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_3 : ∀ m ∈ g23_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_3 all_nil (by decide +kernel)

def g23_4 : List (ℕ × List ℕ) := decodeGroup [0x6014020100301d5b1, 0x18050080400c070755b0, 0x6014020100301d5c1, 0x18050080400c070755c0, 0x6014020100301d5d1, 0x18050080400c070755d0, 0x7018050081d0101b1, 0x1c06014020740400c1b0, 0x7018050081d00c1c1, 0x1c06014020740400c1c0, 0x1c06014020740400c1d0, 0x7018050081d00c1e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_4 : ∀ m ∈ g23_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_4 all_nil (by decide +kernel)

def g23_5 : List (ℕ × List ℕ) := decodeGroup [0x7018050081d0101e1, 0x1c06014020740400c1e0, 0x1c06014040740200c010, 0x1c06014040740200c080, 0x1c06014040740200c0a0, 0x1c06014040740200c090, 0x1c06008040740500c1f0, 0x1c06008040740500c200, 0x1c06008040740500c210, 0x1c06008040740500c220, 0x1c05008040740600c230, 0x1c05008040740600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_5 : ∀ m ∈ g23_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_5 all_nil (by decide +kernel)

def g23_6 : List (ℕ × List ℕ) := decodeGroup [0x1c05008040740600c250, 0x1c05008040740600c260, 0x1805008040740700c270, 0x1805008040740700c280, 0x1805008040740700c290, 0x1805008040740700c2a0, 0x1c0601403074020100b0, 0x1c0601403074020100c0, 0x1c0601403074020100e0, 0x1c0601403074020100d0, 0x70180200c1d0142b1, 0x1c0600803074050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_6 : ∀ m ∈ g23_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_6 all_nil (by decide +kernel)

def g23_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0600803074050102c0, 0x1c0600803074050102d0, 0x70180200c1d0142e1, 0x1c0600803074050102e0, 0x1c0500803074060102f0, 0x1c050080307406010300, 0x1c050080307406010310, 0x1c050080307406010320, 0x18050080307407010330, 0x18050080307407010340, 0x18050080307407010350, 0x18050080307407010360]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_7 : ∀ m ∈ g23_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_7 all_nil (by decide +kernel)

def g23_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0601003074050080f0, 0x1c060100307405008100, 0x1c060100307405008110, 0x1c060100307405008120, 0x1c050100307406008130, 0x1c050100307406008140, 0x1c050100307406008150, 0x1c050100307406008160, 0x18050100307407008170, 0x18050100307407008180, 0x18050100307407008190, 0x180501003074070081a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_8 : ∀ m ∈ g23_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_8 all_nil (by decide +kernel)

def g23_9 : List (ℕ × List ℕ) := decodeGroup [0x1c020100307406014370, 0x1c020100307406014380, 0x1c020100307406014390, 0x1c0201003074060143a0, 0x180201003074070143b0, 0x180201003074070143c0, 0x180201003074070143d0, 0x180201003074070143e0, 0x140201003074070183f0, 0x14020100307407018400, 0x14020100307407018410, 0x14020100307407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_9 : ∀ m ∈ g23_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_9 all_nil (by decide +kernel)

def g23 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c1d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23 : ∀ m ∈ g23, Dead 8 m.1 m.2 :=
  dead_group (g23_1 ++ (g23_2 ++ (g23_3 ++ (g23_4 ++ (g23_5 ++ (g23_6 ++ (g23_7 ++ (g23_8 ++ g23_9)))))))) 6 8 g23 (all_append d23_1 (all_append d23_2 (all_append d23_3 (all_append d23_4 (all_append d23_5 (all_append d23_6 (all_append d23_7 (all_append d23_8 d23_9)))))))) (by decide +kernel)

def g24_1 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c431, 0x1c060140201003078430, 0x701805008040781c1, 0x7018050080400c1c1, 0x1c0601402010030781c0, 0x70180500803010431, 0x1c060140200c04078430, 0x701805008030781b1, 0x701805008030101b1, 0x1c060140200c040781b0, 0x70180501003008641, 0x1c060140400c02078640]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_1 : ∀ m ∈ g24_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_1 all_nil (by decide +kernel)

def g24_2 : List (ℕ × List ℕ) := decodeGroup [0x701805010030095e1, 0x1c060140400c020795e0, 0x70180501003008571, 0x1c060140400c02078570, 0x701805010030095f1, 0x1c060140400c020795f0, 0x70180201003015601, 0x1c060080400c05079600, 0x70180201003015611, 0x1c060080400c05079610, 0x70180201003015621, 0x1c060080400c05079620]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_2 : ∀ m ∈ g24_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_2 all_nil (by decide +kernel)

def g24_3 : List (ℕ × List ℕ) := decodeGroup [0x70180201003015631, 0x1c060080400c05079630, 0x70140201003019641, 0x1c050080400c06079640, 0x70140201003019651, 0x1c050080400c06079650, 0x70140201003019661, 0x1c050080400c06079660, 0x70140201003019671, 0x1c050080400c06079670, 0x6014020100301d681, 0x18050080400c07079680]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_3 : ∀ m ∈ g24_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_3 all_nil (by decide +kernel)

def g24_4 : List (ℕ × List ℕ) := decodeGroup [0x6014020100301d691, 0x18050080400c07079690, 0x6014020100301d6a1, 0x18050080400c070796a0, 0x6014020100301d6b1, 0x18050080400c070796b0, 0x7018050081e00c1b1, 0x1c06014020780400c1b0, 0x7018050081e0101c1, 0x1c06014020780400c1c0, 0x7018050081e00c1d1, 0x7018050081e0101d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_4 : ∀ m ∈ g24_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_4 all_nil (by decide +kernel)

def g24_5 : List (ℕ × List ℕ) := decodeGroup [0x1c06014020780400c1d0, 0x1c06014020780400c1e0, 0x1c06014040780200c010, 0x1c06014040780200c080, 0x1c06014040780200c0a0, 0x1c06014040780200c090, 0x1c06008040780500c1f0, 0x1c06008040780500c200, 0x1c06008040780500c210, 0x1c06008040780500c220, 0x1c05008040780600c230, 0x1c05008040780600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_5 : ∀ m ∈ g24_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_5 all_nil (by decide +kernel)

def g24_6 : List (ℕ × List ℕ) := decodeGroup [0x1c05008040780600c250, 0x1c05008040780600c260, 0x1805008040780700c270, 0x1805008040780700c280, 0x1805008040780700c290, 0x1805008040780700c2a0, 0x1c0601403078020100b0, 0x1c0601403078020100c0, 0x1c0601403078020100e0, 0x1c0601403078020100d0, 0x1c0600803078050102b0, 0x70180200c1e0142c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_6 : ∀ m ∈ g24_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_6 all_nil (by decide +kernel)

def g24_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0600803078050102c0, 0x70180200c1e0142d1, 0x1c0600803078050102d0, 0x1c0600803078050102e0, 0x1c0500803078060102f0, 0x1c050080307806010300, 0x1c050080307806010310, 0x1c050080307806010320, 0x60140200c1e01c331, 0x18050080307807010330, 0x18050080307807010340, 0x18050080307807010350]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_7 : ∀ m ∈ g24_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_7 all_nil (by decide +kernel)

def g24_8 : List (ℕ × List ℕ) := decodeGroup [0x60140200c1e01c361, 0x18050080307807010360, 0x1c0601003078050080f0, 0x1c060100307805008100, 0x1c060100307805008110, 0x1c060100307805008120, 0x1c050100307806008130, 0x1c050100307806008140, 0x1c050100307806008150, 0x1c050100307806008160, 0x18050100307807008170, 0x18050100307807008180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_8 : ∀ m ∈ g24_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_8 all_nil (by decide +kernel)

def g24_9 : List (ℕ × List ℕ) := decodeGroup [0x18050100307807008190, 0x180501003078070081a0, 0x1c020100307806014370, 0x1c020100307806014380, 0x1c020100307806014390, 0x1c0201003078060143a0, 0x180201003078070143b0, 0x180201003078070143c0, 0x180201003078070143d0, 0x180201003078070143e0, 0x140201003078070183f0, 0x14020100307807018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_9 : ∀ m ∈ g24_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_9 all_nil (by decide +kernel)

def g24_10 : List (ℕ × List ℕ) := decodeGroup [0x14020100307807018410, 0x14020100307807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_10 : ∀ m ∈ g24_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_10 all_nil (by decide +kernel)

def g24 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c1e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24 : ∀ m ∈ g24, Dead 8 m.1 m.2 :=
  dead_group (g24_1 ++ (g24_2 ++ (g24_3 ++ (g24_4 ++ (g24_5 ++ (g24_6 ++ (g24_7 ++ (g24_8 ++ (g24_9 ++ g24_10))))))))) 6 8 g24 (all_append d24_1 (all_append d24_2 (all_append d24_3 (all_append d24_4 (all_append d24_5 (all_append d24_6 (all_append d24_7 (all_append d24_8 (all_append d24_9 d24_10))))))))) (by decide +kernel)

def g25_1 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c431, 0x1c06010020140307c430, 0x7018040080507c211, 0x7018040080500c211, 0x1c06010020140307c210, 0x70180400803014431, 0x1c060100200c0507c430, 0x7018040080307c221, 0x70180400803014221, 0x1c060100200c0507c220, 0x70180401403008481, 0x1c060100500c0207c480]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_1 : ∀ m ∈ g25_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_1 all_nil (by decide +kernel)

def g25_2 : List (ℕ × List ℕ) := decodeGroup [0x701804014030096c1, 0x1c060100500c0207d6c0, 0x70180401403008781, 0x1c060100500c0207c780, 0x701804014030096d1, 0x1c060100500c0207d6d0, 0x70180201403011361, 0x1c060080500c0407d360, 0x1c060080500d6e2, 0x7018020140307d6e1, 0x701802014030116e1, 0x1c060080500c0407d6e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_2 : ∀ m ∈ g25_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_2 all_nil (by decide +kernel)

def g25_3 : List (ℕ × List ℕ) := decodeGroup [0x70180201403011521, 0x1c060080500c0407d520, 0x1c060080500d6f2, 0x7018020140307d6f1, 0x701802014030116f1, 0x1c060080500c0407d6f0, 0x70100201403019701, 0x1c040080500c0607d700, 0x70100201403019711, 0x1c040080500c0607d710, 0x70100201403019721, 0x1c040080500c0607d720]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_3 : ∀ m ∈ g25_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_3 all_nil (by decide +kernel)

def g25_4 : List (ℕ × List ℕ) := decodeGroup [0x70100201403019731, 0x1c040080500c0607d730, 0x6010020140301d741, 0x18040080500c0707d740, 0x6010020140301d751, 0x18040080500c0707d750, 0x6010020140301d761, 0x18040080500c0707d760, 0x6010020140301d771, 0x18040080500c0707d770, 0x1c060100207c0500c1f0, 0x1c060100207c202]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_4 : ∀ m ∈ g25_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_4 all_nil (by decide +kernel)

def g25_5 : List (ℕ × List ℕ) := decodeGroup [0x7018040081f00c201, 0x7018040081f014201, 0x1c060100207c0500c200, 0x7018040081f014211, 0x1c060100207c0500c210, 0x7018040081f00c221, 0x1c060100207c0500c220, 0x1c060100507c0200c010, 0x1c060100507c0200c080, 0x1c060100507c0200c0a0, 0x1c060100507c0200c090, 0x1c060080507c0400c1b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_5 : ∀ m ∈ g25_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_5 all_nil (by decide +kernel)

def g25_6 : List (ℕ × List ℕ) := decodeGroup [0x1c060080507c0400c1c0, 0x1c060080507c0400c1d0, 0x1c060080507c0400c1e0, 0x1c040080507c0600c230, 0x1c040080507c0600c240, 0x1c040080507c0600c250, 0x1c040080507c0600c260, 0x18040080507c0700c270, 0x18040080507c0700c280, 0x18040080507c0700c290, 0x18040080507c0700c2a0, 0x1c060100307c020140f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_6 : ∀ m ∈ g25_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_6 all_nil (by decide +kernel)

def g25_7 : List (ℕ × List ℕ) := decodeGroup [0x1c060100307c02014100, 0x1c060100307c02014120, 0x1c060100307c02014110, 0x1c060080307c040142b0, 0x1c060080307c040142c0, 0x1c060080307c040142e0, 0x1c060080307c040142d0, 0x1c040080307c06014370, 0x1c040080307c06014380, 0x1c040080307c06014390, 0x1c040080307c060143a0, 0x18040080307c070143b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_7 : ∀ m ∈ g25_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_7 all_nil (by decide +kernel)

def g25_8 : List (ℕ × List ℕ) := decodeGroup [0x18040080307c070143c0, 0x18040080307c070143d0, 0x18040080307c070143e0, 0x1c060140307c040080b0, 0x1c060140307c040080c0, 0x1c060140307c040080d0, 0x1c060140307c040080e0, 0x1c040140307c06008130, 0x1c040140307c06008140, 0x1c040140307c06008150, 0x1c040140307c06008160, 0x18040140307c07008170]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_8 : ∀ m ∈ g25_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_8 all_nil (by decide +kernel)

def g25_9 : List (ℕ × List ℕ) := decodeGroup [0x18040140307c07008180, 0x18040140307c07008190, 0x18040140307c070081a0, 0x1c020140307c060102f0, 0x1c020140307c06010300, 0x1c020140307c06010310, 0x1c020140307c06010320, 0x18020140307c07010330, 0x18020140307c07010340, 0x18020140307c07010350, 0x18020140307c07010360, 0x10020140307c070183f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_9 : ∀ m ∈ g25_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_9 all_nil (by decide +kernel)

def g25_10 : List (ℕ × List ℕ) := decodeGroup [0x10020140307c07018400, 0x10020140307c07018410, 0x10020140307c07018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_10 : ∀ m ∈ g25_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_10 all_nil (by decide +kernel)

def g25 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c1f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25 : ∀ m ∈ g25, Dead 8 m.1 m.2 :=
  dead_group (g25_1 ++ (g25_2 ++ (g25_3 ++ (g25_4 ++ (g25_5 ++ (g25_6 ++ (g25_7 ++ (g25_8 ++ (g25_9 ++ g25_10))))))))) 6 8 g25 (all_append d25_1 (all_append d25_2 (all_append d25_3 (all_append d25_4 (all_append d25_5 (all_append d25_6 (all_append d25_7 (all_append d25_8 (all_append d25_9 d25_10))))))))) (by decide +kernel)

def g26_1 : List (ℕ × List ℕ) := decodeGroup [0x70180400805080221, 0x7018040080500c221, 0x1c060100201403080220, 0x7018040080500c431, 0x1c060100201403080430, 0x70180400803080211, 0x70180400803014211, 0x1c060100200c05080210, 0x70180400803014431, 0x1c060100200c05080430, 0x1c060100500d782, 0x70180401403081781]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_1 : ∀ m ∈ g26_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_1 all_nil (by decide +kernel)

def g26_2 : List (ℕ × List ℕ) := decodeGroup [0x70180401403009781, 0x1c060100500c02081780, 0x70180401403008591, 0x1c060100500c02080590, 0x1c060100500d792, 0x70180401403081791, 0x70180401403009791, 0x1c060100500c02081790, 0x701804014030086a1, 0x1c060100500c020806a0, 0x1c060080500d7a2, 0x701802014030817a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_2 : ∀ m ∈ g26_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_2 all_nil (by decide +kernel)

def g26_3 : List (ℕ × List ℕ) := decodeGroup [0x701802014030117a1, 0x1c060080500c040817a0, 0x70180201403011451, 0x1c060080500c04081450, 0x1c060080500d7b2, 0x701802014030817b1, 0x701802014030117b1, 0x1c060080500c040817b0, 0x70180201403011621, 0x1c060080500c04081620, 0x1c040080500d7c2, 0x701002014030817c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_3 : ∀ m ∈ g26_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_3 all_nil (by decide +kernel)

def g26_4 : List (ℕ × List ℕ) := decodeGroup [0x701002014030197c1, 0x1c040080500c060817c0, 0x701002014030197d1, 0x1c040080500c060817d0, 0x1c040080500d7e2, 0x701002014030817e1, 0x701002014030197e1, 0x1c040080500c060817e0, 0x701002014030197f1, 0x1c040080500c060817f0, 0x18040080500d802, 0x60100201403081801]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_4 : ∀ m ∈ g26_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_4 all_nil (by decide +kernel)

def g26_5 : List (ℕ × List ℕ) := decodeGroup [0x6010020140301d801, 0x18040080500c07081800, 0x6010020140301d811, 0x18040080500c07081810, 0x18040080500d822, 0x60100201403081821, 0x6010020140301d821, 0x18040080500c07081820, 0x6010020140301d831, 0x18040080500c07081830, 0x1c06010020801f2, 0x7018040082000c1f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_5 : ∀ m ∈ g26_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_5 all_nil (by decide +kernel)

def g26_6 : List (ℕ × List ℕ) := decodeGroup [0x701804008200141f1, 0x1c06010020800500c1f0, 0x1c06010020800500c200, 0x7018040082000c211, 0x1c06010020800500c210, 0x70180400820014221, 0x1c06010020800500c220, 0x1c06010050800200c010, 0x1c06010050800200c080, 0x1c06010050800200c0a0, 0x1c06010050800200c090, 0x1c06008050800400c1b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_6 : ∀ m ∈ g26_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_6 all_nil (by decide +kernel)

def g26_7 : List (ℕ × List ℕ) := decodeGroup [0x1c06008050800400c1c0, 0x1c06008050800400c1d0, 0x1c06008050800400c1e0, 0x1c04008050800600c230, 0x1c04008050800600c240, 0x1c04008050800600c250, 0x1c04008050800600c260, 0x1804008050800700c270, 0x1804008050800700c280, 0x1804008050800700c290, 0x1804008050800700c2a0, 0x1c0601003080020140f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_7 : ∀ m ∈ g26_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_7 all_nil (by decide +kernel)

def g26_8 : List (ℕ × List ℕ) := decodeGroup [0x1c060100308002014100, 0x1c060100308002014120, 0x1c060100308002014110, 0x1c0600803080040142b0, 0x70180200c200102c1, 0x1c0600803080040142c0, 0x70180200c200102e1, 0x1c0600803080040142e0, 0x1c0600803080040142d0, 0x1c040080308006014370, 0x1c040080308006014380, 0x1c040080308006014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_8 : ∀ m ∈ g26_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_8 all_nil (by decide +kernel)

def g26_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0400803080060143a0, 0x60100200c2001c3b1, 0x180400803080070143b0, 0x180400803080070143c0, 0x180400803080070143d0, 0x60100200c2001c3e1, 0x180400803080070143e0, 0x1c0601403080040080b0, 0x1c0601403080040080c0, 0x1c0601403080040080d0, 0x1c0601403080040080e0, 0x1c040140308006008130]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_9 : ∀ m ∈ g26_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_9 all_nil (by decide +kernel)

def g26_10 : List (ℕ × List ℕ) := decodeGroup [0x1c040140308006008140, 0x1c040140308006008150, 0x1c040140308006008160, 0x18040140308007008170, 0x18040140308007008180, 0x18040140308007008190, 0x180401403080070081a0, 0x1c0201403080060102f0, 0x1c020140308006010300, 0x1c020140308006010310, 0x1c020140308006010320, 0x18020140308007010330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_10 : ∀ m ∈ g26_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_10 all_nil (by decide +kernel)

def g26_11 : List (ℕ × List ℕ) := decodeGroup [0x18020140308007010340, 0x18020140308007010350, 0x18020140308007010360, 0x100201403080070183f0, 0x10020140308007018400, 0x10020140308007018410, 0x10020140308007018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_11 : ∀ m ∈ g26_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_11 all_nil (by decide +kernel)

def g26 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c202]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26 : ∀ m ∈ g26, Dead 8 m.1 m.2 :=
  dead_group (g26_1 ++ (g26_2 ++ (g26_3 ++ (g26_4 ++ (g26_5 ++ (g26_6 ++ (g26_7 ++ (g26_8 ++ (g26_9 ++ (g26_10 ++ g26_11)))))))))) 6 8 g26 (all_append d26_1 (all_append d26_2 (all_append d26_3 (all_append d26_4 (all_append d26_5 (all_append d26_6 (all_append d26_7 (all_append d26_8 (all_append d26_9 (all_append d26_10 d26_11)))))))))) (by decide +kernel)

def g27_1 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c431, 0x1c060100201403084430, 0x701804008050841f1, 0x7018040080500c1f1, 0x1c0601002014030841f0, 0x70180400803014431, 0x1c060100200c05084430, 0x70180400803084201, 0x70180400803014201, 0x1c060100200c05084200, 0x701804014030084a1, 0x1c060100500c020844a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_1 : ∀ m ∈ g27_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_1 all_nil (by decide +kernel)

def g27_2 : List (ℕ × List ℕ) := decodeGroup [0x70180401403009841, 0x1c060100500c02085840, 0x701804014030087a1, 0x1c060100500c020847a0, 0x70180401403009851, 0x1c060100500c02085850, 0x70180201403011381, 0x1c060080500c04085380, 0x70180201403011861, 0x1c060080500c04085860, 0x70180201403011541, 0x1c060080500c04085540]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_2 : ∀ m ∈ g27_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_2 all_nil (by decide +kernel)

def g27_3 : List (ℕ × List ℕ) := decodeGroup [0x70180201403011871, 0x1c060080500c04085870, 0x70100201403019881, 0x1c040080500c06085880, 0x70100201403019891, 0x1c040080500c06085890, 0x701002014030198a1, 0x1c040080500c060858a0, 0x701002014030198b1, 0x1c040080500c060858b0, 0x6010020140301d8c1, 0x18040080500c070858c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_3 : ∀ m ∈ g27_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_3 all_nil (by decide +kernel)

def g27_4 : List (ℕ × List ℕ) := decodeGroup [0x6010020140301d8d1, 0x18040080500c070858d0, 0x6010020140301d8e1, 0x18040080500c070858e0, 0x6010020140301d8f1, 0x18040080500c070858f0, 0x701804008210141f1, 0x1c06010020840500c1f0, 0x7018040082100c201, 0x1c06010020840500c200, 0x1c06010020840500c210, 0x7018040082100c221]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_4 : ∀ m ∈ g27_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_4 all_nil (by decide +kernel)

def g27_5 : List (ℕ × List ℕ) := decodeGroup [0x70180400821014221, 0x1c06010020840500c220, 0x1c06010050840200c010, 0x1c06010050840200c080, 0x1c06010050840200c0a0, 0x1c06010050840200c090, 0x1c06008050840400c1b0, 0x1c06008050840400c1c0, 0x1c06008050840400c1d0, 0x1c06008050840400c1e0, 0x1c04008050840600c230, 0x1c04008050840600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_5 : ∀ m ∈ g27_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_5 all_nil (by decide +kernel)

def g27_6 : List (ℕ × List ℕ) := decodeGroup [0x1c04008050840600c250, 0x1c04008050840600c260, 0x1804008050840700c270, 0x1804008050840700c280, 0x1804008050840700c290, 0x1804008050840700c2a0, 0x1c0601003084020140f0, 0x1c060100308402014100, 0x1c060100308402014120, 0x1c060100308402014110, 0x1c0600803084040142b0, 0x1c0600803084040142c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_6 : ∀ m ∈ g27_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_6 all_nil (by decide +kernel)

def g27_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0600803084040142e0, 0x1c0600803084040142d0, 0x1c040080308406014370, 0x1c040080308406014380, 0x1c040080308406014390, 0x1c0400803084060143a0, 0x180400803084070143b0, 0x180400803084070143c0, 0x180400803084070143d0, 0x180400803084070143e0, 0x1c0601403084040080b0, 0x1c0601403084040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_7 : ∀ m ∈ g27_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_7 all_nil (by decide +kernel)

def g27_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0601403084040080d0, 0x1c0601403084040080e0, 0x1c040140308406008130, 0x1c040140308406008140, 0x1c040140308406008150, 0x1c040140308406008160, 0x18040140308407008170, 0x18040140308407008180, 0x18040140308407008190, 0x180401403084070081a0, 0x1c0201403084060102f0, 0x1c020140308406010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_8 : ∀ m ∈ g27_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_8 all_nil (by decide +kernel)

def g27_9 : List (ℕ × List ℕ) := decodeGroup [0x1c020140308406010310, 0x1c020140308406010320, 0x18020140308407010330, 0x18020140308407010340, 0x18020140308407010350, 0x18020140308407010360, 0x100201403084070183f0, 0x10020140308407018400, 0x10020140308407018410, 0x10020140308407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_9 : ∀ m ∈ g27_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_9 all_nil (by decide +kernel)

def g27 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c212]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27 : ∀ m ∈ g27, Dead 8 m.1 m.2 :=
  dead_group (g27_1 ++ (g27_2 ++ (g27_3 ++ (g27_4 ++ (g27_5 ++ (g27_6 ++ (g27_7 ++ (g27_8 ++ g27_9)))))))) 6 8 g27 (all_append d27_1 (all_append d27_2 (all_append d27_3 (all_append d27_4 (all_append d27_5 (all_append d27_6 (all_append d27_7 (all_append d27_8 d27_9)))))))) (by decide +kernel)

def g28_1 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c431, 0x1c060100201403088430, 0x70180400805088201, 0x7018040080500c201, 0x1c060100201403088200, 0x70180400803014431, 0x1c060100200c05088430, 0x701804008030881f1, 0x701804008030141f1, 0x1c060100200c050881f0, 0x70180401403008681, 0x1c060100500c02088680]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_1 : ∀ m ∈ g28_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_1 all_nil (by decide +kernel)

def g28_2 : List (ℕ × List ℕ) := decodeGroup [0x70180401403009901, 0x1c060100500c02089900, 0x701804014030085b1, 0x1c060100500c020885b0, 0x70180401403009911, 0x1c060100500c02089910, 0x70180201403011601, 0x1c060080500c04089600, 0x70180201403011921, 0x1c060080500c04089920, 0x70180201403011471, 0x1c060080500c04089470]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_2 : ∀ m ∈ g28_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_2 all_nil (by decide +kernel)

def g28_3 : List (ℕ × List ℕ) := decodeGroup [0x70180201403011931, 0x1c060080500c04089930, 0x70100201403019941, 0x1c040080500c06089940, 0x70100201403019951, 0x1c040080500c06089950, 0x70100201403019961, 0x1c040080500c06089960, 0x70100201403019971, 0x1c040080500c06089970, 0x6010020140301d981, 0x18040080500c07089980]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_3 : ∀ m ∈ g28_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_3 all_nil (by decide +kernel)

def g28_4 : List (ℕ × List ℕ) := decodeGroup [0x6010020140301d991, 0x18040080500c07089990, 0x6010020140301d9a1, 0x18040080500c070899a0, 0x6010020140301d9b1, 0x18040080500c070899b0, 0x7018040082200c1f1, 0x1c06010020880500c1f0, 0x70180400822014201, 0x1c06010020880500c200, 0x7018040082200c211, 0x70180400822014211]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_4 : ∀ m ∈ g28_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_4 all_nil (by decide +kernel)

def g28_5 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020880500c210, 0x1c06010020880500c220, 0x1c06010050880200c010, 0x1c06010050880200c080, 0x1c06010050880200c0a0, 0x1c06010050880200c090, 0x1c06008050880400c1b0, 0x1c06008050880400c1c0, 0x1c06008050880400c1d0, 0x1c06008050880400c1e0, 0x1c04008050880600c230, 0x1c04008050880600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_5 : ∀ m ∈ g28_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_5 all_nil (by decide +kernel)

def g28_6 : List (ℕ × List ℕ) := decodeGroup [0x1c04008050880600c250, 0x1c04008050880600c260, 0x1804008050880700c270, 0x1804008050880700c280, 0x1804008050880700c290, 0x1804008050880700c2a0, 0x1c0601003088020140f0, 0x1c060100308802014100, 0x1c060100308802014120, 0x1c060100308802014110, 0x1c0600803088040142b0, 0x70180200c220102c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_6 : ∀ m ∈ g28_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_6 all_nil (by decide +kernel)

def g28_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0600803088040142c0, 0x70180200c220102e1, 0x1c0600803088040142e0, 0x1c0600803088040142d0, 0x1c040080308806014370, 0x1c040080308806014380, 0x1c040080308806014390, 0x1c0400803088060143a0, 0x60100200c2201c3b1, 0x180400803088070143b0, 0x180400803088070143c0, 0x180400803088070143d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_7 : ∀ m ∈ g28_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_7 all_nil (by decide +kernel)

def g28_8 : List (ℕ × List ℕ) := decodeGroup [0x60100200c2201c3e1, 0x180400803088070143e0, 0x1c0601403088040080b0, 0x1c0601403088040080c0, 0x1c0601403088040080d0, 0x1c0601403088040080e0, 0x1c040140308806008130, 0x1c040140308806008140, 0x1c040140308806008150, 0x1c040140308806008160, 0x18040140308807008170, 0x18040140308807008180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_8 : ∀ m ∈ g28_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_8 all_nil (by decide +kernel)

def g28_9 : List (ℕ × List ℕ) := decodeGroup [0x18040140308807008190, 0x180401403088070081a0, 0x1c0201403088060102f0, 0x1c020140308806010300, 0x1c020140308806010310, 0x1c020140308806010320, 0x18020140308807010330, 0x18020140308807010340, 0x18020140308807010350, 0x18020140308807010360, 0x100201403088070183f0, 0x10020140308807018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_9 : ∀ m ∈ g28_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_9 all_nil (by decide +kernel)

def g28_10 : List (ℕ × List ℕ) := decodeGroup [0x10020140308807018410, 0x10020140308807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_10 : ∀ m ∈ g28_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_10 all_nil (by decide +kernel)

def g28 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c222]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28 : ∀ m ∈ g28, Dead 8 m.1 m.2 :=
  dead_group (g28_1 ++ (g28_2 ++ (g28_3 ++ (g28_4 ++ (g28_5 ++ (g28_6 ++ (g28_7 ++ (g28_8 ++ (g28_9 ++ g28_10))))))))) 6 8 g28 (all_append d28_1 (all_append d28_2 (all_append d28_3 (all_append d28_4 (all_append d28_5 (all_append d28_6 (all_append d28_7 (all_append d28_8 (all_append d28_9 d28_10))))))))) (by decide +kernel)

def g29_1 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c431, 0x1c05010020180308c430, 0x7014040080608c251, 0x7014040080600c251, 0x1c05010020180308c250, 0x70140400803018431, 0x1c050100200c0608c430, 0x7014040080308c261, 0x70140400803018261, 0x1c050100200c0608c260, 0x701404018030084c1, 0x1c050100600c0208c4c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_1 : ∀ m ∈ g29_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_1 all_nil (by decide +kernel)

def g29_2 : List (ℕ × List ℕ) := decodeGroup [0x1c050100600d9c2, 0x7014040180308d9c1, 0x701404018030099c1, 0x1c050100600c0208d9c0, 0x701404018030087c1, 0x1c050100600c0208c7c0, 0x1c050100600d9d2, 0x7014040180308d9d1, 0x701404018030099d1, 0x1c050100600c0208d9d0, 0x701402018030113a1, 0x1c050080600c0408d3a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_2 : ∀ m ∈ g29_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_2 all_nil (by decide +kernel)

def g29_3 : List (ℕ × List ℕ) := decodeGroup [0x701402018030119e1, 0x1c050080600c0408d9e0, 0x70140201803011561, 0x1c050080600c0408d560, 0x701402018030119f1, 0x1c050080600c0408d9f0, 0x70100201803015701, 0x1c040080600c0508d700, 0x70100201803015a01, 0x1c040080600c0508da00, 0x70100201803015881, 0x1c040080600c0508d880]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_3 : ∀ m ∈ g29_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_3 all_nil (by decide +kernel)

def g29_4 : List (ℕ × List ℕ) := decodeGroup [0x70100201803015a11, 0x1c040080600c0508da10, 0x5010020180301da21, 0x14040080600c0708da20, 0x5010020180301da31, 0x14040080600c0708da30, 0x5010020180301da41, 0x14040080600c0708da40, 0x5010020180301da51, 0x14040080600c0708da50, 0x1c050100208c0600c230, 0x7014040082300c241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_4 : ∀ m ∈ g29_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_4 all_nil (by decide +kernel)

def g29_5 : List (ℕ × List ℕ) := decodeGroup [0x70140400823018241, 0x1c050100208c0600c240, 0x70140400823018251, 0x1c050100208c0600c250, 0x7014040082300c261, 0x1c050100208c0600c260, 0x1c050100608c0200c010, 0x1c050100608c0200c080, 0x1c050100608c0200c0a0, 0x1c050100608c0200c090, 0x1c050080608c0400c1b0, 0x1c050080608c0400c1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_5 : ∀ m ∈ g29_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_5 all_nil (by decide +kernel)

def g29_6 : List (ℕ × List ℕ) := decodeGroup [0x1c050080608c0400c1d0, 0x1c050080608c0400c1e0, 0x1c040080608c0500c1f0, 0x1c040080608c0500c200, 0x1c040080608c0500c210, 0x1c040080608c0500c220, 0x14040080608c0700c270, 0x14040080608c0700c280, 0x14040080608c0700c290, 0x14040080608c0700c2a0, 0x70140400c23008131, 0x1c050100308c02018130]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_6 : ∀ m ∈ g29_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_6 all_nil (by decide +kernel)

def g29_7 : List (ℕ × List ℕ) := decodeGroup [0x1c050100308c02018140, 0x1c050100308c02018160, 0x70140400c23008151, 0x1c050100308c02018150, 0x70140200c230102f1, 0x1c050080308c040182f0, 0x1c050080308c04018300, 0x1c050080308c04018320, 0x70140200c23010311, 0x1c050080308c04018310, 0x70100200c23014371, 0x1c040080308c05018370]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_7 : ∀ m ∈ g29_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_7 all_nil (by decide +kernel)

def g29_8 : List (ℕ × List ℕ) := decodeGroup [0x1c040080308c05018380, 0x1c040080308c050183a0, 0x70100200c23014391, 0x1c040080308c05018390, 0x14040080308c070183f0, 0x50100200c2301c401, 0x14040080308c07018400, 0x50100200c2301c411, 0x14040080308c07018410, 0x14040080308c07018420, 0x1c050180308c040080b0, 0x1c050180308c040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_8 : ∀ m ∈ g29_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_8 all_nil (by decide +kernel)

def g29_9 : List (ℕ × List ℕ) := decodeGroup [0x1c050180308c040080d0, 0x1c050180308c040080e0, 0x1c040180308c050080f0, 0x1c040180308c05008100, 0x1c040180308c05008110, 0x1c040180308c05008120, 0x14040180308c07008170, 0x14040180308c07008180, 0x14040180308c07008190, 0x14040180308c070081a0, 0x1c020180308c050102b0, 0x1c020180308c050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_9 : ∀ m ∈ g29_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_9 all_nil (by decide +kernel)

def g29_10 : List (ℕ × List ℕ) := decodeGroup [0x1c020180308c050102d0, 0x1c020180308c050102e0, 0x14020180308c07010330, 0x14020180308c07010340, 0x14020180308c07010350, 0x14020180308c07010360, 0x10020180308c070143b0, 0x10020180308c070143c0, 0x10020180308c070143d0, 0x10020180308c070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_10 : ∀ m ∈ g29_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_10 all_nil (by decide +kernel)

def g29 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c232]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29 : ∀ m ∈ g29, Dead 8 m.1 m.2 :=
  dead_group (g29_1 ++ (g29_2 ++ (g29_3 ++ (g29_4 ++ (g29_5 ++ (g29_6 ++ (g29_7 ++ (g29_8 ++ (g29_9 ++ g29_10))))))))) 6 8 g29 (all_append d29_1 (all_append d29_2 (all_append d29_3 (all_append d29_4 (all_append d29_5 (all_append d29_6 (all_append d29_7 (all_append d29_8 (all_append d29_9 d29_10))))))))) (by decide +kernel)

def g30_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400806090261, 0x7014040080600c261, 0x1c050100201803090260, 0x7014040080600c431, 0x1c050100201803090430, 0x70140400803090251, 0x70140400803018251, 0x1c050100200c06090250, 0x70140400803018431, 0x1c050100200c06090430, 0x1c050100600da62, 0x70140401803091a61]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_1 : ∀ m ∈ g30_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_1 all_nil (by decide +kernel)

def g30_2 : List (ℕ × List ℕ) := decodeGroup [0x70140401803009a61, 0x1c050100600c02091a60, 0x701404018030085d1, 0x1c050100600c020905d0, 0x1c050100600da72, 0x70140401803091a71, 0x70140401803009a71, 0x1c050100600c02091a70, 0x701404018030086e1, 0x1c050100600c020906e0, 0x70140201803011a81, 0x1c050080600c04091a80]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_2 : ∀ m ∈ g30_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_2 all_nil (by decide +kernel)

def g30_3 : List (ℕ × List ℕ) := decodeGroup [0x70140201803011491, 0x1c050080600c04091490, 0x70140201803011a91, 0x1c050080600c04091a90, 0x70140201803011661, 0x1c050080600c04091660, 0x70100201803015aa1, 0x1c040080600c05091aa0, 0x701002018030157d1, 0x1c040080600c050917d0, 0x70100201803015ab1, 0x1c040080600c05091ab0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_3 : ∀ m ∈ g30_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_3 all_nil (by decide +kernel)

def g30_4 : List (ℕ × List ℕ) := decodeGroup [0x70100201803015961, 0x1c040080600c05091960, 0x14040080600dac2, 0x50100201803091ac1, 0x5010020180301dac1, 0x14040080600c07091ac0, 0x5010020180301dad1, 0x14040080600c07091ad0, 0x14040080600dae2, 0x50100201803091ae1, 0x5010020180301dae1, 0x14040080600c07091ae0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_4 : ∀ m ∈ g30_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_4 all_nil (by decide +kernel)

def g30_5 : List (ℕ × List ℕ) := decodeGroup [0x5010020180301daf1, 0x14040080600c07091af0, 0x7014040082400c231, 0x70140400824018231, 0x1c05010020900600c230, 0x1c05010020900600c240, 0x7014040082400c251, 0x1c05010020900600c250, 0x70140400824018261, 0x1c05010020900600c260, 0x1c05010060900200c010, 0x1c05010060900200c080]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_5 : ∀ m ∈ g30_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_5 all_nil (by decide +kernel)

def g30_6 : List (ℕ × List ℕ) := decodeGroup [0x1c05010060900200c0a0, 0x1c05010060900200c090, 0x1c05008060900400c1b0, 0x1c05008060900400c1c0, 0x1c05008060900400c1d0, 0x1c05008060900400c1e0, 0x1c04008060900500c1f0, 0x1c04008060900500c200, 0x1c04008060900500c210, 0x1c04008060900500c220, 0x1404008060900700c270, 0x1404008060900700c280]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_6 : ∀ m ∈ g30_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_6 all_nil (by decide +kernel)

def g30_7 : List (ℕ × List ℕ) := decodeGroup [0x1404008060900700c290, 0x1404008060900700c2a0, 0x1c050100309002018130, 0x70140400c24008141, 0x1c050100309002018140, 0x70140400c24008161, 0x1c050100309002018160, 0x1c050100309002018150, 0x1c0500803090040182f0, 0x1c050080309004018300, 0x1c050080309004018320, 0x1c050080309004018310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_7 : ∀ m ∈ g30_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_7 all_nil (by decide +kernel)

def g30_8 : List (ℕ × List ℕ) := decodeGroup [0x1c040080309005018370, 0x1c040080309005018380, 0x1c0400803090050183a0, 0x1c040080309005018390, 0x50100200c2401c3f1, 0x140400803090070183f0, 0x14040080309007018400, 0x14040080309007018410, 0x50100200c2401c421, 0x14040080309007018420, 0x1c0501803090040080b0, 0x1c0501803090040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_8 : ∀ m ∈ g30_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_8 all_nil (by decide +kernel)

def g30_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0501803090040080d0, 0x1c0501803090040080e0, 0x1c0401803090050080f0, 0x1c040180309005008100, 0x1c040180309005008110, 0x1c040180309005008120, 0x14040180309007008170, 0x14040180309007008180, 0x14040180309007008190, 0x140401803090070081a0, 0x1c0201803090050102b0, 0x1c0201803090050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_9 : ∀ m ∈ g30_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_9 all_nil (by decide +kernel)

def g30_10 : List (ℕ × List ℕ) := decodeGroup [0x1c0201803090050102d0, 0x1c0201803090050102e0, 0x14020180309007010330, 0x14020180309007010340, 0x14020180309007010350, 0x14020180309007010360, 0x100201803090070143b0, 0x100201803090070143c0, 0x100201803090070143d0, 0x100201803090070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_10 : ∀ m ∈ g30_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_10 all_nil (by decide +kernel)

def g30 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c242]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30 : ∀ m ∈ g30, Dead 8 m.1 m.2 :=
  dead_group (g30_1 ++ (g30_2 ++ (g30_3 ++ (g30_4 ++ (g30_5 ++ (g30_6 ++ (g30_7 ++ (g30_8 ++ (g30_9 ++ g30_10))))))))) 6 8 g30 (all_append d30_1 (all_append d30_2 (all_append d30_3 (all_append d30_4 (all_append d30_5 (all_append d30_6 (all_append d30_7 (all_append d30_8 (all_append d30_9 d30_10))))))))) (by decide +kernel)

def g31_1 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c431, 0x1c050100201803094430, 0x70140400806094231, 0x7014040080600c231, 0x1c050100201803094230, 0x70140400803018431, 0x1c050100200c06094430, 0x70140400803094241, 0x70140400803018241, 0x1c050100200c06094240, 0x701404018030084e1, 0x1c050100600c020944e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_1 : ∀ m ∈ g31_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_1 all_nil (by decide +kernel)

def g31_2 : List (ℕ × List ℕ) := decodeGroup [0x70140401803009b01, 0x1c050100600c02095b00, 0x701404018030087e1, 0x1c050100600c020947e0, 0x70140401803009b11, 0x1c050100600c02095b10, 0x701402018030113c1, 0x1c050080600c040953c0, 0x70140201803011b21, 0x1c050080600c04095b20, 0x70140201803011581, 0x1c050080600c04095580]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_2 : ∀ m ∈ g31_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_2 all_nil (by decide +kernel)

def g31_3 : List (ℕ × List ℕ) := decodeGroup [0x70140201803011b31, 0x1c050080600c04095b30, 0x70100201803015721, 0x1c040080600c05095720, 0x70100201803015b41, 0x1c040080600c05095b40, 0x701002018030158a1, 0x1c040080600c050958a0, 0x70100201803015b51, 0x1c040080600c05095b50, 0x5010020180301db61, 0x14040080600c07095b60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_3 : ∀ m ∈ g31_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_3 all_nil (by decide +kernel)

def g31_4 : List (ℕ × List ℕ) := decodeGroup [0x5010020180301db71, 0x14040080600c07095b70, 0x5010020180301db81, 0x14040080600c07095b80, 0x5010020180301db91, 0x14040080600c07095b90, 0x70140400825018231, 0x1c05010020940600c230, 0x7014040082500c241, 0x1c05010020940600c240, 0x1c05010020940600c250, 0x7014040082500c261]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_4 : ∀ m ∈ g31_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_4 all_nil (by decide +kernel)

def g31_5 : List (ℕ × List ℕ) := decodeGroup [0x70140400825018261, 0x1c05010020940600c260, 0x1c05010060940200c010, 0x1c05010060940200c080, 0x1c05010060940200c0a0, 0x1c05010060940200c090, 0x1c05008060940400c1b0, 0x1c05008060940400c1c0, 0x1c05008060940400c1d0, 0x1c05008060940400c1e0, 0x1c04008060940500c1f0, 0x1c04008060940500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_5 : ∀ m ∈ g31_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_5 all_nil (by decide +kernel)

def g31_6 : List (ℕ × List ℕ) := decodeGroup [0x1c04008060940500c210, 0x1c04008060940500c220, 0x1404008060940700c270, 0x1404008060940700c280, 0x1404008060940700c290, 0x1404008060940700c2a0, 0x70140400c25008131, 0x1c050100309402018130, 0x1c050100309402018140, 0x1c050100309402018160, 0x70140400c25008151, 0x1c050100309402018150]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_6 : ∀ m ∈ g31_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_6 all_nil (by decide +kernel)

def g31_7 : List (ℕ × List ℕ) := decodeGroup [0x70140200c250102f1, 0x1c0500803094040182f0, 0x1c050080309404018300, 0x1c050080309404018320, 0x70140200c25010311, 0x1c050080309404018310, 0x70100200c25014371, 0x1c040080309405018370, 0x1c040080309405018380, 0x1c0400803094050183a0, 0x70100200c25014391, 0x1c040080309405018390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_7 : ∀ m ∈ g31_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_7 all_nil (by decide +kernel)

def g31_8 : List (ℕ × List ℕ) := decodeGroup [0x140400803094070183f0, 0x50100200c2501c401, 0x14040080309407018400, 0x50100200c2501c411, 0x14040080309407018410, 0x14040080309407018420, 0x1c0501803094040080b0, 0x1c0501803094040080c0, 0x1c0501803094040080d0, 0x1c0501803094040080e0, 0x1c0401803094050080f0, 0x1c040180309405008100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_8 : ∀ m ∈ g31_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_8 all_nil (by decide +kernel)

def g31_9 : List (ℕ × List ℕ) := decodeGroup [0x1c040180309405008110, 0x1c040180309405008120, 0x14040180309407008170, 0x14040180309407008180, 0x14040180309407008190, 0x140401803094070081a0, 0x1c0201803094050102b0, 0x1c0201803094050102c0, 0x1c0201803094050102d0, 0x1c0201803094050102e0, 0x14020180309407010330, 0x14020180309407010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_9 : ∀ m ∈ g31_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_9 all_nil (by decide +kernel)

def g31_10 : List (ℕ × List ℕ) := decodeGroup [0x14020180309407010350, 0x14020180309407010360, 0x100201803094070143b0, 0x100201803094070143c0, 0x100201803094070143d0, 0x100201803094070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_10 : ∀ m ∈ g31_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_10 all_nil (by decide +kernel)

def g31 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c252]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31 : ∀ m ∈ g31, Dead 8 m.1 m.2 :=
  dead_group (g31_1 ++ (g31_2 ++ (g31_3 ++ (g31_4 ++ (g31_5 ++ (g31_6 ++ (g31_7 ++ (g31_8 ++ (g31_9 ++ g31_10))))))))) 6 8 g31 (all_append d31_1 (all_append d31_2 (all_append d31_3 (all_append d31_4 (all_append d31_5 (all_append d31_6 (all_append d31_7 (all_append d31_8 (all_append d31_9 d31_10))))))))) (by decide +kernel)

def g32_1 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c431, 0x1c050100201803098430, 0x70140400806098241, 0x7014040080600c241, 0x1c050100201803098240, 0x70140400803018431, 0x1c050100200c06098430, 0x70140400803098231, 0x70140400803018231, 0x1c050100200c06098230, 0x701404018030086c1, 0x1c050100600c020986c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_1 : ∀ m ∈ g32_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_1 all_nil (by decide +kernel)

def g32_2 : List (ℕ × List ℕ) := decodeGroup [0x70140401803009ba1, 0x1c050100600c02099ba0, 0x701404018030085f1, 0x1c050100600c020985f0, 0x70140401803009bb1, 0x1c050100600c02099bb0, 0x70140201803011641, 0x1c050080600c04099640, 0x70140201803011bc1, 0x1c050080600c04099bc0, 0x701402018030114b1, 0x1c050080600c040994b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_2 : ∀ m ∈ g32_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_2 all_nil (by decide +kernel)

def g32_3 : List (ℕ × List ℕ) := decodeGroup [0x70140201803011bd1, 0x1c050080600c04099bd0, 0x70100201803015941, 0x1c040080600c05099940, 0x70100201803015be1, 0x1c040080600c05099be0, 0x701002018030157f1, 0x1c040080600c050997f0, 0x70100201803015bf1, 0x1c040080600c05099bf0, 0x5010020180301dc01, 0x14040080600c07099c00]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_3 : ∀ m ∈ g32_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_3 all_nil (by decide +kernel)

def g32_4 : List (ℕ × List ℕ) := decodeGroup [0x5010020180301dc11, 0x14040080600c07099c10, 0x5010020180301dc21, 0x14040080600c07099c20, 0x5010020180301dc31, 0x14040080600c07099c30, 0x7014040082600c231, 0x1c05010020980600c230, 0x70140400826018241, 0x1c05010020980600c240, 0x7014040082600c251, 0x70140400826018251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_4 : ∀ m ∈ g32_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_4 all_nil (by decide +kernel)

def g32_5 : List (ℕ × List ℕ) := decodeGroup [0x1c05010020980600c250, 0x1c05010020980600c260, 0x1c05010060980200c010, 0x1c05010060980200c080, 0x1c05010060980200c0a0, 0x1c05010060980200c090, 0x1c05008060980400c1b0, 0x1c05008060980400c1c0, 0x1c05008060980400c1d0, 0x1c05008060980400c1e0, 0x1c04008060980500c1f0, 0x1c04008060980500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_5 : ∀ m ∈ g32_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_5 all_nil (by decide +kernel)

def g32_6 : List (ℕ × List ℕ) := decodeGroup [0x1c04008060980500c210, 0x1c04008060980500c220, 0x1404008060980700c270, 0x1404008060980700c280, 0x1404008060980700c290, 0x1404008060980700c2a0, 0x1c050100309802018130, 0x70140400c26008141, 0x1c050100309802018140, 0x70140400c26008161, 0x1c050100309802018160, 0x1c050100309802018150]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_6 : ∀ m ∈ g32_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_6 all_nil (by decide +kernel)

def g32_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0500803098040182f0, 0x1c050080309804018300, 0x1c050080309804018320, 0x1c050080309804018310, 0x1c040080309805018370, 0x1c040080309805018380, 0x1c0400803098050183a0, 0x1c040080309805018390, 0x50100200c2601c3f1, 0x140400803098070183f0, 0x14040080309807018400, 0x14040080309807018410]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_7 : ∀ m ∈ g32_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_7 all_nil (by decide +kernel)

def g32_8 : List (ℕ × List ℕ) := decodeGroup [0x50100200c2601c421, 0x14040080309807018420, 0x1c0501803098040080b0, 0x1c0501803098040080c0, 0x1c0501803098040080d0, 0x1c0501803098040080e0, 0x1c0401803098050080f0, 0x1c040180309805008100, 0x1c040180309805008110, 0x1c040180309805008120, 0x14040180309807008170, 0x14040180309807008180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_8 : ∀ m ∈ g32_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_8 all_nil (by decide +kernel)

def g32_9 : List (ℕ × List ℕ) := decodeGroup [0x14040180309807008190, 0x140401803098070081a0, 0x1c0201803098050102b0, 0x1c0201803098050102c0, 0x1c0201803098050102d0, 0x1c0201803098050102e0, 0x14020180309807010330, 0x14020180309807010340, 0x14020180309807010350, 0x14020180309807010360, 0x100201803098070143b0, 0x100201803098070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_9 : ∀ m ∈ g32_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_9 all_nil (by decide +kernel)

def g32_10 : List (ℕ × List ℕ) := decodeGroup [0x100201803098070143d0, 0x100201803098070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_10 : ∀ m ∈ g32_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_10 all_nil (by decide +kernel)

def g32 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c262]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32 : ∀ m ∈ g32, Dead 8 m.1 m.2 :=
  dead_group (g32_1 ++ (g32_2 ++ (g32_3 ++ (g32_4 ++ (g32_5 ++ (g32_6 ++ (g32_7 ++ (g32_8 ++ (g32_9 ++ g32_10))))))))) 6 8 g32 (all_append d32_1 (all_append d32_2 (all_append d32_3 (all_append d32_4 (all_append d32_5 (all_append d32_6 (all_append d32_7 (all_append d32_8 (all_append d32_9 d32_10))))))))) (by decide +kernel)

def g33_1 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c431, 0x18050100201c0309c430, 0x6014040080709c291, 0x6014040080700c291, 0x18050100201c0309c290, 0x6014040080301c431, 0x18050100200c0709c430, 0x6014040080309c2a1, 0x6014040080301c2a1, 0x18050100200c0709c2a0, 0x60140401c03008501, 0x18050100700c0209c500]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_1 : ∀ m ∈ g33_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_1 all_nil (by decide +kernel)

def g33_2 : List (ℕ × List ℕ) := decodeGroup [0x60140401c03009c41, 0x18050100700c0209dc40, 0x60140401c03008801, 0x18050100700c0209c800, 0x60140401c03009c51, 0x18050100700c0209dc50, 0x60140201c030113e1, 0x18050080700c0409d3e0, 0x60140201c03011c61, 0x18050080700c0409dc60, 0x60140201c030115a1, 0x18050080700c0409d5a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_2 : ∀ m ∈ g33_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_2 all_nil (by decide +kernel)

def g33_3 : List (ℕ × List ℕ) := decodeGroup [0x60140201c03011c71, 0x18050080700c0409dc70, 0x60100201c03015741, 0x18040080700c0509d740, 0x60100201c03015c81, 0x18040080700c0509dc80, 0x60100201c030158c1, 0x18040080700c0509d8c0, 0x60100201c03015c91, 0x18040080700c0509dc90, 0x50100201c03019a21, 0x14040080700c0609da20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_3 : ∀ m ∈ g33_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_3 all_nil (by decide +kernel)

def g33_4 : List (ℕ × List ℕ) := decodeGroup [0x50100201c03019ca1, 0x14040080700c0609dca0, 0x50100201c03019b61, 0x14040080700c0609db60, 0x50100201c03019cb1, 0x14040080700c0609dcb0, 0x18050100209c0700c270, 0x6014040082700c281, 0x6014040082701c281, 0x18050100209c0700c280, 0x6014040082701c291, 0x18050100209c0700c290]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_4 : ∀ m ∈ g33_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_4 all_nil (by decide +kernel)

def g33_5 : List (ℕ × List ℕ) := decodeGroup [0x6014040082700c2a1, 0x18050100209c0700c2a0, 0x18050100709c0200c010, 0x18050100709c0200c080, 0x18050100709c0200c0a0, 0x18050100709c0200c090, 0x18050080709c0400c1b0, 0x18050080709c0400c1c0, 0x18050080709c0400c1d0, 0x18050080709c0400c1e0, 0x18040080709c0500c1f0, 0x18040080709c0500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_5 : ∀ m ∈ g33_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_5 all_nil (by decide +kernel)

def g33_6 : List (ℕ × List ℕ) := decodeGroup [0x18040080709c0500c210, 0x18040080709c0500c220, 0x14040080709c0600c230, 0x14040080709c0600c240, 0x14040080709c0600c250, 0x14040080709c0600c260, 0x60140400c27008171, 0x18050100309c0201c170, 0x18050100309c0201c180, 0x18050100309c0201c1a0, 0x60140400c27008191, 0x18050100309c0201c190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_6 : ∀ m ∈ g33_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_6 all_nil (by decide +kernel)

def g33_7 : List (ℕ × List ℕ) := decodeGroup [0x60140200c27010331, 0x18050080309c0401c330, 0x18050080309c0401c340, 0x18050080309c0401c360, 0x60140200c27010351, 0x18050080309c0401c350, 0x60100200c270143b1, 0x18040080309c0501c3b0, 0x18040080309c0501c3c0, 0x18040080309c0501c3e0, 0x60100200c270143d1, 0x18040080309c0501c3d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_7 : ∀ m ∈ g33_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_7 all_nil (by decide +kernel)

def g33_8 : List (ℕ × List ℕ) := decodeGroup [0x50100200c270183f1, 0x14040080309c0601c3f0, 0x14040080309c0601c400, 0x14040080309c0601c420, 0x50100200c27018411, 0x14040080309c0601c410, 0x180501c0309c040080b0, 0x180501c0309c040080c0, 0x180501c0309c040080d0, 0x180501c0309c040080e0, 0x180401c0309c050080f0, 0x180401c0309c05008100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_8 : ∀ m ∈ g33_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_8 all_nil (by decide +kernel)

def g33_9 : List (ℕ × List ℕ) := decodeGroup [0x180401c0309c05008110, 0x180401c0309c05008120, 0x140401c0309c06008130, 0x140401c0309c06008140, 0x140401c0309c06008150, 0x140401c0309c06008160, 0x180201c0309c050102b0, 0x180201c0309c050102c0, 0x180201c0309c050102d0, 0x180201c0309c050102e0, 0x140201c0309c060102f0, 0x140201c0309c06010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_9 : ∀ m ∈ g33_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_9 all_nil (by decide +kernel)

def g33_10 : List (ℕ × List ℕ) := decodeGroup [0x140201c0309c06010310, 0x140201c0309c06010320, 0x100201c0309c06014370, 0x100201c0309c06014380, 0x100201c0309c06014390, 0x100201c0309c060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_10 : ∀ m ∈ g33_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_10 all_nil (by decide +kernel)

def g33 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c272]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33 : ∀ m ∈ g33, Dead 8 m.1 m.2 :=
  dead_group (g33_1 ++ (g33_2 ++ (g33_3 ++ (g33_4 ++ (g33_5 ++ (g33_6 ++ (g33_7 ++ (g33_8 ++ (g33_9 ++ g33_10))))))))) 6 8 g33 (all_append d33_1 (all_append d33_2 (all_append d33_3 (all_append d33_4 (all_append d33_5 (all_append d33_6 (all_append d33_7 (all_append d33_8 (all_append d33_9 d33_10))))))))) (by decide +kernel)

def g34_1 : List (ℕ × List ℕ) := decodeGroup [0x601404008070a02a1, 0x6014040080700c2a1, 0x18050100201c030a02a0, 0x6014040080700c431, 0x18050100201c030a0430, 0x601404008030a0291, 0x6014040080301c291, 0x18050100200c070a0290, 0x6014040080301c431, 0x18050100200c070a0430, 0x60140401c03009cc1, 0x18050100700c020a1cc0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_1 : ∀ m ∈ g34_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_1 all_nil (by decide +kernel)

def g34_2 : List (ℕ × List ℕ) := decodeGroup [0x60140401c03008611, 0x18050100700c020a0610, 0x60140401c03009cd1, 0x18050100700c020a1cd0, 0x60140401c03008721, 0x18050100700c020a0720, 0x60140201c03011ce1, 0x18050080700c040a1ce0, 0x60140201c030114d1, 0x18050080700c040a14d0, 0x60140201c03011cf1, 0x18050080700c040a1cf0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_2 : ∀ m ∈ g34_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_2 all_nil (by decide +kernel)

def g34_3 : List (ℕ × List ℕ) := decodeGroup [0x60140201c030116a1, 0x18050080700c040a16a0, 0x60100201c03015d01, 0x18040080700c050a1d00, 0x60100201c03015811, 0x18040080700c050a1810, 0x60100201c03015d11, 0x18040080700c050a1d10, 0x60100201c030159a1, 0x18040080700c050a19a0, 0x50100201c03019d21, 0x14040080700c060a1d20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_3 : ∀ m ∈ g34_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_3 all_nil (by decide +kernel)

def g34_4 : List (ℕ × List ℕ) := decodeGroup [0x50100201c03019ad1, 0x14040080700c060a1ad0, 0x50100201c03019d31, 0x14040080700c060a1d30, 0x50100201c03019c21, 0x14040080700c060a1c20, 0x6014040082800c271, 0x6014040082801c271, 0x1805010020a00700c270, 0x1805010020a00700c280, 0x6014040082800c291, 0x1805010020a00700c290]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_4 : ∀ m ∈ g34_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_4 all_nil (by decide +kernel)

def g34_5 : List (ℕ × List ℕ) := decodeGroup [0x6014040082801c2a1, 0x1805010020a00700c2a0, 0x1805010070a00200c010, 0x1805010070a00200c080, 0x1805010070a00200c0a0, 0x1805010070a00200c090, 0x1805008070a00400c1b0, 0x1805008070a00400c1c0, 0x1805008070a00400c1d0, 0x1805008070a00400c1e0, 0x1804008070a00500c1f0, 0x1804008070a00500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_5 : ∀ m ∈ g34_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_5 all_nil (by decide +kernel)

def g34_6 : List (ℕ × List ℕ) := decodeGroup [0x1804008070a00500c210, 0x1804008070a00500c220, 0x1404008070a00600c230, 0x1404008070a00600c240, 0x1404008070a00600c250, 0x1404008070a00600c260, 0x1805010030a00201c170, 0x1805010030a00201c180, 0x1805010030a00201c1a0, 0x1805010030a00201c190, 0x1805008030a00401c330, 0x1805008030a00401c340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_6 : ∀ m ∈ g34_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_6 all_nil (by decide +kernel)

def g34_7 : List (ℕ × List ℕ) := decodeGroup [0x1805008030a00401c360, 0x1805008030a00401c350, 0x1804008030a00501c3b0, 0x1804008030a00501c3c0, 0x1804008030a00501c3e0, 0x1804008030a00501c3d0, 0x1404008030a00601c3f0, 0x1404008030a00601c400, 0x1404008030a00601c420, 0x1404008030a00601c410, 0x180501c030a0040080b0, 0x180501c030a0040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_7 : ∀ m ∈ g34_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_7 all_nil (by decide +kernel)

def g34_8 : List (ℕ × List ℕ) := decodeGroup [0x180501c030a0040080d0, 0x180501c030a0040080e0, 0x180401c030a0050080f0, 0x180401c030a005008100, 0x180401c030a005008110, 0x180401c030a005008120, 0x140401c030a006008130, 0x140401c030a006008140, 0x140401c030a006008150, 0x140401c030a006008160, 0x180201c030a0050102b0, 0x180201c030a0050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_8 : ∀ m ∈ g34_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_8 all_nil (by decide +kernel)

def g34_9 : List (ℕ × List ℕ) := decodeGroup [0x180201c030a0050102d0, 0x180201c030a0050102e0, 0x140201c030a0060102f0, 0x140201c030a006010300, 0x140201c030a006010310, 0x140201c030a006010320, 0x100201c030a006014370, 0x100201c030a006014380, 0x100201c030a006014390, 0x100201c030a0060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_9 : ∀ m ∈ g34_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_9 all_nil (by decide +kernel)

def g34 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c282]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34 : ∀ m ∈ g34, Dead 8 m.1 m.2 :=
  dead_group (g34_1 ++ (g34_2 ++ (g34_3 ++ (g34_4 ++ (g34_5 ++ (g34_6 ++ (g34_7 ++ (g34_8 ++ g34_9)))))))) 6 8 g34 (all_append d34_1 (all_append d34_2 (all_append d34_3 (all_append d34_4 (all_append d34_5 (all_append d34_6 (all_append d34_7 (all_append d34_8 d34_9)))))))) (by decide +kernel)

def g35_1 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c431, 0x18050100201c030a4430, 0x601404008070a4271, 0x6014040080700c271, 0x18050100201c030a4270, 0x6014040080301c431, 0x18050100200c070a4430, 0x601404008030a4281, 0x6014040080301c281, 0x18050100200c070a4280, 0x60140401c03008521, 0x18050100700c020a4520]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_1 : ∀ m ∈ g35_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_1 all_nil (by decide +kernel)

def g35_2 : List (ℕ × List ℕ) := decodeGroup [0x18050100700dd42, 0x60140401c030a5d41, 0x60140401c03009d41, 0x18050100700c020a5d40, 0x60140401c03008821, 0x18050100700c020a4820, 0x18050100700dd52, 0x60140401c030a5d51, 0x60140401c03009d51, 0x18050100700c020a5d50, 0x60140201c03011401, 0x18050080700c040a5400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_2 : ∀ m ∈ g35_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_2 all_nil (by decide +kernel)

def g35_3 : List (ℕ × List ℕ) := decodeGroup [0x18050080700dd62, 0x60140201c030a5d61, 0x60140201c03011d61, 0x18050080700c040a5d60, 0x60140201c030115c1, 0x18050080700c040a55c0, 0x18050080700dd72, 0x60140201c030a5d71, 0x60140201c03011d71, 0x18050080700c040a5d70, 0x60100201c03015761, 0x18040080700c050a5760]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_3 : ∀ m ∈ g35_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_3 all_nil (by decide +kernel)

def g35_4 : List (ℕ × List ℕ) := decodeGroup [0x18040080700dd82, 0x60100201c030a5d81, 0x60100201c03015d81, 0x18040080700c050a5d80, 0x60100201c030158e1, 0x18040080700c050a58e0, 0x18040080700dd92, 0x60100201c030a5d91, 0x60100201c03015d91, 0x18040080700c050a5d90, 0x50100201c03019a41, 0x14040080700c060a5a40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_4 : ∀ m ∈ g35_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_4 all_nil (by decide +kernel)

def g35_5 : List (ℕ × List ℕ) := decodeGroup [0x14040080700dda2, 0x50100201c030a5da1, 0x50100201c03019da1, 0x14040080700c060a5da0, 0x50100201c03019b81, 0x14040080700c060a5b80, 0x14040080700ddb2, 0x50100201c030a5db1, 0x50100201c03019db1, 0x14040080700c060a5db0, 0x6014040082901c271, 0x1805010020a40700c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_5 : ∀ m ∈ g35_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_5 all_nil (by decide +kernel)

def g35_6 : List (ℕ × List ℕ) := decodeGroup [0x6014040082900c281, 0x1805010020a40700c280, 0x1805010020a40700c290, 0x6014040082900c2a1, 0x6014040082901c2a1, 0x1805010020a40700c2a0, 0x1805010070a40200c010, 0x1805010070a40200c080, 0x1805010070a40200c0a0, 0x1805010070a40200c090, 0x1805008070a40400c1b0, 0x1805008070a40400c1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_6 : ∀ m ∈ g35_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_6 all_nil (by decide +kernel)

def g35_7 : List (ℕ × List ℕ) := decodeGroup [0x1805008070a40400c1d0, 0x1805008070a40400c1e0, 0x1804008070a40500c1f0, 0x1804008070a40500c200, 0x1804008070a40500c210, 0x1804008070a40500c220, 0x1404008070a40600c230, 0x1404008070a40600c240, 0x1404008070a40600c250, 0x1404008070a40600c260, 0x60140400c29008171, 0x1805010030a40201c170]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_7 : ∀ m ∈ g35_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_7 all_nil (by decide +kernel)

def g35_8 : List (ℕ × List ℕ) := decodeGroup [0x1805010030a40201c180, 0x1805010030a40201c1a0, 0x60140400c29008191, 0x1805010030a40201c190, 0x60140200c29010331, 0x1805008030a40401c330, 0x1805008030a40401c340, 0x1805008030a40401c360, 0x60140200c29010351, 0x1805008030a40401c350, 0x60100200c290143b1, 0x1804008030a40501c3b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_8 : ∀ m ∈ g35_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_8 all_nil (by decide +kernel)

def g35_9 : List (ℕ × List ℕ) := decodeGroup [0x1804008030a40501c3c0, 0x1804008030a40501c3e0, 0x60100200c290143d1, 0x1804008030a40501c3d0, 0x50100200c290183f1, 0x1404008030a40601c3f0, 0x1404008030a40601c400, 0x1404008030a40601c420, 0x50100200c29018411, 0x1404008030a40601c410, 0x180501c030a4040080b0, 0x180501c030a4040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_9 : ∀ m ∈ g35_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_9 all_nil (by decide +kernel)

def g35_10 : List (ℕ × List ℕ) := decodeGroup [0x180501c030a4040080d0, 0x180501c030a4040080e0, 0x180401c030a4050080f0, 0x180401c030a405008100, 0x180401c030a405008110, 0x180401c030a405008120, 0x140401c030a406008130, 0x140401c030a406008140, 0x140401c030a406008150, 0x140401c030a406008160, 0x180201c030a4050102b0, 0x180201c030a4050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_10 : ∀ m ∈ g35_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_10 all_nil (by decide +kernel)

def g35_11 : List (ℕ × List ℕ) := decodeGroup [0x180201c030a4050102d0, 0x180201c030a4050102e0, 0x140201c030a4060102f0, 0x140201c030a406010300, 0x140201c030a406010310, 0x140201c030a406010320, 0x100201c030a406014370, 0x100201c030a406014380, 0x100201c030a406014390, 0x100201c030a4060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_11 : ∀ m ∈ g35_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_11 all_nil (by decide +kernel)

def g35 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c292]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35 : ∀ m ∈ g35, Dead 8 m.1 m.2 :=
  dead_group (g35_1 ++ (g35_2 ++ (g35_3 ++ (g35_4 ++ (g35_5 ++ (g35_6 ++ (g35_7 ++ (g35_8 ++ (g35_9 ++ (g35_10 ++ g35_11)))))))))) 6 8 g35 (all_append d35_1 (all_append d35_2 (all_append d35_3 (all_append d35_4 (all_append d35_5 (all_append d35_6 (all_append d35_7 (all_append d35_8 (all_append d35_9 (all_append d35_10 d35_11)))))))))) (by decide +kernel)

def g36_1 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c431, 0x18050100201c030a8430, 0x601404008070a8281, 0x6014040080700c281, 0x18050100201c030a8280, 0x6014040080301c431, 0x18050100200c070a8430, 0x601404008030a8271, 0x6014040080301c271, 0x18050100200c070a8270, 0x60140401c03008701, 0x18050100700c020a8700]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_1 : ∀ m ∈ g36_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_1 all_nil (by decide +kernel)

def g36_2 : List (ℕ × List ℕ) := decodeGroup [0x18050100700ddc2, 0x60140401c030a9dc1, 0x60140401c03009dc1, 0x18050100700c020a9dc0, 0x60140401c03008631, 0x18050100700c020a8630, 0x18050100700ddd2, 0x60140401c030a9dd1, 0x60140401c03009dd1, 0x18050100700c020a9dd0, 0x60140201c03011681, 0x18050080700c040a9680]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_2 : ∀ m ∈ g36_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_2 all_nil (by decide +kernel)

def g36_3 : List (ℕ × List ℕ) := decodeGroup [0x60140201c03011de1, 0x18050080700c040a9de0, 0x60140201c030114f1, 0x18050080700c040a94f0, 0x60140201c03011df1, 0x18050080700c040a9df0, 0x60100201c03015981, 0x18040080700c050a9980, 0x60100201c03015e01, 0x18040080700c050a9e00, 0x60100201c03015831, 0x18040080700c050a9830]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_3 : ∀ m ∈ g36_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_3 all_nil (by decide +kernel)

def g36_4 : List (ℕ × List ℕ) := decodeGroup [0x60100201c03015e11, 0x18040080700c050a9e10, 0x50100201c03019c01, 0x14040080700c060a9c00, 0x14040080700de22, 0x50100201c030a9e21, 0x50100201c03019e21, 0x14040080700c060a9e20, 0x50100201c03019af1, 0x14040080700c060a9af0, 0x14040080700de32, 0x50100201c030a9e31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_4 : ∀ m ∈ g36_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_4 all_nil (by decide +kernel)

def g36_5 : List (ℕ × List ℕ) := decodeGroup [0x50100201c03019e31, 0x14040080700c060a9e30, 0x6014040082a00c271, 0x1805010020a80700c270, 0x6014040082a01c281, 0x1805010020a80700c280, 0x6014040082a00c291, 0x6014040082a01c291, 0x1805010020a80700c290, 0x1805010020a80700c2a0, 0x1805010070a80200c010, 0x1805010070a80200c080]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_5 : ∀ m ∈ g36_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_5 all_nil (by decide +kernel)

def g36_6 : List (ℕ × List ℕ) := decodeGroup [0x1805010070a80200c0a0, 0x1805010070a80200c090, 0x1805008070a80400c1b0, 0x1805008070a80400c1c0, 0x1805008070a80400c1d0, 0x1805008070a80400c1e0, 0x1804008070a80500c1f0, 0x1804008070a80500c200, 0x1804008070a80500c210, 0x1804008070a80500c220, 0x1404008070a80600c230, 0x1404008070a80600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_6 : ∀ m ∈ g36_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_6 all_nil (by decide +kernel)

def g36_7 : List (ℕ × List ℕ) := decodeGroup [0x1404008070a80600c250, 0x1404008070a80600c260, 0x1805010030a80201c170, 0x1805010030a80201c180, 0x1805010030a80201c1a0, 0x1805010030a80201c190, 0x1805008030a80401c330, 0x1805008030a80401c340, 0x1805008030a80401c360, 0x1805008030a80401c350, 0x1804008030a80501c3b0, 0x1804008030a80501c3c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_7 : ∀ m ∈ g36_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_7 all_nil (by decide +kernel)

def g36_8 : List (ℕ × List ℕ) := decodeGroup [0x1804008030a80501c3e0, 0x1804008030a80501c3d0, 0x1404008030a80601c3f0, 0x1404008030a80601c400, 0x1404008030a80601c420, 0x1404008030a80601c410, 0x180501c030a8040080b0, 0x180501c030a8040080c0, 0x180501c030a8040080d0, 0x180501c030a8040080e0, 0x180401c030a8050080f0, 0x180401c030a805008100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_8 : ∀ m ∈ g36_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_8 all_nil (by decide +kernel)

def g36_9 : List (ℕ × List ℕ) := decodeGroup [0x180401c030a805008110, 0x180401c030a805008120, 0x140401c030a806008130, 0x140401c030a806008140, 0x140401c030a806008150, 0x140401c030a806008160, 0x180201c030a8050102b0, 0x180201c030a8050102c0, 0x180201c030a8050102d0, 0x180201c030a8050102e0, 0x140201c030a8060102f0, 0x140201c030a806010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_9 : ∀ m ∈ g36_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_9 all_nil (by decide +kernel)

def g36_10 : List (ℕ × List ℕ) := decodeGroup [0x140201c030a806010310, 0x140201c030a806010320, 0x100201c030a806014370, 0x100201c030a806014380, 0x100201c030a806014390, 0x100201c030a8060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_10 : ∀ m ∈ g36_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_10 all_nil (by decide +kernel)

def g36 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c2a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36 : ∀ m ∈ g36, Dead 8 m.1 m.2 :=
  dead_group (g36_1 ++ (g36_2 ++ (g36_3 ++ (g36_4 ++ (g36_5 ++ (g36_6 ++ (g36_7 ++ (g36_8 ++ (g36_9 ++ g36_10))))))))) 6 8 g36 (all_append d36_1 (all_append d36_2 (all_append d36_3 (all_append d36_4 (all_append d36_5 (all_append d36_6 (all_append d36_7 (all_append d36_8 (all_append d36_9 d36_10))))))))) (by decide +kernel)

def g37_1 : List (ℕ × List ℕ) := decodeGroup [0x70180300805010431, 0x1c0600c02014040ac430, 0x701803008050ac2d1, 0x701803008050102d1, 0x1c0600c02014040ac2d0, 0x70180300804014431, 0x1c0600c02010050ac430, 0x701803008040ac2e1, 0x701803008040142e1, 0x1c0600c02010050ac2e0, 0x70180301404008861, 0x1c0600c05010020ac860]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_1 : ∀ m ∈ g37_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_1 all_nil (by decide +kernel)

def g37_2 : List (ℕ × List ℕ) := decodeGroup [0x70180301404009e41, 0x1c0600c05010020ade40, 0x70180301404008b01, 0x1c0600c05010020acb00, 0x70180301404009e51, 0x1c0600c05010020ade50, 0x7018020140400d361, 0x1c0600805010030ad360, 0x7018020140400de61, 0x1c0600805010030ade60, 0x7018020140400d601, 0x1c0600805010030ad600]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_2 : ∀ m ∈ g37_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_2 all_nil (by decide +kernel)

def g37_3 : List (ℕ × List ℕ) := decodeGroup [0x7018020140400de71, 0x1c0600805010030ade70, 0x700c0201404019e81, 0x1c0300805010060ade80, 0x700c0201404019e91, 0x1c0300805010060ade90, 0x700c0201404019ea1, 0x1c0300805010060adea0, 0x700c0201404019eb1, 0x1c0300805010060adeb0, 0x600c020140401dec1, 0x180300805010070adec0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_3 : ∀ m ∈ g37_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_3 all_nil (by decide +kernel)

def g37_4 : List (ℕ × List ℕ) := decodeGroup [0x600c020140401ded1, 0x180300805010070aded0, 0x600c020140401dee1, 0x180300805010070adee0, 0x600c020140401def1, 0x180300805010070adef0, 0x1c0600c020ac050102b0, 0x7018030082b0102c1, 0x7018030082b0142c1, 0x1c0600c020ac050102c0, 0x7018030082b0142d1, 0x1c0600c020ac050102d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_4 : ∀ m ∈ g37_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_4 all_nil (by decide +kernel)

def g37_5 : List (ℕ × List ℕ) := decodeGroup [0x7018030082b0102e1, 0x1c0600c020ac050102e0, 0x1c0600c050ac020100b0, 0x1c0600c050ac020100c0, 0x1c0600c050ac020100e0, 0x1c0600c050ac020100d0, 0x7018020142b00c1b1, 0x1c06008050ac030101b0, 0x1c06008050ac030101c0, 0x1c06008050ac030101e0, 0x7018020142b00c1d1, 0x1c06008050ac030101d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_5 : ∀ m ∈ g37_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_5 all_nil (by decide +kernel)

def g37_6 : List (ℕ × List ℕ) := decodeGroup [0x1c03008050ac060102f0, 0x1c03008050ac06010300, 0x1c03008050ac06010310, 0x1c03008050ac06010320, 0x600c020142b01c331, 0x1803008050ac07010330, 0x1803008050ac07010340, 0x1803008050ac07010350, 0x600c020142b01c361, 0x1803008050ac07010360, 0x1c0600c040ac020140f0, 0x1c0600c040ac02014100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_6 : ∀ m ∈ g37_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_6 all_nil (by decide +kernel)

def g37_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c040ac02014120, 0x1c0600c040ac02014110, 0x1c06008040ac030141f0, 0x1c06008040ac03014200, 0x1c06008040ac03014220, 0x1c06008040ac03014210, 0x1c03008040ac06014370, 0x1c03008040ac06014380, 0x1c03008040ac06014390, 0x1c03008040ac060143a0, 0x1803008040ac070143b0, 0x1803008040ac070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_7 : ∀ m ∈ g37_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_7 all_nil (by decide +kernel)

def g37_8 : List (ℕ × List ℕ) := decodeGroup [0x1803008040ac070143d0, 0x1803008040ac070143e0, 0x1c06014040ac03008010, 0x1c06014040ac03008080, 0x1c06014040ac03008090, 0x1c06014040ac030080a0, 0x1c03014040ac06008130, 0x1c03014040ac06008140, 0x1c03014040ac06008150, 0x1c03014040ac06008160, 0x1803014040ac07008170, 0x1803014040ac07008180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_8 : ∀ m ∈ g37_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_8 all_nil (by decide +kernel)

def g37_9 : List (ℕ × List ℕ) := decodeGroup [0x1803014040ac07008190, 0x1803014040ac070081a0, 0x1c02014040ac0600c230, 0x1c02014040ac0600c240, 0x1c02014040ac0600c250, 0x1c02014040ac0600c260, 0x1802014040ac0700c270, 0x1802014040ac0700c280, 0x1802014040ac0700c290, 0x1802014040ac0700c2a0, 0xc02014040ac070183f0, 0xc02014040ac07018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_9 : ∀ m ∈ g37_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_9 all_nil (by decide +kernel)

def g37_10 : List (ℕ × List ℕ) := decodeGroup [0xc02014040ac07018410, 0xc02014040ac07018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_10 : ∀ m ∈ g37_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_10 all_nil (by decide +kernel)

def g37 : List (ℕ × List ℕ) := decodeGroup [0x701803008050102b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37 : ∀ m ∈ g37, Dead 8 m.1 m.2 :=
  dead_group (g37_1 ++ (g37_2 ++ (g37_3 ++ (g37_4 ++ (g37_5 ++ (g37_6 ++ (g37_7 ++ (g37_8 ++ (g37_9 ++ g37_10))))))))) 6 8 g37 (all_append d37_1 (all_append d37_2 (all_append d37_3 (all_append d37_4 (all_append d37_5 (all_append d37_6 (all_append d37_7 (all_append d37_8 (all_append d37_9 d37_10))))))))) (by decide +kernel)

def g38_1 : List (ℕ × List ℕ) := decodeGroup [0x701803008050b02e1, 0x701803008050102e1, 0x1c0600c02014040b02e0, 0x70180300805010431, 0x1c0600c02014040b0430, 0x701803008040b02d1, 0x701803008040142d1, 0x1c0600c02010050b02d0, 0x70180300804014431, 0x1c0600c02010050b0430, 0x1c0600c05011f02, 0x701803014040b1f01]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_1 : ∀ m ∈ g38_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_1 all_nil (by decide +kernel)

def g38_2 : List (ℕ × List ℕ) := decodeGroup [0x70180301404009f01, 0x1c0600c05010020b1f00, 0x70180301404008951, 0x1c0600c05010020b0950, 0x1c0600c05011f12, 0x701803014040b1f11, 0x70180301404009f11, 0x1c0600c05010020b1f10, 0x70180301404008a41, 0x1c0600c05010020b0a40, 0x7018020140400df21, 0x1c0600805010030b1f20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_2 : ∀ m ∈ g38_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_2 all_nil (by decide +kernel)

def g38_3 : List (ℕ × List ℕ) := decodeGroup [0x7018020140400d451, 0x1c0600805010030b1450, 0x7018020140400df31, 0x1c0600805010030b1f30, 0x7018020140400d541, 0x1c0600805010030b1540, 0x1c0300805011f42, 0x700c02014040b1f41, 0x700c0201404019f41, 0x1c0300805010060b1f40, 0x700c0201404019f51, 0x1c0300805010060b1f50]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_3 : ∀ m ∈ g38_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_3 all_nil (by decide +kernel)

def g38_4 : List (ℕ × List ℕ) := decodeGroup [0x1c0300805011f62, 0x700c02014040b1f61, 0x700c0201404019f61, 0x1c0300805010060b1f60, 0x700c0201404019f71, 0x1c0300805010060b1f70, 0x180300805011f82, 0x600c02014040b1f81, 0x600c020140401df81, 0x180300805010070b1f80, 0x600c020140401df91, 0x180300805010070b1f90]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_4 : ∀ m ∈ g38_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_4 all_nil (by decide +kernel)

def g38_5 : List (ℕ × List ℕ) := decodeGroup [0x180300805011fa2, 0x600c02014040b1fa1, 0x600c020140401dfa1, 0x180300805010070b1fa0, 0x600c020140401dfb1, 0x180300805010070b1fb0, 0x7018030082c0102b1, 0x7018030082c0142b1, 0x1c0600c020b0050102b0, 0x1c0600c020b0050102c0, 0x7018030082c0102d1, 0x1c0600c020b0050102d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_5 : ∀ m ∈ g38_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_5 all_nil (by decide +kernel)

def g38_6 : List (ℕ × List ℕ) := decodeGroup [0x7018030082c0142e1, 0x1c0600c020b0050102e0, 0x1c0600c050b0020100b0, 0x1c0600c050b0020100c0, 0x1c0600c050b0020100e0, 0x1c0600c050b0020100d0, 0x1c06008050b0030101b0, 0x7018020142c00c1c1, 0x1c06008050b0030101c0, 0x7018020142c00c1e1, 0x1c06008050b0030101e0, 0x1c06008050b0030101d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_6 : ∀ m ∈ g38_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_6 all_nil (by decide +kernel)

def g38_7 : List (ℕ × List ℕ) := decodeGroup [0x1c03008050b0060102f0, 0x1c03008050b006010300, 0x1c03008050b006010310, 0x1c03008050b006010320, 0x1803008050b007010330, 0x1803008050b007010340, 0x1803008050b007010350, 0x1803008050b007010360, 0x7018030102c0080f1, 0x1c0600c040b0020140f0, 0x1c0600c040b002014100, 0x1c0600c040b002014120]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_7 : ∀ m ∈ g38_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_7 all_nil (by decide +kernel)

def g38_8 : List (ℕ × List ℕ) := decodeGroup [0x7018030102c008111, 0x1c0600c040b002014110, 0x1c06008040b0030141f0, 0x7018020102c00c201, 0x1c06008040b003014200, 0x7018020102c00c221, 0x1c06008040b003014220, 0x1c06008040b003014210, 0x700c020102c018371, 0x1c03008040b006014370, 0x1c03008040b006014380, 0x1c03008040b006014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_8 : ∀ m ∈ g38_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_8 all_nil (by decide +kernel)

def g38_9 : List (ℕ × List ℕ) := decodeGroup [0x700c020102c0183a1, 0x1c03008040b0060143a0, 0x1803008040b0070143b0, 0x600c020102c01c3c1, 0x1803008040b0070143c0, 0x600c020102c01c3d1, 0x1803008040b0070143d0, 0x1803008040b0070143e0, 0x1c06014040b003008010, 0x1c06014040b003008080, 0x1c06014040b003008090, 0x1c06014040b0030080a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_9 : ∀ m ∈ g38_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_9 all_nil (by decide +kernel)

def g38_10 : List (ℕ × List ℕ) := decodeGroup [0x1c03014040b006008130, 0x1c03014040b006008140, 0x1c03014040b006008150, 0x1c03014040b006008160, 0x1803014040b007008170, 0x1803014040b007008180, 0x1803014040b007008190, 0x1803014040b0070081a0, 0x1c02014040b00600c230, 0x1c02014040b00600c240, 0x1c02014040b00600c250, 0x1c02014040b00600c260]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_10 : ∀ m ∈ g38_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_10 all_nil (by decide +kernel)

def g38_11 : List (ℕ × List ℕ) := decodeGroup [0x1802014040b00700c270, 0x1802014040b00700c280, 0x1802014040b00700c290, 0x1802014040b00700c2a0, 0xc02014040b0070183f0, 0xc02014040b007018400, 0xc02014040b007018410, 0xc02014040b007018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_11 : ∀ m ∈ g38_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_11 all_nil (by decide +kernel)

def g38 : List (ℕ × List ℕ) := decodeGroup [0x701803008050102c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38 : ∀ m ∈ g38, Dead 8 m.1 m.2 :=
  dead_group (g38_1 ++ (g38_2 ++ (g38_3 ++ (g38_4 ++ (g38_5 ++ (g38_6 ++ (g38_7 ++ (g38_8 ++ (g38_9 ++ (g38_10 ++ g38_11)))))))))) 6 8 g38 (all_append d38_1 (all_append d38_2 (all_append d38_3 (all_append d38_4 (all_append d38_5 (all_append d38_6 (all_append d38_7 (all_append d38_8 (all_append d38_9 (all_append d38_10 d38_11)))))))))) (by decide +kernel)

def g39_1 : List (ℕ × List ℕ) := decodeGroup [0x70180300805010431, 0x1c0600c02014040b4430, 0x701803008050b42b1, 0x701803008050102b1, 0x1c0600c02014040b42b0, 0x70180300804014431, 0x1c0600c02010050b4430, 0x701803008040b42c1, 0x701803008040142c1, 0x1c0600c02010050b42c0, 0x70180301404008881, 0x1c0600c05010020b4880]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_1 : ∀ m ∈ g39_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_1 all_nil (by decide +kernel)

def g39_2 : List (ℕ × List ℕ) := decodeGroup [0x70180301404009fc1, 0x1c0600c05010020b5fc0, 0x70180301404008b21, 0x1c0600c05010020b4b20, 0x70180301404009fd1, 0x1c0600c05010020b5fd0, 0x7018020140400d381, 0x1c0600805010030b5380, 0x7018020140400dfe1, 0x1c0600805010030b5fe0, 0x7018020140400d621, 0x1c0600805010030b5620]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_2 : ∀ m ∈ g39_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_2 all_nil (by decide +kernel)

def g39_3 : List (ℕ × List ℕ) := decodeGroup [0x7018020140400dff1, 0x1c0600805010030b5ff0, 0x700c020140401a001, 0x1c0300805010060b6000, 0x700c020140401a011, 0x1c0300805010060b6010, 0x700c020140401a021, 0x1c0300805010060b6020, 0x700c020140401a031, 0x1c0300805010060b6030, 0x600c020140401e041, 0x180300805010070b6040]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_3 : ∀ m ∈ g39_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_3 all_nil (by decide +kernel)

def g39_4 : List (ℕ × List ℕ) := decodeGroup [0x600c020140401e051, 0x180300805010070b6050, 0x600c020140401e061, 0x180300805010070b6060, 0x600c020140401e071, 0x180300805010070b6070, 0x7018030082d0142b1, 0x1c0600c020b4050102b0, 0x7018030082d0102c1, 0x1c0600c020b4050102c0, 0x1c0600c020b4050102d0, 0x7018030082d0102e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_4 : ∀ m ∈ g39_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_4 all_nil (by decide +kernel)

def g39_5 : List (ℕ × List ℕ) := decodeGroup [0x7018030082d0142e1, 0x1c0600c020b4050102e0, 0x1c0600c050b4020100b0, 0x1c0600c050b4020100c0, 0x1c0600c050b4020100e0, 0x1c0600c050b4020100d0, 0x1c06008050b4030101b0, 0x7018020142d00c1c1, 0x1c06008050b4030101c0, 0x7018020142d00c1e1, 0x1c06008050b4030101e0, 0x1c06008050b4030101d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_5 : ∀ m ∈ g39_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_5 all_nil (by decide +kernel)

def g39_6 : List (ℕ × List ℕ) := decodeGroup [0x1c03008050b4060102f0, 0x1c03008050b406010300, 0x1c03008050b406010310, 0x1c03008050b406010320, 0x1803008050b407010330, 0x1803008050b407010340, 0x1803008050b407010350, 0x1803008050b407010360, 0x1c0600c040b4020140f0, 0x1c0600c040b402014100, 0x1c0600c040b402014120, 0x1c0600c040b402014110]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_6 : ∀ m ∈ g39_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_6 all_nil (by decide +kernel)

def g39_7 : List (ℕ × List ℕ) := decodeGroup [0x1c06008040b4030141f0, 0x1c06008040b403014200, 0x1c06008040b403014220, 0x1c06008040b403014210, 0x1c03008040b406014370, 0x1c03008040b406014380, 0x1c03008040b406014390, 0x1c03008040b4060143a0, 0x1803008040b4070143b0, 0x1803008040b4070143c0, 0x1803008040b4070143d0, 0x1803008040b4070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_7 : ∀ m ∈ g39_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_7 all_nil (by decide +kernel)

def g39_8 : List (ℕ × List ℕ) := decodeGroup [0x1c06014040b403008010, 0x1c06014040b403008080, 0x1c06014040b403008090, 0x1c06014040b4030080a0, 0x1c03014040b406008130, 0x1c03014040b406008140, 0x1c03014040b406008150, 0x1c03014040b406008160, 0x1803014040b407008170, 0x1803014040b407008180, 0x1803014040b407008190, 0x1803014040b4070081a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_8 : ∀ m ∈ g39_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_8 all_nil (by decide +kernel)

def g39_9 : List (ℕ × List ℕ) := decodeGroup [0x1c02014040b40600c230, 0x1c02014040b40600c240, 0x1c02014040b40600c250, 0x1c02014040b40600c260, 0x1802014040b40700c270, 0x1802014040b40700c280, 0x1802014040b40700c290, 0x1802014040b40700c2a0, 0xc02014040b4070183f0, 0xc02014040b407018400, 0xc02014040b407018410, 0xc02014040b407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_9 : ∀ m ∈ g39_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_9 all_nil (by decide +kernel)

def g39 : List (ℕ × List ℕ) := decodeGroup [0x701803008050102d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39 : ∀ m ∈ g39, Dead 8 m.1 m.2 :=
  dead_group (g39_1 ++ (g39_2 ++ (g39_3 ++ (g39_4 ++ (g39_5 ++ (g39_6 ++ (g39_7 ++ (g39_8 ++ g39_9)))))))) 6 8 g39 (all_append d39_1 (all_append d39_2 (all_append d39_3 (all_append d39_4 (all_append d39_5 (all_append d39_6 (all_append d39_7 (all_append d39_8 d39_9)))))))) (by decide +kernel)

def g40_1 : List (ℕ × List ℕ) := decodeGroup [0x70180300805010431, 0x1c0600c02014040b8430, 0x701803008050b82c1, 0x701803008050102c1, 0x1c0600c02014040b82c0, 0x70180300804014431, 0x1c0600c02010050b8430, 0x701803008040b82b1, 0x701803008040142b1, 0x1c0600c02010050b82b0, 0x70180301404008a21, 0x1c0600c05010020b8a20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_1 : ∀ m ∈ g40_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_1 all_nil (by decide +kernel)

def g40_2 : List (ℕ × List ℕ) := decodeGroup [0x7018030140400a081, 0x1c0600c05010020ba080, 0x70180301404008971, 0x1c0600c05010020b8970, 0x7018030140400a091, 0x1c0600c05010020ba090, 0x7018020140400d521, 0x1c0600805010030b9520, 0x7018020140400e0a1, 0x1c0600805010030ba0a0, 0x7018020140400d471, 0x1c0600805010030b9470]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_2 : ∀ m ∈ g40_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_2 all_nil (by decide +kernel)

def g40_3 : List (ℕ × List ℕ) := decodeGroup [0x7018020140400e0b1, 0x1c0600805010030ba0b0, 0x700c020140401a0c1, 0x1c0300805010060ba0c0, 0x700c020140401a0d1, 0x1c0300805010060ba0d0, 0x700c020140401a0e1, 0x1c0300805010060ba0e0, 0x700c020140401a0f1, 0x1c0300805010060ba0f0, 0x600c020140401e101, 0x180300805010070ba100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_3 : ∀ m ∈ g40_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_3 all_nil (by decide +kernel)

def g40_4 : List (ℕ × List ℕ) := decodeGroup [0x600c020140401e111, 0x180300805010070ba110, 0x600c020140401e121, 0x180300805010070ba120, 0x600c020140401e131, 0x180300805010070ba130, 0x7018030082e0102b1, 0x1c0600c020b8050102b0, 0x7018030082e0142c1, 0x1c0600c020b8050102c0, 0x7018030082e0102d1, 0x7018030082e0142d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_4 : ∀ m ∈ g40_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_4 all_nil (by decide +kernel)

def g40_5 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c020b8050102d0, 0x1c0600c020b8050102e0, 0x1c0600c050b8020100b0, 0x1c0600c050b8020100c0, 0x1c0600c050b8020100e0, 0x1c0600c050b8020100d0, 0x7018020142e00c1b1, 0x1c06008050b8030101b0, 0x1c06008050b8030101c0, 0x1c06008050b8030101e0, 0x7018020142e00c1d1, 0x1c06008050b8030101d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_5 : ∀ m ∈ g40_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_5 all_nil (by decide +kernel)

def g40_6 : List (ℕ × List ℕ) := decodeGroup [0x1c03008050b8060102f0, 0x1c03008050b806010300, 0x1c03008050b806010310, 0x1c03008050b806010320, 0x600c020142e01c331, 0x1803008050b807010330, 0x1803008050b807010340, 0x1803008050b807010350, 0x600c020142e01c361, 0x1803008050b807010360, 0x7018030102e0080f1, 0x1c0600c040b8020140f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_6 : ∀ m ∈ g40_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_6 all_nil (by decide +kernel)

def g40_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c040b802014100, 0x1c0600c040b802014120, 0x7018030102e008111, 0x1c0600c040b802014110, 0x1c06008040b8030141f0, 0x7018020102e00c201, 0x1c06008040b803014200, 0x7018020102e00c221, 0x1c06008040b803014220, 0x1c06008040b803014210, 0x700c020102e018371, 0x1c03008040b806014370]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_7 : ∀ m ∈ g40_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_7 all_nil (by decide +kernel)

def g40_8 : List (ℕ × List ℕ) := decodeGroup [0x1c03008040b806014380, 0x1c03008040b806014390, 0x700c020102e0183a1, 0x1c03008040b8060143a0, 0x1803008040b8070143b0, 0x600c020102e01c3c1, 0x1803008040b8070143c0, 0x600c020102e01c3d1, 0x1803008040b8070143d0, 0x1803008040b8070143e0, 0x1c06014040b803008010, 0x1c06014040b803008080]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_8 : ∀ m ∈ g40_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_8 all_nil (by decide +kernel)

def g40_9 : List (ℕ × List ℕ) := decodeGroup [0x1c06014040b803008090, 0x1c06014040b8030080a0, 0x1c03014040b806008130, 0x1c03014040b806008140, 0x1c03014040b806008150, 0x1c03014040b806008160, 0x1803014040b807008170, 0x1803014040b807008180, 0x1803014040b807008190, 0x1803014040b8070081a0, 0x1c02014040b80600c230, 0x1c02014040b80600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_9 : ∀ m ∈ g40_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_9 all_nil (by decide +kernel)

def g40_10 : List (ℕ × List ℕ) := decodeGroup [0x1c02014040b80600c250, 0x1c02014040b80600c260, 0x1802014040b80700c270, 0x1802014040b80700c280, 0x1802014040b80700c290, 0x1802014040b80700c2a0, 0xc02014040b8070183f0, 0xc02014040b807018400, 0xc02014040b807018410, 0xc02014040b807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_10 : ∀ m ∈ g40_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_10 all_nil (by decide +kernel)

def g40 : List (ℕ × List ℕ) := decodeGroup [0x701803008050102e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40 : ∀ m ∈ g40, Dead 8 m.1 m.2 :=
  dead_group (g40_1 ++ (g40_2 ++ (g40_3 ++ (g40_4 ++ (g40_5 ++ (g40_6 ++ (g40_7 ++ (g40_8 ++ (g40_9 ++ g40_10))))))))) 6 8 g40 (all_append d40_1 (all_append d40_2 (all_append d40_3 (all_append d40_4 (all_append d40_5 (all_append d40_6 (all_append d40_7 (all_append d40_8 (all_append d40_9 d40_10))))))))) (by decide +kernel)

def g41_1 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010431, 0x1c0500c02018040bc430, 0x701403008060bc311, 0x70140300806010311, 0x1c0500c02018040bc310, 0x70140300804018431, 0x1c0500c02010060bc430, 0x701403008040bc321, 0x70140300804018321, 0x1c0500c02010060bc320, 0x701403018040088a1, 0x1c0500c06010020bc8a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_1 : ∀ m ∈ g41_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_1 all_nil (by decide +kernel)

def g41_2 : List (ℕ × List ℕ) := decodeGroup [0x7014030180400a141, 0x1c0500c06010020be140, 0x70140301804008b41, 0x1c0500c06010020bcb40, 0x7014030180400a151, 0x1c0500c06010020be150, 0x7014020180400d3a1, 0x1c0500806010030bd3a0, 0x7014020180400e161, 0x1c0500806010030be160, 0x7014020180400d641, 0x1c0500806010030bd640]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_2 : ∀ m ∈ g41_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_2 all_nil (by decide +kernel)

def g41_3 : List (ℕ × List ℕ) := decodeGroup [0x7014020180400e171, 0x1c0500806010030be170, 0x700c0201804015e81, 0x1c0300806010050bde80, 0x700c0201804016181, 0x1c0300806010050be180, 0x700c0201804016001, 0x1c0300806010050be000, 0x700c0201804016191, 0x1c0300806010050be190, 0x500c020180401e1a1, 0x140300806010070be1a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_3 : ∀ m ∈ g41_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_3 all_nil (by decide +kernel)

def g41_4 : List (ℕ × List ℕ) := decodeGroup [0x500c020180401e1b1, 0x140300806010070be1b0, 0x500c020180401e1c1, 0x140300806010070be1c0, 0x500c020180401e1d1, 0x140300806010070be1d0, 0x1c0500c020bc060102f0, 0x7014030082f010301, 0x7014030082f018301, 0x1c0500c020bc06010300, 0x7014030082f018311, 0x1c0500c020bc06010310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_4 : ∀ m ∈ g41_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_4 all_nil (by decide +kernel)

def g41_5 : List (ℕ × List ℕ) := decodeGroup [0x7014030082f010321, 0x1c0500c020bc06010320, 0x1c0500c060bc020100b0, 0x1c0500c060bc020100c0, 0x1c0500c060bc020100e0, 0x1c0500c060bc020100d0, 0x1c05008060bc030101b0, 0x1c05008060bc030101c0, 0x1c05008060bc030101e0, 0x1c05008060bc030101d0, 0x1c03008060bc050102b0, 0x1c03008060bc050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_5 : ∀ m ∈ g41_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_5 all_nil (by decide +kernel)

def g41_6 : List (ℕ × List ℕ) := decodeGroup [0x1c03008060bc050102d0, 0x1c03008060bc050102e0, 0x1403008060bc07010330, 0x1403008060bc07010340, 0x1403008060bc07010350, 0x1403008060bc07010360, 0x1c0500c040bc02018130, 0x7014030102f008141, 0x1c0500c040bc02018140, 0x7014030102f008161, 0x1c0500c040bc02018160, 0x1c0500c040bc02018150]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_6 : ∀ m ∈ g41_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_6 all_nil (by decide +kernel)

def g41_7 : List (ℕ × List ℕ) := decodeGroup [0x7014020102f00c231, 0x1c05008040bc03018230, 0x1c05008040bc03018240, 0x1c05008040bc03018260, 0x7014020102f00c251, 0x1c05008040bc03018250, 0x700c020102f014371, 0x1c03008040bc05018370, 0x1c03008040bc05018380, 0x1c03008040bc050183a0, 0x700c020102f014391, 0x1c03008040bc05018390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_7 : ∀ m ∈ g41_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_7 all_nil (by decide +kernel)

def g41_8 : List (ℕ × List ℕ) := decodeGroup [0x500c020102f01c3f1, 0x1403008040bc070183f0, 0x1403008040bc07018400, 0x1403008040bc07018410, 0x500c020102f01c421, 0x1403008040bc07018420, 0x1c05018040bc03008010, 0x1c05018040bc03008080, 0x1c05018040bc03008090, 0x1c05018040bc030080a0, 0x1c03018040bc050080f0, 0x1c03018040bc05008100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_8 : ∀ m ∈ g41_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_8 all_nil (by decide +kernel)

def g41_9 : List (ℕ × List ℕ) := decodeGroup [0x1c03018040bc05008110, 0x1c03018040bc05008120, 0x1403018040bc07008170, 0x1403018040bc07008180, 0x1403018040bc07008190, 0x1403018040bc070081a0, 0x1c02018040bc0500c1f0, 0x1c02018040bc0500c200, 0x1c02018040bc0500c210, 0x1c02018040bc0500c220, 0x1402018040bc0700c270, 0x1402018040bc0700c280]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_9 : ∀ m ∈ g41_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_9 all_nil (by decide +kernel)

def g41_10 : List (ℕ × List ℕ) := decodeGroup [0x1402018040bc0700c290, 0x1402018040bc0700c2a0, 0xc02018040bc070143b0, 0xc02018040bc070143c0, 0xc02018040bc070143d0, 0xc02018040bc070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_10 : ∀ m ∈ g41_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_10 all_nil (by decide +kernel)

def g41 : List (ℕ × List ℕ) := decodeGroup [0x701403008060102f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41 : ∀ m ∈ g41, Dead 8 m.1 m.2 :=
  dead_group (g41_1 ++ (g41_2 ++ (g41_3 ++ (g41_4 ++ (g41_5 ++ (g41_6 ++ (g41_7 ++ (g41_8 ++ (g41_9 ++ g41_10))))))))) 6 8 g41 (all_append d41_1 (all_append d41_2 (all_append d41_3 (all_append d41_4 (all_append d41_5 (all_append d41_6 (all_append d41_7 (all_append d41_8 (all_append d41_9 d41_10))))))))) (by decide +kernel)

def g42_1 : List (ℕ × List ℕ) := decodeGroup [0x701403008060c0321, 0x70140300806010321, 0x1c0500c02018040c0320, 0x70140300806010431, 0x1c0500c02018040c0430, 0x701403008040c0311, 0x70140300804018311, 0x1c0500c02010060c0310, 0x70140300804018431, 0x1c0500c02010060c0430, 0x7014030180400a1e1, 0x1c0500c06010020c21e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_1 : ∀ m ∈ g42_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_1 all_nil (by decide +kernel)

def g42_2 : List (ℕ × List ℕ) := decodeGroup [0x70140301804008991, 0x1c0500c06010020c0990, 0x7014030180400a1f1, 0x1c0500c06010020c21f0, 0x70140301804008a81, 0x1c0500c06010020c0a80, 0x7014020180400e201, 0x1c0500806010030c2200, 0x7014020180400d491, 0x1c0500806010030c1490, 0x7014020180400e211, 0x1c0500806010030c2210]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_2 : ∀ m ∈ g42_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_2 all_nil (by decide +kernel)

def g42_3 : List (ℕ × List ℕ) := decodeGroup [0x7014020180400d581, 0x1c0500806010030c1580, 0x700c0201804016221, 0x1c0300806010050c2220, 0x700c0201804015f51, 0x1c0300806010050c1f50, 0x700c0201804016231, 0x1c0300806010050c2230, 0x700c02018040160e1, 0x1c0300806010050c20e0, 0x500c020180401e241, 0x140300806010070c2240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_3 : ∀ m ∈ g42_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_3 all_nil (by decide +kernel)

def g42_4 : List (ℕ × List ℕ) := decodeGroup [0x500c020180401e251, 0x140300806010070c2250, 0x500c020180401e261, 0x140300806010070c2260, 0x500c020180401e271, 0x140300806010070c2270, 0x701403008300102f1, 0x701403008300182f1, 0x1c0500c020c0060102f0, 0x1c0500c020c006010300, 0x70140300830010311, 0x1c0500c020c006010310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_4 : ∀ m ∈ g42_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_4 all_nil (by decide +kernel)

def g42_5 : List (ℕ × List ℕ) := decodeGroup [0x70140300830018321, 0x1c0500c020c006010320, 0x1c0500c060c0020100b0, 0x1c0500c060c0020100c0, 0x1c0500c060c0020100e0, 0x1c0500c060c0020100d0, 0x1c05008060c0030101b0, 0x1c05008060c0030101c0, 0x1c05008060c0030101e0, 0x1c05008060c0030101d0, 0x1c03008060c0050102b0, 0x1c03008060c0050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_5 : ∀ m ∈ g42_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_5 all_nil (by decide +kernel)

def g42_6 : List (ℕ × List ℕ) := decodeGroup [0x1c03008060c0050102d0, 0x1c03008060c0050102e0, 0x1403008060c007010330, 0x1403008060c007010340, 0x1403008060c007010350, 0x1403008060c007010360, 0x1c0500c040c002018130, 0x1c0500c040c002018140, 0x1c0500c040c002018160, 0x1c0500c040c002018150, 0x1c05008040c003018230, 0x1c05008040c003018240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_6 : ∀ m ∈ g42_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_6 all_nil (by decide +kernel)

def g42_7 : List (ℕ × List ℕ) := decodeGroup [0x1c05008040c003018260, 0x1c05008040c003018250, 0x1c03008040c005018370, 0x1c03008040c005018380, 0x1c03008040c0050183a0, 0x1c03008040c005018390, 0x1403008040c0070183f0, 0x1403008040c007018400, 0x1403008040c007018410, 0x1403008040c007018420, 0x1c05018040c003008010, 0x1c05018040c003008080]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_7 : ∀ m ∈ g42_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_7 all_nil (by decide +kernel)

def g42_8 : List (ℕ × List ℕ) := decodeGroup [0x1c05018040c003008090, 0x1c05018040c0030080a0, 0x1c03018040c0050080f0, 0x1c03018040c005008100, 0x1c03018040c005008110, 0x1c03018040c005008120, 0x1403018040c007008170, 0x1403018040c007008180, 0x1403018040c007008190, 0x1403018040c0070081a0, 0x1c02018040c00500c1f0, 0x1c02018040c00500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_8 : ∀ m ∈ g42_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_8 all_nil (by decide +kernel)

def g42_9 : List (ℕ × List ℕ) := decodeGroup [0x1c02018040c00500c210, 0x1c02018040c00500c220, 0x1402018040c00700c270, 0x1402018040c00700c280, 0x1402018040c00700c290, 0x1402018040c00700c2a0, 0xc02018040c0070143b0, 0xc02018040c0070143c0, 0xc02018040c0070143d0, 0xc02018040c0070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_9 : ∀ m ∈ g42_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_9 all_nil (by decide +kernel)

def g42 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010302]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42 : ∀ m ∈ g42, Dead 8 m.1 m.2 :=
  dead_group (g42_1 ++ (g42_2 ++ (g42_3 ++ (g42_4 ++ (g42_5 ++ (g42_6 ++ (g42_7 ++ (g42_8 ++ g42_9)))))))) 6 8 g42 (all_append d42_1 (all_append d42_2 (all_append d42_3 (all_append d42_4 (all_append d42_5 (all_append d42_6 (all_append d42_7 (all_append d42_8 d42_9)))))))) (by decide +kernel)

def g43_1 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010431, 0x1c0500c02018040c4430, 0x701403008060c42f1, 0x701403008060102f1, 0x1c0500c02018040c42f0, 0x70140300804018431, 0x1c0500c02010060c4430, 0x701403008040c4301, 0x70140300804018301, 0x1c0500c02010060c4300, 0x701403018040088c1, 0x1c0500c06010020c48c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_1 : ∀ m ∈ g43_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_1 all_nil (by decide +kernel)

def g43_2 : List (ℕ × List ℕ) := decodeGroup [0x7014030180400a281, 0x1c0500c06010020c6280, 0x70140301804008b61, 0x1c0500c06010020c4b60, 0x7014030180400a291, 0x1c0500c06010020c6290, 0x7014020180400d3c1, 0x1c0500806010030c53c0, 0x7014020180400e2a1, 0x1c0500806010030c62a0, 0x7014020180400d661, 0x1c0500806010030c5660]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_2 : ∀ m ∈ g43_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_2 all_nil (by decide +kernel)

def g43_3 : List (ℕ × List ℕ) := decodeGroup [0x7014020180400e2b1, 0x1c0500806010030c62b0, 0x700c0201804015ea1, 0x1c0300806010050c5ea0, 0x1c03008060122c2, 0x700c02018040c62c1, 0x700c02018040162c1, 0x1c0300806010050c62c0, 0x700c0201804016021, 0x1c0300806010050c6020, 0x1c03008060122d2, 0x700c02018040c62d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_3 : ∀ m ∈ g43_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_3 all_nil (by decide +kernel)

def g43_4 : List (ℕ × List ℕ) := decodeGroup [0x700c02018040162d1, 0x1c0300806010050c62d0, 0x500c020180401e2e1, 0x140300806010070c62e0, 0x500c020180401e2f1, 0x140300806010070c62f0, 0x500c020180401e301, 0x140300806010070c6300, 0x500c020180401e311, 0x140300806010070c6310, 0x701403008310182f1, 0x1c0500c020c4060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_4 : ∀ m ∈ g43_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_4 all_nil (by decide +kernel)

def g43_5 : List (ℕ × List ℕ) := decodeGroup [0x70140300831010301, 0x1c0500c020c406010300, 0x1c0500c020c406010310, 0x70140300831010321, 0x70140300831018321, 0x1c0500c020c406010320, 0x1c0500c060c4020100b0, 0x1c0500c060c4020100c0, 0x1c0500c060c4020100e0, 0x1c0500c060c4020100d0, 0x1c05008060c4030101b0, 0x1c05008060c4030101c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_5 : ∀ m ∈ g43_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_5 all_nil (by decide +kernel)

def g43_6 : List (ℕ × List ℕ) := decodeGroup [0x1c05008060c4030101e0, 0x1c05008060c4030101d0, 0x1c03008060c4050102b0, 0x1c03008060c4050102c0, 0x1c03008060c4050102d0, 0x1c03008060c4050102e0, 0x1403008060c407010330, 0x1403008060c407010340, 0x1403008060c407010350, 0x1403008060c407010360, 0x1c0500c040c402018130, 0x70140301031008141]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_6 : ∀ m ∈ g43_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_6 all_nil (by decide +kernel)

def g43_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c040c402018140, 0x70140301031008161, 0x1c0500c040c402018160, 0x1c0500c040c402018150, 0x7014020103100c231, 0x1c05008040c403018230, 0x1c05008040c403018240, 0x1c05008040c403018260, 0x7014020103100c251, 0x1c05008040c403018250, 0x700c0201031014371, 0x1c03008040c405018370]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_7 : ∀ m ∈ g43_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_7 all_nil (by decide +kernel)

def g43_8 : List (ℕ × List ℕ) := decodeGroup [0x1c03008040c405018380, 0x1c03008040c4050183a0, 0x700c0201031014391, 0x1c03008040c405018390, 0x500c020103101c3f1, 0x1403008040c4070183f0, 0x1403008040c407018400, 0x1403008040c407018410, 0x500c020103101c421, 0x1403008040c407018420, 0x1c05018040c403008010, 0x1c05018040c403008080]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_8 : ∀ m ∈ g43_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_8 all_nil (by decide +kernel)

def g43_9 : List (ℕ × List ℕ) := decodeGroup [0x1c05018040c403008090, 0x1c05018040c4030080a0, 0x1c03018040c4050080f0, 0x1c03018040c405008100, 0x1c03018040c405008110, 0x1c03018040c405008120, 0x1403018040c407008170, 0x1403018040c407008180, 0x1403018040c407008190, 0x1403018040c4070081a0, 0x1c02018040c40500c1f0, 0x1c02018040c40500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_9 : ∀ m ∈ g43_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_9 all_nil (by decide +kernel)

def g43_10 : List (ℕ × List ℕ) := decodeGroup [0x1c02018040c40500c210, 0x1c02018040c40500c220, 0x1402018040c40700c270, 0x1402018040c40700c280, 0x1402018040c40700c290, 0x1402018040c40700c2a0, 0xc02018040c4070143b0, 0xc02018040c4070143c0, 0xc02018040c4070143d0, 0xc02018040c4070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_10 : ∀ m ∈ g43_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_10 all_nil (by decide +kernel)

def g43 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010312]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43 : ∀ m ∈ g43, Dead 8 m.1 m.2 :=
  dead_group (g43_1 ++ (g43_2 ++ (g43_3 ++ (g43_4 ++ (g43_5 ++ (g43_6 ++ (g43_7 ++ (g43_8 ++ (g43_9 ++ g43_10))))))))) 6 8 g43 (all_append d43_1 (all_append d43_2 (all_append d43_3 (all_append d43_4 (all_append d43_5 (all_append d43_6 (all_append d43_7 (all_append d43_8 (all_append d43_9 d43_10))))))))) (by decide +kernel)

def g44_1 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010431, 0x1c0500c02018040c8430, 0x701403008060c8301, 0x70140300806010301, 0x1c0500c02018040c8300, 0x70140300804018431, 0x1c0500c02010060c8430, 0x701403008040c82f1, 0x701403008040182f1, 0x1c0500c02010060c82f0, 0x70140301804008a61, 0x1c0500c06010020c8a60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_1 : ∀ m ∈ g44_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_1 all_nil (by decide +kernel)

def g44_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c06012322, 0x701403018040ca321, 0x7014030180400a321, 0x1c0500c06010020ca320, 0x701403018040089b1, 0x1c0500c06010020c89b0, 0x1c0500c06012332, 0x701403018040ca331, 0x7014030180400a331, 0x1c0500c06010020ca330, 0x7014020180400d561, 0x1c0500806010030c9560]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_2 : ∀ m ∈ g44_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_2 all_nil (by decide +kernel)

def g44_3 : List (ℕ × List ℕ) := decodeGroup [0x7014020180400e341, 0x1c0500806010030ca340, 0x7014020180400d4b1, 0x1c0500806010030c94b0, 0x7014020180400e351, 0x1c0500806010030ca350, 0x700c02018040160c1, 0x1c0300806010050ca0c0, 0x700c0201804016361, 0x1c0300806010050ca360, 0x700c0201804015f71, 0x1c0300806010050c9f70]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_3 : ∀ m ∈ g44_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_3 all_nil (by decide +kernel)

def g44_4 : List (ℕ × List ℕ) := decodeGroup [0x700c0201804016371, 0x1c0300806010050ca370, 0x500c020180401e381, 0x140300806010070ca380, 0x500c020180401e391, 0x140300806010070ca390, 0x500c020180401e3a1, 0x140300806010070ca3a0, 0x500c020180401e3b1, 0x140300806010070ca3b0, 0x701403008320102f1, 0x1c0500c020c8060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_4 : ∀ m ∈ g44_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_4 all_nil (by decide +kernel)

def g44_5 : List (ℕ × List ℕ) := decodeGroup [0x70140300832018301, 0x1c0500c020c806010300, 0x70140300832010311, 0x70140300832018311, 0x1c0500c020c806010310, 0x1c0500c020c806010320, 0x1c0500c060c8020100b0, 0x1c0500c060c8020100c0, 0x1c0500c060c8020100e0, 0x1c0500c060c8020100d0, 0x1c05008060c8030101b0, 0x1c05008060c8030101c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_5 : ∀ m ∈ g44_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_5 all_nil (by decide +kernel)

def g44_6 : List (ℕ × List ℕ) := decodeGroup [0x1c05008060c8030101e0, 0x1c05008060c8030101d0, 0x1c03008060c8050102b0, 0x1c03008060c8050102c0, 0x1c03008060c8050102d0, 0x1c03008060c8050102e0, 0x1403008060c807010330, 0x1403008060c807010340, 0x1403008060c807010350, 0x1403008060c807010360, 0x1c0500c040c802018130, 0x1c0500c040c802018140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_6 : ∀ m ∈ g44_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_6 all_nil (by decide +kernel)

def g44_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c040c802018160, 0x1c0500c040c802018150, 0x1c05008040c803018230, 0x1c05008040c803018240, 0x1c05008040c803018260, 0x1c05008040c803018250, 0x1c03008040c805018370, 0x1c03008040c805018380, 0x1c03008040c8050183a0, 0x1c03008040c805018390, 0x1403008040c8070183f0, 0x1403008040c807018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_7 : ∀ m ∈ g44_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_7 all_nil (by decide +kernel)

def g44_8 : List (ℕ × List ℕ) := decodeGroup [0x1403008040c807018410, 0x1403008040c807018420, 0x1c05018040c803008010, 0x1c05018040c803008080, 0x1c05018040c803008090, 0x1c05018040c8030080a0, 0x1c03018040c8050080f0, 0x1c03018040c805008100, 0x1c03018040c805008110, 0x1c03018040c805008120, 0x1403018040c807008170, 0x1403018040c807008180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_8 : ∀ m ∈ g44_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_8 all_nil (by decide +kernel)

def g44_9 : List (ℕ × List ℕ) := decodeGroup [0x1403018040c807008190, 0x1403018040c8070081a0, 0x1c02018040c80500c1f0, 0x1c02018040c80500c200, 0x1c02018040c80500c210, 0x1c02018040c80500c220, 0x1402018040c80700c270, 0x1402018040c80700c280, 0x1402018040c80700c290, 0x1402018040c80700c2a0, 0xc02018040c8070143b0, 0xc02018040c8070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_9 : ∀ m ∈ g44_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_9 all_nil (by decide +kernel)

def g44_10 : List (ℕ × List ℕ) := decodeGroup [0xc02018040c8070143d0, 0xc02018040c8070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_10 : ∀ m ∈ g44_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_10 all_nil (by decide +kernel)

def g44 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010322]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44 : ∀ m ∈ g44, Dead 8 m.1 m.2 :=
  dead_group (g44_1 ++ (g44_2 ++ (g44_3 ++ (g44_4 ++ (g44_5 ++ (g44_6 ++ (g44_7 ++ (g44_8 ++ (g44_9 ++ g44_10))))))))) 6 8 g44 (all_append d44_1 (all_append d44_2 (all_append d44_3 (all_append d44_4 (all_append d44_5 (all_append d44_6 (all_append d44_7 (all_append d44_8 (all_append d44_9 d44_10))))))))) (by decide +kernel)

def g45_1 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010431, 0x180500c0201c040cc430, 0x601403008070cc351, 0x60140300807010351, 0x180500c0201c040cc350, 0x6014030080401c431, 0x180500c02010070cc430, 0x601403008040cc361, 0x6014030080401c361, 0x180500c02010070cc360, 0x60140301c040088e1, 0x180500c07010020cc8e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_1 : ∀ m ∈ g45_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_1 all_nil (by decide +kernel)

def g45_2 : List (ℕ × List ℕ) := decodeGroup [0x60140301c0400a3c1, 0x180500c07010020ce3c0, 0x60140301c04008b81, 0x180500c07010020ccb80, 0x60140301c0400a3d1, 0x180500c07010020ce3d0, 0x60140201c0400d3e1, 0x180500807010030cd3e0, 0x60140201c0400e3e1, 0x180500807010030ce3e0, 0x60140201c0400d681, 0x180500807010030cd680]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_2 : ∀ m ∈ g45_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_2 all_nil (by decide +kernel)

def g45_3 : List (ℕ × List ℕ) := decodeGroup [0x60140201c0400e3f1, 0x180500807010030ce3f0, 0x600c0201c04015ec1, 0x180300807010050cdec0, 0x180300807012402, 0x600c0201c040ce401, 0x600c0201c04016401, 0x180300807010050ce400, 0x600c0201c04016041, 0x180300807010050ce040, 0x180300807012412, 0x600c0201c040ce411]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_3 : ∀ m ∈ g45_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_3 all_nil (by decide +kernel)

def g45_4 : List (ℕ × List ℕ) := decodeGroup [0x600c0201c04016411, 0x180300807010050ce410, 0x500c0201c0401a1a1, 0x140300807010060ce1a0, 0x500c0201c0401a421, 0x140300807010060ce420, 0x500c0201c0401a2e1, 0x140300807010060ce2e0, 0x500c0201c0401a431, 0x140300807010060ce430, 0x180500c020cc07010330, 0x60140300833010341]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_4 : ∀ m ∈ g45_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_4 all_nil (by decide +kernel)

def g45_5 : List (ℕ × List ℕ) := decodeGroup [0x6014030083301c341, 0x180500c020cc07010340, 0x6014030083301c351, 0x180500c020cc07010350, 0x60140300833010361, 0x180500c020cc07010360, 0x180500c070cc020100b0, 0x180500c070cc020100c0, 0x180500c070cc020100e0, 0x180500c070cc020100d0, 0x1805008070cc030101b0, 0x60140201c3300c1c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_5 : ∀ m ∈ g45_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_5 all_nil (by decide +kernel)

def g45_6 : List (ℕ × List ℕ) := decodeGroup [0x1805008070cc030101c0, 0x60140201c3300c1e1, 0x1805008070cc030101e0, 0x1805008070cc030101d0, 0x600c0201c330142b1, 0x1803008070cc050102b0, 0x1803008070cc050102c0, 0x1803008070cc050102d0, 0x600c0201c330142e1, 0x1803008070cc050102e0, 0x1403008070cc060102f0, 0x1403008070cc06010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_6 : ∀ m ∈ g45_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_6 all_nil (by decide +kernel)

def g45_7 : List (ℕ × List ℕ) := decodeGroup [0x1403008070cc06010310, 0x1403008070cc06010320, 0x180500c040cc0201c170, 0x180500c040cc0201c180, 0x180500c040cc0201c1a0, 0x180500c040cc0201c190, 0x6014020103300c271, 0x1805008040cc0301c270, 0x1805008040cc0301c280, 0x1805008040cc0301c2a0, 0x6014020103300c291, 0x1805008040cc0301c290]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_7 : ∀ m ∈ g45_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_7 all_nil (by decide +kernel)

def g45_8 : List (ℕ × List ℕ) := decodeGroup [0x600c02010330143b1, 0x1803008040cc0501c3b0, 0x1803008040cc0501c3c0, 0x1803008040cc0501c3e0, 0x600c02010330143d1, 0x1803008040cc0501c3d0, 0x1403008040cc0601c3f0, 0x1403008040cc0601c400, 0x1403008040cc0601c420, 0x1403008040cc0601c410, 0x180501c040cc03008010, 0x180501c040cc03008080]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_8 : ∀ m ∈ g45_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_8 all_nil (by decide +kernel)

def g45_9 : List (ℕ × List ℕ) := decodeGroup [0x180501c040cc03008090, 0x180501c040cc030080a0, 0x180301c040cc050080f0, 0x180301c040cc05008100, 0x180301c040cc05008110, 0x180301c040cc05008120, 0x140301c040cc06008130, 0x140301c040cc06008140, 0x140301c040cc06008150, 0x140301c040cc06008160, 0x180201c040cc0500c1f0, 0x180201c040cc0500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_9 : ∀ m ∈ g45_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_9 all_nil (by decide +kernel)

def g45_10 : List (ℕ × List ℕ) := decodeGroup [0x180201c040cc0500c210, 0x180201c040cc0500c220, 0x140201c040cc0600c230, 0x140201c040cc0600c240, 0x140201c040cc0600c250, 0x140201c040cc0600c260, 0xc0201c040cc06014370, 0xc0201c040cc06014380, 0xc0201c040cc06014390, 0xc0201c040cc060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_10 : ∀ m ∈ g45_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_10 all_nil (by decide +kernel)

def g45 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010332]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45 : ∀ m ∈ g45, Dead 8 m.1 m.2 :=
  dead_group (g45_1 ++ (g45_2 ++ (g45_3 ++ (g45_4 ++ (g45_5 ++ (g45_6 ++ (g45_7 ++ (g45_8 ++ (g45_9 ++ g45_10))))))))) 6 8 g45 (all_append d45_1 (all_append d45_2 (all_append d45_3 (all_append d45_4 (all_append d45_5 (all_append d45_6 (all_append d45_7 (all_append d45_8 (all_append d45_9 d45_10))))))))) (by decide +kernel)

def g46_1 : List (ℕ × List ℕ) := decodeGroup [0x601403008070d0361, 0x60140300807010361, 0x180500c0201c040d0360, 0x60140300807010431, 0x180500c0201c040d0430, 0x601403008040d0351, 0x6014030080401c351, 0x180500c02010070d0350, 0x6014030080401c431, 0x180500c02010070d0430, 0x180500c07012442, 0x60140301c040d2441]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_1 : ∀ m ∈ g46_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_1 all_nil (by decide +kernel)

def g46_2 : List (ℕ × List ℕ) := decodeGroup [0x60140301c0400a441, 0x180500c07010020d2440, 0x60140301c040089d1, 0x180500c07010020d09d0, 0x180500c07012452, 0x60140301c040d2451, 0x60140301c0400a451, 0x180500c07010020d2450, 0x60140301c04008ac1, 0x180500c07010020d0ac0, 0x60140201c0400e461, 0x180500807010030d2460]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_2 : ∀ m ∈ g46_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_2 all_nil (by decide +kernel)

def g46_3 : List (ℕ × List ℕ) := decodeGroup [0x60140201c0400d4d1, 0x180500807010030d14d0, 0x60140201c0400e471, 0x180500807010030d2470, 0x60140201c0400d5c1, 0x180500807010030d15c0, 0x600c0201c04016481, 0x180300807010050d2480, 0x600c0201c04015f91, 0x180300807010050d1f90, 0x600c0201c04016491, 0x180300807010050d2490]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_3 : ∀ m ∈ g46_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_3 all_nil (by decide +kernel)

def g46_4 : List (ℕ × List ℕ) := decodeGroup [0x600c0201c04016121, 0x180300807010050d2120, 0x1403008070124a2, 0x500c0201c040d24a1, 0x500c0201c0401a4a1, 0x140300807010060d24a0, 0x500c0201c0401a251, 0x140300807010060d2250, 0x1403008070124b2, 0x500c0201c040d24b1, 0x500c0201c0401a4b1, 0x140300807010060d24b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_4 : ∀ m ∈ g46_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_4 all_nil (by decide +kernel)

def g46_5 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c0401a3a1, 0x140300807010060d23a0, 0x60140300834010331, 0x6014030083401c331, 0x180500c020d007010330, 0x180500c020d007010340, 0x60140300834010351, 0x180500c020d007010350, 0x6014030083401c361, 0x180500c020d007010360, 0x180500c070d0020100b0, 0x180500c070d0020100c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_5 : ∀ m ∈ g46_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_5 all_nil (by decide +kernel)

def g46_6 : List (ℕ × List ℕ) := decodeGroup [0x180500c070d0020100e0, 0x180500c070d0020100d0, 0x1805008070d0030101b0, 0x1805008070d0030101c0, 0x1805008070d0030101e0, 0x1805008070d0030101d0, 0x1803008070d0050102b0, 0x1803008070d0050102c0, 0x1803008070d0050102d0, 0x1803008070d0050102e0, 0x1403008070d0060102f0, 0x1403008070d006010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_6 : ∀ m ∈ g46_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_6 all_nil (by decide +kernel)

def g46_7 : List (ℕ × List ℕ) := decodeGroup [0x1403008070d006010310, 0x1403008070d006010320, 0x180500c040d00201c170, 0x180500c040d00201c180, 0x180500c040d00201c1a0, 0x180500c040d00201c190, 0x1805008040d00301c270, 0x1805008040d00301c280, 0x1805008040d00301c2a0, 0x1805008040d00301c290, 0x1803008040d00501c3b0, 0x1803008040d00501c3c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_7 : ∀ m ∈ g46_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_7 all_nil (by decide +kernel)

def g46_8 : List (ℕ × List ℕ) := decodeGroup [0x1803008040d00501c3e0, 0x1803008040d00501c3d0, 0x1403008040d00601c3f0, 0x1403008040d00601c400, 0x1403008040d00601c420, 0x1403008040d00601c410, 0x180501c040d003008010, 0x180501c040d003008080, 0x180501c040d003008090, 0x180501c040d0030080a0, 0x180301c040d0050080f0, 0x180301c040d005008100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_8 : ∀ m ∈ g46_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_8 all_nil (by decide +kernel)

def g46_9 : List (ℕ × List ℕ) := decodeGroup [0x180301c040d005008110, 0x180301c040d005008120, 0x140301c040d006008130, 0x140301c040d006008140, 0x140301c040d006008150, 0x140301c040d006008160, 0x180201c040d00500c1f0, 0x180201c040d00500c200, 0x180201c040d00500c210, 0x180201c040d00500c220, 0x140201c040d00600c230, 0x140201c040d00600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_9 : ∀ m ∈ g46_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_9 all_nil (by decide +kernel)

def g46_10 : List (ℕ × List ℕ) := decodeGroup [0x140201c040d00600c250, 0x140201c040d00600c260, 0xc0201c040d006014370, 0xc0201c040d006014380, 0xc0201c040d006014390, 0xc0201c040d0060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_10 : ∀ m ∈ g46_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_10 all_nil (by decide +kernel)

def g46 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010342]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46 : ∀ m ∈ g46, Dead 8 m.1 m.2 :=
  dead_group (g46_1 ++ (g46_2 ++ (g46_3 ++ (g46_4 ++ (g46_5 ++ (g46_6 ++ (g46_7 ++ (g46_8 ++ (g46_9 ++ g46_10))))))))) 6 8 g46 (all_append d46_1 (all_append d46_2 (all_append d46_3 (all_append d46_4 (all_append d46_5 (all_append d46_6 (all_append d46_7 (all_append d46_8 (all_append d46_9 d46_10))))))))) (by decide +kernel)

def g47_1 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010431, 0x180500c0201c040d4430, 0x601403008070d4331, 0x60140300807010331, 0x180500c0201c040d4330, 0x6014030080401c431, 0x180500c02010070d4430, 0x601403008040d4341, 0x6014030080401c341, 0x180500c02010070d4340, 0x60140301c04008901, 0x180500c07010020d4900]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_1 : ∀ m ∈ g47_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_1 all_nil (by decide +kernel)

def g47_2 : List (ℕ × List ℕ) := decodeGroup [0x60140301c0400a4c1, 0x180500c07010020d64c0, 0x60140301c04008ba1, 0x180500c07010020d4ba0, 0x60140301c0400a4d1, 0x180500c07010020d64d0, 0x60140201c0400d401, 0x180500807010030d5400, 0x60140201c0400e4e1, 0x180500807010030d64e0, 0x60140201c0400d6a1, 0x180500807010030d56a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_2 : ∀ m ∈ g47_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_2 all_nil (by decide +kernel)

def g47_3 : List (ℕ × List ℕ) := decodeGroup [0x60140201c0400e4f1, 0x180500807010030d64f0, 0x600c0201c04015ee1, 0x180300807010050d5ee0, 0x600c0201c04016501, 0x180300807010050d6500, 0x600c0201c04016061, 0x180300807010050d6060, 0x600c0201c04016511, 0x180300807010050d6510, 0x500c0201c0401a1c1, 0x140300807010060d61c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_3 : ∀ m ∈ g47_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_3 all_nil (by decide +kernel)

def g47_4 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c0401a521, 0x140300807010060d6520, 0x500c0201c0401a301, 0x140300807010060d6300, 0x500c0201c0401a531, 0x140300807010060d6530, 0x6014030083501c331, 0x180500c020d407010330, 0x60140300835010341, 0x180500c020d407010340, 0x180500c020d407010350, 0x60140300835010361]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_4 : ∀ m ∈ g47_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_4 all_nil (by decide +kernel)

def g47_5 : List (ℕ × List ℕ) := decodeGroup [0x6014030083501c361, 0x180500c020d407010360, 0x180500c070d4020100b0, 0x180500c070d4020100c0, 0x180500c070d4020100e0, 0x180500c070d4020100d0, 0x1805008070d4030101b0, 0x1805008070d4030101c0, 0x1805008070d4030101e0, 0x1805008070d4030101d0, 0x1803008070d4050102b0, 0x1803008070d4050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_5 : ∀ m ∈ g47_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_5 all_nil (by decide +kernel)

def g47_6 : List (ℕ × List ℕ) := decodeGroup [0x1803008070d4050102d0, 0x1803008070d4050102e0, 0x1403008070d4060102f0, 0x1403008070d406010300, 0x1403008070d406010310, 0x1403008070d406010320, 0x180500c040d40201c170, 0x180500c040d40201c180, 0x180500c040d40201c1a0, 0x180500c040d40201c190, 0x6014020103500c271, 0x1805008040d40301c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_6 : ∀ m ∈ g47_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_6 all_nil (by decide +kernel)

def g47_7 : List (ℕ × List ℕ) := decodeGroup [0x1805008040d40301c280, 0x1805008040d40301c2a0, 0x6014020103500c291, 0x1805008040d40301c290, 0x600c02010350143b1, 0x1803008040d40501c3b0, 0x1803008040d40501c3c0, 0x1803008040d40501c3e0, 0x600c02010350143d1, 0x1803008040d40501c3d0, 0x1403008040d40601c3f0, 0x1403008040d40601c400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_7 : ∀ m ∈ g47_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_7 all_nil (by decide +kernel)

def g47_8 : List (ℕ × List ℕ) := decodeGroup [0x1403008040d40601c420, 0x1403008040d40601c410, 0x180501c040d403008010, 0x180501c040d403008080, 0x180501c040d403008090, 0x180501c040d4030080a0, 0x180301c040d4050080f0, 0x180301c040d405008100, 0x180301c040d405008110, 0x180301c040d405008120, 0x140301c040d406008130, 0x140301c040d406008140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_8 : ∀ m ∈ g47_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_8 all_nil (by decide +kernel)

def g47_9 : List (ℕ × List ℕ) := decodeGroup [0x140301c040d406008150, 0x140301c040d406008160, 0x180201c040d40500c1f0, 0x180201c040d40500c200, 0x180201c040d40500c210, 0x180201c040d40500c220, 0x140201c040d40600c230, 0x140201c040d40600c240, 0x140201c040d40600c250, 0x140201c040d40600c260, 0xc0201c040d406014370, 0xc0201c040d406014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_9 : ∀ m ∈ g47_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_9 all_nil (by decide +kernel)

def g47_10 : List (ℕ × List ℕ) := decodeGroup [0xc0201c040d406014390, 0xc0201c040d4060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_10 : ∀ m ∈ g47_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_10 all_nil (by decide +kernel)

def g47 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010352]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47 : ∀ m ∈ g47, Dead 8 m.1 m.2 :=
  dead_group (g47_1 ++ (g47_2 ++ (g47_3 ++ (g47_4 ++ (g47_5 ++ (g47_6 ++ (g47_7 ++ (g47_8 ++ (g47_9 ++ g47_10))))))))) 6 8 g47 (all_append d47_1 (all_append d47_2 (all_append d47_3 (all_append d47_4 (all_append d47_5 (all_append d47_6 (all_append d47_7 (all_append d47_8 (all_append d47_9 d47_10))))))))) (by decide +kernel)

def g48_1 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010431, 0x180500c0201c040d8430, 0x601403008070d8341, 0x60140300807010341, 0x180500c0201c040d8340, 0x6014030080401c431, 0x180500c02010070d8430, 0x601403008040d8331, 0x6014030080401c331, 0x180500c02010070d8330, 0x60140301c04008aa1, 0x180500c07010020d8aa0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_1 : ∀ m ∈ g48_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_1 all_nil (by decide +kernel)

def g48_2 : List (ℕ × List ℕ) := decodeGroup [0x60140301c0400a541, 0x180500c07010020da540, 0x60140301c040089f1, 0x180500c07010020d89f0, 0x60140301c0400a551, 0x180500c07010020da550, 0x60140201c0400d5a1, 0x180500807010030d95a0, 0x60140201c0400e561, 0x180500807010030da560, 0x60140201c0400d4f1, 0x180500807010030d94f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_2 : ∀ m ∈ g48_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_2 all_nil (by decide +kernel)

def g48_3 : List (ℕ × List ℕ) := decodeGroup [0x60140201c0400e571, 0x180500807010030da570, 0x600c0201c04016101, 0x180300807010050da100, 0x600c0201c04016581, 0x180300807010050da580, 0x600c0201c04015fb1, 0x180300807010050d9fb0, 0x600c0201c04016591, 0x180300807010050da590, 0x500c0201c0401a381, 0x140300807010060da380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_3 : ∀ m ∈ g48_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_3 all_nil (by decide +kernel)

def g48_4 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c0401a5a1, 0x140300807010060da5a0, 0x500c0201c0401a271, 0x140300807010060da270, 0x500c0201c0401a5b1, 0x140300807010060da5b0, 0x60140300836010331, 0x180500c020d807010330, 0x6014030083601c341, 0x180500c020d807010340, 0x60140300836010351, 0x6014030083601c351]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_4 : ∀ m ∈ g48_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_4 all_nil (by decide +kernel)

def g48_5 : List (ℕ × List ℕ) := decodeGroup [0x180500c020d807010350, 0x180500c020d807010360, 0x180500c070d8020100b0, 0x180500c070d8020100c0, 0x180500c070d8020100e0, 0x180500c070d8020100d0, 0x1805008070d8030101b0, 0x60140201c3600c1c1, 0x1805008070d8030101c0, 0x60140201c3600c1e1, 0x1805008070d8030101e0, 0x1805008070d8030101d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_5 : ∀ m ∈ g48_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_5 all_nil (by decide +kernel)

def g48_6 : List (ℕ × List ℕ) := decodeGroup [0x600c0201c360142b1, 0x1803008070d8050102b0, 0x1803008070d8050102c0, 0x1803008070d8050102d0, 0x600c0201c360142e1, 0x1803008070d8050102e0, 0x1403008070d8060102f0, 0x1403008070d806010300, 0x1403008070d806010310, 0x1403008070d806010320, 0x180500c040d80201c170, 0x180500c040d80201c180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_6 : ∀ m ∈ g48_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_6 all_nil (by decide +kernel)

def g48_7 : List (ℕ × List ℕ) := decodeGroup [0x180500c040d80201c1a0, 0x180500c040d80201c190, 0x1805008040d80301c270, 0x1805008040d80301c280, 0x1805008040d80301c2a0, 0x1805008040d80301c290, 0x1803008040d80501c3b0, 0x1803008040d80501c3c0, 0x1803008040d80501c3e0, 0x1803008040d80501c3d0, 0x1403008040d80601c3f0, 0x1403008040d80601c400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_7 : ∀ m ∈ g48_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_7 all_nil (by decide +kernel)

def g48_8 : List (ℕ × List ℕ) := decodeGroup [0x1403008040d80601c420, 0x1403008040d80601c410, 0x180501c040d803008010, 0x180501c040d803008080, 0x180501c040d803008090, 0x180501c040d8030080a0, 0x180301c040d8050080f0, 0x180301c040d805008100, 0x180301c040d805008110, 0x180301c040d805008120, 0x140301c040d806008130, 0x140301c040d806008140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_8 : ∀ m ∈ g48_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_8 all_nil (by decide +kernel)

def g48_9 : List (ℕ × List ℕ) := decodeGroup [0x140301c040d806008150, 0x140301c040d806008160, 0x180201c040d80500c1f0, 0x180201c040d80500c200, 0x180201c040d80500c210, 0x180201c040d80500c220, 0x140201c040d80600c230, 0x140201c040d80600c240, 0x140201c040d80600c250, 0x140201c040d80600c260, 0xc0201c040d806014370, 0xc0201c040d806014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_9 : ∀ m ∈ g48_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_9 all_nil (by decide +kernel)

def g48_10 : List (ℕ × List ℕ) := decodeGroup [0xc0201c040d806014390, 0xc0201c040d8060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_10 : ∀ m ∈ g48_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_10 all_nil (by decide +kernel)

def g48 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010362]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48 : ∀ m ∈ g48, Dead 8 m.1 m.2 :=
  dead_group (g48_1 ++ (g48_2 ++ (g48_3 ++ (g48_4 ++ (g48_5 ++ (g48_6 ++ (g48_7 ++ (g48_8 ++ (g48_9 ++ g48_10))))))))) 6 8 g48 (all_append d48_1 (all_append d48_2 (all_append d48_3 (all_append d48_4 (all_append d48_5 (all_append d48_6 (all_append d48_7 (all_append d48_8 (all_append d48_9 d48_10))))))))) (by decide +kernel)

def g49_1 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014431, 0x1c0400c02018050dc430, 0x701003008060dc391, 0x70100300806014391, 0x1c0400c02018050dc390, 0x70100300805018431, 0x1c0400c02014060dc430, 0x701003008050dc3a1, 0x701003008050183a1, 0x1c0400c02014060dc3a0, 0x70100301805008c01, 0x1c0400c06014020dcc00]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_1 : ∀ m ∈ g49_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_1 all_nil (by decide +kernel)

def g49_2 : List (ℕ × List ℕ) := decodeGroup [0x7010030180500a5c1, 0x1c0400c06014020de5c0, 0x70100301805008e41, 0x1c0400c06014020dce40, 0x7010030180500a5d1, 0x1c0400c06014020de5d0, 0x7010020180500d701, 0x1c0400806014030dd700, 0x7010020180500e5e1, 0x1c0400806014030de5e0, 0x7010020180500d941, 0x1c0400806014030dd940]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_2 : ∀ m ∈ g49_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_2 all_nil (by decide +kernel)

def g49_3 : List (ℕ × List ℕ) := decodeGroup [0x7010020180500e5f1, 0x1c0400806014030de5f0, 0x700c0201805011e81, 0x1c0300806014040dde80, 0x700c0201805012601, 0x1c0300806014040de600, 0x700c02018050120c1, 0x1c0300806014040de0c0, 0x700c0201805012611, 0x1c0300806014040de610, 0x400c020180501e621, 0x100300806014070de620]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_3 : ∀ m ∈ g49_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_3 all_nil (by decide +kernel)

def g49_4 : List (ℕ × List ℕ) := decodeGroup [0x400c020180501e631, 0x100300806014070de630, 0x400c020180501e641, 0x100300806014070de640, 0x400c020180501e651, 0x100300806014070de650, 0x1c0400c020dc06014370, 0x70100300837014381, 0x70100300837018381, 0x1c0400c020dc06014380, 0x70100300837018391, 0x1c0400c020dc06014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_4 : ∀ m ∈ g49_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_4 all_nil (by decide +kernel)

def g49_5 : List (ℕ × List ℕ) := decodeGroup [0x701003008370143a1, 0x1c0400c020dc060143a0, 0x1c0400c060dc020140f0, 0x1c0400c060dc02014100, 0x1c0400c060dc02014120, 0x1c0400c060dc02014110, 0x1c04008060dc030141f0, 0x1c04008060dc03014200, 0x1c04008060dc03014220, 0x1c04008060dc03014210, 0x1c03008060dc040142b0, 0x700c02018370102c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_5 : ∀ m ∈ g49_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_5 all_nil (by decide +kernel)

def g49_6 : List (ℕ × List ℕ) := decodeGroup [0x1c03008060dc040142c0, 0x700c02018370102e1, 0x1c03008060dc040142e0, 0x1c03008060dc040142d0, 0x1003008060dc070143b0, 0x1003008060dc070143c0, 0x1003008060dc070143d0, 0x1003008060dc070143e0, 0x1c0400c050dc02018130, 0x70100301437008141, 0x1c0400c050dc02018140, 0x70100301437008161]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_6 : ∀ m ∈ g49_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_6 all_nil (by decide +kernel)

def g49_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c050dc02018160, 0x1c0400c050dc02018150, 0x7010020143700c231, 0x1c04008050dc03018230, 0x1c04008050dc03018240, 0x1c04008050dc03018260, 0x7010020143700c251, 0x1c04008050dc03018250, 0x700c02014370102f1, 0x1c03008050dc040182f0, 0x1c03008050dc04018300, 0x1c03008050dc04018320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_7 : ∀ m ∈ g49_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_7 all_nil (by decide +kernel)

def g49_8 : List (ℕ × List ℕ) := decodeGroup [0x700c0201437010311, 0x1c03008050dc04018310, 0x400c020143701c3f1, 0x1003008050dc070183f0, 0x1003008050dc07018400, 0x1003008050dc07018410, 0x400c020143701c421, 0x1003008050dc07018420, 0x1c04018050dc03008010, 0x1c04018050dc03008080, 0x1c04018050dc03008090, 0x1c04018050dc030080a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_8 : ∀ m ∈ g49_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_8 all_nil (by decide +kernel)

def g49_9 : List (ℕ × List ℕ) := decodeGroup [0x1c03018050dc040080b0, 0x1c03018050dc040080c0, 0x1c03018050dc040080d0, 0x1c03018050dc040080e0, 0x1003018050dc07008170, 0x1003018050dc07008180, 0x1003018050dc07008190, 0x1003018050dc070081a0, 0x1c02018050dc0400c1b0, 0x1c02018050dc0400c1c0, 0x1c02018050dc0400c1d0, 0x1c02018050dc0400c1e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_9 : ∀ m ∈ g49_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_9 all_nil (by decide +kernel)

def g49_10 : List (ℕ × List ℕ) := decodeGroup [0x1002018050dc0700c270, 0x1002018050dc0700c280, 0x1002018050dc0700c290, 0x1002018050dc0700c2a0, 0xc02018050dc07010330, 0xc02018050dc07010340, 0xc02018050dc07010350, 0xc02018050dc07010360]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_10 : ∀ m ∈ g49_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_10 all_nil (by decide +kernel)

def g49 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014372]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49 : ∀ m ∈ g49, Dead 8 m.1 m.2 :=
  dead_group (g49_1 ++ (g49_2 ++ (g49_3 ++ (g49_4 ++ (g49_5 ++ (g49_6 ++ (g49_7 ++ (g49_8 ++ (g49_9 ++ g49_10))))))))) 6 8 g49 (all_append d49_1 (all_append d49_2 (all_append d49_3 (all_append d49_4 (all_append d49_5 (all_append d49_6 (all_append d49_7 (all_append d49_8 (all_append d49_9 d49_10))))))))) (by decide +kernel)

def g50_1 : List (ℕ × List ℕ) := decodeGroup [0x701003008060e03a1, 0x701003008060143a1, 0x1c0400c02018050e03a0, 0x70100300806014431, 0x1c0400c02018050e0430, 0x701003008050e0391, 0x70100300805018391, 0x1c0400c02014060e0390, 0x70100300805018431, 0x1c0400c02014060e0430, 0x7010030180500a661, 0x1c0400c06014020e2660]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_1 : ∀ m ∈ g50_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_1 all_nil (by decide +kernel)

def g50_2 : List (ℕ × List ℕ) := decodeGroup [0x70100301805008cd1, 0x1c0400c06014020e0cd0, 0x7010030180500a671, 0x1c0400c06014020e2670, 0x70100301805008da1, 0x1c0400c06014020e0da0, 0x7010020180500e681, 0x1c0400806014030e2680, 0x7010020180500d7d1, 0x1c0400806014030e17d0, 0x7010020180500e691, 0x1c0400806014030e2690]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_2 : ∀ m ∈ g50_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_2 all_nil (by decide +kernel)

def g50_3 : List (ℕ × List ℕ) := decodeGroup [0x7010020180500d8a1, 0x1c0400806014030e18a0, 0x700c02018050126a1, 0x1c0300806014040e26a0, 0x700c0201805011f51, 0x1c0300806014040e1f50, 0x700c02018050126b1, 0x1c0300806014040e26b0, 0x700c0201805012021, 0x1c0300806014040e2020, 0x400c020180501e6c1, 0x100300806014070e26c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_3 : ∀ m ∈ g50_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_3 all_nil (by decide +kernel)

def g50_4 : List (ℕ × List ℕ) := decodeGroup [0x400c020180501e6d1, 0x100300806014070e26d0, 0x400c020180501e6e1, 0x100300806014070e26e0, 0x400c020180501e6f1, 0x100300806014070e26f0, 0x70100300838014371, 0x70100300838018371, 0x1c0400c020e006014370, 0x1c0400c020e006014380, 0x70100300838014391, 0x1c0400c020e006014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_4 : ∀ m ∈ g50_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_4 all_nil (by decide +kernel)

def g50_5 : List (ℕ × List ℕ) := decodeGroup [0x701003008380183a1, 0x1c0400c020e0060143a0, 0x1c0400c060e0020140f0, 0x1c0400c060e002014100, 0x1c0400c060e002014120, 0x1c0400c060e002014110, 0x1c04008060e0030141f0, 0x1c04008060e003014200, 0x1c04008060e003014220, 0x1c04008060e003014210, 0x1c03008060e0040142b0, 0x1c03008060e0040142c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_5 : ∀ m ∈ g50_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_5 all_nil (by decide +kernel)

def g50_6 : List (ℕ × List ℕ) := decodeGroup [0x1c03008060e0040142e0, 0x1c03008060e0040142d0, 0x1003008060e0070143b0, 0x1003008060e0070143c0, 0x1003008060e0070143d0, 0x1003008060e0070143e0, 0x1c0400c050e002018130, 0x1c0400c050e002018140, 0x1c0400c050e002018160, 0x1c0400c050e002018150, 0x1c04008050e003018230, 0x1c04008050e003018240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_6 : ∀ m ∈ g50_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_6 all_nil (by decide +kernel)

def g50_7 : List (ℕ × List ℕ) := decodeGroup [0x1c04008050e003018260, 0x1c04008050e003018250, 0x1c03008050e0040182f0, 0x1c03008050e004018300, 0x1c03008050e004018320, 0x1c03008050e004018310, 0x1003008050e0070183f0, 0x1003008050e007018400, 0x1003008050e007018410, 0x1003008050e007018420, 0x1c04018050e003008010, 0x1c04018050e003008080]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_7 : ∀ m ∈ g50_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_7 all_nil (by decide +kernel)

def g50_8 : List (ℕ × List ℕ) := decodeGroup [0x1c04018050e003008090, 0x1c04018050e0030080a0, 0x1c03018050e0040080b0, 0x1c03018050e0040080c0, 0x1c03018050e0040080d0, 0x1c03018050e0040080e0, 0x1003018050e007008170, 0x1003018050e007008180, 0x1003018050e007008190, 0x1003018050e0070081a0, 0x1c02018050e00400c1b0, 0x1c02018050e00400c1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_8 : ∀ m ∈ g50_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_8 all_nil (by decide +kernel)

def g50_9 : List (ℕ × List ℕ) := decodeGroup [0x1c02018050e00400c1d0, 0x1c02018050e00400c1e0, 0x1002018050e00700c270, 0x1002018050e00700c280, 0x1002018050e00700c290, 0x1002018050e00700c2a0, 0xc02018050e007010330, 0xc02018050e007010340, 0xc02018050e007010350, 0xc02018050e007010360]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_9 : ∀ m ∈ g50_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_9 all_nil (by decide +kernel)

def g50 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014382]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50 : ∀ m ∈ g50, Dead 8 m.1 m.2 :=
  dead_group (g50_1 ++ (g50_2 ++ (g50_3 ++ (g50_4 ++ (g50_5 ++ (g50_6 ++ (g50_7 ++ (g50_8 ++ g50_9)))))))) 6 8 g50 (all_append d50_1 (all_append d50_2 (all_append d50_3 (all_append d50_4 (all_append d50_5 (all_append d50_6 (all_append d50_7 (all_append d50_8 d50_9)))))))) (by decide +kernel)

def g51_1 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014431, 0x1c0400c02018050e4430, 0x701003008060e4371, 0x70100300806014371, 0x1c0400c02018050e4370, 0x70100300805018431, 0x1c0400c02014060e4430, 0x701003008050e4381, 0x70100300805018381, 0x1c0400c02014060e4380, 0x70100301805008c21, 0x1c0400c06014020e4c20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_1 : ∀ m ∈ g51_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_1 all_nil (by decide +kernel)

def g51_2 : List (ℕ × List ℕ) := decodeGroup [0x7010030180500a701, 0x1c0400c06014020e6700, 0x70100301805008e61, 0x1c0400c06014020e4e60, 0x7010030180500a711, 0x1c0400c06014020e6710, 0x7010020180500d721, 0x1c0400806014030e5720, 0x7010020180500e721, 0x1c0400806014030e6720, 0x7010020180500d961, 0x1c0400806014030e5960]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_2 : ∀ m ∈ g51_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_2 all_nil (by decide +kernel)

def g51_3 : List (ℕ × List ℕ) := decodeGroup [0x7010020180500e731, 0x1c0400806014030e6730, 0x700c0201805011ea1, 0x1c0300806014040e5ea0, 0x700c0201805012741, 0x1c0300806014040e6740, 0x700c02018050120e1, 0x1c0300806014040e60e0, 0x700c0201805012751, 0x1c0300806014040e6750, 0x400c020180501e761, 0x100300806014070e6760]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_3 : ∀ m ∈ g51_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_3 all_nil (by decide +kernel)

def g51_4 : List (ℕ × List ℕ) := decodeGroup [0x400c020180501e771, 0x100300806014070e6770, 0x400c020180501e781, 0x100300806014070e6780, 0x400c020180501e791, 0x100300806014070e6790, 0x70100300839018371, 0x1c0400c020e406014370, 0x70100300839014381, 0x1c0400c020e406014380, 0x1c0400c020e406014390, 0x701003008390143a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_4 : ∀ m ∈ g51_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_4 all_nil (by decide +kernel)

def g51_5 : List (ℕ × List ℕ) := decodeGroup [0x701003008390183a1, 0x1c0400c020e4060143a0, 0x1c0400c060e4020140f0, 0x1c0400c060e402014100, 0x1c0400c060e402014120, 0x1c0400c060e402014110, 0x1c04008060e4030141f0, 0x1c04008060e403014200, 0x1c04008060e403014220, 0x1c04008060e403014210, 0x1c03008060e4040142b0, 0x1c03008060e4040142c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_5 : ∀ m ∈ g51_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_5 all_nil (by decide +kernel)

def g51_6 : List (ℕ × List ℕ) := decodeGroup [0x1c03008060e4040142e0, 0x1c03008060e4040142d0, 0x1003008060e4070143b0, 0x1003008060e4070143c0, 0x1003008060e4070143d0, 0x1003008060e4070143e0, 0x1c0400c050e402018130, 0x70100301439008141, 0x1c0400c050e402018140, 0x70100301439008161, 0x1c0400c050e402018160, 0x1c0400c050e402018150]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_6 : ∀ m ∈ g51_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_6 all_nil (by decide +kernel)

def g51_7 : List (ℕ × List ℕ) := decodeGroup [0x7010020143900c231, 0x1c04008050e403018230, 0x1c04008050e403018240, 0x1c04008050e403018260, 0x7010020143900c251, 0x1c04008050e403018250, 0x700c02014390102f1, 0x1c03008050e4040182f0, 0x1c03008050e404018300, 0x1c03008050e404018320, 0x700c0201439010311, 0x1c03008050e404018310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_7 : ∀ m ∈ g51_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_7 all_nil (by decide +kernel)

def g51_8 : List (ℕ × List ℕ) := decodeGroup [0x400c020143901c3f1, 0x1003008050e4070183f0, 0x1003008050e407018400, 0x1003008050e407018410, 0x400c020143901c421, 0x1003008050e407018420, 0x1c04018050e403008010, 0x1c04018050e403008080, 0x1c04018050e403008090, 0x1c04018050e4030080a0, 0x1c03018050e4040080b0, 0x1c03018050e4040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_8 : ∀ m ∈ g51_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_8 all_nil (by decide +kernel)

def g51_9 : List (ℕ × List ℕ) := decodeGroup [0x1c03018050e4040080d0, 0x1c03018050e4040080e0, 0x1003018050e407008170, 0x1003018050e407008180, 0x1003018050e407008190, 0x1003018050e4070081a0, 0x1c02018050e40400c1b0, 0x1c02018050e40400c1c0, 0x1c02018050e40400c1d0, 0x1c02018050e40400c1e0, 0x1002018050e40700c270, 0x1002018050e40700c280]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_9 : ∀ m ∈ g51_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_9 all_nil (by decide +kernel)

def g51_10 : List (ℕ × List ℕ) := decodeGroup [0x1002018050e40700c290, 0x1002018050e40700c2a0, 0xc02018050e407010330, 0xc02018050e407010340, 0xc02018050e407010350, 0xc02018050e407010360]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_10 : ∀ m ∈ g51_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_10 all_nil (by decide +kernel)

def g51 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014392]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51 : ∀ m ∈ g51, Dead 8 m.1 m.2 :=
  dead_group (g51_1 ++ (g51_2 ++ (g51_3 ++ (g51_4 ++ (g51_5 ++ (g51_6 ++ (g51_7 ++ (g51_8 ++ (g51_9 ++ g51_10))))))))) 6 8 g51 (all_append d51_1 (all_append d51_2 (all_append d51_3 (all_append d51_4 (all_append d51_5 (all_append d51_6 (all_append d51_7 (all_append d51_8 (all_append d51_9 d51_10))))))))) (by decide +kernel)

def g52_1 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014431, 0x1c0400c02018050e8430, 0x701003008060e8381, 0x70100300806014381, 0x1c0400c02018050e8380, 0x70100300805018431, 0x1c0400c02014060e8430, 0x701003008050e8371, 0x70100300805018371, 0x1c0400c02014060e8370, 0x70100301805008d81, 0x1c0400c06014020e8d80]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_1 : ∀ m ∈ g52_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_1 all_nil (by decide +kernel)

def g52_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c060167a2, 0x701003018050ea7a1, 0x7010030180500a7a1, 0x1c0400c06014020ea7a0, 0x70100301805008cf1, 0x1c0400c06014020e8cf0, 0x1c0400c060167b2, 0x701003018050ea7b1, 0x7010030180500a7b1, 0x1c0400c06014020ea7b0, 0x7010020180500d881, 0x1c0400806014030e9880]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_2 : ∀ m ∈ g52_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_2 all_nil (by decide +kernel)

def g52_3 : List (ℕ × List ℕ) := decodeGroup [0x7010020180500e7c1, 0x1c0400806014030ea7c0, 0x7010020180500d7f1, 0x1c0400806014030e97f0, 0x7010020180500e7d1, 0x1c0400806014030ea7d0, 0x700c0201805012001, 0x1c0300806014040ea000, 0x700c02018050127e1, 0x1c0300806014040ea7e0, 0x700c0201805011f71, 0x1c0300806014040e9f70]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_3 : ∀ m ∈ g52_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_3 all_nil (by decide +kernel)

def g52_4 : List (ℕ × List ℕ) := decodeGroup [0x700c02018050127f1, 0x1c0300806014040ea7f0, 0x400c020180501e801, 0x100300806014070ea800, 0x400c020180501e811, 0x100300806014070ea810, 0x400c020180501e821, 0x100300806014070ea820, 0x400c020180501e831, 0x100300806014070ea830, 0x7010030083a014371, 0x1c0400c020e806014370]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_4 : ∀ m ∈ g52_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_4 all_nil (by decide +kernel)

def g52_5 : List (ℕ × List ℕ) := decodeGroup [0x7010030083a018381, 0x1c0400c020e806014380, 0x7010030083a014391, 0x7010030083a018391, 0x1c0400c020e806014390, 0x1c0400c020e8060143a0, 0x1c0400c060e8020140f0, 0x1c0400c060e802014100, 0x1c0400c060e802014120, 0x1c0400c060e802014110, 0x1c04008060e8030141f0, 0x1c04008060e803014200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_5 : ∀ m ∈ g52_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_5 all_nil (by decide +kernel)

def g52_6 : List (ℕ × List ℕ) := decodeGroup [0x1c04008060e803014220, 0x1c04008060e803014210, 0x1c03008060e8040142b0, 0x700c020183a0102c1, 0x1c03008060e8040142c0, 0x700c020183a0102e1, 0x1c03008060e8040142e0, 0x1c03008060e8040142d0, 0x1003008060e8070143b0, 0x1003008060e8070143c0, 0x1003008060e8070143d0, 0x1003008060e8070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_6 : ∀ m ∈ g52_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_6 all_nil (by decide +kernel)

def g52_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c050e802018130, 0x1c0400c050e802018140, 0x1c0400c050e802018160, 0x1c0400c050e802018150, 0x1c04008050e803018230, 0x1c04008050e803018240, 0x1c04008050e803018260, 0x1c04008050e803018250, 0x1c03008050e8040182f0, 0x1c03008050e804018300, 0x1c03008050e804018320, 0x1c03008050e804018310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_7 : ∀ m ∈ g52_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_7 all_nil (by decide +kernel)

def g52_8 : List (ℕ × List ℕ) := decodeGroup [0x1003008050e8070183f0, 0x1003008050e807018400, 0x1003008050e807018410, 0x1003008050e807018420, 0x1c04018050e803008010, 0x1c04018050e803008080, 0x1c04018050e803008090, 0x1c04018050e8030080a0, 0x1c03018050e8040080b0, 0x1c03018050e8040080c0, 0x1c03018050e8040080d0, 0x1c03018050e8040080e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_8 : ∀ m ∈ g52_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_8 all_nil (by decide +kernel)

def g52_9 : List (ℕ × List ℕ) := decodeGroup [0x1003018050e807008170, 0x1003018050e807008180, 0x1003018050e807008190, 0x1003018050e8070081a0, 0x1c02018050e80400c1b0, 0x1c02018050e80400c1c0, 0x1c02018050e80400c1d0, 0x1c02018050e80400c1e0, 0x1002018050e80700c270, 0x1002018050e80700c280, 0x1002018050e80700c290, 0x1002018050e80700c2a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_9 : ∀ m ∈ g52_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_9 all_nil (by decide +kernel)

def g52_10 : List (ℕ × List ℕ) := decodeGroup [0xc02018050e807010330, 0xc02018050e807010340, 0xc02018050e807010350, 0xc02018050e807010360]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_10 : ∀ m ∈ g52_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_10 all_nil (by decide +kernel)

def g52 : List (ℕ × List ℕ) := decodeGroup [0x701003008060143a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52 : ∀ m ∈ g52, Dead 8 m.1 m.2 :=
  dead_group (g52_1 ++ (g52_2 ++ (g52_3 ++ (g52_4 ++ (g52_5 ++ (g52_6 ++ (g52_7 ++ (g52_8 ++ (g52_9 ++ g52_10))))))))) 6 8 g52 (all_append d52_1 (all_append d52_2 (all_append d52_3 (all_append d52_4 (all_append d52_5 (all_append d52_6 (all_append d52_7 (all_append d52_8 (all_append d52_9 d52_10))))))))) (by decide +kernel)

def g53_1 : List (ℕ × List ℕ) := decodeGroup [0x60100300807014431, 0x180400c0201c050ec430, 0x601003008070ec3d1, 0x601003008070143d1, 0x180400c0201c050ec3d0, 0x6010030080501c431, 0x180400c02014070ec430, 0x601003008050ec3e1, 0x6010030080501c3e1, 0x180400c02014070ec3e0, 0x60100301c05008c41, 0x180400c07014020ecc40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_1 : ∀ m ∈ g53_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_1 all_nil (by decide +kernel)

def g53_2 : List (ℕ × List ℕ) := decodeGroup [0x60100301c0500a841, 0x180400c07014020ee840, 0x60100301c05008e81, 0x180400c07014020ece80, 0x60100301c0500a851, 0x180400c07014020ee850, 0x60100201c0500d741, 0x180400807014030ed740, 0x60100201c0500e861, 0x180400807014030ee860, 0x60100201c0500d981, 0x180400807014030ed980]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_2 : ∀ m ∈ g53_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_2 all_nil (by decide +kernel)

def g53_3 : List (ℕ × List ℕ) := decodeGroup [0x60100201c0500e871, 0x180400807014030ee870, 0x600c0201c05011ec1, 0x180300807014040edec0, 0x600c0201c05012881, 0x180300807014040ee880, 0x600c0201c05012101, 0x180300807014040ee100, 0x600c0201c05012891, 0x180300807014040ee890, 0x400c0201c0501a621, 0x100300807014060ee620]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_3 : ∀ m ∈ g53_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_3 all_nil (by decide +kernel)

def g53_4 : List (ℕ × List ℕ) := decodeGroup [0x400c0201c0501a8a1, 0x100300807014060ee8a0, 0x400c0201c0501a761, 0x100300807014060ee760, 0x400c0201c0501a8b1, 0x100300807014060ee8b0, 0x180400c020ec070143b0, 0x6010030083b0143c1, 0x6010030083b01c3c1, 0x180400c020ec070143c0, 0x6010030083b01c3d1, 0x180400c020ec070143d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_4 : ∀ m ∈ g53_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_4 all_nil (by decide +kernel)

def g53_5 : List (ℕ × List ℕ) := decodeGroup [0x6010030083b0143e1, 0x180400c020ec070143e0, 0x180400c070ec020140f0, 0x180400c070ec02014100, 0x180400c070ec02014120, 0x180400c070ec02014110, 0x1804008070ec030141f0, 0x60100201c3b00c201, 0x1804008070ec03014200, 0x60100201c3b00c221, 0x1804008070ec03014220, 0x1804008070ec03014210]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_5 : ∀ m ∈ g53_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_5 all_nil (by decide +kernel)

def g53_6 : List (ℕ × List ℕ) := decodeGroup [0x1803008070ec040142b0, 0x1803008070ec040142c0, 0x1803008070ec040142e0, 0x1803008070ec040142d0, 0x1003008070ec06014370, 0x1003008070ec06014380, 0x1003008070ec06014390, 0x1003008070ec060143a0, 0x180400c050ec0201c170, 0x180400c050ec0201c180, 0x180400c050ec0201c1a0, 0x180400c050ec0201c190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_6 : ∀ m ∈ g53_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_6 all_nil (by decide +kernel)

def g53_7 : List (ℕ × List ℕ) := decodeGroup [0x6010020143b00c271, 0x1804008050ec0301c270, 0x1804008050ec0301c280, 0x1804008050ec0301c2a0, 0x6010020143b00c291, 0x1804008050ec0301c290, 0x600c020143b010331, 0x1803008050ec0401c330, 0x1803008050ec0401c340, 0x1803008050ec0401c360, 0x600c020143b010351, 0x1803008050ec0401c350]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_7 : ∀ m ∈ g53_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_7 all_nil (by decide +kernel)

def g53_8 : List (ℕ × List ℕ) := decodeGroup [0x1003008050ec0601c3f0, 0x1003008050ec0601c400, 0x1003008050ec0601c420, 0x1003008050ec0601c410, 0x180401c050ec03008010, 0x180401c050ec03008080, 0x180401c050ec03008090, 0x180401c050ec030080a0, 0x180301c050ec040080b0, 0x180301c050ec040080c0, 0x180301c050ec040080d0, 0x180301c050ec040080e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_8 : ∀ m ∈ g53_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_8 all_nil (by decide +kernel)

def g53_9 : List (ℕ × List ℕ) := decodeGroup [0x100301c050ec06008130, 0x100301c050ec06008140, 0x100301c050ec06008150, 0x100301c050ec06008160, 0x180201c050ec0400c1b0, 0x180201c050ec0400c1c0, 0x180201c050ec0400c1d0, 0x180201c050ec0400c1e0, 0x100201c050ec0600c230, 0x100201c050ec0600c240, 0x100201c050ec0600c250, 0x100201c050ec0600c260]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_9 : ∀ m ∈ g53_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_9 all_nil (by decide +kernel)

def g53_10 : List (ℕ × List ℕ) := decodeGroup [0xc0201c050ec060102f0, 0xc0201c050ec06010300, 0xc0201c050ec06010310, 0xc0201c050ec06010320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_10 : ∀ m ∈ g53_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_10 all_nil (by decide +kernel)

def g53 : List (ℕ × List ℕ) := decodeGroup [0x601003008070143b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53 : ∀ m ∈ g53, Dead 8 m.1 m.2 :=
  dead_group (g53_1 ++ (g53_2 ++ (g53_3 ++ (g53_4 ++ (g53_5 ++ (g53_6 ++ (g53_7 ++ (g53_8 ++ (g53_9 ++ g53_10))))))))) 6 8 g53 (all_append d53_1 (all_append d53_2 (all_append d53_3 (all_append d53_4 (all_append d53_5 (all_append d53_6 (all_append d53_7 (all_append d53_8 (all_append d53_9 d53_10))))))))) (by decide +kernel)

def g54_1 : List (ℕ × List ℕ) := decodeGroup [0x601003008070f03e1, 0x601003008070143e1, 0x180400c0201c050f03e0, 0x60100300807014431, 0x180400c0201c050f0430, 0x601003008050f03d1, 0x6010030080501c3d1, 0x180400c02014070f03d0, 0x6010030080501c431, 0x180400c02014070f0430, 0x180400c070168c2, 0x60100301c050f28c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_1 : ∀ m ∈ g54_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_1 all_nil (by decide +kernel)

def g54_2 : List (ℕ × List ℕ) := decodeGroup [0x60100301c0500a8c1, 0x180400c07014020f28c0, 0x60100301c05008d11, 0x180400c07014020f0d10, 0x180400c070168d2, 0x60100301c050f28d1, 0x60100301c0500a8d1, 0x180400c07014020f28d0, 0x60100301c05008de1, 0x180400c07014020f0de0, 0x60100201c0500e8e1, 0x180400807014030f28e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_2 : ∀ m ∈ g54_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_2 all_nil (by decide +kernel)

def g54_3 : List (ℕ × List ℕ) := decodeGroup [0x60100201c0500d811, 0x180400807014030f1810, 0x60100201c0500e8f1, 0x180400807014030f28f0, 0x60100201c0500d8e1, 0x180400807014030f18e0, 0x180300807016902, 0x600c0201c050f2901, 0x600c0201c05012901, 0x180300807014040f2900, 0x600c0201c05011f91, 0x180300807014040f1f90]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_3 : ∀ m ∈ g54_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_3 all_nil (by decide +kernel)

def g54_4 : List (ℕ × List ℕ) := decodeGroup [0x180300807016912, 0x600c0201c050f2911, 0x600c0201c05012911, 0x180300807014040f2910, 0x600c0201c05012061, 0x180300807014040f2060, 0x100300807016922, 0x400c0201c050f2921, 0x400c0201c0501a921, 0x100300807014060f2920, 0x400c0201c0501a6d1, 0x100300807014060f26d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_4 : ∀ m ∈ g54_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_4 all_nil (by decide +kernel)

def g54_5 : List (ℕ × List ℕ) := decodeGroup [0x100300807016932, 0x400c0201c050f2931, 0x400c0201c0501a931, 0x100300807014060f2930, 0x400c0201c0501a821, 0x100300807014060f2820, 0x6010030083c0143b1, 0x6010030083c01c3b1, 0x180400c020f0070143b0, 0x180400c020f0070143c0, 0x6010030083c0143d1, 0x180400c020f0070143d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_5 : ∀ m ∈ g54_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_5 all_nil (by decide +kernel)

def g54_6 : List (ℕ × List ℕ) := decodeGroup [0x6010030083c01c3e1, 0x180400c020f0070143e0, 0x180400c070f0020140f0, 0x180400c070f002014100, 0x180400c070f002014120, 0x180400c070f002014110, 0x1804008070f0030141f0, 0x1804008070f003014200, 0x1804008070f003014220, 0x1804008070f003014210, 0x1803008070f0040142b0, 0x600c0201c3c0102c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_6 : ∀ m ∈ g54_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_6 all_nil (by decide +kernel)

def g54_7 : List (ℕ × List ℕ) := decodeGroup [0x1803008070f0040142c0, 0x600c0201c3c0102e1, 0x1803008070f0040142e0, 0x1803008070f0040142d0, 0x1003008070f006014370, 0x1003008070f006014380, 0x1003008070f006014390, 0x1003008070f0060143a0, 0x180400c050f00201c170, 0x180400c050f00201c180, 0x180400c050f00201c1a0, 0x180400c050f00201c190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_7 : ∀ m ∈ g54_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_7 all_nil (by decide +kernel)

def g54_8 : List (ℕ × List ℕ) := decodeGroup [0x1804008050f00301c270, 0x1804008050f00301c280, 0x1804008050f00301c2a0, 0x1804008050f00301c290, 0x1803008050f00401c330, 0x1803008050f00401c340, 0x1803008050f00401c360, 0x1803008050f00401c350, 0x1003008050f00601c3f0, 0x1003008050f00601c400, 0x1003008050f00601c420, 0x1003008050f00601c410]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_8 : ∀ m ∈ g54_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_8 all_nil (by decide +kernel)

def g54_9 : List (ℕ × List ℕ) := decodeGroup [0x180401c050f003008010, 0x180401c050f003008080, 0x180401c050f003008090, 0x180401c050f0030080a0, 0x180301c050f0040080b0, 0x180301c050f0040080c0, 0x180301c050f0040080d0, 0x180301c050f0040080e0, 0x100301c050f006008130, 0x100301c050f006008140, 0x100301c050f006008150, 0x100301c050f006008160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_9 : ∀ m ∈ g54_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_9 all_nil (by decide +kernel)

def g54_10 : List (ℕ × List ℕ) := decodeGroup [0x180201c050f00400c1b0, 0x180201c050f00400c1c0, 0x180201c050f00400c1d0, 0x180201c050f00400c1e0, 0x100201c050f00600c230, 0x100201c050f00600c240, 0x100201c050f00600c250, 0x100201c050f00600c260, 0xc0201c050f0060102f0, 0xc0201c050f006010300, 0xc0201c050f006010310, 0xc0201c050f006010320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_10 : ∀ m ∈ g54_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_10 all_nil (by decide +kernel)

def g54 : List (ℕ × List ℕ) := decodeGroup [0x601003008070143c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54 : ∀ m ∈ g54, Dead 8 m.1 m.2 :=
  dead_group (g54_1 ++ (g54_2 ++ (g54_3 ++ (g54_4 ++ (g54_5 ++ (g54_6 ++ (g54_7 ++ (g54_8 ++ (g54_9 ++ g54_10))))))))) 6 8 g54 (all_append d54_1 (all_append d54_2 (all_append d54_3 (all_append d54_4 (all_append d54_5 (all_append d54_6 (all_append d54_7 (all_append d54_8 (all_append d54_9 d54_10))))))))) (by decide +kernel)

def g55_1 : List (ℕ × List ℕ) := decodeGroup [0x60100300807014431, 0x180400c0201c050f4430, 0x601003008070f43b1, 0x601003008070143b1, 0x180400c0201c050f43b0, 0x6010030080501c431, 0x180400c02014070f4430, 0x601003008050f43c1, 0x6010030080501c3c1, 0x180400c02014070f43c0, 0x60100301c05008c61, 0x180400c07014020f4c60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_1 : ∀ m ∈ g55_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_1 all_nil (by decide +kernel)

def g55_2 : List (ℕ × List ℕ) := decodeGroup [0x60100301c0500a941, 0x180400c07014020f6940, 0x60100301c05008ea1, 0x180400c07014020f4ea0, 0x60100301c0500a951, 0x180400c07014020f6950, 0x60100201c0500d761, 0x180400807014030f5760, 0x60100201c0500e961, 0x180400807014030f6960, 0x60100201c0500d9a1, 0x180400807014030f59a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_2 : ∀ m ∈ g55_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_2 all_nil (by decide +kernel)

def g55_3 : List (ℕ × List ℕ) := decodeGroup [0x60100201c0500e971, 0x180400807014030f6970, 0x600c0201c05011ee1, 0x180300807014040f5ee0, 0x600c0201c05012981, 0x180300807014040f6980, 0x600c0201c05012121, 0x180300807014040f6120, 0x600c0201c05012991, 0x180300807014040f6990, 0x400c0201c0501a641, 0x100300807014060f6640]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_3 : ∀ m ∈ g55_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_3 all_nil (by decide +kernel)

def g55_4 : List (ℕ × List ℕ) := decodeGroup [0x400c0201c0501a9a1, 0x100300807014060f69a0, 0x400c0201c0501a781, 0x100300807014060f6780, 0x400c0201c0501a9b1, 0x100300807014060f69b0, 0x6010030083d01c3b1, 0x180400c020f4070143b0, 0x6010030083d0143c1, 0x180400c020f4070143c0, 0x180400c020f4070143d0, 0x6010030083d0143e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_4 : ∀ m ∈ g55_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_4 all_nil (by decide +kernel)

def g55_5 : List (ℕ × List ℕ) := decodeGroup [0x6010030083d01c3e1, 0x180400c020f4070143e0, 0x180400c070f4020140f0, 0x180400c070f402014100, 0x180400c070f402014120, 0x180400c070f402014110, 0x1804008070f4030141f0, 0x1804008070f403014200, 0x1804008070f403014220, 0x1804008070f403014210, 0x1803008070f4040142b0, 0x600c0201c3d0102c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_5 : ∀ m ∈ g55_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_5 all_nil (by decide +kernel)

def g55_6 : List (ℕ × List ℕ) := decodeGroup [0x1803008070f4040142c0, 0x600c0201c3d0102e1, 0x1803008070f4040142e0, 0x1803008070f4040142d0, 0x1003008070f406014370, 0x1003008070f406014380, 0x1003008070f406014390, 0x1003008070f4060143a0, 0x180400c050f40201c170, 0x180400c050f40201c180, 0x180400c050f40201c1a0, 0x180400c050f40201c190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_6 : ∀ m ∈ g55_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_6 all_nil (by decide +kernel)

def g55_7 : List (ℕ × List ℕ) := decodeGroup [0x6010020143d00c271, 0x1804008050f40301c270, 0x1804008050f40301c280, 0x1804008050f40301c2a0, 0x6010020143d00c291, 0x1804008050f40301c290, 0x600c020143d010331, 0x1803008050f40401c330, 0x1803008050f40401c340, 0x1803008050f40401c360, 0x600c020143d010351, 0x1803008050f40401c350]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_7 : ∀ m ∈ g55_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_7 all_nil (by decide +kernel)

def g55_8 : List (ℕ × List ℕ) := decodeGroup [0x1003008050f40601c3f0, 0x1003008050f40601c400, 0x1003008050f40601c420, 0x1003008050f40601c410, 0x180401c050f403008010, 0x180401c050f403008080, 0x180401c050f403008090, 0x180401c050f4030080a0, 0x180301c050f4040080b0, 0x180301c050f4040080c0, 0x180301c050f4040080d0, 0x180301c050f4040080e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_8 : ∀ m ∈ g55_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_8 all_nil (by decide +kernel)

def g55_9 : List (ℕ × List ℕ) := decodeGroup [0x100301c050f406008130, 0x100301c050f406008140, 0x100301c050f406008150, 0x100301c050f406008160, 0x180201c050f40400c1b0, 0x180201c050f40400c1c0, 0x180201c050f40400c1d0, 0x180201c050f40400c1e0, 0x100201c050f40600c230, 0x100201c050f40600c240, 0x100201c050f40600c250, 0x100201c050f40600c260]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_9 : ∀ m ∈ g55_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_9 all_nil (by decide +kernel)

def g55_10 : List (ℕ × List ℕ) := decodeGroup [0xc0201c050f4060102f0, 0xc0201c050f406010300, 0xc0201c050f406010310, 0xc0201c050f406010320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_10 : ∀ m ∈ g55_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_10 all_nil (by decide +kernel)

def g55 : List (ℕ × List ℕ) := decodeGroup [0x601003008070143d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55 : ∀ m ∈ g55, Dead 8 m.1 m.2 :=
  dead_group (g55_1 ++ (g55_2 ++ (g55_3 ++ (g55_4 ++ (g55_5 ++ (g55_6 ++ (g55_7 ++ (g55_8 ++ (g55_9 ++ g55_10))))))))) 6 8 g55 (all_append d55_1 (all_append d55_2 (all_append d55_3 (all_append d55_4 (all_append d55_5 (all_append d55_6 (all_append d55_7 (all_append d55_8 (all_append d55_9 d55_10))))))))) (by decide +kernel)

def g56_1 : List (ℕ × List ℕ) := decodeGroup [0x60100300807014431, 0x180400c0201c050f8430, 0x601003008070f83c1, 0x601003008070143c1, 0x180400c0201c050f83c0, 0x6010030080501c431, 0x180400c02014070f8430, 0x601003008050f83b1, 0x6010030080501c3b1, 0x180400c02014070f83b0, 0x60100301c05008dc1, 0x180400c07014020f8dc0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_1 : ∀ m ∈ g56_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_1 all_nil (by decide +kernel)

def g56_2 : List (ℕ × List ℕ) := decodeGroup [0x60100301c0500a9c1, 0x180400c07014020fa9c0, 0x60100301c05008d31, 0x180400c07014020f8d30, 0x60100301c0500a9d1, 0x180400c07014020fa9d0, 0x60100201c0500d8c1, 0x180400807014030f98c0, 0x60100201c0500e9e1, 0x180400807014030fa9e0, 0x60100201c0500d831, 0x180400807014030f9830]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_2 : ∀ m ∈ g56_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_2 all_nil (by decide +kernel)

def g56_3 : List (ℕ × List ℕ) := decodeGroup [0x60100201c0500e9f1, 0x180400807014030fa9f0, 0x600c0201c05012041, 0x180300807014040fa040, 0x600c0201c05012a01, 0x180300807014040faa00, 0x600c0201c05011fb1, 0x180300807014040f9fb0, 0x600c0201c05012a11, 0x180300807014040faa10, 0x400c0201c0501a801, 0x100300807014060fa800]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_3 : ∀ m ∈ g56_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_3 all_nil (by decide +kernel)

def g56_4 : List (ℕ × List ℕ) := decodeGroup [0x400c0201c0501aa21, 0x100300807014060faa20, 0x400c0201c0501a6f1, 0x100300807014060fa6f0, 0x400c0201c0501aa31, 0x100300807014060faa30, 0x6010030083e0143b1, 0x180400c020f8070143b0, 0x6010030083e01c3c1, 0x180400c020f8070143c0, 0x6010030083e0143d1, 0x6010030083e01c3d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_4 : ∀ m ∈ g56_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_4 all_nil (by decide +kernel)

def g56_5 : List (ℕ × List ℕ) := decodeGroup [0x180400c020f8070143d0, 0x180400c020f8070143e0, 0x180400c070f8020140f0, 0x180400c070f802014100, 0x180400c070f802014120, 0x180400c070f802014110, 0x1804008070f8030141f0, 0x60100201c3e00c201, 0x1804008070f803014200, 0x60100201c3e00c221, 0x1804008070f803014220, 0x1804008070f803014210]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_5 : ∀ m ∈ g56_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_5 all_nil (by decide +kernel)

def g56_6 : List (ℕ × List ℕ) := decodeGroup [0x1803008070f8040142b0, 0x1803008070f8040142c0, 0x1803008070f8040142e0, 0x1803008070f8040142d0, 0x1003008070f806014370, 0x1003008070f806014380, 0x1003008070f806014390, 0x1003008070f8060143a0, 0x180400c050f80201c170, 0x180400c050f80201c180, 0x180400c050f80201c1a0, 0x180400c050f80201c190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_6 : ∀ m ∈ g56_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_6 all_nil (by decide +kernel)

def g56_7 : List (ℕ × List ℕ) := decodeGroup [0x1804008050f80301c270, 0x1804008050f80301c280, 0x1804008050f80301c2a0, 0x1804008050f80301c290, 0x1803008050f80401c330, 0x1803008050f80401c340, 0x1803008050f80401c360, 0x1803008050f80401c350, 0x1003008050f80601c3f0, 0x1003008050f80601c400, 0x1003008050f80601c420, 0x1003008050f80601c410]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_7 : ∀ m ∈ g56_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_7 all_nil (by decide +kernel)

def g56_8 : List (ℕ × List ℕ) := decodeGroup [0x180401c050f803008010, 0x180401c050f803008080, 0x180401c050f803008090, 0x180401c050f8030080a0, 0x180301c050f8040080b0, 0x180301c050f8040080c0, 0x180301c050f8040080d0, 0x180301c050f8040080e0, 0x100301c050f806008130, 0x100301c050f806008140, 0x100301c050f806008150, 0x100301c050f806008160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_8 : ∀ m ∈ g56_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_8 all_nil (by decide +kernel)

def g56_9 : List (ℕ × List ℕ) := decodeGroup [0x180201c050f80400c1b0, 0x180201c050f80400c1c0, 0x180201c050f80400c1d0, 0x180201c050f80400c1e0, 0x100201c050f80600c230, 0x100201c050f80600c240, 0x100201c050f80600c250, 0x100201c050f80600c260, 0xc0201c050f8060102f0, 0xc0201c050f806010300, 0xc0201c050f806010310, 0xc0201c050f806010320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_9 : ∀ m ∈ g56_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_9 all_nil (by decide +kernel)

def g56 : List (ℕ × List ℕ) := decodeGroup [0x601003008070143e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56 : ∀ m ∈ g56, Dead 8 m.1 m.2 :=
  dead_group (g56_1 ++ (g56_2 ++ (g56_3 ++ (g56_4 ++ (g56_5 ++ (g56_6 ++ (g56_7 ++ (g56_8 ++ g56_9)))))))) 6 8 g56 (all_append d56_1 (all_append d56_2 (all_append d56_3 (all_append d56_4 (all_append d56_5 (all_append d56_6 (all_append d56_7 (all_append d56_8 d56_9)))))))) (by decide +kernel)

def g57_1 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018431, 0x140400c0201c060fc430, 0x501003008070fc411, 0x50100300807018411, 0x140400c0201c060fc410, 0x5010030080601c431, 0x140400c02018070fc430, 0x501003008060fc421, 0x5010030080601c421, 0x140400c02018070fc420, 0x50100301c06008f21, 0x140400c07018020fcf20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_1 : ∀ m ∈ g57_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_1 all_nil (by decide +kernel)

def g57_2 : List (ℕ × List ℕ) := decodeGroup [0x140400c0701aa42, 0x50100301c060fea41, 0x50100301c0600aa41, 0x140400c07018020fea40, 0x50100301c06009101, 0x140400c07018020fd100, 0x140400c0701aa52, 0x50100301c060fea51, 0x50100301c0600aa51, 0x140400c07018020fea50, 0x50100201c0600da21, 0x140400807018030fda20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_2 : ∀ m ∈ g57_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_2 all_nil (by decide +kernel)

def g57_3 : List (ℕ × List ℕ) := decodeGroup [0x50100201c0600ea61, 0x140400807018030fea60, 0x50100201c0600dc01, 0x140400807018030fdc00, 0x50100201c0600ea71, 0x140400807018030fea70, 0x500c0201c060121a1, 0x140300807018040fe1a0, 0x500c0201c06012a81, 0x140300807018040fea80, 0x500c0201c06012381, 0x140300807018040fe380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_3 : ∀ m ∈ g57_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_3 all_nil (by decide +kernel)

def g57_4 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c06012a91, 0x140300807018040fea90, 0x400c0201c06016621, 0x100300807018050fe620, 0x400c0201c06016aa1, 0x100300807018050feaa0, 0x400c0201c06016801, 0x100300807018050fe800, 0x400c0201c06016ab1, 0x100300807018050feab0, 0x140400c020fc070183f0, 0x5010030083f018401]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_4 : ∀ m ∈ g57_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_4 all_nil (by decide +kernel)

def g57_5 : List (ℕ × List ℕ) := decodeGroup [0x5010030083f01c401, 0x140400c020fc07018400, 0x5010030083f01c411, 0x140400c020fc07018410, 0x5010030083f018421, 0x140400c020fc07018420, 0x50100301c3f008131, 0x140400c070fc02018130, 0x140400c070fc02018140, 0x140400c070fc02018160, 0x50100301c3f008151, 0x140400c070fc02018150]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_5 : ∀ m ∈ g57_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_5 all_nil (by decide +kernel)

def g57_6 : List (ℕ × List ℕ) := decodeGroup [0x1404008070fc03018230, 0x50100201c3f00c241, 0x1404008070fc03018240, 0x50100201c3f00c261, 0x1404008070fc03018260, 0x1404008070fc03018250, 0x500c0201c3f0102f1, 0x1403008070fc040182f0, 0x1403008070fc04018300, 0x1403008070fc04018320, 0x500c0201c3f010311, 0x1403008070fc04018310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_6 : ∀ m ∈ g57_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_6 all_nil (by decide +kernel)

def g57_7 : List (ℕ × List ℕ) := decodeGroup [0x400c0201c3f014371, 0x1003008070fc05018370, 0x1003008070fc05018380, 0x1003008070fc050183a0, 0x400c0201c3f014391, 0x1003008070fc05018390, 0x5010030183f008171, 0x140400c060fc0201c170, 0x140400c060fc0201c180, 0x140400c060fc0201c1a0, 0x5010030183f008191, 0x140400c060fc0201c190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_7 : ∀ m ∈ g57_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_7 all_nil (by decide +kernel)

def g57_8 : List (ℕ × List ℕ) := decodeGroup [0x5010020183f00c271, 0x1404008060fc0301c270, 0x1404008060fc0301c280, 0x1404008060fc0301c2a0, 0x5010020183f00c291, 0x1404008060fc0301c290, 0x1403008060fc0401c330, 0x1403008060fc0401c340, 0x1403008060fc0401c360, 0x1403008060fc0401c350, 0x1003008060fc0501c3b0, 0x1003008060fc0501c3c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_8 : ∀ m ∈ g57_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_8 all_nil (by decide +kernel)

def g57_9 : List (ℕ × List ℕ) := decodeGroup [0x1003008060fc0501c3e0, 0x1003008060fc0501c3d0, 0x140401c060fc03008010, 0x140401c060fc03008080, 0x140401c060fc03008090, 0x140401c060fc030080a0, 0x140301c060fc040080b0, 0x140301c060fc040080c0, 0x140301c060fc040080d0, 0x140301c060fc040080e0, 0x100301c060fc050080f0, 0x100301c060fc05008100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_9 : ∀ m ∈ g57_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_9 all_nil (by decide +kernel)

def g57_10 : List (ℕ × List ℕ) := decodeGroup [0x100301c060fc05008110, 0x100301c060fc05008120, 0x140201c060fc0400c1b0, 0x140201c060fc0400c1c0, 0x140201c060fc0400c1d0, 0x140201c060fc0400c1e0, 0x100201c060fc0500c1f0, 0x100201c060fc0500c200, 0x100201c060fc0500c210, 0x100201c060fc0500c220, 0xc0201c060fc050102b0, 0xc0201c060fc050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_10 : ∀ m ∈ g57_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_10 all_nil (by decide +kernel)

def g57_11 : List (ℕ × List ℕ) := decodeGroup [0xc0201c060fc050102d0, 0xc0201c060fc050102e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_11 : ∀ m ∈ g57_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_11 all_nil (by decide +kernel)

def g57 : List (ℕ × List ℕ) := decodeGroup [0x501003008070183f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57 : ∀ m ∈ g57, Dead 8 m.1 m.2 :=
  dead_group (g57_1 ++ (g57_2 ++ (g57_3 ++ (g57_4 ++ (g57_5 ++ (g57_6 ++ (g57_7 ++ (g57_8 ++ (g57_9 ++ (g57_10 ++ g57_11)))))))))) 6 8 g57 (all_append d57_1 (all_append d57_2 (all_append d57_3 (all_append d57_4 (all_append d57_5 (all_append d57_6 (all_append d57_7 (all_append d57_8 (all_append d57_9 (all_append d57_10 d57_11)))))))))) (by decide +kernel)

def g58_1 : List (ℕ × List ℕ) := decodeGroup [0x50100300807100421, 0x50100300807018421, 0x140400c0201c06100420, 0x50100300807018431, 0x140400c0201c06100430, 0x50100300806100411, 0x5010030080601c411, 0x140400c0201807100410, 0x5010030080601c431, 0x140400c0201807100430, 0x140400c0701aac2, 0x50100301c06102ac1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_1 : ∀ m ∈ g58_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_1 all_nil (by decide +kernel)

def g58_2 : List (ℕ × List ℕ) := decodeGroup [0x50100301c0600aac1, 0x140400c0701802102ac0, 0x50100301c06008fd1, 0x140400c0701802100fd0, 0x140400c0701aad2, 0x50100301c06102ad1, 0x50100301c0600aad1, 0x140400c0701802102ad0, 0x50100301c06009081, 0x140400c0701802101080, 0x50100201c0600eae1, 0x14040080701803102ae0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_2 : ∀ m ∈ g58_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_2 all_nil (by decide +kernel)

def g58_3 : List (ℕ × List ℕ) := decodeGroup [0x50100201c0600dad1, 0x14040080701803101ad0, 0x50100201c0600eaf1, 0x14040080701803102af0, 0x50100201c0600db81, 0x14040080701803101b80, 0x500c0201c06012b01, 0x14030080701804102b00, 0x500c0201c06012251, 0x14030080701804102250, 0x500c0201c06012b11, 0x14030080701804102b10]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_3 : ∀ m ∈ g58_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_3 all_nil (by decide +kernel)

def g58_4 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c06012301, 0x14030080701804102300, 0x400c0201c06016b21, 0x10030080701805102b20, 0x400c0201c060166d1, 0x100300807018051026d0, 0x400c0201c06016b31, 0x10030080701805102b30, 0x400c0201c06016781, 0x10030080701805102780, 0x501003008400183f1, 0x5010030084001c3f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_4 : ∀ m ∈ g58_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_4 all_nil (by decide +kernel)

def g58_5 : List (ℕ × List ℕ) := decodeGroup [0x140400c02100070183f0, 0x140400c0210007018400, 0x50100300840018411, 0x140400c0210007018410, 0x5010030084001c421, 0x140400c0210007018420, 0x140400c0710002018130, 0x50100301c40008141, 0x140400c0710002018140, 0x50100301c40008161, 0x140400c0710002018160, 0x140400c0710002018150]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_5 : ∀ m ∈ g58_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_5 all_nil (by decide +kernel)

def g58_6 : List (ℕ × List ℕ) := decodeGroup [0x50100201c4000c231, 0x14040080710003018230, 0x14040080710003018240, 0x14040080710003018260, 0x50100201c4000c251, 0x14040080710003018250, 0x140300807100040182f0, 0x14030080710004018300, 0x14030080710004018320, 0x14030080710004018310, 0x10030080710005018370, 0x10030080710005018380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_6 : ∀ m ∈ g58_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_6 all_nil (by decide +kernel)

def g58_7 : List (ℕ × List ℕ) := decodeGroup [0x100300807100050183a0, 0x10030080710005018390, 0x140400c061000201c170, 0x140400c061000201c180, 0x140400c061000201c1a0, 0x140400c061000201c190, 0x1404008061000301c270, 0x1404008061000301c280, 0x1404008061000301c2a0, 0x1404008061000301c290, 0x1403008061000401c330, 0x1403008061000401c340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_7 : ∀ m ∈ g58_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_7 all_nil (by decide +kernel)

def g58_8 : List (ℕ × List ℕ) := decodeGroup [0x1403008061000401c360, 0x1403008061000401c350, 0x1003008061000501c3b0, 0x1003008061000501c3c0, 0x1003008061000501c3e0, 0x1003008061000501c3d0, 0x140401c0610003008010, 0x140401c0610003008080, 0x140401c0610003008090, 0x140401c06100030080a0, 0x140301c06100040080b0, 0x140301c06100040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_8 : ∀ m ∈ g58_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_8 all_nil (by decide +kernel)

def g58_9 : List (ℕ × List ℕ) := decodeGroup [0x140301c06100040080d0, 0x140301c06100040080e0, 0x100301c06100050080f0, 0x100301c0610005008100, 0x100301c0610005008110, 0x100301c0610005008120, 0x140201c061000400c1b0, 0x140201c061000400c1c0, 0x140201c061000400c1d0, 0x140201c061000400c1e0, 0x100201c061000500c1f0, 0x100201c061000500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_9 : ∀ m ∈ g58_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_9 all_nil (by decide +kernel)

def g58_10 : List (ℕ × List ℕ) := decodeGroup [0x100201c061000500c210, 0x100201c061000500c220, 0xc0201c06100050102b0, 0xc0201c06100050102c0, 0xc0201c06100050102d0, 0xc0201c06100050102e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_10 : ∀ m ∈ g58_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_10 all_nil (by decide +kernel)

def g58 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018402]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58 : ∀ m ∈ g58, Dead 8 m.1 m.2 :=
  dead_group (g58_1 ++ (g58_2 ++ (g58_3 ++ (g58_4 ++ (g58_5 ++ (g58_6 ++ (g58_7 ++ (g58_8 ++ (g58_9 ++ g58_10))))))))) 6 8 g58 (all_append d58_1 (all_append d58_2 (all_append d58_3 (all_append d58_4 (all_append d58_5 (all_append d58_6 (all_append d58_7 (all_append d58_8 (all_append d58_9 d58_10))))))))) (by decide +kernel)

def g59_1 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018431, 0x140400c0201c06104430, 0x501003008071043f1, 0x501003008070183f1, 0x140400c0201c061043f0, 0x5010030080601c431, 0x140400c0201807104430, 0x50100300806104401, 0x5010030080601c401, 0x140400c0201807104400, 0x50100301c06008f41, 0x140400c0701802104f40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_1 : ∀ m ∈ g59_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_1 all_nil (by decide +kernel)

def g59_2 : List (ℕ × List ℕ) := decodeGroup [0x50100301c0600ab41, 0x140400c0701802106b40, 0x50100301c06009121, 0x140400c0701802105120, 0x50100301c0600ab51, 0x140400c0701802106b50, 0x50100201c0600da41, 0x14040080701803105a40, 0x50100201c0600eb61, 0x14040080701803106b60, 0x50100201c0600dc21, 0x14040080701803105c20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_2 : ∀ m ∈ g59_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_2 all_nil (by decide +kernel)

def g59_3 : List (ℕ × List ℕ) := decodeGroup [0x50100201c0600eb71, 0x14040080701803106b70, 0x500c0201c060121c1, 0x140300807018041061c0, 0x500c0201c06012b81, 0x14030080701804106b80, 0x500c0201c060123a1, 0x140300807018041063a0, 0x500c0201c06012b91, 0x14030080701804106b90, 0x400c0201c06016641, 0x10030080701805106640]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_3 : ∀ m ∈ g59_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_3 all_nil (by decide +kernel)

def g59_4 : List (ℕ × List ℕ) := decodeGroup [0x400c0201c06016ba1, 0x10030080701805106ba0, 0x400c0201c06016821, 0x10030080701805106820, 0x400c0201c06016bb1, 0x10030080701805106bb0, 0x5010030084101c3f1, 0x140400c02104070183f0, 0x50100300841018401, 0x140400c0210407018400, 0x140400c0210407018410, 0x50100300841018421]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_4 : ∀ m ∈ g59_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_4 all_nil (by decide +kernel)

def g59_5 : List (ℕ × List ℕ) := decodeGroup [0x5010030084101c421, 0x140400c0210407018420, 0x140400c0710402018130, 0x50100301c41008141, 0x140400c0710402018140, 0x50100301c41008161, 0x140400c0710402018160, 0x140400c0710402018150, 0x50100201c4100c231, 0x14040080710403018230, 0x14040080710403018240, 0x14040080710403018260]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_5 : ∀ m ∈ g59_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_5 all_nil (by decide +kernel)

def g59_6 : List (ℕ × List ℕ) := decodeGroup [0x50100201c4100c251, 0x14040080710403018250, 0x140300807104040182f0, 0x14030080710404018300, 0x14030080710404018320, 0x14030080710404018310, 0x10030080710405018370, 0x10030080710405018380, 0x100300807104050183a0, 0x10030080710405018390, 0x50100301841008171, 0x140400c061040201c170]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_6 : ∀ m ∈ g59_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_6 all_nil (by decide +kernel)

def g59_7 : List (ℕ × List ℕ) := decodeGroup [0x140400c061040201c180, 0x140400c061040201c1a0, 0x50100301841008191, 0x140400c061040201c190, 0x5010020184100c271, 0x1404008061040301c270, 0x1404008061040301c280, 0x1404008061040301c2a0, 0x5010020184100c291, 0x1404008061040301c290, 0x1403008061040401c330, 0x1403008061040401c340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_7 : ∀ m ∈ g59_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_7 all_nil (by decide +kernel)

def g59_8 : List (ℕ × List ℕ) := decodeGroup [0x1403008061040401c360, 0x1403008061040401c350, 0x1003008061040501c3b0, 0x1003008061040501c3c0, 0x1003008061040501c3e0, 0x1003008061040501c3d0, 0x140401c0610403008010, 0x140401c0610403008080, 0x140401c0610403008090, 0x140401c06104030080a0, 0x140301c06104040080b0, 0x140301c06104040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_8 : ∀ m ∈ g59_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_8 all_nil (by decide +kernel)

def g59_9 : List (ℕ × List ℕ) := decodeGroup [0x140301c06104040080d0, 0x140301c06104040080e0, 0x100301c06104050080f0, 0x100301c0610405008100, 0x100301c0610405008110, 0x100301c0610405008120, 0x140201c061040400c1b0, 0x140201c061040400c1c0, 0x140201c061040400c1d0, 0x140201c061040400c1e0, 0x100201c061040500c1f0, 0x100201c061040500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_9 : ∀ m ∈ g59_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_9 all_nil (by decide +kernel)

def g59_10 : List (ℕ × List ℕ) := decodeGroup [0x100201c061040500c210, 0x100201c061040500c220, 0xc0201c06104050102b0, 0xc0201c06104050102c0, 0xc0201c06104050102d0, 0xc0201c06104050102e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_10 : ∀ m ∈ g59_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_10 all_nil (by decide +kernel)

def g59 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018412]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59 : ∀ m ∈ g59, Dead 8 m.1 m.2 :=
  dead_group (g59_1 ++ (g59_2 ++ (g59_3 ++ (g59_4 ++ (g59_5 ++ (g59_6 ++ (g59_7 ++ (g59_8 ++ (g59_9 ++ g59_10))))))))) 6 8 g59 (all_append d59_1 (all_append d59_2 (all_append d59_3 (all_append d59_4 (all_append d59_5 (all_append d59_6 (all_append d59_7 (all_append d59_8 (all_append d59_9 d59_10))))))))) (by decide +kernel)

def g60_1 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018431, 0x140400c0201c06108430, 0x50100300807108401, 0x50100300807018401, 0x140400c0201c06108400, 0x5010030080601c431, 0x140400c0201807108430, 0x501003008061083f1, 0x5010030080601c3f1, 0x140400c02018071083f0, 0x50100301c06009061, 0x140400c0701802109060]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_1 : ∀ m ∈ g60_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_1 all_nil (by decide +kernel)

def g60_2 : List (ℕ × List ℕ) := decodeGroup [0x50100301c0600abc1, 0x140400c070180210abc0, 0x50100301c06008ff1, 0x140400c0701802108ff0, 0x50100301c0600abd1, 0x140400c070180210abd0, 0x50100201c0600db61, 0x14040080701803109b60, 0x50100201c0600ebe1, 0x1404008070180310abe0, 0x50100201c0600daf1, 0x14040080701803109af0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_2 : ∀ m ∈ g60_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_2 all_nil (by decide +kernel)

def g60_3 : List (ℕ × List ℕ) := decodeGroup [0x50100201c0600ebf1, 0x1404008070180310abf0, 0x500c0201c060122e1, 0x1403008070180410a2e0, 0x500c0201c06012c01, 0x1403008070180410ac00, 0x500c0201c06012271, 0x1403008070180410a270, 0x500c0201c06012c11, 0x1403008070180410ac10, 0x400c0201c06016761, 0x1003008070180510a760]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_3 : ∀ m ∈ g60_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_3 all_nil (by decide +kernel)

def g60_4 : List (ℕ × List ℕ) := decodeGroup [0x400c0201c06016c21, 0x1003008070180510ac20, 0x400c0201c060166f1, 0x1003008070180510a6f0, 0x400c0201c06016c31, 0x1003008070180510ac30, 0x501003008420183f1, 0x140400c02108070183f0, 0x5010030084201c401, 0x140400c0210807018400, 0x50100300842018411, 0x5010030084201c411]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_4 : ∀ m ∈ g60_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_4 all_nil (by decide +kernel)

def g60_5 : List (ℕ × List ℕ) := decodeGroup [0x140400c0210807018410, 0x140400c0210807018420, 0x50100301c42008131, 0x140400c0710802018130, 0x140400c0710802018140, 0x140400c0710802018160, 0x50100301c42008151, 0x140400c0710802018150, 0x14040080710803018230, 0x50100201c4200c241, 0x14040080710803018240, 0x50100201c4200c261]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_5 : ∀ m ∈ g60_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_5 all_nil (by decide +kernel)

def g60_6 : List (ℕ × List ℕ) := decodeGroup [0x14040080710803018260, 0x14040080710803018250, 0x500c0201c420102f1, 0x140300807108040182f0, 0x14030080710804018300, 0x14030080710804018320, 0x500c0201c42010311, 0x14030080710804018310, 0x400c0201c42014371, 0x10030080710805018370, 0x10030080710805018380, 0x100300807108050183a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_6 : ∀ m ∈ g60_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_6 all_nil (by decide +kernel)

def g60_7 : List (ℕ × List ℕ) := decodeGroup [0x400c0201c42014391, 0x10030080710805018390, 0x140400c061080201c170, 0x140400c061080201c180, 0x140400c061080201c1a0, 0x140400c061080201c190, 0x1404008061080301c270, 0x1404008061080301c280, 0x1404008061080301c2a0, 0x1404008061080301c290, 0x1403008061080401c330, 0x1403008061080401c340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_7 : ∀ m ∈ g60_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_7 all_nil (by decide +kernel)

def g60_8 : List (ℕ × List ℕ) := decodeGroup [0x1403008061080401c360, 0x1403008061080401c350, 0x1003008061080501c3b0, 0x1003008061080501c3c0, 0x1003008061080501c3e0, 0x1003008061080501c3d0, 0x140401c0610803008010, 0x140401c0610803008080, 0x140401c0610803008090, 0x140401c06108030080a0, 0x140301c06108040080b0, 0x140301c06108040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_8 : ∀ m ∈ g60_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_8 all_nil (by decide +kernel)

def g60_9 : List (ℕ × List ℕ) := decodeGroup [0x140301c06108040080d0, 0x140301c06108040080e0, 0x100301c06108050080f0, 0x100301c0610805008100, 0x100301c0610805008110, 0x100301c0610805008120, 0x140201c061080400c1b0, 0x140201c061080400c1c0, 0x140201c061080400c1d0, 0x140201c061080400c1e0, 0x100201c061080500c1f0, 0x100201c061080500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_9 : ∀ m ∈ g60_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_9 all_nil (by decide +kernel)

def g60_10 : List (ℕ × List ℕ) := decodeGroup [0x100201c061080500c210, 0x100201c061080500c220, 0xc0201c06108050102b0, 0xc0201c06108050102c0, 0xc0201c06108050102d0, 0xc0201c06108050102e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_10 : ∀ m ∈ g60_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_10 all_nil (by decide +kernel)

def g60 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018422]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60 : ∀ m ∈ g60, Dead 8 m.1 m.2 :=
  dead_group (g60_1 ++ (g60_2 ++ (g60_3 ++ (g60_4 ++ (g60_5 ++ (g60_6 ++ (g60_7 ++ (g60_8 ++ (g60_9 ++ g60_10))))))))) 6 8 g60 (all_append d60_1 (all_append d60_2 (all_append d60_3 (all_append d60_4 (all_append d60_5 (all_append d60_6 (all_append d60_7 (all_append d60_8 (all_append d60_9 d60_10))))))))) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rejectN : searchZ 9 rowsN = false :=
  search_of_run (g1 ++ (g2 ++ (g3 ++ (g4 ++ (g5 ++ (g6 ++ (g7 ++ (g8 ++ (g9 ++ (g10 ++ (g11 ++ (g12 ++ (g13 ++ (g14 ++ (g15 ++ (g16 ++ (g17 ++ (g18 ++ (g19 ++ (g20 ++ (g21 ++ (g22 ++ (g23 ++ (g24 ++ (g25 ++ (g26 ++ (g27 ++ (g28 ++ (g29 ++ (g30 ++ (g31 ++ (g32 ++ (g33 ++ (g34 ++ (g35 ++ (g36 ++ (g37 ++ (g38 ++ (g39 ++ (g40 ++ (g41 ++ (g42 ++ (g43 ++ (g44 ++ (g45 ++ (g46 ++ (g47 ++ (g48 ++ (g49 ++ (g50 ++ (g51 ++ (g52 ++ (g53 ++ (g54 ++ (g55 ++ (g56 ++ (g57 ++ (g58 ++ (g59 ++ g60))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 7 9 rowsN (all_append d1 (all_append d2 (all_append d3 (all_append d4 (all_append d5 (all_append d6 (all_append d7 (all_append d8 (all_append d9 (all_append d10 (all_append d11 (all_append d12 (all_append d13 (all_append d14 (all_append d15 (all_append d16 (all_append d17 (all_append d18 (all_append d19 (all_append d20 (all_append d21 (all_append d22 (all_append d23 (all_append d24 (all_append d25 (all_append d26 (all_append d27 (all_append d28 (all_append d29 (all_append d30 (all_append d31 (all_append d32 (all_append d33 (all_append d34 (all_append d35 (all_append d36 (all_append d37 (all_append d38 (all_append d39 (all_append d40 (all_append d41 (all_append d42 (all_append d43 (all_append d44 (all_append d45 (all_append d46 (all_append d47 (all_append d48 (all_append d49 (all_append d50 (all_append d51 (all_append d52 (all_append d53 (all_append d54 (all_append d55 (all_append d56 (all_append d57 (all_append d58 (all_append d59 d60))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)

theorem reject : search 9 rows = false :=
  search_of_fast 9 rows (by rw [rows_nat]; exact rejectN)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 256, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

def Below (w v : List Bool) : Prop :=
  w.length = v.length ∧ ∀ i, w.getD i false = true → v.getD i false = true

def plain (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

theorem below_snoc {w v : List Bool} (h : Below w v) {c e : Bool} (hc : c = true → e = true) :
    Below (w ++ [c]) (v ++ [e]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rcases Nat.lt_trichotomy i w.length with lt | eq | gt
  · rw [List.getD_append _ _ _ _ lt] at hi
    rw [List.getD_append _ _ _ _ (h.1 ▸ lt)]
    exact h.2 i hi
  · subst eq
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)] at hi
    rw [h.1, List.getD_append_right _ _ _ _ (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getD_cons_zero] at hi ⊢
    exact hc hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem below_step {w v : List Bool} (h : Below w v) (g : Gate) (hg : plain g) :
    Below (step w g) (step v g) := by
  apply below_snoc h
  rcases hg with e | e
  · rw [e]
    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    rintro all x ⟨j, hj, rfl⟩
    exact h.2 j (all _ ⟨j, hj, rfl⟩)
  · rw [e]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
    exact ⟨_, ⟨j, hj, rfl⟩, h.2 j hx⟩

theorem below_fold (gs : List Gate) (hg : ∀ g ∈ gs, plain g) :
    ∀ {w v : List Bool}, Below w v → Below (gs.foldl step w) (gs.foldl step v) := by
  induction gs with
  | nil => intro w v h; exact h
  | cons g gs ih =>
    intro w v h
    exact ih (fun t ht => hg t (List.mem_cons_of_mem _ ht)) (below_step h g (hg g List.mem_cons_self))

theorem below_inputs {n : ℕ} (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true) :
    Below (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases h : i < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h, dite_true, Option.getD_some] at hi ⊢
    exact hxy _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem eval_fold (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (gs.foldl step x).getD o false := rfl

theorem no_not {n : ℕ} (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, plain g)
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨gs, o⟩ (List.ofFn x) = true) : Circuit.eval ⟨gs, o⟩ (List.ofFn y) = true := by
  rw [eval_fold] at hx ⊢
  exact (below_fold gs hg (below_inputs x y hxy)).2 o hx

def reads (g : Gate) (w : List Bool) : Bool := (g.inputs.map fun i => w.getD i false).headD false

theorem reads_below (g : Gate) {w v : List Bool} (h : Below w v) (hr : reads g w = true) :
    reads g v = true := by
  unfold reads at hr ⊢
  cases hi : g.inputs with
  | nil => rw [hi] at hr; simp at hr
  | cons a rest =>
    rw [hi] at hr
    simp only [List.map_cons, List.headD_cons] at hr ⊢
    exact h.2 a hr

theorem one_drop {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x) = true)
    (hy : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn y) = false) :
    reads g (pre.foldl step (List.ofFn x)) = false ∧ reads g (pre.foldl step (List.ofFn y)) = true := by
  have early := below_fold pre hpre (below_inputs x y hxy)
  rw [eval_fold, List.foldl_append, List.foldl_cons] at hx hy
  have shape (w : List Bool) : step w g = w ++ [!reads g w] := by
    simp only [step, hg, GateOp.eval, reads]
  rw [shape] at hx hy
  cases rx : reads g (pre.foldl step (List.ofFn x)) <;>
    cases ry : reads g (pre.foldl step (List.ofFn y))
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !false) (e := !false) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)
  · exact ⟨rfl, rfl⟩
  · rw [reads_below g early rx] at ry
    exact absurd ry (by simp)
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !true) (e := !true) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)

theorem two_drops {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x1 x2 x3 x4 : Fin n → Bool)
    (h12 : ∀ j, x1 j = true → x2 j = true) (h23 : ∀ j, x2 j = true → x3 j = true)
    (h34 : ∀ j, x3 j = true → x4 j = true)
    (e1 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x1) = true)
    (e2 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x2) = false)
    (e3 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x3) = true)
    (e4 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x4) = false) : False := by
  have a := (one_drop pre post g o hg hpre hpost x1 x2 h12 e1 e2).2
  have b := (one_drop pre post g o hg hpre hpost x3 x4 h34 e3 e4).1
  rw [reads_below g (below_fold pre hpre (below_inputs x2 x3 h23)) a] at b
  exact absurd b (by simp)

theorem split_not (gs : List Gate) (hl : ∀ g ∈ gs, legal g) :
    (∀ g ∈ gs, plain g) ∨
    (binaryCost gs + 1 ≤ gs.length ∧ ∃ pre g post, gs = pre ++ g :: post ∧ g.op = GateOp.not ∧
      (∀ t ∈ pre, plain t) ∧ (∀ t ∈ post, plain t)) ∨
    binaryCost gs + 2 ≤ gs.length := by
  induction gs with
  | nil => exact .inl (by simp)
  | cons a t ih =>
    have cap : binaryCost t ≤ t.length := List.length_filter_le _ _
    rcases (hl a List.mem_cons_self).1 with op | op | op
    all_goals have ih := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inl op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inl op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inr op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inr op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inr (.inl ⟨by rw [cost, List.length_cons]; omega, [], a, t, rfl, op, by simp, h0⟩)
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))

def p1 : Fin 6 → Bool := fun j => Nat.testBit 9 j.val
theorem v1 : target p1 = true := by decide +kernel
def p2 : Fin 6 → Bool := fun j => Nat.testBit 13 j.val
theorem v2 : target p2 = false := by decide +kernel
def p3 : Fin 6 → Bool := fun j => Nat.testBit 31 j.val
theorem v3 : target p3 = true := by decide +kernel
def p4 : Fin 6 → Bool := fun j => Nat.testBit 63 j.val
theorem v4 : target p4 = false := by decide +kernel
theorem le12 : ∀ j, p1 j = true → p2 j = true := by decide
theorem le23 : ∀ j, p2 j = true → p3 j = true := by decide
theorem le34 : ∀ j, p3 j = true → p4 j = true := by decide

set_option maxHeartbeats 0 in
theorem lower (s : ℕ) : HasCircuitSize 6 target s → 12 ≤ s := by
  rintro ⟨⟨gs,o⟩, fits, size, computes⟩
  have low := bound_from_search rows rfl (by decide) reject sample_ok gs o fits computes
  have e1 := (computes p1).trans v1
  have e2 := (computes p2).trans v2
  have e3 := (computes p3).trans v3
  have e4 := (computes p4).trans v4
  change gs.length ≤ s at size
  rcases split_not gs fits with h0 | ⟨_, pre, g, post, eq, hg, hpre, hpost⟩ | h2
  · have e := no_not gs o h0 p1 p2 le12 e1
    exact (Bool.false_ne_true (e2.symm.trans e)).elim
  · exact (two_drops pre post g o hg hpre hpost p1 p2 p3 p4 le12 le23 le34
      (by simpa [eq] using e1) (by simpa [eq] using e2)
      (by simpa [eq] using e3) (by simpa [eq] using e4)).elim
  · omega

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [14, 5]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 13]⟩], 17⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 target 12 := by
  refine ⟨witness, by simp [FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end PEqualNP.Outside.V_meta_129192__k12

theorem PEqualNP.Outside.V_meta_129192__k12 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (219628877600575436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (219628877600575436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129192__k12.upper, PEqualNP.Outside.V_meta_129192__k12.lower⟩
