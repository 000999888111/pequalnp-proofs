import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130701__k13.Cofactor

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

section CanonicalLive

variable {α : Type} [DecidableEq α]

def safeLive (ops : α → α → Finset α) (g : α) : ℕ → Finset α → Finset α → Prop
  | 0, _, s => s = {g}
  | k + 1, seen, s => safeLive ops g k seen s ∨
      ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ seen ∧
        ∃ r : Finset α, s = insert a (insert b r) ∧
          safeLive ops g k (insert z seen) (insert z r)

def safeNext (ops : α → α → Finset α) (g : α) (k : ℕ) (seen s : Finset α) (z : α) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ z ∈ ops a b ∧ z ∉ seen ∧
    ∃ r : Finset α, s = insert a (insert b r) ∧ safeLive ops g k (insert z seen) (insert z r)

theorem safe_compress {ops : α → α → Finset α} {g : α} {k : ℕ} {available : Finset α}
    (h : build ops g k available) : ∃ s ⊆ available, safeLive ops g k available s := by
  induction k generalizing available with
  | zero => exact ⟨{g}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · by_cases known : z ∈ available
      · rw [Finset.insert_eq_of_mem known] at tail
        obtain ⟨s, hs, hrun⟩ := ih tail
        exact ⟨s, hs, Or.inl hrun⟩
      obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases hzmem : z ∈ t
      · let r := t.erase z
        have hr : r ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b r)
        refine ⟨s, Finset.insert_subset ha (Finset.insert_subset hb hr),
          Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz, known, r, rfl, ?_⟩⟩
        simpa [r, Finset.insert_erase hzmem] using hrun
      · have sub : t ⊆ available := fun u hu =>
          (Finset.mem_insert.mp (ht hu)).resolve_left (fun e => hzmem (e ▸ hu))
        have remove_unused {n : ℕ} {history : Finset α} {s : Finset α}
            (hh : safeLive ops g n history s) {smaller : Finset α} (hsm : smaller ⊆ history) :
            safeLive ops g n smaller s := by
          induction n generalizing history s smaller with
          | zero => exact hh
          | succ n inner =>
            rcases hh with skip | ⟨a, ha, b, hb, hab, z, hz, fresh, r, eq, tail⟩
            · exact Or.inl (inner skip hsm)
            have sub' : insert z smaller ⊆ insert z history := by
              intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw
              · simp
              · exact Finset.mem_insert_of_mem (hsm hw)
            exact Or.inr ⟨a, ha, b, hb, hab, z, hz, fun hm => fresh (hsm hm), r, eq, inner tail sub'⟩
        exact ⟨t, sub, Or.inl (remove_unused hrun (fun _ h => Finset.mem_insert_of_mem h))⟩

theorem safe_ordinary {ops : α → α → Finset α} {g : α} {k : ℕ} {seen s : Finset α}
    (sub : s ⊆ seen) (h : safeLive ops g k seen s) : live ops g k s := by
  induction k generalizing seen s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hnew, r, eq, tail⟩
    · exact Or.inl (ih sub skip)
    refine Or.inr ⟨a, ha, b, hb, hab, z, hz, fun hz => hnew (sub hz), r, eq, ih ?_ tail⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp
    · exact Finset.mem_insert_of_mem (sub (by simp [eq, hw]))

theorem first_safe {ops : α → α → Finset α} {g : α} {k : ℕ} {seen s : Finset α}
    (h : safeLive ops g (k + 1) seen s) : s = {g} ∨ ∃ z, safeNext ops g k seen s z := by
  induction k with
  | zero =>
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, hnew, r, eq, tail⟩
    · exact .inl h
    · exact .inr ⟨z, a, ha, b, hb, hab, hz, hnew, r, eq, tail⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hnew, r, eq, tail⟩
    · rcases ih skip with done | ⟨z, a, ha, b, hb, hab, hz, hnew, r, eq, tail⟩
      · exact .inl done
      · exact .inr ⟨z, a, ha, b, hb, hab, hz, hnew, r, eq, Or.inl tail⟩
    · exact .inr ⟨z, a, ha, b, hb, hab, hz, hnew, r, eq, tail⟩

theorem minimal_safe {ops : α → α → Finset α} {g : α} {k : ℕ} {seen s : Finset α}
    (priority : α → ℕ) (h : safeLive ops g (k + 1) seen s) : s = {g} ∨
      ∃ z, safeNext ops g k seen s z ∧ ∀ y, safeNext ops g k seen s y → priority z ≤ priority y := by
  classical
  rcases first_safe h with done | ⟨u, hu⟩
  · exact .inl done
  let feasible (m : ℕ) := ∃ w, safeNext ops g k seen s w ∧ priority w = m
  have exists_feasible : ∃ m, feasible m := ⟨priority u, u, hu, rfl⟩
  obtain ⟨z, hz, he⟩ := Nat.find_spec exists_feasible
  refine .inr ⟨z, hz, fun y hy => ?_⟩
  rw [he]
  exact Nat.find_min' exists_feasible ⟨y, hy, rfl⟩

theorem safe_swap {ops : α → α → Finset α} {g : α} {k : ℕ} {seen s r : Finset α} {a b z y : α}
    (sub : s ⊆ seen) (hab : a ≠ b)
    (hz : z ∈ ops a b) (fresh : z ∉ seen) (eq : s = insert a (insert b r))
    (second : ∃ u ∈ insert z r, ∃ v ∈ insert z r, u ≠ v ∧ u ≠ z ∧ v ≠ z ∧
      y ∈ ops u v ∧ y ∉ insert z seen ∧ ∃ r', insert z r = insert u (insert v r') ∧
        safeLive ops g k (insert y (insert z seen)) (insert y r')) :
    safeNext ops g (k + 1) seen s y := by
  obtain ⟨u, hu, v, hv, huv, hzu, hzv, hy, hf, r', hs, tail⟩ := second
  have hys : y ∉ seen := fun hw => hf (Finset.mem_insert_of_mem hw)
  have hyz : y ≠ z := fun h => hf (by simp [h])
  have hu' : u ∈ r := (Finset.mem_insert.mp hu).resolve_left hzu
  have hv' : v ∈ r := (Finset.mem_insert.mp hv).resolve_left hzv
  have hr : r ⊆ seen := fun w hw => sub (by simp [eq, hw])
  have hzr : z ∉ r := fun hz => fresh (hr hz)
  have hzr' : z ∈ r' := by
    have hin : z ∈ insert u (insert v r') := hs ▸ (Finset.mem_insert_self _ _)
    simpa [hzu.symm, hzv.symm] using hin
  let q := r'.erase z
  have hr' : r' = insert z q := (Finset.insert_erase hzr').symm
  have hmiddle : r = insert u (insert v q) := by
    have he := congrArg (fun t : Finset α => t.erase z) hs
    simpa [q, hzr, hzu, hzv, Finset.erase_insert_of_ne] using he
  have hs' : s = insert u (insert v (insert a (insert b q))) := by
    ext w
    simp only [eq, hmiddle, Finset.mem_insert]
    tauto
  refine ⟨u, by simp [eq, hu'], v, by simp [eq, hv'], huv, hy, hys,
    insert a (insert b q), hs', Or.inr ⟨a, by simp, b, by simp, hab, z, hz, ?_, insert y q, ?_, ?_⟩⟩
  · exact fun hm => (Finset.mem_insert.mp hm).elim (fun he => hyz he.symm) fresh
  · rw [Finset.insert_comm y a, Finset.insert_comm y b]
  · rwa [Finset.insert_comm z y seen, Finset.insert_comm z y q, ← hr']

end CanonicalLive

abbrev W := BitVec 128

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 64 := ((x >>> 64) ^^^ x).setWidth 64
def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 64) ++ (0 : BitVec 64)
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

def differs (i : Fin 64) (w : W) : Prop :=
  w.getLsbD (64+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 64+i.val < 128 := by omega
  have hi' : i.val < 128 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 64) :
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
  change (cuts ws)[j] = (BitVec.allOnes 64)[j]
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
    ∀ i : Fin 64, ¬ differs i b → differs i z →
      z.getLsbD i.val = Bool.xor (a.getLsbD i.val) flip := by
  have bounds (i : Fin 64) : (64 + i.val < 128) ∧ (i.val < 128) := by omega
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

def twist (i j : Fin 64) (s : Finset W) : Prop :=
  ∃ w ∈ s, differs i w ∧ differs j w ∧ w.getLsbD i.val ≠ w.getLsbD j.val ∧
    ∀ v ∈ s, v ≠ w → ¬differs i v ∧ ¬differs j v

theorem no_twist {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) {s : Finset W}
    (h : live basicOps g n s) (hc : s.card = n + 1) (i j : Fin 64) : ¬twist i j s := by
  have hd : ∀ t, differs t g := by rcases hg with rfl | rfl <;> simp only [differs] <;> decide +kernel
  have di := hd i
  have dj := hd j
  induction n generalizing s with
  | zero =>
    change s = {g} at h
    subst s
    rintro ⟨w, hw, _, _, bad, _⟩
    rw [Finset.mem_singleton.mp hw] at bad
    have stable : ∀ p q : Fin 64, g.getLsbD p.val = g.getLsbD q.val := by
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

def agree (w : W) (other : BitVec 64) : Bool :=
  let unique := sep w &&& ~~~other
  let chosen := unique &&& w.setWidth 64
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
  have unique (i : Fin 64) : (sep w &&& ~~~cuts rest).getLsbD i.val = true ↔
      differs i w ∧ ∀ u ∈ rest, ¬differs i u := by
    have hx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    have hs : (sep w).getLsbD i.val = true ↔ differs i w := by
      simp [sep, i.isLt, differs, Nat.add_comm, hx]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and,
      Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true (b := (cuts rest).getLsbD i.val),
      cuts_spec, hs, not_exists, not_and]
  have hnt := no_twist hg n h ((List.toFinset_card_of_nodup hn).trans hc)
  let u := sep w &&& ~~~cuts rest
  let selected := u &&& w.setWidth 64
  change (selected == 0 || selected == u) = true
  by_contra! no
  have hn' : (selected == 0 || selected == u) = false := Bool.eq_false_iff.mpr no
  have nz : selected ≠ 0 := by simpa using (Bool.or_eq_false_iff.mp hn').1
  have nu : selected ≠ u := by simpa using (Bool.or_eq_false_iff.mp hn').2
  have getDiff {a b : BitVec 64} (hne : a ≠ b) : ∃ i : Fin 64, a.getLsbD i.val ≠ b.getLsbD i.val := by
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

def priority : List W → ℕ
  | [] => 0
  | w :: _ => w.toNat

def inOrder (p : ℕ) (a b w : W) : Bool :=
  decide (p ≤ w.toNat) || (a.toNat == p || b.toNat == p)

def Prior (g : W) (k p : ℕ) (seen s : Finset W) : Prop := p = 0 ∨
  ∃ prev start a b z r, p = z.toNat ∧ seen = insert z prev ∧ s = insert z r ∧
    start ⊆ prev ∧ a ≠ b ∧ z ∈ basicOps a b ∧ z ∉ prev ∧
    start = insert a (insert b r) ∧
    ∀ y, safeNext basicOps g k prev start y → z.toNat ≤ y.toNat

theorem allowed_order {g : W} {k p : ℕ} {seen s : Finset W} {a b z : W}
    (hprior : Prior g (k + 1) p seen s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hz : z ∈ basicOps a b) (fresh : z ∉ seen) {kept : Finset W}
    (eq : s = insert a (insert b kept))
    (tail : safeLive basicOps g k (insert z seen) (insert z kept)) : inOrder p a b z = true := by
  rcases hprior with h0 | ⟨prev, start, aa, bb, prevOut, r, hp, hseen, hs, sub,
    hab', hop, hnew, hstart, minimal⟩
  · simp [inOrder, h0]
  subst p seen
  rw [hs] at ha hb eq
  by_cases ea : a = prevOut
  · simp [inOrder, ea]
  by_cases eb : b = prevOut
  · simp [inOrder, eb]
  have smaller := minimal z (safe_swap sub hab' hop hnew hstart
    ⟨a, ha, b, hb, hab, ea, eb, hz, fresh, kept, eq, tail⟩)
  simp [inOrder, smaller]

def tryOut (p : ℕ) (next : ℕ → List W → Bool) (a b w : W)
    (extra : ℕ) (kept : List W) : Bool :=
  !(w == a || w == b) && inOrder p a b w && next extra (w :: kept)

def dispatch (p extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && tryOut p next a b w extra (r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && tryOut p next a b w (extra - 1) (a :: r)) ||
                       ((v ||| sep b == -1) && tryOut p next a b w (extra - 1) (b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && tryOut p next a b w (extra - 2) (a :: b :: r))

def optimized : ℕ → ℕ → ℕ → List W → Bool
  | 0, _, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, p, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    ((if extra = 0 ∧ 3 < k + 1 then consistent ws else true) &&
      (pairs ws).any (fun (a, b, r) => dispatch p extra (fun e l => optimized k (priority l) e l) a b r))

theorem dispatch_complete {k p extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (fresh : z ∉ a :: b :: r) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ordered : inOrder p a b z = true) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch p extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  have ha : (z == a) = false := by simp [show z ≠ a from fun h => fresh (by simp [h])]
  have hb : (z == b) = false := by simp [show z ≠ b from fun h => fresh (by simp [h])]
  simp only [tryOut, ha, hb, ordered, Bool.or_false, Bool.not_false, Bool.true_and]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (p extra : ℕ)
    (hn : ws.Nodup) (room : extra + ws.length = n + 1) {seen : Finset W} (sub : ws.toFinset ⊆ seen)
    (h : safeLive basicOps g n seen ws.toFinset) (hpast : Prior g n p seen ws.toFinset) :
    optimized n p extra ws = true := by
  induction n generalizing ws p extra seen with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases minimal_safe BitVec.toNat h with done | ⟨z, step, minimal⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · rcases step with ⟨a, ha, b, hb, hab, hz, hfresh, needed, hs, tail⟩
      have hout : z ∉ ws.toFinset := fun hm => hfresh (sub hm)
      have ordered := allowed_order hpast ha hb hab hz hfresh hs tail
      obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      let cont := fun e l => optimized k (priority l) e l
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b)
          (ho : inOrder p a b z = true) : dispatch p extra cont a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have eqKept : (z :: kept).toFinset = insert z needed := by simp [hfin]
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have sub' : (z :: kept).toFinset ⊆ insert z seen := by
          rw [eqKept]
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · simp
          · exact Finset.mem_insert_of_mem (sub (by simp [hset, hu]))
        have hs' : safeLive basicOps g k (insert z seen) (z :: kept).toFinset := eqKept.symm ▸ tail
        have hl := safe_ordinary sub' hs'
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        have fresh : z ∉ a :: b :: r := by
          intro hmem
          apply hout
          exact List.mem_toFinset.mpr (perm.mem_iff.mpr hmem)
        apply dispatch_complete (k := k) (extra := extra) cont hop fresh hk (by omega) (by omega) (cuts_full hg hl) ho
        apply ih _ _ _ hnd (by simp; omega) sub' hs'
        exact .inr ⟨seen, ws.toFinset, _, _, z, needed, rfl, rfl, eqKept, sub,
          hab, hz, hfresh, hs, minimal⟩
      have hguard : (if extra = 0 ∧ 3 < k + 1 then consistent ws else true) = true := by
        split
        next hh => exact consistent_live hg (k + 1) ws hn (by omega) (safe_ordinary sub h)
        next => rfl
      simp only [optimized, hguard, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz ordered⟩
      · have he : inOrder p b a z = inOrder p a b z := by simp [inOrder, Bool.or_comm]
        exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm])
          (ops_swap a b ▸ hz) (he.trans ordered)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n 0 (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := safe_compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hp : ws.toFinset ⊆ inputs.toFinset := eq.symm ▸ hs
  have hs' : safeLive basicOps g n inputs.toFinset ws.toFinset := eq.symm ▸ hl
  have hl' := safe_ordinary hp hs'
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws 0 _ hnd (by omega : n+1-ws.length+ws.length=n+1) hp hs' (.inl rfl)]⟩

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
  · change reachable av (BitVec.allOnes 128 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 128)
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

private def bit (k : Fin 128) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 128) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 128) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#128)[k.val] = false; simp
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

def sepN (P x : ℕ) : ℕ := Nat.mod (Nat.xor (Nat.shiftRight x 64) x) P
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
def priorityZ : List Z → ℕ
  | [] => 0
  | w :: _ => w.1

def orderZ (p : ℕ) (a b : Z) (w : ℕ) : Bool :=
  bor (Nat.ble p w) (bor (Nat.beq a.1 p) (Nat.beq b.1 p))

def tryOutZ (p : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (w sw e : ℕ) (kept : List Z) : Bool :=
  Bool.rec (motive := fun _ => Bool) (band (orderZ p a b w) (next e ((w, sw) :: kept))) false (bor (Nat.beq w a.1) (Nat.beq w b.1))

def tryZ (P M p extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) (w : ℕ) : Bool :=
  st (sepN P w) fun sw => st (Nat.lor sw base) fun v =>
    bor (band (Nat.beq v M) (tryOutZ p next a b w sw extra (r)))
      (bor (band (bnot (Nat.beq extra 0)) (st (Nat.sub extra 1) fun e =>
              bor (band (Nat.beq (Nat.lor v a.2) M) (tryOutZ p next a b w sw e (a :: r)))
                  (band (Nat.beq (Nat.lor v b.2) M) (tryOutZ p next a b w sw e (b :: r)))))
           (band (Nat.ble 2 extra) (band (Nat.beq (Nat.lor (Nat.lor v a.2) b.2) M)
              (st (Nat.sub extra 2) fun e => tryOutZ p next a b w sw e (a :: b :: r)))))
def tryR (P M p extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) : Bool :=
  st (sepN P w) fun sw => st (Nat.lor sw base) fun v =>
    bor (band (Nat.beq v M) (mkR pre t fun r => tryOutZ p next a b w sw extra (r)))
      (bor (band (bnot (Nat.beq extra 0)) (st (Nat.sub extra 1) fun e =>
              bor (band (Nat.beq (Nat.lor v a.2) M) (mkR pre t fun r => tryOutZ p next a b w sw e (a :: r)))
                  (band (Nat.beq (Nat.lor v b.2) M) (mkR pre t fun r => tryOutZ p next a b w sw e (b :: r)))))
           (band (Nat.ble 2 extra) (band (Nat.beq (Nat.lor (Nat.lor v a.2) b.2) M)
              (st (Nat.sub extra 2) fun e => mkR pre t fun r => tryOutZ p next a b w sw e (a :: b :: r)))))
def dispB (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryZ P M p extra next base a b r))
    (bor (st (Nat.lor a.1 b.1) (tryZ P M p extra next base a b r))
      (bor (st (Nat.land a.1 (Nat.sub F b.1)) (tryZ P M p extra next base a b r))
           (st (Nat.land b.1 (Nat.sub F a.1)) (tryZ P M p extra next base a b r))))
def dispR (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryR P M p extra next base a b pre t))
    (bor (st (Nat.lor a.1 b.1) (tryR P M p extra next base a b pre t))
      (bor (st (Nat.land a.1 (Nat.sub F b.1)) (tryR P M p extra next base a b pre t))
           (st (Nat.land b.1 (Nat.sub F a.1)) (tryR P M p extra next base a b pre t))))
def dispH (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  Bool.rec (motive := fun _ => Bool) (dispR P M F p extra next a b base pre t)
    (mkR pre t fun r => dispB P M F p extra next base a b r) (Nat.ble 2 extra)
def dispZ (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (r : List Z) : Bool :=
  st (cutsZ r) fun base => dispB P M F p extra next base a b r
def dispHf (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  dispH P M F p extra next a b base pre t
def try0d (p : ℕ) (nx : List Z → Bool) (a b : Z) (w sw : ℕ) (r : List Z) : Bool := tryOutZ p (fun _ => nx) a b w sw 0 r
def try0e (p : ℕ) (nx : List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (w sw : ℕ) : Bool := mkR pre t (try0d p nx a b w sw)
def try0c (P p : ℕ) (nx : List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) : Bool :=
  st (sepN P w) (try0e p nx a b pre t w)
def disp0 (P M F p : ℕ) (nx : List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (st (Nat.land b.1 (Nat.sub F a.1)) (try0c P p nx a b pre t))
          (Nat.beq (Nat.lor (sepN P (Nat.land b.1 (Nat.sub F a.1))) base) M))
        true
        (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 (Nat.sub F b.1)) (try0c P p nx a b pre t))
          (Nat.beq (Nat.lor (sepN P (Nat.land a.1 (Nat.sub F b.1))) base) M)))
      true
      (Bool.rec (motive := fun _ => Bool) false (st (Nat.lor a.1 b.1) (try0c P p nx a b pre t))
        (Nat.beq (Nat.lor (sepN P (Nat.lor a.1 b.1)) base) M)))
    true
    (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 b.1) (try0c P p nx a b pre t))
      (Nat.beq (Nat.lor (sepN P (Nat.land a.1 b.1)) base) M))
def fastK (P M F p : ℕ) (nx : List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool := loopA (disp0 P M F p nx) ts [] 0
def genK (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool :=
  loopA (dispHf P M F p extra next) ts [] 0
def agreeZ (M : ℕ) (w : Z) (other : ℕ) : Bool :=
  st (Nat.land w.2 (Nat.sub M other)) fun unique =>
    st (Nat.land unique w.1) fun chosen => bor (Nat.beq chosen 0) (Nat.beq chosen unique)

def agreeLoop (M : ℕ) (ts : List Z3) (pre : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun (w, rest) _ ih cp => band (agreeZ M w (Nat.lor cp rest))
      (st (Nat.lor cp w.2) ih)) ts pre

def consistentZ (M : ℕ) (zs : List Z) : Bool := sufK zs (fun ts _ => agreeLoop M ts 0)

def zeroK (P M F j p : ℕ) (nx : List Z → Bool) (ts : List Z3) (c : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (band (agreeLoop M ts 0) (fastK P M F p nx ts c))
    (fastK P M F p nx ts c) (Nat.ble j 2)

def optimizedZ (P M F G k : ℕ) : ℕ → ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List Z → Bool) (fun _ _ zs => isGoalZ G M zs)
    (fun j ih p extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (sufK zs (genK P M F p extra (fun e l => ih (priorityZ l) e l)))
        (sufK zs (zeroK P M F j p (fun l => ih (priorityZ l) 0 l)))
        (Nat.beq extra 0))
      true (isGoalZ G M zs)) k
def zipK (P : ℕ) (ws : List ℕ) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun w _ ih k => st w fun w' => st (sepN P w') fun s => ih (fun r => k ((w', s) :: r))) ws
def searchZ (n : ℕ) (inputs : List ℕ) : Bool :=
  st (Nat.pow 2 64) fun P => st (Nat.sub P 1) fun M => st (Nat.sub (Nat.pow 2 128) 1) fun F => st (Nat.mul M P) fun G =>
    zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => optimizedZ P M F G n 0 e s)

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

theorem tryR_eq (P M p extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) :
    tryR P M p extra next base a b pre t w = tryZ P M p extra next base a b (pre.reverse ++ t.map Prod.fst) w := by
  unfold tryR tryZ
  simp only [mkR_eq]

theorem dispR_eq (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    dispR P M F p extra next a b base pre t = dispB P M F p extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold dispR dispB
  simp only [st_eq, tryR_eq]

theorem dispH_eq (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    dispH P M F p extra next a b base pre t = dispB P M F p extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold dispH
  cases Nat.ble 2 extra with
  | false => exact dispR_eq P M F p extra next a b base pre t
  | true => exact mkR_eq pre t _

theorem tryZ_zero (P M p : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) (w : ℕ) :
    tryZ P M p 0 next base a b r w = (Nat.beq (Nat.lor (sepN P w) base) M && tryOutZ p next a b w (sepN P w) 0 r) := by
  unfold tryZ
  simp only [st_eq, bor_eq, band_eq, bnot_eq]
  simp [show Nat.ble 2 0 = false from rfl]

theorem disp0_eq (P M F p : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) :
    disp0 P M F p (next 0) a b pre t base = dispB P M F p 0 next base a b (pre.reverse ++ t.map Prod.fst) := by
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

theorem optimizedZ_succ (P M F G k p extra : ℕ) (zs : List Z) :
    optimizedZ P M F G (k + 1) p extra zs =
      (isGoalZ G M zs || ((if extra = 0 ∧ 3 < k + 1 then consistentZ M zs else true) &&
        (pairs zs).any (fun q => dispZ P M F p extra (fun e l => optimizedZ P M F G k (priorityZ l) e l) q.1 q.2.1 q.2.2))) := by
  show Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F p extra (fun e l => optimizedZ P M F G k (priorityZ l) e l)))
        (sufK zs (zeroK P M F k p (fun l => optimizedZ P M F G k (priorityZ l) 0 l))) (Nat.beq extra 0))
      true (isGoalZ G M zs) = _
  rw [rec_or]
  congr 1
  cases he : Nat.beq extra 0 with
  | true =>
    have e0 : extra = 0 := Nat.eq_of_beq_eq_true he
    subst e0
    show sufK zs (zeroK P M F k p (fun l => optimizedZ P M F G k (priorityZ l) 0 l)) = _
    have h := loopA_eq (disp0 P M F p (fun l => optimizedZ P M F G k (priorityZ l) 0 l))
      (fun a b base r => dispB P M F p 0 (fun e l => optimizedZ P M F G k (priorityZ l) e l) base a b r)
      (fun a b pre t base => disp0_eq P M F p (fun e l => optimizedZ P M F G k (priorityZ l) e l) a b pre t base) zs []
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
    show sufK zs (genK P M F p extra (fun e l => optimizedZ P M F G k (priorityZ l) e l)) = _
    rw [sufK_eq]
    have h := loopA_eq (dispHf P M F p extra (fun e l => optimizedZ P M F G k (priorityZ l) e l))
      (fun a b base r => dispB P M F p extra (fun e l => optimizedZ P M F G k (priorityZ l) e l) base a b r)
      (fun a b pre t base => dispH_eq P M F p extra _ a b base pre t) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    show loopA (dispHf P M F p extra (fun e l => optimizedZ P M F G k (priorityZ l) e l)) (triples zs) [] 0 = _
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

theorem sepN_enc (w : W) : sepN (2 ^ 64) w.toNat = (sep w).toNat := by
  show ((w.toNat >>> 64) ^^^ w.toNat) % 2 ^ 64 = _
  rw [Nat.xor_mod_two_pow]
  simp [sep]

theorem cutsZ_enc (ws : List W) : cutsZ (ws.map enc) = (cuts ws).toNat := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    show Nat.lor (sep w).toNat (cutsZ (t.map enc)) = _
    rw [ih]; simp [cuts]

theorem agreeZ_enc (w : W) (r : List W) :
    agreeZ (2 ^ 64 - 1) (enc w) (cutsZ (r.map enc)) = agree w (cuts r) := by
  have hc := cutsZ_enc r
  have hn : Nat.sub (2 ^ 64 - 1) (cuts r).toNat = (~~~cuts r).toNat := by simp
  rw [hc]
  unfold agreeZ agree
  simp only [st_eq, bor_eq, enc, hn]
  have hu : Nat.land (sep w).toNat (~~~cuts r).toNat = (sep w &&& ~~~cuts r).toNat := by simp
  rw [hu]
  have he (u : BitVec 64) : Nat.land u.toNat w.toNat = (u &&& w.setWidth 64).toNat := by
    have hm : (u.toNat &&& w.toNat) % 2 ^ 64 = (u.toNat % 2 ^ 64) &&& (w.toNat % 2 ^ 64) :=
      Nat.and_mod_two_pow
    simp only [Nat.mod_eq_of_lt u.isLt, BitVec.toNat_and, BitVec.toNat_setWidth] at hm ⊢
    rw [← hm]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.and_le_left ..) u.isLt)).symm
  rw [he]
  have cmp (a b : BitVec 64) : Nat.beq a.toNat b.toNat = (a == b) := by
    rw [Bool.eq_iff_iff]
    simp [← BitVec.toNat_inj]
  rw [show (0 : ℕ) = (0 : BitVec 64).toNat from rfl, cmp, cmp]

theorem consistentZ_enc (ws : List W) : consistentZ (2 ^ 64 - 1) (ws.map enc) = consistent ws := by
  unfold consistentZ consistent
  rw [sufK_eq, show (0 : ℕ) = cutsZ [] from rfl, agreeLoop_eq]
  simp only [singles_map, List.all_map, Function.comp_def, List.reverse_nil, List.nil_append]
  apply congrArg (fun f => List.all (singles ws) f)
  funext p
  rcases p with ⟨a, r⟩
  exact agreeZ_enc a r

theorem beq_full (x : BitVec 64) : Nat.beq x.toNat (2 ^ 64 - 1) = (x == -1) := by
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

theorem orderZ_enc (p : ℕ) (a b w : W) :
    orderZ p (enc a) (enc b) w.toNat = inOrder p a b w := by
  have le : Nat.ble p w.toNat = decide (p ≤ w.toNat) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact Iff.of_eq Nat.ble_eq
  unfold orderZ inOrder enc
  simp only [bor_eq, le]
  rfl

theorem tryZ_enc (p extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b w : W) (r : List W) :
    tryZ (2 ^ 64) (2 ^ 64 - 1) p extra nextN (cuts r).toNat (enc a) (enc b) (r.map enc) w.toNat =
      (((sep w ||| cuts r == -1) && tryOut p next a b w extra (r)) ||
      ((extra != 0) && (((sep w ||| cuts r ||| sep a == -1) && tryOut p next a b w (extra - 1) (a :: r)) ||
                         ((sep w ||| cuts r ||| sep b == -1) && tryOut p next a b w (extra - 1) (b :: r)))) ||
      ((extra ≥ 2) && (sep w ||| cuts r ||| sep a ||| sep b == -1) && tryOut p next a b w (extra - 2) (a :: b :: r))) := by
  have e1 : ((w.toNat, (sep w).toNat) :: r.map enc) = (w :: r).map enc := rfl
  have e2 : ((w.toNat, (sep w).toNat) :: enc a :: r.map enc) = (w :: a :: r).map enc := rfl
  have e3 : ((w.toNat, (sep w).toNat) :: enc b :: r.map enc) = (w :: b :: r).map enc := rfl
  have e4 : ((w.toNat, (sep w).toNat) :: enc a :: enc b :: r.map enc) = (w :: a :: b :: r).map enc := rfl
  have o1 : Nat.lor (sep w).toNat (cuts r).toNat = (sep w ||| cuts r).toNat := by simp
  have o2 : Nat.lor (sep w ||| cuts r).toNat (enc a).2 = (sep w ||| cuts r ||| sep a).toNat := by simp [enc]
  have o3 : Nat.lor (sep w ||| cuts r).toNat (enc b).2 = (sep w ||| cuts r ||| sep b).toNat := by simp [enc]
  have o4 : Nat.lor (sep w ||| cuts r ||| sep a).toNat (enc b).2 = (sep w ||| cuts r ||| sep a ||| sep b).toNat := by simp [enc]
  unfold tryZ tryOutZ tryOut
  simp only [st_eq, bor_eq, band_eq, bnot_eq, sameZ_enc, orderZ_enc]
  have red (x y : Bool) : Bool.rec (motive := fun _ => Bool) x false y = (!y && x) := by cases y <;> rfl
  simp only [red]
  rw [sepN_enc, o1, o2, o3, o4, e1, e2, e3, e4, hn, hn, hn, hn, beq_full, beq_full, beq_full, beq_full]
  have hb : ∀ m : ℕ, Nat.beq (m + 1) 0 = false := fun _ => rfl
  have hl1 : Nat.ble 2 1 = false := rfl
  have hl2 : ∀ m : ℕ, Nat.ble 2 (m + 1 + 1) = true := fun m => by simp [Nat.ble_eq]
  cases extra with
  | zero => simp [Bool.and_assoc, show Nat.ble 2 0 = false from rfl]
  | succ m => cases m <;> simp [hb, hl1, hl2, Bool.or_assoc, Bool.and_assoc]

theorem dispZ_enc (p extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b : W) (r : List W) :
    dispZ (2 ^ 64) (2 ^ 64 - 1) (2 ^ 128 - 1) p extra nextN (enc a) (enc b) (r.map enc) = dispatch p extra next a b r := by
  have a1 : Nat.land (enc a).1 (enc b).1 = (a &&& b).toNat := by simp [enc]
  have a2 : Nat.lor (enc a).1 (enc b).1 = (a ||| b).toNat := by simp [enc]
  have a3 : Nat.land (enc a).1 (Nat.sub (2 ^ 128 - 1) (enc b).1) = (a &&& ~~~b).toNat := by simp [enc]
  have a4 : Nat.land (enc b).1 (Nat.sub (2 ^ 128 - 1) (enc a).1) = (b &&& ~~~a).toNat := by simp [enc]
  unfold dispZ dispB
  simp only [st_eq, bor_eq]
  rw [cutsZ_enc, a1, a2, a3, a4, tryZ_enc p extra nextN next hn, tryZ_enc p extra nextN next hn,
    tryZ_enc p extra nextN next hn, tryZ_enc p extra nextN next hn]
  simp [dispatch, ops, Bool.or_assoc, BitVec.or_comm]

theorem priorityZ_enc (ws : List W) : priorityZ (ws.map enc) = priority ws := by
  cases ws <;> rfl

theorem optimizedZ_enc (k : ℕ) : ∀ (p extra : ℕ) (ws : List W),
    optimizedZ (2 ^ 64) (2 ^ 64 - 1) (2 ^ 128 - 1) goal.toNat k p extra (ws.map enc) = optimized k p extra ws := by
  have gm : (2 ^ 64 - 1 : ℕ) = (~~~goal).toNat := by decide +kernel
  induction k with
  | zero =>
    intro p extra ws
    show isGoalZ goal.toNat (2 ^ 64 - 1) (ws.map enc) = _
    rw [gm, isGoalZ_enc]; simp [optimized]
  | succ k ih =>
    intro p extra ws
    rw [optimizedZ_succ, gm, isGoalZ_enc, pairs_map, List.any_map, ← gm]
    simp only [optimized, consistentZ_enc]
    congr 1
    congr 1
    apply congrArg (fun f => List.any (pairs ws) f)
    funext entry
    obtain ⟨a, b, r⟩ := entry
    let nextN := fun e l => optimizedZ (2 ^ 64) (2 ^ 64 - 1) (2 ^ 128 - 1) goal.toNat k (priorityZ l) e l
    let next := fun e l => optimized k (priority l) e l
    have hcon : ∀ e l, nextN e (l.map enc) = next e l := by
      intro e l
      show optimizedZ (2 ^ 64) (2 ^ 64 - 1) (2 ^ 128 - 1) goal.toNat k (priorityZ (l.map enc)) e (l.map enc) =
        optimized k (priority l) e l
      rw [priorityZ_enc]
      exact ih (priority l) e l
    simpa [nextN, next] using dispZ_enc p extra nextN next hcon a b r

theorem zipK_eq (P : ℕ) (ws : List ℕ) (k : List Z → Bool) :
    zipK P ws k = k (ws.map fun w => (w, sepN P w)) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w t ih =>
    show st w (fun w' => st (sepN P w') fun s => zipK P t (fun r => k ((w', s) :: r))) = _
    rw [st_eq, st_eq, ih]; rfl

theorem searchZ_enc (n : ℕ) (inputs : List W) : searchZ n (inputs.map BitVec.toNat) = search n inputs := by
  have gm : (Nat.mul (Nat.sub (Nat.pow 2 64) 1) (Nat.pow 2 64)) = goal.toNat := by decide +kernel
  have hz : ((inputs.map BitVec.toNat).map fun w => (w, sepN (2 ^ 64) w)) = inputs.map enc := by
    rw [List.map_map]; apply List.map_congr_left; intro w _
    show (w.toNat, sepN (2 ^ 64) w.toNat) = enc w
    rw [sepN_enc]; rfl
  unfold searchZ search
  simp only [st_eq]
  rw [zipK_eq, gm]
  show ((List.map (fun w => (w, sepN (2 ^ 64) w)) (List.map BitVec.toNat inputs)).sublists.any _) = _
  rw [hz, List.sublists_map, List.any_map]
  apply congrArg (fun f => List.any inputs.sublists f)
  funext s
  simp only [Function.comp, forceL_eq, List.length_map, cutsZ_enc]
  rw [show Nat.sub (Nat.pow 2 64) 1 = 2 ^ 64 - 1 from rfl, show Nat.sub (Nat.pow 2 128) 1 = 2 ^ 128 - 1 from rfl,
    show Nat.pow 2 64 = 2 ^ 64 from rfl, beq_full, optimizedZ_enc, Bool.and_assoc]

theorem search_of_fast (n : ℕ) (inputs : List W) (h : searchZ n (inputs.map BitVec.toNat) = false) :
    search n inputs = false := by
  rw [← searchZ_enc]; exact h

def cP : ℕ := Nat.pow 2 64
def cM : ℕ := Nat.sub cP 1
def cF : ℕ := Nat.sub (Nat.pow 2 128) 1
def cG : ℕ := Nat.mul cM cP

def eqL (x y : List Z) : Bool :=
  List.rec (motive := fun _ => List Z → Bool)
    (fun y => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) y)
    (fun a _ ih y => List.rec (motive := fun _ => Bool) false
      (fun b t _ => band (Nat.beq a.1 b.1) (band (Nat.beq a.2 b.2) (ih t))) y) x y
def lookup (e : ℕ) (zs : List Z) (memo : List (ℕ × List Z)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => bor (band (Nat.beq m.1 e) (eqL m.2 zs)) ih) memo
def optimizedM (P M F G : ℕ) (memo : List (ℕ × List Z)) (cut k : ℕ) : ℕ → ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List Z → Bool) (fun _ _ zs => isGoalZ G M zs)
    (fun j ih p extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (sufK zs (genK P M F p extra (fun e l => ih (priorityZ l) e l)))
          (sufK zs (zeroK P M F j p (fun l => ih (priorityZ l) 0 l)))
          (Nat.beq extra 0))
        true (isGoalZ G M zs))
      false (band (Nat.beq j cut) (band (Nat.beq p (priorityZ zs)) (lookup extra zs memo)))) k
def zipMemo (P : ℕ) (mw : List (ℕ × List ℕ)) : (List (ℕ × List Z) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (ℕ × List Z) → Bool) → Bool) (fun k => k [])
    (fun m _ ih k => st m.1 fun e => zipK P m.2 fun zs => ih (fun r => k ((e, zs) :: r))) mw
def anyRec (f : ℕ × List Z → Bool) (l : List (ℕ × List Z)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => bor (f m) ih) l
def runG (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ)) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    zipMemo P mw fun memo => zipMemo P group fun grp =>
      anyRec (fun m => optimizedM P M F G memo cut k (priorityZ m.2) m.1 m.2) grp
def runS (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    zipMemo P mw fun memo => zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => optimizedM P M F G memo cut n 0 e s)
def zl (ws : List ℕ) : List Z := ws.map fun w => (w, sepN cP w)
def Dead (k e : ℕ) (ws : List ℕ) : Prop := optimizedZ cP cM cF cG k (priorityZ (zl ws)) e (zl ws) = false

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
    (hm : ∀ m ∈ memo, optimizedZ P M F G (cut + 1) (priorityZ m.2) m.1 m.2 = false) :
    ∀ (k p e : ℕ) (zs : List Z), optimizedM P M F G memo cut k p e zs = optimizedZ P M F G k p e zs := by
  intro k
  induction k with
  | zero => intro p e zs; rfl
  | succ j ih =>
    intro p e zs
    have hfun : optimizedM P M F G memo cut j = optimizedZ P M F G j :=
      funext fun pp => funext fun ee => funext fun ls => ih pp ee ls
    show Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (sufK zs (genK P M F p e (fun ee ls => optimizedM P M F G memo cut j (priorityZ ls) ee ls)))
            (sufK zs (zeroK P M F j p (fun ls => optimizedM P M F G memo cut j (priorityZ ls) 0 ls)))
            (Nat.beq e 0))
          true (isGoalZ G M zs))
        false (band (Nat.beq j cut) (band (Nat.beq p (priorityZ zs)) (lookup e zs memo))) =
          optimizedZ P M F G (j + 1) p e zs
    rw [hfun]
    cases hc : band (Nat.beq j cut) (band (Nat.beq p (priorityZ zs)) (lookup e zs memo)) with
    | false => rfl
    | true =>
      rw [band_eq, band_eq] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hj, hp, hmem⟩ := hc
      have hj' := Nat.eq_of_beq_eq_true hj
      have hp' := Nat.eq_of_beq_eq_true hp
      have hd := hm _ (lookup_mem e zs memo hmem)
      subst j p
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
    ∀ x ∈ (mw.map fun m => (m.1, m.2.map fun w => (w, sepN cP w))), optimizedZ cP cM cF cG k (priorityZ x.2) x.1 x.2 = false := by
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
    decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) cM && optimizedZ cP cM cF cG n 0 (n + 1 - s.length) s)) := by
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

def tbl : ℕ := 3720401281

def target (x : Fin 5 → Bool) : Bool :=
  Nat.testBit tbl (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 5)
    (nd : inputs.Nodup) (reject : search 9 inputs = false)
    (sample : ∀ k : Fin 128,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 5 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    9 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 128) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 5) : Bool := bit k (inputs.getD i.val 0)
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
  (0xebf5c5b5fe63c451#64 ++ 0x9214654ea62c0d0#64 : BitVec 128),
  (0x162e304078fb92#64 ++ 0x893d46d4eafaf3d0#64 : BitVec 128),
  (0x9deb51c7338303e4#64 ++ 0xb9ed54c573ab53f0#64 : BitVec 128),
  (0xa26143207c03fc00#64 ++ 0xf7d0db39fd57fd20#64 : BitVec 128),
  (0x7995248abffc0008#64 ++ 0x63dd5294fffca200#64 : BitVec 128)]

def rowsN : List ℕ := [
  Nat.lor (Nat.shiftLeft 0xebf5c5b5fe63c451 64) 0x9214654ea62c0d0,
  Nat.lor (Nat.shiftLeft 0x162e304078fb92 64) 0x893d46d4eafaf3d0,
  Nat.lor (Nat.shiftLeft 0x9deb51c7338303e4 64) 0xb9ed54c573ab53f0,
  Nat.lor (Nat.shiftLeft 0xa26143207c03fc00 64) 0xf7d0db39fd57fd20,
  Nat.lor (Nat.shiftLeft 0x7995248abffc0008 64) 0x63dd5294fffca200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rows_nat : rows.map BitVec.toNat = rowsN := by decide +kernel

def wireWords : Array ℕ := #[0,
  0x1404304060c01009214654ea62c0d0,
  0xebf5c5b5fe63c45109214654ea62c0d0,
  0x162e304078fb92893d46d4eafaf3d0,
  0x9deb51c7338303e4b9ed54c573ab53f0,
  0xa26143207c03fc00f7d0db39fd57fd20,
  0x7995248abffc000863dd5294fffca200,
  0xebf7efb5fe7bffd3893d46d4eafaf3d0,
  0xebe1c185be0304410000000000000000,
  0x22a0000183b82801c008000983300,
  0x89e141853203004009214444622240d0,
  0xffffd5f7ffe3c7f5b9ed56d5fbebd3f0,
  0x62148430cc60c4110000021088408000,
  0x140a1042018003a4b0cc108111891320,
  0xa26141207c03c40001004210e842c000,
  0xebf5c7b5fe63fc51fff1df7dff77fdf0,
  0x499484958260005108210444022000d0,
  0x20000003800f6d0992915153d20,
  0x69950480be60000001014214ea608000,
  0xfbf5e5bfffffc4596bfd56d4fffee2d0,
  0x8260c1354003c45108200440000240d0,
  0x1000200a019c000862dc1080159c2200,
  0x2000000000380892d44c462aa53d0,
  0x9dff7ff773fbfbf6b9fd56d5fbfbf3f0,
  0x142e304078f812001002108850a000,
  0x9de951c73383006430c0100111010020,
  0x2204000f80081104210e852f100,
  0xa2776f307c7bff92fffddffdfffffff0,
  0x162c1000780392082d04c402a802d0,
  0xa26141003c03040076c0992915050c20,
  0x14240000780000011d4294eaf8a200,
  0x79972ebafffcfb9aebfd56d4fffef3d0,
  0x20a304000fb9288200440000251d0,
  0x7981008abf84000862c0100015040000,
  0x8061410030030000b1c0500171035120,
  0xbfeb53e77f83ffe4fffddffdfffffff0,
  0x1d8a10c7038003e4082d04c402a802d0,
  0x220002204c00fc0046108b388c54ac00,
  0x198100823380000021cd508473a80200,
  0xfdff75cfbfff03ecfbfd56d5fffff3f0,
  0x846a5145000303e498200441000351f0,
  0x601424088c7c0008421002108c54a000,
  0x200100003c00000063d05210fd54a000,
  0xfbf567aafffffc08f7dddbbdffffff20,
  0x826043204003fc009400892900035d20,
  0x5994248a83fc0008000d008402a80200,
  0x0,
  0x9214444622240d0,
  0x9dff55f773e3c3f4b9ed56d5fbebd3f0,
  0x1404304060c0100000021088408000,
  0x9deb51c7338303e4b0cc108111891320,
  0x204000c00001004210e842c000,
  0xa27547307c63fc10fff1df7dff77fdf0,
  0x1404100060001008210444022000d0,
  0xa26143003c033c00f6d0992915153d20,
  0x1404000060000001014214ea608000,
  0x799524bafffcc0186bfd56d4fffee2d0,
  0x304000c01008200440000240d0,
  0x7981208abf9c000862dc1080159c2200,
  0x89e34185320303c0892d44c462aa53d0,
  0xfffffff7fffbfff7b9fd56d5fbfbf3f0,
  0x6214ae30cc78fc13001002108850a000,
  0x140810420180002430c0100111010020,
  0xa26143207c03fc0081104210e852f100,
  0xebf7efb5fe7bffd3fffddffdfffffff0,
  0x4996ac95827803d3082d04c402a802d0,
  0x76c0992915050c20,
  0x69952480be780000011d4294eaf8a200,
  0xfbf7efbfffffffdbebfd56d4fffef3d0,
  0x8262cb354003ffd388200440000251d0,
  0x1000000a0184000862c0100015040000,
  0x89e14185320300400000000000000000,
  0xffebd1c7bf8307e5b9ed54c573ab53f0,
  0x620080008c0004010000000000000000,
  0x140a1042018003a4b9ed54c573ab53f0,
  0xa26141003c0304000000000000000000,
  0xebe1c3a5fe03fc41f7d0db39fd57fd20,
  0x49808085820000410000000000000000,
  0x2204000f800f7d0db39fd57fd20,
  0x69810080be0000000000000000000000,
  0xfbf5e58fbfff044963dd5294fffca200,
  0x8260c105000304410000000000000000,
  0x1014240a01fc000863dd5294fffca200,
  0x2000000000380800c008000881300,
  0x9deb7bc7339b3be6b9fd54c573bb73f0,
  0x2a00001838020010000000102000,
  0x9de951c73383006439e15445732340f0,
  0x200000038008010000000103100,
  0xa2636b207c1bff82f7dcdbb9fddfff20,
  0x2280000180382000c008000880200,
  0xa26141207c03c40077c0db39fd47cc20,
  0x200000180000001c008000982200,
  0x79972e8abffc3b8ae3dd5294fffcb300,
  0x20a0000003b828000000000001100,
  0x7995048abfe4000863c15214ff648000,
  0x89f76fb5727bfbd2893d46d4eafaf3d0,
  0x162e304078fb92801c029088d8b300,
  0x80614100300300000100400060024000,
  0xabe143a57e03fc40fff1df7dff77fdf0,
  0x98000850200004008210444022000d0,
  0x220002204c00fc00f6d09b399d55bd20,
  0x9810080320000000101400462200000,
  0xf9f5658fbfff00486bfd56d4fffee2d0,
  0x806041050003004008200440000240d0,
  0x7014240a8dfc000862dc12909ddca200,
  0x1604304060c390892d46d4eaead3d0,
  0xffe9d1c7bf83046530c0100111010020,
  0xa26141207c03c400b1c05211f943d120,
  0xffffd7f7ffe3fff5fffddffdfffffff0,
  0x5d9e94d783e003f5082d04c402a802d0,
  0x200000038004610892804142c00,
  0x79950482bfe0000021cd5294fbe88200,
  0xfffff5ffffffc7fdfbfd56d5fffff3f0,
  0x866ad1754003c7f598200441000351f0,
  0x2008001c00084210000004142000,
  0x6216ae30cc78ff93893d46d4eafaf3d0,
  0x22a0000183b82893d44c462ba73d0,
  0x220000204c00c4000000021088408000,
  0xe275c730fc63fc11f7d0db39fd57fd20,
  0x40148410806000110000000000000000,
  0x8061430030033800f7d0d92975177d20,
  0x601404008c6000000000021088408000,
  0x7b95a4bafffcc41963dd5294fffca200,
  0x20080304000c4110000000000000000,
  0x1981208a339c000863dd508477bc2200,
  0x141e3e7241f8fbb6b9fd56d5fbfbf3f0,
  0x142e304078f81209314654ea72e0d0,
  0xb0c0100111011120,
  0xb66b53627d83ffa4f7dcdbb9fddfff20,
  0x140a1042018003a4000c008000880200,
  0xa26143207c03fc004710cb38ec56ec00,
  0x100000020180000020cc108011880200,
  0x7d9f34cabffc03acf3dd5295fffdb320,
  0x40a1040000003a49000000100011120,
  0x69952488be7c000843114214ee74a000,
  0xa2776f307c7bff92893d46d4eafaf3d0,
  0x162e1000783b92883d04c402b833d0,
  0xbfeb51e77f83c7e4b9ed56d5fbebd3f0,
  0x1d8a10c7038003e4b8ed14c513a913f0,
  0x200100003c00000001004210e8408000,
  0xfbf565aaffffc40863dd5294fffee200,
  0x826041204003c4000000000000024000,
  0x5994248a83fc000862dd108417bc2200,
  0x1406304060f81089314654ea72f1d0,
  0xebe1c185be03044176c0992915050c20,
  0x89e1418532030040b9e15445732351f0,
  0x62148630cc60fc1146108b388c54ac00,
  0x69950480be60000063d15214ff74a000,
  0xfbf5e7bffffffc59fffddffdfffffff0,
  0x8260c3354003fc519c208d6900035df0,
  0x1000200a019c0008000c008000880200,
  0x4996aeb5c278fbd3893d46d4eafaf3d0,
  0x22a204018fb82811c4290e8daf300,
  0xddffd5d7b3e303f5b9ed54c573ab53f0,
  0x946b5142318303a4b1cc5081718b5320,
  0x49940480826000000001000402200000,
  0x7995a49fbffc00596bfd56d4fffca2d0,
  0x80150000005108200440000000d0,
  0x3001200a3d9c000863dc5290fddca200,
  0x162e304078fb92fffddffdfffffff0,
  0x162c304078c392092d46d4eaeac2d0,
  0x9deb53c733833be4fffddded77bf7ff0,
  0x9deb51c7338303e4092d44c462aa42d0,
  0x62d0100015142000,
  0x7995268abffc3808f7dddbbdfffdbf20,
  0x200000038009400892900011d20,
  0x7995248abffc0008010d4294eae88200,
  0x69972eb0fe78fb92893d46d4eafaf3d0,
  0x22a304018fb92883c04c0009a73d0,
  0xfdff55c7bfe303e4b9ed56d5fbebd3f0,
  0x946a5147018303e4b8ec14c1118b53f0,
  0xebf547a0fe63fc00f7d1db3dff77fd20,
  0x826043204003fc00f6d0992915177d20,
  0x1424304078c010093d46d4eafae2d0,
  0xfbe1c18fbf87044962c0100015040000,
  0x99e141873383004029ed54c473aa42d0,
  0x6214a438cc7cc419421002108c54a000,
  0xa26141207c03c40063d05210fd56e000,
  0x5994a49f83fc0059082d04c402a802d0,
  0x8276ef35407bffd3893d46d4eafaf3d0,
  0x162e0000783b82811d4294eaf8b300,
  0x9febd1f77383c7f5b9ed54c573ab53f0,
  0x1d8b10c2338003a4b1cd508573a91320,
  0xa261c3357c03fc51fff0df79fd57fdf0,
  0x200102003c003800f7d0db39fd55bd20,
  0x10162e3a41fcfb9aebfd56d4fffef3d0,
  0x160e304060fb9289214654ea62d1d0,
  0x9deb71cf339f03ecfbfd54c577bf73f0,
  0x8deb51c5320303e499214445622351f0,
  0xb261632a7d9ffc08f7dcdbb9fddfff20,
  0xa26143207c03fc009500cb39e843dd20,
  0xebf7c5b5fe63c7d1892d46d4eaead3d0,
  0xebf5c5b5fe63c4510000021088408000,
  0x8100400060025100,
  0xa26343207c03ff80fffddffdfffffff0,
  0x2000000000380082d04c402a802d0,
  0xa26143207c03fc0076d09b399d55ac20,
  0x10d408462a80200,
  0x7997248abffc0388ebfd56d4fffef3d0,
  0x200000000038088200440000251d0,
  0x7995248abffc000862d012109d54a000,
  0x89f545b57263c05009214654ea62c0d0,
  0x140a3a4201983ba6b0dc108111993320,
  0x806143207003f800b1d05211f953f120,
  0xbfff7ff77ffbfff6fffddffdfffffff0,
  0x1d9e3cd703f803f6082d04c402a802d0,
  0x220000000c0004004600892804040c00,
  0x1995248233f8000021dd5294fbf8a200,
  0xfdff7ffffffffbfefbfd56d5fffff3f0,
  0x846a5b754003fbf698200441000351f0,
  0x600000088c0400084200000004040000,
  0xebf5efb5fe7bfc5309314654ea72e0d0,
  0xebe1c185be03044109214444622240d0,
  0x2204000f800001002108850a000,
  0xa2756f307c7bfc12f7d0db39fd57fd20,
  0x142c10007800120000000000000000,
  0xa26141003c030400f7c0d92975075d20,
  0x14240000780000001002108850a000,
  0x79952ebafffcf81a63dd5294fffca200,
  0xa304000f8120000000000000000,
  0x7981008abf84000863cd508477ac0200,
  0xfffdd5f7ffe3c47539e15655fb63c0f0,
  0x62148430cc60c41109214654ea62c0d0,
  0x806141003003000030c0100111010020,
  0xbfe953e77f83fc64f7d0db39fd57fd20,
  0x1d8810c7038000640000000000000000,
  0x220002204c00fc00c710cb38ec56fd00,
  0x198100823380000020c0100011000000,
  0xfdfd75cfbfff006c73dd5295fffda220,
  0x84685145000300641000000100010020,
  0x601424088c7c0008431d4294eefca200,
  0xebf5c7b5fe63fc5189314654ea72f1d0,
  0xebf5c595be63045108210444022000d0,
  0x9deb53e77383fbe4b9fd56d5fbfbf3f0,
  0x9deb51c7338303e438ed14c513a902f0,
  0x1104210e850a000,
  0x799526aafffcf808e3dd5294fffef300,
  0x2204000f8008000000000025100,
  0x7995248abffc000862cd108417ac0200,
  0xa27545307c63c41009214654ea62c0d0,
  0x22a0000183b82f6dc99a9159d3f20,
  0x8063410030030380b9ed54c573ab53f0,
  0x22142e304c78fc1246108b388c54ac00,
  0x201524003c78000063dd5294fffca200,
  0xfbf76fbaffffff9afffddffdfffffff0,
  0x82624b304003ff929c208d6900035df0,
  0x5980008a838400080000000000000000,
  0xebf7edb5fe7bc7d3092d46d4eaeac2d0,
  0xebe1c1a5fe03c44101004210e842c000,
  0x9dff7dd733fb03f6b9ed54c573ab53f0,
  0x9de951c733830064b1c0500171035120,
  0x14240000780000000d008402a80200,
  0x79972c9abffc039a6bfd56d4fffca2d0,
  0x208100000039208200440000000d0,
  0x7981008abf84000863d05210fd54a000,
  0xebf5c5b5fe63c4517fe1df7dff67ccf0,
  0x499484b5c260c05109214654ea62c0d0,
  0xbfeb51c73f8307e4ffeddded77af5ff0,
  0x1d8a10c7038003e4892d44c462aa53d0,
  0x200100003c00000062c0100015040000,
  0xfbf5658abfff040877dddbbdfffdae20,
  0x82604100000304001400892900010c20,
  0x5994248a83fc0008011d4294eaf8a200,
  0xebf5e5b5fe7bc451093d46d4eafae2d0,
  0xebe1c1b5fe03c45108200440000240d0,
  0x9dff75c733fb03e4b9fd56d5fbfbf3f0,
  0x9deb51c7338303e4b8e01441110351f0,
  0xa27567207c7bfc00f7dddbbdffffff20,
  0xa26143207c03fc00f6c0992915075d20,
  0x699504b0fe60c01009214654ea62c0d0,
  0x10022a0a019c3b8ae2dc1080159c3300,
  0x1983008233800380a9ed54c473aa53d0,
  0x60142e38cc7cf81a421002108c54a000,
  0x200102207c00f800e3d05210fd56f100,
  0x59962c9a83fc039a082d04c402a802d0,
  0xebf7cfb5fe63ffd389214654ea62d1d0,
  0xebf5c585be63044101014214ea608000,
  0x9deb5bf77383fbf6b9ed54c573ab53f0,
  0x9de951c73383006431cd508573a90220,
  0xa2634b307c03ff92fff0df79fd57fdf0,
  0xa26141003c03040077d0db39fd55ac20,
  0xfbf5c5bfffe7c4596be15654ff66c0d0,
  0x8274c5354063c45109214654ea62c0d0,
  0xfdeb51cfbf8703ecfbed54c577af53f0,
  0x846a5145000303e4992d44c562ab53f0,
  0xfbe143aaff87fc08f7d0db39fd57fd20,
  0x826043204003fc009510cb39e853fd20,
  0xebf5c5b5fe63c451b9e15655fb63d1f0,
  0x6b9484b5ce60c451082106548a6080d0,
  0x80776f30707bfb92b9fd56d5fbfbf3f0,
  0x162e304078fb92083d06d48af8a2d0,
  0x100003000000021c0500071000000,
  0xf9f5658abfff0008f3dd5295fffff320,
  0x80604100000300009000000100035120,
  0x7994248a8ffc0008421d02948efca200,
  0xabe141a57e03c44009214654ea62c0d0,
  0x140a124201803ba4f6dc99a9159d3f20,
  0x202204000fb80893d46d4eafaf3d0,
  0xbfe951c73f83046476c0992915050c20,
  0x398100823f80000063dd5294fffca200,
  0xffff77efffffffecfffddffdfffffff0,
  0x866a53654003ffe49c208d6900035df0,
  0x40142408807c00080000000000000000,
  0xffffd5f7ffe3c7f5092d46d4eaeac2d0,
  0xe275c530fc63c41101004210e842c000,
  0x1d9e3ef743f8fbf6893d46d4eafaf3d0,
  0x142e304078f81281104210e852f100,
  0x1980008203800000000d008402a80200,
  0x7d9f34cfbffc03ec6bfd56d4fffca2d0,
  0x40a1045000003e408200440000000d0,
  0x60152408bc7c000863d05210fd54a000,
  0xebf5c7b5fe63fc514f31cf7cee76ecd0,
  0xc9f5c595b263005109214444622240d0,
  0x22162e304c78ff92cf3dcffceefeffd0,
  0x162c1000780392892d44c462aa53d0,
  0x200000000c000000421002108c54a000,
  0x7b9526aafffcfc0867dddbbcfffcae00,
  0x20002204000fc000400892800000c00,
  0x5995248ab3fc000821cd508473a80200,
  0xfbf5c5b7ffe3c45129ed56d4fbeac2d0,
  0xe274c535cc63c451082006508842c0d0,
  0x19972eb273f8fb92a9fd56d4fbfaf3d0,
  0x162e304078fb92883006508852f1d0,
  0xbbe143a27f83fc00f7dddbbdffffff20,
  0xa26043204c03fc00d6108b398c57fd20,
  0xe9f54585be63004009214654ea62c0d0,
  0x140a304a019c03acf2dc1081159d3320,
  0x16240000780380893d46d4eafaf3d0,
  0xfde951cfbf87006c72c0100115050020,
  0xa06141003c030000f3d05211fd57f120,
  0x5d9e34cf83fc03ec082d04c402a802d0,
  0xefffd5f5fe63c7f599214655ea63d1f0,
  0x6b9584b0fe60c41101014214ea608000,
  0x847e7f75407bfbf6993d46d5eafbf3f0,
  0x142e304078f812011d4294eaf8a200,
  0xa66b53657c03ffe4fff0df79fd57fdf0,
  0x220102207c00fc0067d0db38fd54ac00,
  0xebf5e5bdfe7fc4594b314654ee76e0d0,
  0x8be1c1b57203c45109214444622240d0,
  0x60162e38cc7cfb9acb3d46d4eefef3d0,
  0x20a304000fb92892d44c462aa53d0,
  0xe2756728fc7ffc08f7d0db39fd57fd20,
  0x826143207003fc00b5c0d92971035d20,
  0xebf5c5b5fe63c4516bf15654ff76e0d0,
  0xcbf4c5b5c263c45108210444022240d0,
  0x20172e307c78fb92ebfd56d4fffef3d0,
  0x162e304078fb92882d04c402aa53d0,
  0xbdeb51c73f8303e4fbfd56d5fffff3f0,
  0x9dea51c7038303e4982d04c502ab53f0,
  0xebf545a0fe63c40001014214ea62c000,
  0x1000220a019c3808f6dc99a9159d3f20,
  0x1426204078f800811d4294eafaf300,
  0xfbe1418abf87040876c0992915050c20,
  0x99e1418233830000b1cd508573ab5320,
  0x62142628cc7cfc0846108b388c54ac00,
  0xebf5c7b5fe63fc519d21cf7dea63ddf0,
  0x69958495be60005109214654ea6080d0,
  0x82766f30407bff929d3dcffdeafbfff0,
  0x162c1000780392093d46d4eaf8a2d0,
  0x9feb53e77383ffe4bdeddded73ab5ff0,
  0x1d8b10c7338003e429ed54c473a802d0,
  0xfbf5e5bfffffc459092d46d4eaeac2d0,
  0xa261c1357c03c45109204650e842c0d0,
  0x59962ebac3fcfb9a893d46d4eafaf3d0,
  0x20a304000fb9289304650e852f1d0,
  0xddff75cfb3ff03ecb9ed54c573ab53f0,
  0x846b5145300303e4b9e05441710351f0]

def decodeW : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => if v == 0 then [] else wireWords[v % 512]?.getD 0 :: decodeW n (v / 512)

def decodeGroup (packedStates : List ℕ) : List (ℕ × List ℕ) :=
  packedStates.map fun v => (v % 16, decodeW 12 (v / 16))

def g1_1 : List (ℕ × List ℕ) := decodeGroup [0xc050200c042e2, 0x180a0401808022e1, 0xc050200c02082, 0xc050200c04082]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_1 : ∀ m ∈ g1_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_1 all_nil (by decide +kernel)

def g1_2 : List (ℕ × List ℕ) := decodeGroup [0x180a040180802081, 0xc0502008062e2, 0x180a040100c022e1, 0xc050200802092]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_2 : ∀ m ∈ g1_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_2 all_nil (by decide +kernel)

def g1_3 : List (ℕ × List ℕ) := decodeGroup [0xc050200806092, 0x180a040100c02091, 0xc0501808082f2, 0x180a0301010022f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_3 : ∀ m ∈ g1_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_3 all_nil (by decide +kernel)

def g1_4 : List (ℕ × List ℕ) := decodeGroup [0xc050180808302, 0x180a030101002301, 0xc050180808312, 0x180a030101002311]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_4 : ∀ m ∈ g1_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_4 all_nil (by decide +kernel)

def g1_5 : List (ℕ × List ℕ) := decodeGroup [0xc050180808322, 0x180a030101002321, 0xc04018080a332, 0x1808030101402331]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_5 : ∀ m ∈ g1_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_5 all_nil (by decide +kernel)

def g1_6 : List (ℕ × List ℕ) := decodeGroup [0xc04018080a342, 0x1808030101402341, 0xc04018080a352, 0x1808030101402351]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_6 : ∀ m ∈ g1_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_6 all_nil (by decide +kernel)

def g1_7 : List (ℕ × List ℕ) := decodeGroup [0xc04018080a362, 0x1808030101402361, 0xa04018080c372, 0x1408030101802371]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_7 : ∀ m ∈ g1_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_7 all_nil (by decide +kernel)

def g1_8 : List (ℕ × List ℕ) := decodeGroup [0xa04018080c382, 0x1408030101802381, 0xa04018080c392, 0x1408030101802391]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_8 : ∀ m ∈ g1_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_8 all_nil (by decide +kernel)

def g1_9 : List (ℕ × List ℕ) := decodeGroup [0xa04018080c3a2, 0x14080301018023a1, 0x180a040080c04011, 0xc050200404072]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_9 : ∀ m ∈ g1_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_9 all_nil (by decide +kernel)

def g1_10 : List (ℕ × List ℕ) := decodeGroup [0xc050200406072, 0x180a040080c04071, 0xc050200406082, 0x180a040080c04081]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_10 : ∀ m ∈ g1_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_10 all_nil (by decide +kernel)

def g1_11 : List (ℕ × List ℕ) := decodeGroup [0x180a0300810040a1, 0x180a0300810040b1, 0x180a0300810040c1, 0x180a0300810040d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_11 : ∀ m ∈ g1_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_11 all_nil (by decide +kernel)

def g1_12 : List (ℕ × List ℕ) := decodeGroup [0x18080300814040e1, 0x18080300814040f1, 0x1808030081404101, 0x1408030081804121]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_12 : ∀ m ∈ g1_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_12 all_nil (by decide +kernel)

def g1_13 : List (ℕ × List ℕ) := decodeGroup [0x1408030081804131, 0x1408030081804141, 0x1408030081804151, 0x180a020081006171]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_13 : ∀ m ∈ g1_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_13 all_nil (by decide +kernel)

def g1_14 : List (ℕ × List ℕ) := decodeGroup [0x180a020081006181, 0x180a020081006191, 0x18080200814061b1, 0x18080200814061c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_14 : ∀ m ∈ g1_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_14 all_nil (by decide +kernel)

def g1_15 : List (ℕ × List ℕ) := decodeGroup [0x18080200814061d1, 0x14080200818061e1, 0x14080200818061f1, 0x1408020081806211]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_15 : ∀ m ∈ g1_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_15 all_nil (by decide +kernel)

def g1_16 : List (ℕ × List ℕ) := decodeGroup [0x1806020081408221, 0x1806020081408231, 0x1806020081408241, 0x1806020081408251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_16 : ∀ m ∈ g1_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_16 all_nil (by decide +kernel)

def g1_17 : List (ℕ × List ℕ) := decodeGroup [0x1406020081808261, 0x1406020081808271, 0x1406020081808281, 0x1406020081808291]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_17 : ∀ m ∈ g1_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_17 all_nil (by decide +kernel)

def g1_18 : List (ℕ × List ℕ) := decodeGroup [0x100602008180a2a1, 0x100602008180a2b1, 0x100602008180a2c1, 0x100602008180a2d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_18 : ∀ m ∈ g1_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_18 all_nil (by decide +kernel)

def g1 : List (ℕ × List ℕ) := decodeGroup [0xc050200c04013]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1 : ∀ m ∈ g1, Dead 8 m.1 m.2 :=
  dead_group (g1_1 ++ (g1_2 ++ (g1_3 ++ (g1_4 ++ (g1_5 ++ (g1_6 ++ (g1_7 ++ (g1_8 ++ (g1_9 ++ (g1_10 ++ (g1_11 ++ (g1_12 ++ (g1_13 ++ (g1_14 ++ (g1_15 ++ (g1_16 ++ (g1_17 ++ g1_18))))))))))))))))) 6 8 g1 (all_append d1_1 (all_append d1_2 (all_append d1_3 (all_append d1_4 (all_append d1_5 (all_append d1_6 (all_append d1_7 (all_append d1_8 (all_append d1_9 (all_append d1_10 (all_append d1_11 (all_append d1_12 (all_append d1_13 (all_append d1_14 (all_append d1_15 (all_append d1_16 (all_append d1_17 d1_18))))))))))))))))) (by decide +kernel)

def g2_1 : List (ℕ × List ℕ) := decodeGroup [0xc050200c0e092, 0xc050200c04092, 0x180a04018080e091, 0xc050200c042e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_1 : ∀ m ∈ g2_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_1 all_nil (by decide +kernel)

def g2_2 : List (ℕ × List ℕ) := decodeGroup [0x180a04018080e2e1, 0xc05020080e082, 0xc050200806082, 0x180a040100c0e081]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_2 : ∀ m ∈ g2_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_2 all_nil (by decide +kernel)

def g2_3 : List (ℕ × List ℕ) := decodeGroup [0xc0502008062e2, 0x180a040100c0e2e1, 0xc0501808083b2, 0x180a03010100e3b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_3 : ∀ m ∈ g2_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_3 all_nil (by decide +kernel)

def g2_4 : List (ℕ × List ℕ) := decodeGroup [0xc0501808083c2, 0x180a03010100e3c1, 0xc0501808083d2, 0x180a03010100e3d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_4 : ∀ m ∈ g2_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_4 all_nil (by decide +kernel)

def g2_5 : List (ℕ × List ℕ) := decodeGroup [0xc0501808083e2, 0x180a03010100e3e1, 0xc04018080a3f2, 0x180803010140e3f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_5 : ∀ m ∈ g2_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_5 all_nil (by decide +kernel)

def g2_6 : List (ℕ × List ℕ) := decodeGroup [0xc04018080a402, 0x180803010140e401, 0xc04018080a412, 0x180803010140e411]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_6 : ∀ m ∈ g2_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_6 all_nil (by decide +kernel)

def g2_7 : List (ℕ × List ℕ) := decodeGroup [0xc04018080a422, 0x180803010140e421, 0xa04018080c432, 0x140803010180e431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_7 : ∀ m ∈ g2_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_7 all_nil (by decide +kernel)

def g2_8 : List (ℕ × List ℕ) := decodeGroup [0xa04018080c442, 0x140803010180e441, 0xa04018080c452, 0x140803010180e451]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_8 : ∀ m ∈ g2_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_8 all_nil (by decide +kernel)

def g2_9 : List (ℕ × List ℕ) := decodeGroup [0xa04018080c462, 0x140803010180e461, 0x180a040380c04071, 0x180a0303810040b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_9 : ∀ m ∈ g2_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_9 all_nil (by decide +kernel)

def g2_10 : List (ℕ × List ℕ) := decodeGroup [0xa040181c0c132, 0x1408030381804131, 0x1406020381808271, 0x100602038180a2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_10 : ∀ m ∈ g2_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_10 all_nil (by decide +kernel)

def g2 : List (ℕ × List ℕ) := decodeGroup [0xc050200c04073]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2 : ∀ m ∈ g2, Dead 8 m.1 m.2 :=
  dead_group (g2_1 ++ (g2_2 ++ (g2_3 ++ (g2_4 ++ (g2_5 ++ (g2_6 ++ (g2_7 ++ (g2_8 ++ (g2_9 ++ g2_10))))))))) 6 8 g2 (all_append d2_1 (all_append d2_2 (all_append d2_3 (all_append d2_4 (all_append d2_5 (all_append d2_6 (all_append d2_7 (all_append d2_8 (all_append d2_9 d2_10))))))))) (by decide +kernel)

def g3_1 : List (ℕ × List ℕ) := decodeGroup [0xc050200c042e2, 0x180a0401808102e1, 0xc050200c10012, 0xc050200c04012]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_1 : ∀ m ∈ g3_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_1 all_nil (by decide +kernel)

def g3_2 : List (ℕ × List ℕ) := decodeGroup [0x180a040180810011, 0xc0502008062e2, 0x180a040100c102e1, 0xc050200810072]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_2 : ∀ m ∈ g3_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_2 all_nil (by decide +kernel)

def g3_3 : List (ℕ × List ℕ) := decodeGroup [0xc050200806072, 0x180a040100c10071, 0xc050180808472, 0x180a030101010471]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_3 : ∀ m ∈ g3_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_3 all_nil (by decide +kernel)

def g3_4 : List (ℕ × List ℕ) := decodeGroup [0x60280c04483, 0xc050180810482, 0xc050180808482, 0x180a030101010481]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_4 : ∀ m ∈ g3_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_4 all_nil (by decide +kernel)

def g3_5 : List (ℕ × List ℕ) := decodeGroup [0xc050180808492, 0x180a030101010491, 0x60280c044a3, 0xc0501808104a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_5 : ∀ m ∈ g3_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_5 all_nil (by decide +kernel)

def g3_6 : List (ℕ × List ℕ) := decodeGroup [0xc0501808084a2, 0x180a0301010104a1, 0xc04018080a4b2, 0x18080301014104b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_6 : ∀ m ∈ g3_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_6 all_nil (by decide +kernel)

def g3_7 : List (ℕ × List ℕ) := decodeGroup [0x60200c044c3, 0xc0401808104c2, 0xc04018080a4c2, 0x18080301014104c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_7 : ∀ m ∈ g3_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_7 all_nil (by decide +kernel)

def g3_8 : List (ℕ × List ℕ) := decodeGroup [0xc04018080a4d2, 0x18080301014104d1, 0x60200c044e3, 0xc0401808104e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_8 : ∀ m ∈ g3_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_8 all_nil (by decide +kernel)

def g3_9 : List (ℕ × List ℕ) := decodeGroup [0xc04018080a4e2, 0x18080301014104e1, 0xa04018080c4f2, 0x14080301018104f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_9 : ∀ m ∈ g3_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_9 all_nil (by decide +kernel)

def g3_10 : List (ℕ × List ℕ) := decodeGroup [0x50200c04503, 0xa040180810502, 0xa04018080c502, 0x1408030101810501]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_10 : ∀ m ∈ g3_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_10 all_nil (by decide +kernel)

def g3_11 : List (ℕ × List ℕ) := decodeGroup [0xa04018080c512, 0x1408030101810511, 0x50200c04523, 0xa040180810522]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_11 : ∀ m ∈ g3_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_11 all_nil (by decide +kernel)

def g3_12 : List (ℕ × List ℕ) := decodeGroup [0xa04018080c522, 0x1408030101810521, 0xc050202004072, 0x180a040400c04071]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_12 : ∀ m ∈ g3_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_12 all_nil (by decide +kernel)

def g3_13 : List (ℕ × List ℕ) := decodeGroup [0x180a040400c04081, 0x180a0304010040b1, 0xc04018200a0f2, 0x18080304014040f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_13 : ∀ m ∈ g3_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_13 all_nil (by decide +kernel)

def g3_14 : List (ℕ × List ℕ) := decodeGroup [0xa04018200c132, 0x1408030401804131, 0x1406020401808271, 0x100602040180a2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_14 : ∀ m ∈ g3_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_14 all_nil (by decide +kernel)

def g3 : List (ℕ × List ℕ) := decodeGroup [0xc050200c04083]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3 : ∀ m ∈ g3, Dead 8 m.1 m.2 :=
  dead_group (g3_1 ++ (g3_2 ++ (g3_3 ++ (g3_4 ++ (g3_5 ++ (g3_6 ++ (g3_7 ++ (g3_8 ++ (g3_9 ++ (g3_10 ++ (g3_11 ++ (g3_12 ++ (g3_13 ++ g3_14))))))))))))) 6 8 g3 (all_append d3_1 (all_append d3_2 (all_append d3_3 (all_append d3_4 (all_append d3_5 (all_append d3_6 (all_append d3_7 (all_append d3_8 (all_append d3_9 (all_append d3_10 (all_append d3_11 (all_append d3_12 (all_append d3_13 d3_14))))))))))))) (by decide +kernel)

def g4_1 : List (ℕ × List ℕ) := decodeGroup [0xc050200c042e2, 0x180a0401808122e1, 0xc050200c12072, 0xc050200c04072]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_1 : ∀ m ∈ g4_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_1 all_nil (by decide +kernel)

def g4_2 : List (ℕ × List ℕ) := decodeGroup [0x180a040180812071, 0xc0502008062e2, 0x180a040100c122e1, 0xc050200812012]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_2 : ∀ m ∈ g4_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_2 all_nil (by decide +kernel)

def g4_3 : List (ℕ × List ℕ) := decodeGroup [0xc050200806012, 0x180a040100c12011, 0xc050180808532, 0x180a030101012531]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_3 : ∀ m ∈ g4_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_3 all_nil (by decide +kernel)

def g4_4 : List (ℕ × List ℕ) := decodeGroup [0xc050180808542, 0x180a030101012541, 0xc050180808552, 0x180a030101012551]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_4 : ∀ m ∈ g4_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_4 all_nil (by decide +kernel)

def g4_5 : List (ℕ × List ℕ) := decodeGroup [0xc050180808562, 0x180a030101012561, 0xc04018080a572, 0x1808030101412571]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_5 : ∀ m ∈ g4_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_5 all_nil (by decide +kernel)

def g4_6 : List (ℕ × List ℕ) := decodeGroup [0xc04018080a582, 0x1808030101412581, 0xc04018080a592, 0x1808030101412591]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_6 : ∀ m ∈ g4_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_6 all_nil (by decide +kernel)

def g4_7 : List (ℕ × List ℕ) := decodeGroup [0xc04018080a5a2, 0x18080301014125a1, 0xa04018080c5b2, 0x14080301018125b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_7 : ∀ m ∈ g4_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_7 all_nil (by decide +kernel)

def g4_8 : List (ℕ × List ℕ) := decodeGroup [0xa04018080c5c2, 0x14080301018125c1, 0xa04018080c5d2, 0x14080301018125d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_8 : ∀ m ∈ g4_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_8 all_nil (by decide +kernel)

def g4_9 : List (ℕ × List ℕ) := decodeGroup [0xa04018080c5e2, 0x14080301018125e1, 0xc050202404012, 0x180a040480c04011]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_9 : ∀ m ∈ g4_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_9 all_nil (by decide +kernel)

def g4_10 : List (ℕ × List ℕ) := decodeGroup [0xc050202406072, 0x180a040480c04071, 0xc050202404082, 0xc050202406082]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_10 : ∀ m ∈ g4_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_10 all_nil (by decide +kernel)

def g4_11 : List (ℕ × List ℕ) := decodeGroup [0x180a040480c04081, 0x180a040480c04091, 0x180a0304810040a1, 0x180a0304810040b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_11 : ∀ m ∈ g4_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_11 all_nil (by decide +kernel)

def g4_12 : List (ℕ × List ℕ) := decodeGroup [0x180a0304810040c1, 0x180a0304810040d1, 0x18080304814040e1, 0x18080304814040f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_12 : ∀ m ∈ g4_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_12 all_nil (by decide +kernel)

def g4_13 : List (ℕ × List ℕ) := decodeGroup [0x1808030481404101, 0x1408030481804121, 0x1408030481804131, 0x1408030481804141]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_13 : ∀ m ∈ g4_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_13 all_nil (by decide +kernel)

def g4_14 : List (ℕ × List ℕ) := decodeGroup [0x1408030481804151, 0x180a020481006171, 0x180a020481006181, 0x180a020481006191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_14 : ∀ m ∈ g4_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_14 all_nil (by decide +kernel)

def g4_15 : List (ℕ × List ℕ) := decodeGroup [0x18080204814061b1, 0x18080204814061c1, 0x18080204814061d1, 0x14080204818061e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_15 : ∀ m ∈ g4_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_15 all_nil (by decide +kernel)

def g4_16 : List (ℕ × List ℕ) := decodeGroup [0x14080204818061f1, 0x1408020481806211, 0x1806020481408221, 0x1806020481408231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_16 : ∀ m ∈ g4_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_16 all_nil (by decide +kernel)

def g4_17 : List (ℕ × List ℕ) := decodeGroup [0x1806020481408241, 0x1806020481408251, 0x1406020481808261, 0x1406020481808271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_17 : ∀ m ∈ g4_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_17 all_nil (by decide +kernel)

def g4_18 : List (ℕ × List ℕ) := decodeGroup [0x1406020481808281, 0x1406020481808291, 0x100602048180a2a1, 0x100602048180a2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_18 : ∀ m ∈ g4_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_18 all_nil (by decide +kernel)

def g4_19 : List (ℕ × List ℕ) := decodeGroup [0x100602048180a2c1, 0x100602048180a2d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_19 : ∀ m ∈ g4_19, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_19 all_nil (by decide +kernel)

def g4 : List (ℕ × List ℕ) := decodeGroup [0xc050200c04093]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4 : ∀ m ∈ g4, Dead 8 m.1 m.2 :=
  dead_group (g4_1 ++ (g4_2 ++ (g4_3 ++ (g4_4 ++ (g4_5 ++ (g4_6 ++ (g4_7 ++ (g4_8 ++ (g4_9 ++ (g4_10 ++ (g4_11 ++ (g4_12 ++ (g4_13 ++ (g4_14 ++ (g4_15 ++ (g4_16 ++ (g4_17 ++ (g4_18 ++ g4_19)))))))))))))))))) 6 8 g4 (all_append d4_1 (all_append d4_2 (all_append d4_3 (all_append d4_4 (all_append d4_5 (all_append d4_6 (all_append d4_7 (all_append d4_8 (all_append d4_9 (all_append d4_10 (all_append d4_11 (all_append d4_12 (all_append d4_13 (all_append d4_14 (all_append d4_15 (all_append d4_16 (all_append d4_17 (all_append d4_18 d4_19)))))))))))))))))) (by decide +kernel)

def g5_1 : List (ℕ × List ℕ) := decodeGroup [0xc0501810042e2, 0x180a0302008142e1, 0xc0501810140c2, 0xc0501810040c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_1 : ∀ m ∈ g5_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_1 all_nil (by decide +kernel)

def g5_2 : List (ℕ × List ℕ) := decodeGroup [0x180a0302008140c1, 0xc0501808082e2, 0x180a0301010142e1, 0xc0501808140d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_2 : ∀ m ∈ g5_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_2 all_nil (by decide +kernel)

def g5_3 : List (ℕ × List ℕ) := decodeGroup [0xc0501808080d2, 0x180a0301010140d1, 0xc0502008062f2, 0x180a040100c142f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_3 : ∀ m ∈ g5_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_3 all_nil (by decide +kernel)

def g5_4 : List (ℕ × List ℕ) := decodeGroup [0xc0502008065f2, 0x180a040100c145f1, 0xc050200806472, 0x180a040100c14471]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_4 : ∀ m ∈ g5_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_4 all_nil (by decide +kernel)

def g5_5 : List (ℕ × List ℕ) := decodeGroup [0xc050200806602, 0x180a040100c14601, 0xc03020080a612, 0x1806040101414611]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_5 : ∀ m ∈ g5_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_5 all_nil (by decide +kernel)

def g5_6 : List (ℕ × List ℕ) := decodeGroup [0x60181004623, 0xc030200814622, 0xc03020080a622, 0x1806040101414621]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_6 : ∀ m ∈ g5_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_6 all_nil (by decide +kernel)

def g5_7 : List (ℕ × List ℕ) := decodeGroup [0xc03020080a632, 0x1806040101414631, 0x60181004643, 0xc030200814642]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_7 : ∀ m ∈ g5_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_7 all_nil (by decide +kernel)

def g5_8 : List (ℕ × List ℕ) := decodeGroup [0xc03020080a642, 0x1806040101414641, 0xa03020080c652, 0x1406040101814651]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_8 : ∀ m ∈ g5_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_8 all_nil (by decide +kernel)

def g5_9 : List (ℕ × List ℕ) := decodeGroup [0x50181004663, 0xa030200814662, 0xa03020080c662, 0x1406040101814661]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_9 : ∀ m ∈ g5_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_9 all_nil (by decide +kernel)

def g5_10 : List (ℕ × List ℕ) := decodeGroup [0xa03020080c672, 0x1406040101814671, 0x50181004683, 0xa030200814682]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_10 : ∀ m ∈ g5_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_10 all_nil (by decide +kernel)

def g5_11 : List (ℕ × List ℕ) := decodeGroup [0xa03020080c682, 0x1406040101814681, 0x180a0305010040a1, 0xc0501828040b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_11 : ∀ m ∈ g5_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_11 all_nil (by decide +kernel)

def g5_12 : List (ℕ × List ℕ) := decodeGroup [0xc0501828080b2, 0x180a0305010040b1, 0xc050202806072, 0x180a040500c04071]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_12 : ∀ m ∈ g5_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_12 all_nil (by decide +kernel)

def g5_13 : List (ℕ × List ℕ) := decodeGroup [0xc050202806082, 0x180a040500c04081, 0x18060405014040e1, 0x18060405014040f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_13 : ∀ m ∈ g5_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_13 all_nil (by decide +kernel)

def g5_14 : List (ℕ × List ℕ) := decodeGroup [0x1406040501804131, 0x180a020500c08171, 0x180a020500c08191, 0x1806020501408231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_14 : ∀ m ∈ g5_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_14 all_nil (by decide +kernel)

def g5_15 : List (ℕ × List ℕ) := decodeGroup [0x1406020501808271, 0x18080205014061b1, 0x18080205014061d1, 0xc0802050180a2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_15 : ∀ m ∈ g5_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_15 all_nil (by decide +kernel)

def g5 : List (ℕ × List ℕ) := decodeGroup [0xc0501810040a3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5 : ∀ m ∈ g5, Dead 8 m.1 m.2 :=
  dead_group (g5_1 ++ (g5_2 ++ (g5_3 ++ (g5_4 ++ (g5_5 ++ (g5_6 ++ (g5_7 ++ (g5_8 ++ (g5_9 ++ (g5_10 ++ (g5_11 ++ (g5_12 ++ (g5_13 ++ (g5_14 ++ g5_15)))))))))))))) 6 8 g5 (all_append d5_1 (all_append d5_2 (all_append d5_3 (all_append d5_4 (all_append d5_5 (all_append d5_6 (all_append d5_7 (all_append d5_8 (all_append d5_9 (all_append d5_10 (all_append d5_11 (all_append d5_12 (all_append d5_13 (all_append d5_14 d5_15)))))))))))))) (by decide +kernel)

def g6_1 : List (ℕ × List ℕ) := decodeGroup [0xc0501810160d2, 0xc0501810040d2, 0x180a0302008160d1, 0xc0501810042e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_1 : ∀ m ∈ g6_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_1 all_nil (by decide +kernel)

def g6_2 : List (ℕ × List ℕ) := decodeGroup [0x180a0302008162e1, 0xc0501808160c2, 0xc0501808080c2, 0x180a0301010160c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_2 : ∀ m ∈ g6_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_2 all_nil (by decide +kernel)

def g6_3 : List (ℕ × List ℕ) := decodeGroup [0xc0501808082e2, 0x180a0301010162e1, 0xc050200806692, 0x180a040100c16691]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_3 : ∀ m ∈ g6_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_3 all_nil (by decide +kernel)

def g6_4 : List (ℕ × List ℕ) := decodeGroup [0xc0502008063c2, 0x180a040100c163c1, 0xc0502008066a2, 0x180a040100c166a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_4 : ∀ m ∈ g6_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_4 all_nil (by decide +kernel)

def g6_5 : List (ℕ × List ℕ) := decodeGroup [0xc050200806552, 0x180a040100c16551, 0xc03020080a6b2, 0x18060401014166b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_5 : ∀ m ∈ g6_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_5 all_nil (by decide +kernel)

def g6_6 : List (ℕ × List ℕ) := decodeGroup [0xc03020080a6c2, 0x18060401014166c1, 0xc03020080a6d2, 0x18060401014166d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_6 : ∀ m ∈ g6_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_6 all_nil (by decide +kernel)

def g6_7 : List (ℕ × List ℕ) := decodeGroup [0xc03020080a6e2, 0x18060401014166e1, 0xa03020080c6f2, 0x14060401018166f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_7 : ∀ m ∈ g6_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_7 all_nil (by decide +kernel)

def g6_8 : List (ℕ × List ℕ) := decodeGroup [0xa03020080c702, 0x1406040101816701, 0xa03020080c712, 0x1406040101816711]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_8 : ∀ m ∈ g6_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_8 all_nil (by decide +kernel)

def g6_9 : List (ℕ × List ℕ) := decodeGroup [0xa03020080c722, 0x1406040101816721, 0x180a0305810040b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_9 : ∀ m ∈ g6_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_9 all_nil (by decide +kernel)

def g6 : List (ℕ × List ℕ) := decodeGroup [0xc0501810040b3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6 : ∀ m ∈ g6, Dead 8 m.1 m.2 :=
  dead_group (g6_1 ++ (g6_2 ++ (g6_3 ++ (g6_4 ++ (g6_5 ++ (g6_6 ++ (g6_7 ++ (g6_8 ++ g6_9)))))))) 6 8 g6 (all_append d6_1 (all_append d6_2 (all_append d6_3 (all_append d6_4 (all_append d6_5 (all_append d6_6 (all_append d6_7 (all_append d6_8 d6_9)))))))) (by decide +kernel)

def g7_1 : List (ℕ × List ℕ) := decodeGroup [0xc0501810042e2, 0x180a0302008182e1, 0xc0501810180a2, 0xc0501810040a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_1 : ∀ m ∈ g7_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_1 all_nil (by decide +kernel)

def g7_2 : List (ℕ × List ℕ) := decodeGroup [0x180a0302008180a1, 0xc0501808082e2, 0x180a0301010182e1, 0xc0501808180b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_2 : ∀ m ∈ g7_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_2 all_nil (by decide +kernel)

def g7_3 : List (ℕ × List ℕ) := decodeGroup [0xc0501808080b2, 0x180a0301010180b1, 0xc050200806312, 0x180a040100c18311]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_3 : ∀ m ∈ g7_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_3 all_nil (by decide +kernel)

def g7_4 : List (ℕ × List ℕ) := decodeGroup [0xc050200806732, 0x180a040100c18731, 0xc050200806492, 0x180a040100c18491]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_4 : ∀ m ∈ g7_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_4 all_nil (by decide +kernel)

def g7_5 : List (ℕ × List ℕ) := decodeGroup [0xc050200806742, 0x180a040100c18741, 0xc03020080a752, 0x1806040101418751]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_5 : ∀ m ∈ g7_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_5 all_nil (by decide +kernel)

def g7_6 : List (ℕ × List ℕ) := decodeGroup [0xc03020080a762, 0x1806040101418761, 0xc03020080a772, 0x1806040101418771]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_6 : ∀ m ∈ g7_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_6 all_nil (by decide +kernel)

def g7_7 : List (ℕ × List ℕ) := decodeGroup [0xc03020080a782, 0x1806040101418781, 0xa03020080c792, 0x1406040101818791]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_7 : ∀ m ∈ g7_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_7 all_nil (by decide +kernel)

def g7_8 : List (ℕ × List ℕ) := decodeGroup [0xa03020080c7a2, 0x14060401018187a1, 0xa03020080c7b2, 0x14060401018187b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_8 : ∀ m ∈ g7_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_8 all_nil (by decide +kernel)

def g7_9 : List (ℕ × List ℕ) := decodeGroup [0xa03020080c7c2, 0x14060401018187c1, 0xc0501830080a2, 0x180a0306010040a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_9 : ∀ m ∈ g7_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_9 all_nil (by decide +kernel)

def g7_10 : List (ℕ × List ℕ) := decodeGroup [0xc0501830040b2, 0x180a0306010040b1, 0x180a0306010040c1, 0x180a040600c04071]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_10 : ∀ m ∈ g7_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_10 all_nil (by decide +kernel)

def g7_11 : List (ℕ × List ℕ) := decodeGroup [0x180a040600c04081, 0x18060406014040e1, 0x18060406014040f1, 0x1406040601804121]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_11 : ∀ m ∈ g7_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_11 all_nil (by decide +kernel)

def g7_12 : List (ℕ × List ℕ) := decodeGroup [0x1406040601804131, 0x1406040601804141, 0x180a020600c08171, 0x180a020600c08191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_12 : ∀ m ∈ g7_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_12 all_nil (by decide +kernel)

def g7_13 : List (ℕ × List ℕ) := decodeGroup [0x1806020601408221, 0x1806020601408231, 0x1406020601808271, 0x1406020601808281]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_13 : ∀ m ∈ g7_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_13 all_nil (by decide +kernel)

def g7_14 : List (ℕ × List ℕ) := decodeGroup [0x18080206014061b1, 0x18080206014061d1, 0x14080206018061f1, 0x1408020601806211]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_14 : ∀ m ∈ g7_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_14 all_nil (by decide +kernel)

def g7_15 : List (ℕ × List ℕ) := decodeGroup [0xc0802060180a2b1, 0xc0802060180a2c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_15 : ∀ m ∈ g7_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_15 all_nil (by decide +kernel)

def g7 : List (ℕ × List ℕ) := decodeGroup [0xc0501810040c3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7 : ∀ m ∈ g7, Dead 8 m.1 m.2 :=
  dead_group (g7_1 ++ (g7_2 ++ (g7_3 ++ (g7_4 ++ (g7_5 ++ (g7_6 ++ (g7_7 ++ (g7_8 ++ (g7_9 ++ (g7_10 ++ (g7_11 ++ (g7_12 ++ (g7_13 ++ (g7_14 ++ g7_15)))))))))))))) 6 8 g7 (all_append d7_1 (all_append d7_2 (all_append d7_3 (all_append d7_4 (all_append d7_5 (all_append d7_6 (all_append d7_7 (all_append d7_8 (all_append d7_9 (all_append d7_10 (all_append d7_11 (all_append d7_12 (all_append d7_13 (all_append d7_14 d7_15)))))))))))))) (by decide +kernel)

def g8_1 : List (ℕ × List ℕ) := decodeGroup [0xc0501810042e2, 0x180a03020081a2e1, 0xc05018101a0b2, 0xc0501810040b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_1 : ∀ m ∈ g8_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_1 all_nil (by decide +kernel)

def g8_2 : List (ℕ × List ℕ) := decodeGroup [0x180a03020081a0b1, 0xc0501808082e2, 0x180a03010101a2e1, 0xc05018081a0a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_2 : ∀ m ∈ g8_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_2 all_nil (by decide +kernel)

def g8_3 : List (ℕ × List ℕ) := decodeGroup [0xc0501808080a2, 0x180a03010101a0a1, 0xc050200806532, 0x180a040100c1a531]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_3 : ∀ m ∈ g8_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_3 all_nil (by decide +kernel)

def g8_4 : List (ℕ × List ℕ) := decodeGroup [0xc0502008067d2, 0x180a040100c1a7d1, 0xc0502008063e2, 0x180a040100c1a3e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_4 : ∀ m ∈ g8_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_4 all_nil (by decide +kernel)

def g8_5 : List (ℕ × List ℕ) := decodeGroup [0xc0502008067e2, 0x180a040100c1a7e1, 0xc03020080a7f2, 0x180604010141a7f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_5 : ∀ m ∈ g8_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_5 all_nil (by decide +kernel)

def g8_6 : List (ℕ × List ℕ) := decodeGroup [0xc03020080a802, 0x180604010141a801, 0xc03020080a812, 0x180604010141a811]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_6 : ∀ m ∈ g8_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_6 all_nil (by decide +kernel)

def g8_7 : List (ℕ × List ℕ) := decodeGroup [0xc03020080a822, 0x180604010141a821, 0xa03020080c832, 0x140604010181a831]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_7 : ∀ m ∈ g8_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_7 all_nil (by decide +kernel)

def g8_8 : List (ℕ × List ℕ) := decodeGroup [0xa03020080c842, 0x140604010181a841, 0xa03020080c852, 0x140604010181a851]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_8 : ∀ m ∈ g8_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_8 all_nil (by decide +kernel)

def g8_9 : List (ℕ × List ℕ) := decodeGroup [0xa03020080c862, 0x140604010181a861, 0xc0501834040a2, 0x180a0306810040a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_9 : ∀ m ∈ g8_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_9 all_nil (by decide +kernel)

def g8_10 : List (ℕ × List ℕ) := decodeGroup [0xc0501834080b2, 0x180a0306810040b1, 0xc0501834040c2, 0xc0501834080c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_10 : ∀ m ∈ g8_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_10 all_nil (by decide +kernel)

def g8_11 : List (ℕ × List ℕ) := decodeGroup [0x180a0306810040c1, 0x180a0306810040d1, 0xc050203406072, 0x180a040680c04071]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_11 : ∀ m ∈ g8_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_11 all_nil (by decide +kernel)

def g8_12 : List (ℕ × List ℕ) := decodeGroup [0xc050203406082, 0x180a040680c04081, 0x18060406814040e1, 0x18060406814040f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_12 : ∀ m ∈ g8_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_12 all_nil (by decide +kernel)

def g8_13 : List (ℕ × List ℕ) := decodeGroup [0x1806040681404101, 0x1406040681804121, 0x1406040681804131, 0x1406040681804141]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_13 : ∀ m ∈ g8_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_13 all_nil (by decide +kernel)

def g8_14 : List (ℕ × List ℕ) := decodeGroup [0x180a020680c08171, 0x180a020680c08191, 0x1806020681408221, 0x1806020681408231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_14 : ∀ m ∈ g8_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_14 all_nil (by decide +kernel)

def g8_15 : List (ℕ × List ℕ) := decodeGroup [0x1806020681408241, 0x1806020681408251, 0x1406020681808261, 0x1406020681808271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_15 : ∀ m ∈ g8_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_15 all_nil (by decide +kernel)

def g8_16 : List (ℕ × List ℕ) := decodeGroup [0x1406020681808281, 0x1406020681808291, 0x18080206814061b1, 0x18080206814061d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_16 : ∀ m ∈ g8_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_16 all_nil (by decide +kernel)

def g8_17 : List (ℕ × List ℕ) := decodeGroup [0x14080206818061f1, 0x1408020681806211, 0xc0802068180a2a1, 0xc0802068180a2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_17 : ∀ m ∈ g8_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_17 all_nil (by decide +kernel)

def g8_18 : List (ℕ × List ℕ) := decodeGroup [0xc0802068180a2c1, 0xc0802068180a2d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_18 : ∀ m ∈ g8_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_18 all_nil (by decide +kernel)

def g8 : List (ℕ × List ℕ) := decodeGroup [0xc0501810040d3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8 : ∀ m ∈ g8, Dead 8 m.1 m.2 :=
  dead_group (g8_1 ++ (g8_2 ++ (g8_3 ++ (g8_4 ++ (g8_5 ++ (g8_6 ++ (g8_7 ++ (g8_8 ++ (g8_9 ++ (g8_10 ++ (g8_11 ++ (g8_12 ++ (g8_13 ++ (g8_14 ++ (g8_15 ++ (g8_16 ++ (g8_17 ++ g8_18))))))))))))))))) 6 8 g8 (all_append d8_1 (all_append d8_2 (all_append d8_3 (all_append d8_4 (all_append d8_5 (all_append d8_6 (all_append d8_7 (all_append d8_8 (all_append d8_9 (all_append d8_10 (all_append d8_11 (all_append d8_12 (all_append d8_13 (all_append d8_14 (all_append d8_15 (all_append d8_16 (all_append d8_17 d8_18))))))))))))))))) (by decide +kernel)

def g9_1 : List (ℕ × List ℕ) := decodeGroup [0xc0401814042e2, 0x180803028081c2e1, 0xc04018141c102, 0xc040181404102]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_1 : ∀ m ∈ g9_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_1 all_nil (by decide +kernel)

def g9_2 : List (ℕ × List ℕ) := decodeGroup [0x180803028081c101, 0xc04018080a2e2, 0x180803010141c2e1, 0xc04018081c112]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_2 : ∀ m ∈ g9_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_2 all_nil (by decide +kernel)

def g9_3 : List (ℕ × List ℕ) := decodeGroup [0xc04018080a112, 0x180803010141c111, 0xc040280806332, 0x1808050100c1c331]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_3 : ∀ m ∈ g9_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_3 all_nil (by decide +kernel)

def g9_4 : List (ℕ × List ℕ) := decodeGroup [0xc040280806872, 0x1808050100c1c871, 0xc0402808064b2, 0x1808050100c1c4b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_4 : ∀ m ∈ g9_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_4 all_nil (by decide +kernel)

def g9_5 : List (ℕ × List ℕ) := decodeGroup [0xc040280806882, 0x1808050100c1c881, 0xc030280808612, 0x180605010101c611]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_5 : ∀ m ∈ g9_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_5 all_nil (by decide +kernel)

def g9_6 : List (ℕ × List ℕ) := decodeGroup [0xc030280808892, 0x180605010101c891, 0xc030280808752, 0x180605010101c751]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_6 : ∀ m ∈ g9_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_6 all_nil (by decide +kernel)

def g9_7 : List (ℕ × List ℕ) := decodeGroup [0xc0302808088a2, 0x180605010101c8a1, 0x803028080c8b2, 0x100605010181c8b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_7 : ∀ m ∈ g9_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_7 all_nil (by decide +kernel)

def g9_8 : List (ℕ × List ℕ) := decodeGroup [0x803028080c8c2, 0x100605010181c8c1, 0x803028080c8d2, 0x100605010181c8d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_8 : ∀ m ∈ g9_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_8 all_nil (by decide +kernel)

def g9_9 : List (ℕ × List ℕ) := decodeGroup [0x803028080c8e2, 0x100605010181c8e1, 0x18080307014040e1, 0xc0401838040f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_9 : ∀ m ∈ g9_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_9 all_nil (by decide +kernel)

def g9_10 : List (ℕ × List ℕ) := decodeGroup [0xc04018380a0f2, 0x18080307014040f1, 0x1808050700c04071, 0x1808050700c04081]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_10 : ∀ m ∈ g9_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_10 all_nil (by decide +kernel)

def g9_11 : List (ℕ × List ℕ) := decodeGroup [0x18060507010040b1, 0x803028380c132, 0x1006050701804131, 0x1808020700c0a1b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_11 : ∀ m ∈ g9_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_11 all_nil (by decide +kernel)

def g9_12 : List (ℕ × List ℕ) := decodeGroup [0x180602070100a231, 0x100602070180a2b1, 0xc0a020701808271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_12 : ∀ m ∈ g9_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_12 all_nil (by decide +kernel)

def g9 : List (ℕ × List ℕ) := decodeGroup [0xc0401814040e3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9 : ∀ m ∈ g9, Dead 8 m.1 m.2 :=
  dead_group (g9_1 ++ (g9_2 ++ (g9_3 ++ (g9_4 ++ (g9_5 ++ (g9_6 ++ (g9_7 ++ (g9_8 ++ (g9_9 ++ (g9_10 ++ (g9_11 ++ g9_12))))))))))) 6 8 g9 (all_append d9_1 (all_append d9_2 (all_append d9_3 (all_append d9_4 (all_append d9_5 (all_append d9_6 (all_append d9_7 (all_append d9_8 (all_append d9_9 (all_append d9_10 (all_append d9_11 d9_12))))))))))) (by decide +kernel)

def g10_1 : List (ℕ × List ℕ) := decodeGroup [0xc04018141e112, 0xc040181404112, 0x180803028081e111, 0xc0401814042e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_1 : ∀ m ∈ g10_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_1 all_nil (by decide +kernel)

def g10_2 : List (ℕ × List ℕ) := decodeGroup [0x180803028081e2e1, 0xc04018081e102, 0xc04018080a102, 0x180803010141e101]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_2 : ∀ m ∈ g10_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_2 all_nil (by decide +kernel)

def g10_3 : List (ℕ × List ℕ) := decodeGroup [0xc04018080a2e2, 0x180803010141e2e1, 0xc0402808068f2, 0x1808050100c1e8f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_3 : ∀ m ∈ g10_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_3 all_nil (by decide +kernel)

def g10_4 : List (ℕ × List ℕ) := decodeGroup [0xc040280806402, 0x1808050100c1e401, 0xc040280806902, 0x1808050100c1e901]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_4 : ∀ m ∈ g10_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_4 all_nil (by decide +kernel)

def g10_5 : List (ℕ × List ℕ) := decodeGroup [0xc040280806592, 0x1808050100c1e591, 0xc030280808912, 0x180605010101e911]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_5 : ∀ m ∈ g10_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_5 all_nil (by decide +kernel)

def g10_6 : List (ℕ × List ℕ) := decodeGroup [0xc0302808086c2, 0x180605010101e6c1, 0xc030280808922, 0x180605010101e921]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_6 : ∀ m ∈ g10_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_6 all_nil (by decide +kernel)

def g10_7 : List (ℕ × List ℕ) := decodeGroup [0xc030280808812, 0x180605010101e811, 0x803028080c932, 0x100605010181e931]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_7 : ∀ m ∈ g10_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_7 all_nil (by decide +kernel)

def g10_8 : List (ℕ × List ℕ) := decodeGroup [0x803028080c942, 0x100605010181e941, 0x803028080c952, 0x100605010181e951]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_8 : ∀ m ∈ g10_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_8 all_nil (by decide +kernel)

def g10_9 : List (ℕ × List ℕ) := decodeGroup [0x803028080c962, 0x100605010181e961, 0x18080307814040f1, 0xc040283c06072]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_9 : ∀ m ∈ g10_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_9 all_nil (by decide +kernel)

def g10_10 : List (ℕ × List ℕ) := decodeGroup [0x1808050780c04071, 0x18060507810040b1, 0x1006050781804131, 0x100602078180a2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_10 : ∀ m ∈ g10_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_10 all_nil (by decide +kernel)

def g10_11 : List (ℕ × List ℕ) := decodeGroup [0xc0a020781808271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_11 : ∀ m ∈ g10_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_11 all_nil (by decide +kernel)

def g10 : List (ℕ × List ℕ) := decodeGroup [0xc0401814040f3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10 : ∀ m ∈ g10, Dead 8 m.1 m.2 :=
  dead_group (g10_1 ++ (g10_2 ++ (g10_3 ++ (g10_4 ++ (g10_5 ++ (g10_6 ++ (g10_7 ++ (g10_8 ++ (g10_9 ++ (g10_10 ++ g10_11)))))))))) 6 8 g10 (all_append d10_1 (all_append d10_2 (all_append d10_3 (all_append d10_4 (all_append d10_5 (all_append d10_6 (all_append d10_7 (all_append d10_8 (all_append d10_9 (all_append d10_10 d10_11)))))))))) (by decide +kernel)

def g11_1 : List (ℕ × List ℕ) := decodeGroup [0xc0401814042e2, 0x18080302808202e1, 0xc0401814200e2, 0xc0401814040e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_1 : ∀ m ∈ g11_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_1 all_nil (by decide +kernel)

def g11_2 : List (ℕ × List ℕ) := decodeGroup [0x18080302808200e1, 0xc04018080a2e2, 0x18080301014202e1, 0xc0401808200f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_2 : ∀ m ∈ g11_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_2 all_nil (by decide +kernel)

def g11_3 : List (ℕ × List ℕ) := decodeGroup [0xc04018080a0f2, 0x18080301014200f1, 0xc040280806352, 0x1808050100c20351]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_3 : ∀ m ∈ g11_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_3 all_nil (by decide +kernel)

def g11_4 : List (ℕ × List ℕ) := decodeGroup [0xc040280806972, 0x1808050100c20971, 0xc0402808064d2, 0x1808050100c204d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_4 : ∀ m ∈ g11_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_4 all_nil (by decide +kernel)

def g11_5 : List (ℕ × List ℕ) := decodeGroup [0xc040280806982, 0x1808050100c20981, 0xc030280808632, 0x1806050101020631]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_5 : ∀ m ∈ g11_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_5 all_nil (by decide +kernel)

def g11_6 : List (ℕ × List ℕ) := decodeGroup [0xc030280808992, 0x1806050101020991, 0xc030280808772, 0x1806050101020771]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_6 : ∀ m ∈ g11_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_6 all_nil (by decide +kernel)

def g11_7 : List (ℕ × List ℕ) := decodeGroup [0xc0302808089a2, 0x18060501010209a1, 0x803028080c9b2, 0x10060501018209b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_7 : ∀ m ∈ g11_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_7 all_nil (by decide +kernel)

def g11_8 : List (ℕ × List ℕ) := decodeGroup [0x401814049c3, 0x80302808209c2, 0x803028080c9c2, 0x10060501018209c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_8 : ∀ m ∈ g11_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_8 all_nil (by decide +kernel)

def g11_9 : List (ℕ × List ℕ) := decodeGroup [0x803028080c9d2, 0x10060501018209d1, 0x401814049e3, 0x80302808209e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_9 : ∀ m ∈ g11_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_9 all_nil (by decide +kernel)

def g11_10 : List (ℕ × List ℕ) := decodeGroup [0x803028080c9e2, 0x10060501018209e1, 0xc04018400a0e2, 0x18080308014040e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_10 : ∀ m ∈ g11_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_10 all_nil (by decide +kernel)

def g11_11 : List (ℕ × List ℕ) := decodeGroup [0xc0401840040f2, 0x18080308014040f1, 0x1808030801404101, 0xc040284006072]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_11 : ∀ m ∈ g11_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_11 all_nil (by decide +kernel)

def g11_12 : List (ℕ × List ℕ) := decodeGroup [0x1808050800c04071, 0xc040284006082, 0x1808050800c04081, 0x18060508010040a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_12 : ∀ m ∈ g11_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_12 all_nil (by decide +kernel)

def g11_13 : List (ℕ × List ℕ) := decodeGroup [0x18060508010040b1, 0x18060508010040c1, 0x1006050801804121, 0x1006050801804131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_13 : ∀ m ∈ g11_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_13 all_nil (by decide +kernel)

def g11_14 : List (ℕ × List ℕ) := decodeGroup [0x1006050801804141, 0x1808020800c0a1b1, 0x1808020800c0a1d1, 0x180602080100a221]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_14 : ∀ m ∈ g11_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_14 all_nil (by decide +kernel)

def g11_15 : List (ℕ × List ℕ) := decodeGroup [0x180602080100a231, 0x100602080180a2b1, 0x100602080180a2c1, 0x100602080180a2d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_15 : ∀ m ∈ g11_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_15 all_nil (by decide +kernel)

def g11_16 : List (ℕ × List ℕ) := decodeGroup [0x180a020801006171, 0x180a020801006191, 0x100a0208018061f1, 0x100a020801806211]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_16 : ∀ m ∈ g11_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_16 all_nil (by decide +kernel)

def g11_17 : List (ℕ × List ℕ) := decodeGroup [0xc0a020801808271, 0xc0a020801808281, 0xc0a020801808291]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_17 : ∀ m ∈ g11_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_17 all_nil (by decide +kernel)

def g11 : List (ℕ × List ℕ) := decodeGroup [0xc040181404103]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11 : ∀ m ∈ g11, Dead 8 m.1 m.2 :=
  dead_group (g11_1 ++ (g11_2 ++ (g11_3 ++ (g11_4 ++ (g11_5 ++ (g11_6 ++ (g11_7 ++ (g11_8 ++ (g11_9 ++ (g11_10 ++ (g11_11 ++ (g11_12 ++ (g11_13 ++ (g11_14 ++ (g11_15 ++ (g11_16 ++ g11_17)))))))))))))))) 6 8 g11 (all_append d11_1 (all_append d11_2 (all_append d11_3 (all_append d11_4 (all_append d11_5 (all_append d11_6 (all_append d11_7 (all_append d11_8 (all_append d11_9 (all_append d11_10 (all_append d11_11 (all_append d11_12 (all_append d11_13 (all_append d11_14 (all_append d11_15 (all_append d11_16 d11_17)))))))))))))))) (by decide +kernel)

def g12_1 : List (ℕ × List ℕ) := decodeGroup [0xc0401814042e2, 0x18080302808222e1, 0xc0401814220f2, 0xc0401814040f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_1 : ∀ m ∈ g12_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_1 all_nil (by decide +kernel)

def g12_2 : List (ℕ × List ℕ) := decodeGroup [0x18080302808220f1, 0xc04018080a2e2, 0x18080301014222e1, 0xc0401808220e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_2 : ∀ m ∈ g12_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_2 all_nil (by decide +kernel)

def g12_3 : List (ℕ × List ℕ) := decodeGroup [0xc04018080a0e2, 0x18080301014220e1, 0xc040280806572, 0x1808050100c22571]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_3 : ∀ m ∈ g12_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_3 all_nil (by decide +kernel)

def g12_4 : List (ℕ × List ℕ) := decodeGroup [0xc0402808069f2, 0x1808050100c229f1, 0xc040280806422, 0x1808050100c22421]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_4 : ∀ m ∈ g12_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_4 all_nil (by decide +kernel)

def g12_5 : List (ℕ × List ℕ) := decodeGroup [0xc040280806a02, 0x1808050100c22a01, 0xc0302808087f2, 0x18060501010227f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_5 : ∀ m ∈ g12_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_5 all_nil (by decide +kernel)

def g12_6 : List (ℕ × List ℕ) := decodeGroup [0xc030280808a12, 0x1806050101022a11, 0xc0302808086e2, 0x18060501010226e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_6 : ∀ m ∈ g12_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_6 all_nil (by decide +kernel)

def g12_7 : List (ℕ × List ℕ) := decodeGroup [0xc030280808a22, 0x1806050101022a21, 0x803028080ca32, 0x1006050101822a31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_7 : ∀ m ∈ g12_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_7 all_nil (by decide +kernel)

def g12_8 : List (ℕ × List ℕ) := decodeGroup [0x803028080ca42, 0x1006050101822a41, 0x803028080ca52, 0x1006050101822a51]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_8 : ∀ m ∈ g12_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_8 all_nil (by decide +kernel)

def g12_9 : List (ℕ × List ℕ) := decodeGroup [0x803028080ca62, 0x1006050101822a61, 0xc0401844040e2, 0x18080308814040e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_9 : ∀ m ∈ g12_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_9 all_nil (by decide +kernel)

def g12_10 : List (ℕ × List ℕ) := decodeGroup [0xc04018440a0f2, 0x18080308814040f1, 0x60200c22103, 0xc040184404102]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_10 : ∀ m ∈ g12_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_10 all_nil (by decide +kernel)

def g12_11 : List (ℕ × List ℕ) := decodeGroup [0xc04018440a102, 0x1808030881404101, 0x1808030881404111, 0x1808050880c04011]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_11 : ∀ m ∈ g12_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_11 all_nil (by decide +kernel)

def g12_12 : List (ℕ × List ℕ) := decodeGroup [0x1808050880c04071, 0x1808050880c04081, 0x1808050880c04091, 0x18060508810040a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_12 : ∀ m ∈ g12_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_12 all_nil (by decide +kernel)

def g12_13 : List (ℕ × List ℕ) := decodeGroup [0x18060508810040b1, 0x18060508810040c1, 0x18060508810040d1, 0x1006050881804121]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_13 : ∀ m ∈ g12_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_13 all_nil (by decide +kernel)

def g12_14 : List (ℕ × List ℕ) := decodeGroup [0x803028440c132, 0x1006050881804131, 0x803028440c142, 0x1006050881804141]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_14 : ∀ m ∈ g12_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_14 all_nil (by decide +kernel)

def g12_15 : List (ℕ × List ℕ) := decodeGroup [0x1006050881804151, 0xc0401044061a2, 0x1808020880c0a1a1, 0x1808020880c0a1b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_15 : ∀ m ∈ g12_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_15 all_nil (by decide +kernel)

def g12_16 : List (ℕ × List ℕ) := decodeGroup [0x1808020880c0a1d1, 0xc0401044061c2, 0x1808020880c0a1c1, 0x180602088100a221]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_16 : ∀ m ∈ g12_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_16 all_nil (by decide +kernel)

def g12_17 : List (ℕ × List ℕ) := decodeGroup [0xc030104408232, 0x180602088100a231, 0xc030104408252, 0x180602088100a251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_17 : ∀ m ∈ g12_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_17 all_nil (by decide +kernel)

def g12_18 : List (ℕ × List ℕ) := decodeGroup [0x180602088100a241, 0x803010440c2a2, 0x100602088180a2a1, 0x100602088180a2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_18 : ∀ m ∈ g12_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_18 all_nil (by decide +kernel)

def g12_19 : List (ℕ × List ℕ) := decodeGroup [0x100602088180a2c1, 0x803010440c2d2, 0x100602088180a2d1, 0x180a020881006161]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_19 : ∀ m ∈ g12_19, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_19 all_nil (by decide +kernel)

def g12_20 : List (ℕ × List ℕ) := decodeGroup [0x180a020881006171, 0x180a020881006181, 0x180a020881006191, 0x100a0208818061e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_20 : ∀ m ∈ g12_20, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_20 all_nil (by decide +kernel)

def g12_21 : List (ℕ × List ℕ) := decodeGroup [0x100a0208818061f1, 0x100a020881806201, 0x100a020881806211, 0xc0a020881808261]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_21 : ∀ m ∈ g12_21, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_21 all_nil (by decide +kernel)

def g12_22 : List (ℕ × List ℕ) := decodeGroup [0xc0a020881808271, 0xc0a020881808281, 0xc0a020881808291]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_22 : ∀ m ∈ g12_22, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_22 all_nil (by decide +kernel)

def g12 : List (ℕ × List ℕ) := decodeGroup [0xc040181404113]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12 : ∀ m ∈ g12, Dead 8 m.1 m.2 :=
  dead_group (g12_1 ++ (g12_2 ++ (g12_3 ++ (g12_4 ++ (g12_5 ++ (g12_6 ++ (g12_7 ++ (g12_8 ++ (g12_9 ++ (g12_10 ++ (g12_11 ++ (g12_12 ++ (g12_13 ++ (g12_14 ++ (g12_15 ++ (g12_16 ++ (g12_17 ++ (g12_18 ++ (g12_19 ++ (g12_20 ++ (g12_21 ++ g12_22))))))))))))))))))))) 6 8 g12 (all_append d12_1 (all_append d12_2 (all_append d12_3 (all_append d12_4 (all_append d12_5 (all_append d12_6 (all_append d12_7 (all_append d12_8 (all_append d12_9 (all_append d12_10 (all_append d12_11 (all_append d12_12 (all_append d12_13 (all_append d12_14 (all_append d12_15 (all_append d12_16 (all_append d12_17 (all_append d12_18 (all_append d12_19 (all_append d12_20 (all_append d12_21 d12_22))))))))))))))))))))) (by decide +kernel)

def g13_1 : List (ℕ × List ℕ) := decodeGroup [0xa0401818042e2, 0x14080303008242e1, 0xa040181824142, 0xa040181804142]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_1 : ∀ m ∈ g13_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_1 all_nil (by decide +kernel)

def g13_2 : List (ℕ × List ℕ) := decodeGroup [0x1408030300824141, 0xa04018080c2e2, 0x14080301018242e1, 0xa040180824152]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_2 : ∀ m ∈ g13_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_2 all_nil (by decide +kernel)

def g13_3 : List (ℕ × List ℕ) := decodeGroup [0xa04018080c152, 0x1408030101824151, 0xa040300806372, 0x1408060100c24371]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_3 : ∀ m ∈ g13_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_3 all_nil (by decide +kernel)

def g13_4 : List (ℕ × List ℕ) := decodeGroup [0xa040300806a72, 0x1408060100c24a71, 0xa0403008064f2, 0x1408060100c244f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_4 : ∀ m ∈ g13_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_4 all_nil (by decide +kernel)

def g13_5 : List (ℕ × List ℕ) := decodeGroup [0xa040300806a82, 0x1408060100c24a81, 0xa030300808652, 0x1406060101024651]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_5 : ∀ m ∈ g13_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_5 all_nil (by decide +kernel)

def g13_6 : List (ℕ × List ℕ) := decodeGroup [0xa030300808a92, 0x1406060101024a91, 0xa030300808792, 0x1406060101024791]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_6 : ∀ m ∈ g13_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_6 all_nil (by decide +kernel)

def g13_7 : List (ℕ × List ℕ) := decodeGroup [0xa030300808aa2, 0x1406060101024aa1, 0x803030080a8b2, 0x10060601014248b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_7 : ∀ m ∈ g13_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_7 all_nil (by decide +kernel)

def g13_8 : List (ℕ × List ℕ) := decodeGroup [0x803030080aab2, 0x1006060101424ab1, 0x803030080a9b2, 0x10060601014249b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_8 : ∀ m ∈ g13_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_8 all_nil (by decide +kernel)

def g13_9 : List (ℕ × List ℕ) := decodeGroup [0x803030080aac2, 0x1006060101424ac1, 0x1408030901804121, 0xa040184804132]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_9 : ∀ m ∈ g13_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_9 all_nil (by decide +kernel)

def g13_10 : List (ℕ × List ℕ) := decodeGroup [0xa04018480c132, 0x1408030901804131, 0xa04018480c142, 0x1408030901804141]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_10 : ∀ m ∈ g13_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_10 all_nil (by decide +kernel)

def g13_11 : List (ℕ × List ℕ) := decodeGroup [0x1408060900c04071, 0x1408060900c04081, 0x14060609010040a1, 0x14060609010040b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_11 : ∀ m ∈ g13_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_11 all_nil (by decide +kernel)

def g13_12 : List (ℕ × List ℕ) := decodeGroup [0x10060609014040e1, 0x10060609014040f1, 0x1408020900c0c1f1, 0x1408020900c0c211]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_12 : ∀ m ∈ g13_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_12 all_nil (by decide +kernel)

def g13_13 : List (ℕ × List ℕ) := decodeGroup [0x140602090100c271, 0x140602090100c281, 0x100602090140c2b1, 0x100602090140c2c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_13 : ∀ m ∈ g13_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_13 all_nil (by decide +kernel)

def g13_14 : List (ℕ × List ℕ) := decodeGroup [0x140c020901006171, 0x140c020901006191, 0x100c0209014061b1, 0x100c0209014061d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_14 : ∀ m ∈ g13_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_14 all_nil (by decide +kernel)

def g13_15 : List (ℕ × List ℕ) := decodeGroup [0xc0c020901408221, 0xc0c020901408231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_15 : ∀ m ∈ g13_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_15 all_nil (by decide +kernel)

def g13 : List (ℕ × List ℕ) := decodeGroup [0xa040181804123]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13 : ∀ m ∈ g13, Dead 8 m.1 m.2 :=
  dead_group (g13_1 ++ (g13_2 ++ (g13_3 ++ (g13_4 ++ (g13_5 ++ (g13_6 ++ (g13_7 ++ (g13_8 ++ (g13_9 ++ (g13_10 ++ (g13_11 ++ (g13_12 ++ (g13_13 ++ (g13_14 ++ g13_15)))))))))))))) 6 8 g13 (all_append d13_1 (all_append d13_2 (all_append d13_3 (all_append d13_4 (all_append d13_5 (all_append d13_6 (all_append d13_7 (all_append d13_8 (all_append d13_9 (all_append d13_10 (all_append d13_11 (all_append d13_12 (all_append d13_13 (all_append d13_14 d13_15)))))))))))))) (by decide +kernel)

def g14_1 : List (ℕ × List ℕ) := decodeGroup [0xa040181826152, 0xa040181804152, 0x1408030300826151, 0xa0401818042e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_1 : ∀ m ∈ g14_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_1 all_nil (by decide +kernel)

def g14_2 : List (ℕ × List ℕ) := decodeGroup [0x14080303008262e1, 0xa040180826142, 0xa04018080c142, 0x1408030101826141]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_2 : ∀ m ∈ g14_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_2 all_nil (by decide +kernel)

def g14_3 : List (ℕ × List ℕ) := decodeGroup [0xa04018080c2e2, 0x14080301018262e1, 0xa040300806ad2, 0x1408060100c26ad1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_3 : ∀ m ∈ g14_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_3 all_nil (by decide +kernel)

def g14_4 : List (ℕ × List ℕ) := decodeGroup [0xa040300806442, 0x1408060100c26441, 0xa040300806ae2, 0x1408060100c26ae1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_4 : ∀ m ∈ g14_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_4 all_nil (by decide +kernel)

def g14_5 : List (ℕ × List ℕ) := decodeGroup [0xa0403008065d2, 0x1408060100c265d1, 0xa030300808af2, 0x1406060101026af1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_5 : ∀ m ∈ g14_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_5 all_nil (by decide +kernel)

def g14_6 : List (ℕ × List ℕ) := decodeGroup [0xa030300808702, 0x1406060101026701, 0xa030300808b02, 0x1406060101026b01]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_6 : ∀ m ∈ g14_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_6 all_nil (by decide +kernel)

def g14_7 : List (ℕ × List ℕ) := decodeGroup [0xa030300808852, 0x1406060101026851, 0x803030080ab12, 0x1006060101426b11]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_7 : ∀ m ∈ g14_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_7 all_nil (by decide +kernel)

def g14_8 : List (ℕ × List ℕ) := decodeGroup [0x803030080a942, 0x1006060101426941, 0x803030080ab22, 0x1006060101426b21]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_8 : ∀ m ∈ g14_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_8 all_nil (by decide +kernel)

def g14_9 : List (ℕ × List ℕ) := decodeGroup [0x803030080aa52, 0x1006060101426a51, 0x1408030981804131, 0x14060609810040b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_9 : ∀ m ∈ g14_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_9 all_nil (by decide +kernel)

def g14_10 : List (ℕ × List ℕ) := decodeGroup [0xa030104c08272, 0x140602098100c271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_10 : ∀ m ∈ g14_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_10 all_nil (by decide +kernel)

def g14 : List (ℕ × List ℕ) := decodeGroup [0xa040181804133]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14 : ∀ m ∈ g14, Dead 8 m.1 m.2 :=
  dead_group (g14_1 ++ (g14_2 ++ (g14_3 ++ (g14_4 ++ (g14_5 ++ (g14_6 ++ (g14_7 ++ (g14_8 ++ (g14_9 ++ g14_10))))))))) 6 8 g14 (all_append d14_1 (all_append d14_2 (all_append d14_3 (all_append d14_4 (all_append d14_5 (all_append d14_6 (all_append d14_7 (all_append d14_8 (all_append d14_9 d14_10))))))))) (by decide +kernel)

def g15_1 : List (ℕ × List ℕ) := decodeGroup [0xa0401818042e2, 0x14080303008282e1, 0xa040181828122, 0xa040181804122]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_1 : ∀ m ∈ g15_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_1 all_nil (by decide +kernel)

def g15_2 : List (ℕ × List ℕ) := decodeGroup [0x1408030300828121, 0xa04018080c2e2, 0x14080301018282e1, 0xa040180828132]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_2 : ∀ m ∈ g15_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_2 all_nil (by decide +kernel)

def g15_3 : List (ℕ × List ℕ) := decodeGroup [0xa04018080c132, 0x1408030101828131, 0xa040300806392, 0x1408060100c28391]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_3 : ∀ m ∈ g15_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_3 all_nil (by decide +kernel)

def g15_4 : List (ℕ × List ℕ) := decodeGroup [0xa040300806b32, 0x1408060100c28b31, 0xa040300806512, 0x1408060100c28511]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_4 : ∀ m ∈ g15_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_4 all_nil (by decide +kernel)

def g15_5 : List (ℕ × List ℕ) := decodeGroup [0xa040300806b42, 0x1408060100c28b41, 0xa030300808672, 0x1406060101028671]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_5 : ∀ m ∈ g15_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_5 all_nil (by decide +kernel)

def g15_6 : List (ℕ × List ℕ) := decodeGroup [0xa030300808b52, 0x1406060101028b51, 0xa0303008087b2, 0x14060601010287b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_6 : ∀ m ∈ g15_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_6 all_nil (by decide +kernel)

def g15_7 : List (ℕ × List ℕ) := decodeGroup [0xa030300808b62, 0x1406060101028b61, 0x803030080a8d2, 0x10060601014288d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_7 : ∀ m ∈ g15_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_7 all_nil (by decide +kernel)

def g15_8 : List (ℕ × List ℕ) := decodeGroup [0x40181804b73, 0x8030300828b72, 0x803030080ab72, 0x1006060101428b71]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_8 : ∀ m ∈ g15_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_8 all_nil (by decide +kernel)

def g15_9 : List (ℕ × List ℕ) := decodeGroup [0x803030080a9d2, 0x10060601014289d1, 0x40181804b83, 0x8030300828b82]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_9 : ∀ m ∈ g15_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_9 all_nil (by decide +kernel)

def g15_10 : List (ℕ × List ℕ) := decodeGroup [0x803030080ab82, 0x1006060101428b81, 0xa040185004132, 0x1408030a01804131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_10 : ∀ m ∈ g15_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_10 all_nil (by decide +kernel)

def g15_11 : List (ℕ × List ℕ) := decodeGroup [0x1408030a01804141, 0xa040305006072, 0x1408060a00c04071, 0xa040305006082]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_11 : ∀ m ∈ g15_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_11 all_nil (by decide +kernel)

def g15_12 : List (ℕ × List ℕ) := decodeGroup [0x1408060a00c04081, 0x1406060a010040a1, 0x1406060a010040b1, 0x803030500a0e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_12 : ∀ m ∈ g15_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_12 all_nil (by decide +kernel)

def g15_13 : List (ℕ × List ℕ) := decodeGroup [0x1006060a014040e1, 0x1006060a014040f1, 0x1406020a0100c271, 0x1406020a0100c281]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_13 : ∀ m ∈ g15_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_13 all_nil (by decide +kernel)

def g15_14 : List (ℕ × List ℕ) := decodeGroup [0x1006020a0140c2b1, 0x140c020a01006171, 0x140c020a01006191, 0x100c020a014061b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_14 : ∀ m ∈ g15_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_14 all_nil (by decide +kernel)

def g15_15 : List (ℕ × List ℕ) := decodeGroup [0x100c020a014061d1, 0xc0c020a01408231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_15 : ∀ m ∈ g15_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_15 all_nil (by decide +kernel)

def g15 : List (ℕ × List ℕ) := decodeGroup [0xa040181804143]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15 : ∀ m ∈ g15, Dead 8 m.1 m.2 :=
  dead_group (g15_1 ++ (g15_2 ++ (g15_3 ++ (g15_4 ++ (g15_5 ++ (g15_6 ++ (g15_7 ++ (g15_8 ++ (g15_9 ++ (g15_10 ++ (g15_11 ++ (g15_12 ++ (g15_13 ++ (g15_14 ++ g15_15)))))))))))))) 6 8 g15 (all_append d15_1 (all_append d15_2 (all_append d15_3 (all_append d15_4 (all_append d15_5 (all_append d15_6 (all_append d15_7 (all_append d15_8 (all_append d15_9 (all_append d15_10 (all_append d15_11 (all_append d15_12 (all_append d15_13 (all_append d15_14 d15_15)))))))))))))) (by decide +kernel)

def g16_1 : List (ℕ × List ℕ) := decodeGroup [0xa0401818042e2, 0x140803030082a2e1, 0xa04018182a132, 0xa040181804132]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_1 : ∀ m ∈ g16_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_1 all_nil (by decide +kernel)

def g16_2 : List (ℕ × List ℕ) := decodeGroup [0x140803030082a131, 0xa04018080c2e2, 0x140803010182a2e1, 0xa04018082a122]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_2 : ∀ m ∈ g16_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_2 all_nil (by decide +kernel)

def g16_3 : List (ℕ × List ℕ) := decodeGroup [0xa04018080c122, 0x140803010182a121, 0xa0403008065b2, 0x1408060100c2a5b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_3 : ∀ m ∈ g16_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_3 all_nil (by decide +kernel)

def g16_4 : List (ℕ × List ℕ) := decodeGroup [0xa040300806b92, 0x1408060100c2ab91, 0xa040300806462, 0x1408060100c2a461]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_4 : ∀ m ∈ g16_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_4 all_nil (by decide +kernel)

def g16_5 : List (ℕ × List ℕ) := decodeGroup [0xa040300806ba2, 0x1408060100c2aba1, 0xa030300808832, 0x140606010102a831]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_5 : ∀ m ∈ g16_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_5 all_nil (by decide +kernel)

def g16_6 : List (ℕ × List ℕ) := decodeGroup [0xa030300808bb2, 0x140606010102abb1, 0xa030300808722, 0x140606010102a721]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_6 : ∀ m ∈ g16_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_6 all_nil (by decide +kernel)

def g16_7 : List (ℕ × List ℕ) := decodeGroup [0xa030300808bc2, 0x140606010102abc1, 0x803030080aa32, 0x100606010142aa31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_7 : ∀ m ∈ g16_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_7 all_nil (by decide +kernel)

def g16_8 : List (ℕ × List ℕ) := decodeGroup [0x803030080abd2, 0x100606010142abd1, 0x803030080a962, 0x100606010142a961]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_8 : ∀ m ∈ g16_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_8 all_nil (by decide +kernel)

def g16_9 : List (ℕ × List ℕ) := decodeGroup [0x803030080abe2, 0x100606010142abe1, 0xa040185404122, 0x1408030a81804121]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_9 : ∀ m ∈ g16_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_9 all_nil (by decide +kernel)

def g16_10 : List (ℕ × List ℕ) := decodeGroup [0xa04018540c132, 0x1408030a81804131, 0xa040185404142, 0xa04018540c142]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_10 : ∀ m ∈ g16_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_10 all_nil (by decide +kernel)

def g16_11 : List (ℕ × List ℕ) := decodeGroup [0x1408030a81804141, 0x1408030a81804151, 0x1408060a80c04071, 0x1408060a80c04081]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_11 : ∀ m ∈ g16_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_11 all_nil (by decide +kernel)

def g16_12 : List (ℕ × List ℕ) := decodeGroup [0x1406060a810040a1, 0x1406060a810040b1, 0x1406060a810040c1, 0x1406060a810040d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_12 : ∀ m ∈ g16_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_12 all_nil (by decide +kernel)

def g16_13 : List (ℕ × List ℕ) := decodeGroup [0x1006060a814040e1, 0x1006060a814040f1, 0x1006060a81404101, 0x1408020a80c0c1f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_13 : ∀ m ∈ g16_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_13 all_nil (by decide +kernel)

def g16_14 : List (ℕ × List ℕ) := decodeGroup [0x1408020a80c0c211, 0x1406020a8100c261, 0xa030105408272, 0x1406020a8100c271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_14 : ∀ m ∈ g16_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_14 all_nil (by decide +kernel)

def g16_15 : List (ℕ × List ℕ) := decodeGroup [0xa030105408292, 0x1406020a8100c291, 0x1406020a8100c281, 0x803010540a2a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_15 : ∀ m ∈ g16_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_15 all_nil (by decide +kernel)

def g16_16 : List (ℕ × List ℕ) := decodeGroup [0x1006020a8140c2a1, 0x1006020a8140c2b1, 0x1006020a8140c2d1, 0x803010540a2c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_16 : ∀ m ∈ g16_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_16 all_nil (by decide +kernel)

def g16_17 : List (ℕ × List ℕ) := decodeGroup [0x1006020a8140c2c1, 0x140c020a81006171, 0x140c020a81006191, 0x100c020a814061b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_17 : ∀ m ∈ g16_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_17 all_nil (by decide +kernel)

def g16_18 : List (ℕ × List ℕ) := decodeGroup [0x100c020a814061d1, 0xc0c020a81408221, 0xc0c020a81408231, 0xc0c020a81408241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_18 : ∀ m ∈ g16_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_18 all_nil (by decide +kernel)

def g16_19 : List (ℕ × List ℕ) := decodeGroup [0xc0c020a81408251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_19 : ∀ m ∈ g16_19, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_19 all_nil (by decide +kernel)

def g16 : List (ℕ × List ℕ) := decodeGroup [0xa040181804153]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16 : ∀ m ∈ g16, Dead 8 m.1 m.2 :=
  dead_group (g16_1 ++ (g16_2 ++ (g16_3 ++ (g16_4 ++ (g16_5 ++ (g16_6 ++ (g16_7 ++ (g16_8 ++ (g16_9 ++ (g16_10 ++ (g16_11 ++ (g16_12 ++ (g16_13 ++ (g16_14 ++ (g16_15 ++ (g16_16 ++ (g16_17 ++ (g16_18 ++ g16_19)))))))))))))))))) 6 8 g16 (all_append d16_1 (all_append d16_2 (all_append d16_3 (all_append d16_4 (all_append d16_5 (all_append d16_6 (all_append d16_7 (all_append d16_8 (all_append d16_9 (all_append d16_10 (all_append d16_11 (all_append d16_12 (all_append d16_13 (all_append d16_14 (all_append d16_15 (all_append d16_16 (all_append d16_17 (all_append d16_18 d16_19)))))))))))))))))) (by decide +kernel)

def g17_1 : List (ℕ × List ℕ) := decodeGroup [0xc0501010062e2, 0x180a020200c2c2e1, 0xc05010102c182, 0xc050101006182]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_1 : ∀ m ∈ g17_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_1 all_nil (by decide +kernel)

def g17_2 : List (ℕ × List ℕ) := decodeGroup [0x180a020200c2c181, 0xc050100c082e2, 0x180a02018102c2e1, 0xc050100c2c192]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_2 : ∀ m ∈ g17_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_2 all_nil (by decide +kernel)

def g17_3 : List (ℕ × List ℕ) := decodeGroup [0xc050100c08192, 0x180a02018102c191, 0xc050200c042f2, 0x180a04018082c2f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_3 : ∀ m ∈ g17_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_3 all_nil (by decide +kernel)

def g17_4 : List (ℕ × List ℕ) := decodeGroup [0xc050200c04bf2, 0x180a04018082cbf1, 0xc050200c04532, 0x180a04018082c531]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_4 : ∀ m ∈ g17_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_4 all_nil (by decide +kernel)

def g17_5 : List (ℕ × List ℕ) := decodeGroup [0xc050200c04c02, 0x180a04018082cc01, 0xc020200c0ac12, 0x180404018142cc11]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_5 : ∀ m ∈ g17_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_5 all_nil (by decide +kernel)

def g17_6 : List (ℕ × List ℕ) := decodeGroup [0xc020200c0ac22, 0x180404018142cc21, 0xc020200c0ac32, 0x180404018142cc31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_6 : ∀ m ∈ g17_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_6 all_nil (by decide +kernel)

def g17_7 : List (ℕ × List ℕ) := decodeGroup [0xc020200c0ac42, 0x180404018142cc41, 0xa020200c0cc52, 0x140404018182cc51]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_7 : ∀ m ∈ g17_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_7 all_nil (by decide +kernel)

def g17_8 : List (ℕ × List ℕ) := decodeGroup [0xa020200c0cc62, 0x140404018182cc61, 0xa020200c0cc72, 0x140404018182cc71]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_8 : ∀ m ∈ g17_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_8 all_nil (by decide +kernel)

def g17_9 : List (ℕ × List ℕ) := decodeGroup [0xa020200c0cc82, 0x140404018182cc81, 0x180a020b01006161, 0x6028082c173]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_9 : ∀ m ∈ g17_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_9 all_nil (by decide +kernel)

def g17_10 : List (ℕ × List ℕ) := decodeGroup [0xc050105806172, 0xc050105808172, 0x180a020b01006171, 0xc050105808182]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_10 : ∀ m ∈ g17_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_10 all_nil (by decide +kernel)

def g17_11 : List (ℕ × List ℕ) := decodeGroup [0x180a020b01006181, 0xc050105806192, 0x180a020b01006191, 0x180a040b00806011]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_11 : ∀ m ∈ g17_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_11 all_nil (by decide +kernel)

def g17_12 : List (ℕ × List ℕ) := decodeGroup [0x180a040b00806071, 0x180a040b00806091, 0x180a040b00806081, 0x1804040b014061b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_12 : ∀ m ∈ g17_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_12 all_nil (by decide +kernel)

def g17_13 : List (ℕ × List ℕ) := decodeGroup [0x1804040b014061c1, 0x1804040b014061d1, 0x1404040b018061e1, 0x1404040b018061f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_13 : ∀ m ∈ g17_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_13 all_nil (by decide +kernel)

def g17_14 : List (ℕ × List ℕ) := decodeGroup [0x1404040b01806201, 0x1404040b01806211, 0x180a030b008080a1, 0xc0501858040b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_14 : ∀ m ∈ g17_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_14 all_nil (by decide +kernel)

def g17_15 : List (ℕ × List ℕ) := decodeGroup [0x180a030b008080b1, 0xc0501858040d2, 0x180a030b008080d1, 0x180a030b008080c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_15 : ∀ m ∈ g17_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_15 all_nil (by decide +kernel)

def g17_16 : List (ℕ × List ℕ) := decodeGroup [0x1804030b01408221, 0xc02018580a232, 0x1804030b01408231, 0xc02018580a242]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_16 : ∀ m ∈ g17_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_16 all_nil (by decide +kernel)

def g17_17 : List (ℕ × List ℕ) := decodeGroup [0x1804030b01408241, 0x1804030b01408251, 0x1404030b01808261, 0xa02018580c272]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_17 : ∀ m ∈ g17_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_17 all_nil (by decide +kernel)

def g17_18 : List (ℕ × List ℕ) := decodeGroup [0x1404030b01808271, 0xa02018580c282, 0x1404030b01808281, 0x1404030b01808291]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_18 : ∀ m ∈ g17_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_18 all_nil (by decide +kernel)

def g17_19 : List (ℕ × List ℕ) := decodeGroup [0x1808030b014040e1, 0x1808030b014040f1, 0x1808030b01404101, 0x1408030b01804121]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_19 : ∀ m ∈ g17_19, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_19 all_nil (by decide +kernel)

def g17_20 : List (ℕ × List ℕ) := decodeGroup [0x1408030b01804131, 0x1408030b01804141, 0x1408030b01804151, 0x808030b0180a2a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_20 : ∀ m ∈ g17_20, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_20 all_nil (by decide +kernel)

def g17_21 : List (ℕ × List ℕ) := decodeGroup [0x808030b0180a2b1, 0x808030b0180a2c1, 0x808030b0180a2d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_21 : ∀ m ∈ g17_21, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_21 all_nil (by decide +kernel)

def g17 : List (ℕ × List ℕ) := decodeGroup [0xc050101006163]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17 : ∀ m ∈ g17, Dead 8 m.1 m.2 :=
  dead_group (g17_1 ++ (g17_2 ++ (g17_3 ++ (g17_4 ++ (g17_5 ++ (g17_6 ++ (g17_7 ++ (g17_8 ++ (g17_9 ++ (g17_10 ++ (g17_11 ++ (g17_12 ++ (g17_13 ++ (g17_14 ++ (g17_15 ++ (g17_16 ++ (g17_17 ++ (g17_18 ++ (g17_19 ++ (g17_20 ++ g17_21)))))))))))))))))))) 6 8 g17 (all_append d17_1 (all_append d17_2 (all_append d17_3 (all_append d17_4 (all_append d17_5 (all_append d17_6 (all_append d17_7 (all_append d17_8 (all_append d17_9 (all_append d17_10 (all_append d17_11 (all_append d17_12 (all_append d17_13 (all_append d17_14 (all_append d17_15 (all_append d17_16 (all_append d17_17 (all_append d17_18 (all_append d17_19 (all_append d17_20 d17_21)))))))))))))))))))) (by decide +kernel)

def g18_1 : List (ℕ × List ℕ) := decodeGroup [0xc05010102e192, 0xc050101006192, 0x180a020200c2e191, 0xc0501010062e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_1 : ∀ m ∈ g18_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_1 all_nil (by decide +kernel)

def g18_2 : List (ℕ × List ℕ) := decodeGroup [0x180a020200c2e2e1, 0xc050100c2e182, 0xc050100c08182, 0x180a02018102e181]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_2 : ∀ m ∈ g18_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_2 all_nil (by decide +kernel)

def g18_3 : List (ℕ × List ℕ) := decodeGroup [0xc050100c082e2, 0x180a02018102e2e1, 0xc050200c04c92, 0x180a04018082ec91]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_3 : ∀ m ∈ g18_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_3 all_nil (by decide +kernel)

def g18_4 : List (ℕ × List ℕ) := decodeGroup [0xc050200c043c2, 0x180a04018082e3c1, 0xc050200c04ca2, 0x180a04018082eca1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_4 : ∀ m ∈ g18_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_4 all_nil (by decide +kernel)

def g18_5 : List (ℕ × List ℕ) := decodeGroup [0xc050200c04492, 0x180a04018082e491, 0xc020200c0acb2, 0x180404018142ecb1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_5 : ∀ m ∈ g18_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_5 all_nil (by decide +kernel)

def g18_6 : List (ℕ × List ℕ) := decodeGroup [0xc020200c0acc2, 0x180404018142ecc1, 0xc020200c0acd2, 0x180404018142ecd1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_6 : ∀ m ∈ g18_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_6 all_nil (by decide +kernel)

def g18_7 : List (ℕ × List ℕ) := decodeGroup [0xc020200c0ace2, 0x180404018142ece1, 0xa020200c0ccf2, 0x140404018182ecf1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_7 : ∀ m ∈ g18_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_7 all_nil (by decide +kernel)

def g18_8 : List (ℕ × List ℕ) := decodeGroup [0xa020200c0cd02, 0x140404018182ed01, 0xa020200c0cd12, 0x140404018182ed11]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_8 : ∀ m ∈ g18_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_8 all_nil (by decide +kernel)

def g18_9 : List (ℕ × List ℕ) := decodeGroup [0xa020200c0cd22, 0x140404018182ed21, 0x180a020b81006171, 0x180a040b80806071]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_9 : ∀ m ∈ g18_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_9 all_nil (by decide +kernel)

def g18_10 : List (ℕ × List ℕ) := decodeGroup [0x180a040b80806081, 0x1804040b814061b1, 0x1804040b814061d1, 0x180a030b808080b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_10 : ∀ m ∈ g18_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_10 all_nil (by decide +kernel)

def g18_11 : List (ℕ × List ℕ) := decodeGroup [0x1804030b81408231, 0x1404030b81808271, 0x1808030b814040e1, 0x1808030b814040f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_11 : ∀ m ∈ g18_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_11 all_nil (by decide +kernel)

def g18_12 : List (ℕ × List ℕ) := decodeGroup [0x1408030b81804131, 0x808030b8180a2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_12 : ∀ m ∈ g18_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_12 all_nil (by decide +kernel)

def g18 : List (ℕ × List ℕ) := decodeGroup [0xc050101006173]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18 : ∀ m ∈ g18, Dead 8 m.1 m.2 :=
  dead_group (g18_1 ++ (g18_2 ++ (g18_3 ++ (g18_4 ++ (g18_5 ++ (g18_6 ++ (g18_7 ++ (g18_8 ++ (g18_9 ++ (g18_10 ++ (g18_11 ++ g18_12))))))))))) 6 8 g18 (all_append d18_1 (all_append d18_2 (all_append d18_3 (all_append d18_4 (all_append d18_5 (all_append d18_6 (all_append d18_7 (all_append d18_8 (all_append d18_9 (all_append d18_10 (all_append d18_11 d18_12))))))))))) (by decide +kernel)

def g19_1 : List (ℕ × List ℕ) := decodeGroup [0xc0501010062e2, 0x180a020200c302e1, 0xc050101030162, 0xc050101006162]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_1 : ∀ m ∈ g19_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_1 all_nil (by decide +kernel)

def g19_2 : List (ℕ × List ℕ) := decodeGroup [0x180a020200c30161, 0xc050100c082e2, 0x180a0201810302e1, 0xc050100c30172]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_2 : ∀ m ∈ g19_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_2 all_nil (by decide +kernel)

def g19_3 : List (ℕ × List ℕ) := decodeGroup [0xc050100c08172, 0x180a020181030171, 0xc050200c04312, 0x180a040180830311]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_3 : ∀ m ∈ g19_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_3 all_nil (by decide +kernel)

def g19_4 : List (ℕ × List ℕ) := decodeGroup [0x60281006d33, 0xc050200c30d32, 0xc050200c04d32, 0x180a040180830d31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_4 : ∀ m ∈ g19_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_4 all_nil (by decide +kernel)

def g19_5 : List (ℕ × List ℕ) := decodeGroup [0xc050200c04552, 0x180a040180830551, 0x60281006d43, 0xc050200c30d42]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_5 : ∀ m ∈ g19_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_5 all_nil (by decide +kernel)

def g19_6 : List (ℕ × List ℕ) := decodeGroup [0xc050200c04d42, 0x180a040180830d41, 0xc020200c0ad52, 0x1804040181430d51]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_6 : ∀ m ∈ g19_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_6 all_nil (by decide +kernel)

def g19_7 : List (ℕ × List ℕ) := decodeGroup [0xc020200c0ad62, 0x1804040181430d61, 0xc020200c0ad72, 0x1804040181430d71]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_7 : ∀ m ∈ g19_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_7 all_nil (by decide +kernel)

def g19_8 : List (ℕ × List ℕ) := decodeGroup [0xc020200c0ad82, 0x1804040181430d81, 0xa020200c0cd92, 0x1404040181830d91]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_8 : ∀ m ∈ g19_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_8 all_nil (by decide +kernel)

def g19_9 : List (ℕ × List ℕ) := decodeGroup [0xa020200c0cda2, 0x1404040181830da1, 0xa020200c0cdb2, 0x1404040181830db1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_9 : ∀ m ∈ g19_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_9 all_nil (by decide +kernel)

def g19_10 : List (ℕ × List ℕ) := decodeGroup [0xa020200c0cdc2, 0x1404040181830dc1, 0xc050106006172, 0x180a020c01006171]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_10 : ∀ m ∈ g19_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_10 all_nil (by decide +kernel)

def g19_11 : List (ℕ × List ℕ) := decodeGroup [0x180a020c01006181, 0xc050106006192, 0xc050106008192, 0x180a020c01006191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_11 : ∀ m ∈ g19_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_11 all_nil (by decide +kernel)

def g19_12 : List (ℕ × List ℕ) := decodeGroup [0x180a040c00806071, 0x180a040c00806081, 0x1804040c014061b1, 0x1804040c014061c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_12 : ∀ m ∈ g19_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_12 all_nil (by decide +kernel)

def g19_13 : List (ℕ × List ℕ) := decodeGroup [0x1804040c014061d1, 0x1404040c018061f1, 0x1404040c01806211, 0x180a030c008080a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_13 : ∀ m ∈ g19_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_13 all_nil (by decide +kernel)

def g19_14 : List (ℕ × List ℕ) := decodeGroup [0xc0501860040b2, 0x180a030c008080b1, 0xc0501860040d2, 0x180a030c008080d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_14 : ∀ m ∈ g19_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_14 all_nil (by decide +kernel)

def g19_15 : List (ℕ × List ℕ) := decodeGroup [0x180a030c008080c1, 0x1804030c01408221, 0xc02018600a232, 0x1804030c01408231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_15 : ∀ m ∈ g19_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_15 all_nil (by decide +kernel)

def g19_16 : List (ℕ × List ℕ) := decodeGroup [0xc02018600a242, 0x1804030c01408241, 0x1804030c01408251, 0x1404030c01808261]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_16 : ∀ m ∈ g19_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_16 all_nil (by decide +kernel)

def g19_17 : List (ℕ × List ℕ) := decodeGroup [0xa02018600c272, 0x1404030c01808271, 0xa02018600c282, 0x1404030c01808281]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_17 : ∀ m ∈ g19_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_17 all_nil (by decide +kernel)

def g19_18 : List (ℕ × List ℕ) := decodeGroup [0x1404030c01808291, 0x1808030c014040e1, 0x1808030c014040f1, 0x1808030c01404101]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_18 : ∀ m ∈ g19_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_18 all_nil (by decide +kernel)

def g19_19 : List (ℕ × List ℕ) := decodeGroup [0x1408030c01804121, 0x1408030c01804131, 0x1408030c01804141, 0x1408030c01804151]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_19 : ∀ m ∈ g19_19, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_19 all_nil (by decide +kernel)

def g19_20 : List (ℕ × List ℕ) := decodeGroup [0x808030c0180a2a1, 0x808030c0180a2b1, 0x808030c0180a2c1, 0x808030c0180a2d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_20 : ∀ m ∈ g19_20, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_20 all_nil (by decide +kernel)

def g19 : List (ℕ × List ℕ) := decodeGroup [0xc050101006183]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19 : ∀ m ∈ g19, Dead 8 m.1 m.2 :=
  dead_group (g19_1 ++ (g19_2 ++ (g19_3 ++ (g19_4 ++ (g19_5 ++ (g19_6 ++ (g19_7 ++ (g19_8 ++ (g19_9 ++ (g19_10 ++ (g19_11 ++ (g19_12 ++ (g19_13 ++ (g19_14 ++ (g19_15 ++ (g19_16 ++ (g19_17 ++ (g19_18 ++ (g19_19 ++ g19_20))))))))))))))))))) 6 8 g19 (all_append d19_1 (all_append d19_2 (all_append d19_3 (all_append d19_4 (all_append d19_5 (all_append d19_6 (all_append d19_7 (all_append d19_8 (all_append d19_9 (all_append d19_10 (all_append d19_11 (all_append d19_12 (all_append d19_13 (all_append d19_14 (all_append d19_15 (all_append d19_16 (all_append d19_17 (all_append d19_18 (all_append d19_19 d19_20))))))))))))))))))) (by decide +kernel)

def g20_1 : List (ℕ × List ℕ) := decodeGroup [0xc0501010062e2, 0x180a020200c322e1, 0xc050101032172, 0xc050101006172]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_1 : ∀ m ∈ g20_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_1 all_nil (by decide +kernel)

def g20_2 : List (ℕ × List ℕ) := decodeGroup [0x180a020200c32171, 0xc050100c082e2, 0x180a0201810322e1, 0xc050100c32162]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_2 : ∀ m ∈ g20_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_2 all_nil (by decide +kernel)

def g20_3 : List (ℕ × List ℕ) := decodeGroup [0xc050100c08162, 0x180a020181032161, 0xc050200c04472, 0x180a040180832471]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_3 : ∀ m ∈ g20_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_3 all_nil (by decide +kernel)

def g20_4 : List (ℕ × List ℕ) := decodeGroup [0xc050200c04dd2, 0x180a040180832dd1, 0xc050200c043e2, 0x180a0401808323e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_4 : ∀ m ∈ g20_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_4 all_nil (by decide +kernel)

def g20_5 : List (ℕ × List ℕ) := decodeGroup [0xc050200c04de2, 0x180a040180832de1, 0xc020200c0adf2, 0x1804040181432df1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_5 : ∀ m ∈ g20_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_5 all_nil (by decide +kernel)

def g20_6 : List (ℕ × List ℕ) := decodeGroup [0xc020200c0ae02, 0x1804040181432e01, 0xc020200c0ae12, 0x1804040181432e11]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_6 : ∀ m ∈ g20_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_6 all_nil (by decide +kernel)

def g20_7 : List (ℕ × List ℕ) := decodeGroup [0xc020200c0ae22, 0x1804040181432e21, 0xa020200c0ce32, 0x1404040181832e31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_7 : ∀ m ∈ g20_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_7 all_nil (by decide +kernel)

def g20_8 : List (ℕ × List ℕ) := decodeGroup [0x50101006e43, 0xa020200c32e42, 0xa020200c0ce42, 0x1404040181832e41]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_8 : ∀ m ∈ g20_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_8 all_nil (by decide +kernel)

def g20_9 : List (ℕ × List ℕ) := decodeGroup [0xa020200c0ce52, 0x1404040181832e51, 0x50101006e63, 0xa020200c32e62]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_9 : ∀ m ∈ g20_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_9 all_nil (by decide +kernel)

def g20_10 : List (ℕ × List ℕ) := decodeGroup [0xa020200c0ce62, 0x1404040181832e61, 0xc050106408172, 0x180a020c81006171]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_10 : ∀ m ∈ g20_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_10 all_nil (by decide +kernel)

def g20_11 : List (ℕ × List ℕ) := decodeGroup [0x180a020c81006191, 0x180a040c80806071, 0x180a040c80806081, 0x1804040c814061b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_11 : ∀ m ∈ g20_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_11 all_nil (by decide +kernel)

def g20_12 : List (ℕ × List ℕ) := decodeGroup [0x1804040c814061d1, 0x180a030c808080b1, 0x1804030c81408231, 0x1404030c81808271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_12 : ∀ m ∈ g20_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_12 all_nil (by decide +kernel)

def g20_13 : List (ℕ × List ℕ) := decodeGroup [0x1808030c814040e1, 0x1808030c814040f1, 0x1408030c81804131, 0x808030c8180a2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_13 : ∀ m ∈ g20_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_13 all_nil (by decide +kernel)

def g20 : List (ℕ × List ℕ) := decodeGroup [0xc050101006193]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20 : ∀ m ∈ g20, Dead 8 m.1 m.2 :=
  dead_group (g20_1 ++ (g20_2 ++ (g20_3 ++ (g20_4 ++ (g20_5 ++ (g20_6 ++ (g20_7 ++ (g20_8 ++ (g20_9 ++ (g20_10 ++ (g20_11 ++ (g20_12 ++ g20_13)))))))))))) 6 8 g20 (all_append d20_1 (all_append d20_2 (all_append d20_3 (all_append d20_4 (all_append d20_5 (all_append d20_6 (all_append d20_7 (all_append d20_8 (all_append d20_9 (all_append d20_10 (all_append d20_11 (all_append d20_12 d20_13)))))))))))) (by decide +kernel)

def g21_1 : List (ℕ × List ℕ) := decodeGroup [0xc0401014062e2, 0x1808020280c342e1, 0xc0401014341c2, 0xc0401014061c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_1 : ∀ m ∈ g21_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_1 all_nil (by decide +kernel)

def g21_2 : List (ℕ × List ℕ) := decodeGroup [0x1808020280c341c1, 0xc040100c0a2e2, 0x18080201814342e1, 0xc040100c341d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_2 : ∀ m ∈ g21_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_2 all_nil (by decide +kernel)

def g21_3 : List (ℕ × List ℕ) := decodeGroup [0xc040100c0a1d2, 0x18080201814341d1, 0xc040280c04332, 0x1808050180834331]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_3 : ∀ m ∈ g21_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_3 all_nil (by decide +kernel)

def g21_4 : List (ℕ × List ℕ) := decodeGroup [0x60201406e73, 0xc040280c34e72, 0xc040280c04e72, 0x1808050180834e71]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_4 : ∀ m ∈ g21_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_4 all_nil (by decide +kernel)

def g21_5 : List (ℕ × List ℕ) := decodeGroup [0xc040280c04572, 0x1808050180834571, 0x60201406e83, 0xc040280c34e82]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_5 : ∀ m ∈ g21_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_5 all_nil (by decide +kernel)

def g21_6 : List (ℕ × List ℕ) := decodeGroup [0xc040280c04e82, 0x1808050180834e81, 0xc020280c08c12, 0x1804050181034c11]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_6 : ∀ m ∈ g21_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_6 all_nil (by decide +kernel)

def g21_7 : List (ℕ × List ℕ) := decodeGroup [0xc020280c08e92, 0x1804050181034e91, 0xc020280c08d52, 0x1804050181034d51]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_7 : ∀ m ∈ g21_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_7 all_nil (by decide +kernel)

def g21_8 : List (ℕ × List ℕ) := decodeGroup [0xc020280c08ea2, 0x1804050181034ea1, 0x8020280c0ceb2, 0x1004050181834eb1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_8 : ∀ m ∈ g21_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_8 all_nil (by decide +kernel)

def g21_9 : List (ℕ × List ℕ) := decodeGroup [0x8020280c0cec2, 0x1004050181834ec1, 0x8020280c0ced2, 0x1004050181834ed1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_9 : ∀ m ∈ g21_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_9 all_nil (by decide +kernel)

def g21_10 : List (ℕ × List ℕ) := decodeGroup [0x8020280c0cee2, 0x1004050181834ee1, 0x1808020d014061a1, 0xc0401068061b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_10 : ∀ m ∈ g21_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_10 all_nil (by decide +kernel)

def g21_11 : List (ℕ × List ℕ) := decodeGroup [0xc04010680a1b2, 0x1808020d014061b1, 0xc04010680a1c2, 0x1808020d014061c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_11 : ∀ m ∈ g21_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_11 all_nil (by decide +kernel)

def g21_12 : List (ℕ × List ℕ) := decodeGroup [0xc0401068061d2, 0x1808020d014061d1, 0x1808050d00806011, 0x1808050d00806071]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_12 : ∀ m ∈ g21_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_12 all_nil (by decide +kernel)

def g21_13 : List (ℕ × List ℕ) := decodeGroup [0x1808050d00806091, 0x1808050d00806081, 0x1804050d01006161, 0x1804050d01006171]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_13 : ∀ m ∈ g21_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_13 all_nil (by decide +kernel)

def g21_14 : List (ℕ × List ℕ) := decodeGroup [0x1804050d01006181, 0x1804050d01006191, 0x1004050d018061e1, 0x1004050d018061f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_14 : ∀ m ∈ g21_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_14 all_nil (by decide +kernel)

def g21_15 : List (ℕ × List ℕ) := decodeGroup [0x1004050d01806201, 0x1004050d01806211, 0x1808030d0080a0e1, 0xc0401868040f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_15 : ∀ m ∈ g21_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_15 all_nil (by decide +kernel)

def g21_16 : List (ℕ × List ℕ) := decodeGroup [0x1808030d0080a0f1, 0x1808030d0080a101, 0x1804030d0100a221, 0x1804030d0100a231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_16 : ∀ m ∈ g21_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_16 all_nil (by decide +kernel)

def g21_17 : List (ℕ × List ℕ) := decodeGroup [0x1804030d0100a251, 0x1804030d0100a241, 0x1004030d0180a2a1, 0x1004030d0180a2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_17 : ∀ m ∈ g21_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_17 all_nil (by decide +kernel)

def g21_18 : List (ℕ × List ℕ) := decodeGroup [0x1004030d0180a2c1, 0x1004030d0180a2d1, 0x180a030d010040a1, 0x180a030d010040b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_18 : ∀ m ∈ g21_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_18 all_nil (by decide +kernel)

def g21_19 : List (ℕ × List ℕ) := decodeGroup [0x180a030d010040c1, 0x180a030d010040d1, 0x100a030d01804121, 0x100a030d01804131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_19 : ∀ m ∈ g21_19, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_19 all_nil (by decide +kernel)

def g21_20 : List (ℕ × List ℕ) := decodeGroup [0x100a030d01804141, 0x100a030d01804151, 0x80a030d01808261, 0x80a030d01808271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_20 : ∀ m ∈ g21_20, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_20 all_nil (by decide +kernel)

def g21_21 : List (ℕ × List ℕ) := decodeGroup [0x80a030d01808281, 0x80a030d01808291]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_21 : ∀ m ∈ g21_21, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_21 all_nil (by decide +kernel)

def g21 : List (ℕ × List ℕ) := decodeGroup [0xc0401014061a3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21 : ∀ m ∈ g21, Dead 8 m.1 m.2 :=
  dead_group (g21_1 ++ (g21_2 ++ (g21_3 ++ (g21_4 ++ (g21_5 ++ (g21_6 ++ (g21_7 ++ (g21_8 ++ (g21_9 ++ (g21_10 ++ (g21_11 ++ (g21_12 ++ (g21_13 ++ (g21_14 ++ (g21_15 ++ (g21_16 ++ (g21_17 ++ (g21_18 ++ (g21_19 ++ (g21_20 ++ g21_21)))))))))))))))))))) 6 8 g21 (all_append d21_1 (all_append d21_2 (all_append d21_3 (all_append d21_4 (all_append d21_5 (all_append d21_6 (all_append d21_7 (all_append d21_8 (all_append d21_9 (all_append d21_10 (all_append d21_11 (all_append d21_12 (all_append d21_13 (all_append d21_14 (all_append d21_15 (all_append d21_16 (all_append d21_17 (all_append d21_18 (all_append d21_19 (all_append d21_20 d21_21)))))))))))))))))))) (by decide +kernel)

def g22_1 : List (ℕ × List ℕ) := decodeGroup [0xc0401014361d2, 0xc0401014061d2, 0x1808020280c361d1, 0xc0401014062e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_1 : ∀ m ∈ g22_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_1 all_nil (by decide +kernel)

def g22_2 : List (ℕ × List ℕ) := decodeGroup [0x1808020280c362e1, 0xc040100c361c2, 0xc040100c0a1c2, 0x18080201814361c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_2 : ∀ m ∈ g22_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_2 all_nil (by decide +kernel)

def g22_3 : List (ℕ × List ℕ) := decodeGroup [0xc040100c0a2e2, 0x18080201814362e1, 0xc040280c04ef2, 0x1808050180836ef1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_3 : ∀ m ∈ g22_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_3 all_nil (by decide +kernel)

def g22_4 : List (ℕ × List ℕ) := decodeGroup [0xc040280c04402, 0x1808050180836401, 0xc040280c04f02, 0x1808050180836f01]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_4 : ∀ m ∈ g22_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_4 all_nil (by decide +kernel)

def g22_5 : List (ℕ × List ℕ) := decodeGroup [0xc040280c044d2, 0x18080501808364d1, 0xc020280c08f12, 0x1804050181036f11]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_5 : ∀ m ∈ g22_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_5 all_nil (by decide +kernel)

def g22_6 : List (ℕ × List ℕ) := decodeGroup [0xc020280c08cc2, 0x1804050181036cc1, 0xc020280c08f22, 0x1804050181036f21]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_6 : ∀ m ∈ g22_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_6 all_nil (by decide +kernel)

def g22_7 : List (ℕ × List ℕ) := decodeGroup [0xc020280c08e12, 0x1804050181036e11, 0x8020280c0cf32, 0x1004050181836f31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_7 : ∀ m ∈ g22_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_7 all_nil (by decide +kernel)

def g22_8 : List (ℕ × List ℕ) := decodeGroup [0x8020280c0cf42, 0x1004050181836f41, 0x8020280c0cf52, 0x1004050181836f51]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_8 : ∀ m ∈ g22_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_8 all_nil (by decide +kernel)

def g22_9 : List (ℕ × List ℕ) := decodeGroup [0x8020280c0cf62, 0x1004050181836f61, 0x1808020d814061b1, 0x1808050d80806071]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_9 : ∀ m ∈ g22_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_9 all_nil (by decide +kernel)

def g22_10 : List (ℕ × List ℕ) := decodeGroup [0x1808050d80806081, 0x1808030d8080a0f1, 0x1804030d8100a231, 0x1004030d8180a2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_10 : ∀ m ∈ g22_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_10 all_nil (by decide +kernel)

def g22_11 : List (ℕ × List ℕ) := decodeGroup [0x180a030d810040b1, 0x100a030d81804131, 0x80a030d81808271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_11 : ∀ m ∈ g22_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_11 all_nil (by decide +kernel)

def g22 : List (ℕ × List ℕ) := decodeGroup [0xc0401014061b3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22 : ∀ m ∈ g22, Dead 8 m.1 m.2 :=
  dead_group (g22_1 ++ (g22_2 ++ (g22_3 ++ (g22_4 ++ (g22_5 ++ (g22_6 ++ (g22_7 ++ (g22_8 ++ (g22_9 ++ (g22_10 ++ g22_11)))))))))) 6 8 g22 (all_append d22_1 (all_append d22_2 (all_append d22_3 (all_append d22_4 (all_append d22_5 (all_append d22_6 (all_append d22_7 (all_append d22_8 (all_append d22_9 (all_append d22_10 d22_11)))))))))) (by decide +kernel)

def g23_1 : List (ℕ × List ℕ) := decodeGroup [0xc0401014062e2, 0x1808020280c382e1, 0xc0401014381a2, 0xc0401014061a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_1 : ∀ m ∈ g23_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_1 all_nil (by decide +kernel)

def g23_2 : List (ℕ × List ℕ) := decodeGroup [0x1808020280c381a1, 0xc040100c0a2e2, 0x18080201814382e1, 0xc040100c381b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_2 : ∀ m ∈ g23_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_2 all_nil (by decide +kernel)

def g23_3 : List (ℕ × List ℕ) := decodeGroup [0xc040100c0a1b2, 0x18080201814381b1, 0xc040280c04352, 0x1808050180838351]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_3 : ∀ m ∈ g23_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_3 all_nil (by decide +kernel)

def g23_4 : List (ℕ × List ℕ) := decodeGroup [0xc040280c04f72, 0x1808050180838f71, 0xc040280c04592, 0x1808050180838591]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_4 : ∀ m ∈ g23_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_4 all_nil (by decide +kernel)

def g23_5 : List (ℕ × List ℕ) := decodeGroup [0xc040280c04f82, 0x1808050180838f81, 0xc020280c08c32, 0x1804050181038c31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_5 : ∀ m ∈ g23_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_5 all_nil (by decide +kernel)

def g23_6 : List (ℕ × List ℕ) := decodeGroup [0xc020280c08f92, 0x1804050181038f91, 0xc020280c08d72, 0x1804050181038d71]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_6 : ∀ m ∈ g23_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_6 all_nil (by decide +kernel)

def g23_7 : List (ℕ × List ℕ) := decodeGroup [0xc020280c08fa2, 0x1804050181038fa1, 0x8020280c0cfb2, 0x1004050181838fb1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_7 : ∀ m ∈ g23_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_7 all_nil (by decide +kernel)

def g23_8 : List (ℕ × List ℕ) := decodeGroup [0x8020280c0cfc2, 0x1004050181838fc1, 0x8020280c0cfd2, 0x1004050181838fd1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_8 : ∀ m ∈ g23_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_8 all_nil (by decide +kernel)

def g23_9 : List (ℕ × List ℕ) := decodeGroup [0x8020280c0cfe2, 0x1004050181838fe1, 0xc0401070061b2, 0x1808020e014061b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_9 : ∀ m ∈ g23_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_9 all_nil (by decide +kernel)

def g23_10 : List (ℕ × List ℕ) := decodeGroup [0x1808020e014061c1, 0xc0401070061d2, 0xc04010700a1d2, 0x1808020e014061d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_10 : ∀ m ∈ g23_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_10 all_nil (by decide +kernel)

def g23_11 : List (ℕ × List ℕ) := decodeGroup [0x1808050e00806071, 0x1808050e00806081, 0x1804050e01006171, 0x1804050e01006191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_11 : ∀ m ∈ g23_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_11 all_nil (by decide +kernel)

def g23_12 : List (ℕ × List ℕ) := decodeGroup [0x1004050e018061f1, 0x1004050e01806211, 0x1808030e0080a0e1, 0xc0401870040f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_12 : ∀ m ∈ g23_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_12 all_nil (by decide +kernel)

def g23_13 : List (ℕ × List ℕ) := decodeGroup [0x1808030e0080a0f1, 0x1808030e0080a101, 0x1804030e0100a221, 0x1804030e0100a231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_13 : ∀ m ∈ g23_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_13 all_nil (by decide +kernel)

def g23_14 : List (ℕ × List ℕ) := decodeGroup [0x1804030e0100a251, 0x1804030e0100a241, 0x1004030e0180a2a1, 0x1004030e0180a2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_14 : ∀ m ∈ g23_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_14 all_nil (by decide +kernel)

def g23_15 : List (ℕ × List ℕ) := decodeGroup [0x1004030e0180a2c1, 0x1004030e0180a2d1, 0x180a030e010040a1, 0x180a030e010040b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_15 : ∀ m ∈ g23_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_15 all_nil (by decide +kernel)

def g23_16 : List (ℕ × List ℕ) := decodeGroup [0x180a030e010040c1, 0x180a030e010040d1, 0x100a030e01804121, 0x100a030e01804131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_16 : ∀ m ∈ g23_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_16 all_nil (by decide +kernel)

def g23_17 : List (ℕ × List ℕ) := decodeGroup [0x100a030e01804141, 0x100a030e01804151, 0x80a030e01808261, 0x80a030e01808271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_17 : ∀ m ∈ g23_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_17 all_nil (by decide +kernel)

def g23_18 : List (ℕ × List ℕ) := decodeGroup [0x80a030e01808281, 0x80a030e01808291]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_18 : ∀ m ∈ g23_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_18 all_nil (by decide +kernel)

def g23 : List (ℕ × List ℕ) := decodeGroup [0xc0401014061c3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23 : ∀ m ∈ g23, Dead 8 m.1 m.2 :=
  dead_group (g23_1 ++ (g23_2 ++ (g23_3 ++ (g23_4 ++ (g23_5 ++ (g23_6 ++ (g23_7 ++ (g23_8 ++ (g23_9 ++ (g23_10 ++ (g23_11 ++ (g23_12 ++ (g23_13 ++ (g23_14 ++ (g23_15 ++ (g23_16 ++ (g23_17 ++ g23_18))))))))))))))))) 6 8 g23 (all_append d23_1 (all_append d23_2 (all_append d23_3 (all_append d23_4 (all_append d23_5 (all_append d23_6 (all_append d23_7 (all_append d23_8 (all_append d23_9 (all_append d23_10 (all_append d23_11 (all_append d23_12 (all_append d23_13 (all_append d23_14 (all_append d23_15 (all_append d23_16 (all_append d23_17 d23_18))))))))))))))))) (by decide +kernel)

def g24_1 : List (ℕ × List ℕ) := decodeGroup [0xc0401014062e2, 0x1808020280c3a2e1, 0xc04010143a1b2, 0xc0401014061b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_1 : ∀ m ∈ g24_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_1 all_nil (by decide +kernel)

def g24_2 : List (ℕ × List ℕ) := decodeGroup [0x1808020280c3a1b1, 0xc040100c0a2e2, 0x180802018143a2e1, 0xc040100c3a1a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_2 : ∀ m ∈ g24_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_2 all_nil (by decide +kernel)

def g24_3 : List (ℕ × List ℕ) := decodeGroup [0xc040100c0a1a2, 0x180802018143a1a1, 0xc040280c044b2, 0x180805018083a4b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_3 : ∀ m ∈ g24_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_3 all_nil (by decide +kernel)

def g24_4 : List (ℕ × List ℕ) := decodeGroup [0xc040280c04ff2, 0x180805018083aff1, 0xc040280c04422, 0x180805018083a421]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_4 : ∀ m ∈ g24_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_4 all_nil (by decide +kernel)

def g24_5 : List (ℕ × List ℕ) := decodeGroup [0xc040280c05002, 0x180805018083b001, 0xc020280c08df2, 0x180405018103adf1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_5 : ∀ m ∈ g24_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_5 all_nil (by decide +kernel)

def g24_6 : List (ℕ × List ℕ) := decodeGroup [0x60101407013, 0xc020280c3b012, 0xc020280c09012, 0x180405018103b011]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_6 : ∀ m ∈ g24_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_6 all_nil (by decide +kernel)

def g24_7 : List (ℕ × List ℕ) := decodeGroup [0xc020280c08ce2, 0x180405018103ace1, 0x60101407023, 0xc020280c3b022]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_7 : ∀ m ∈ g24_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_7 all_nil (by decide +kernel)

def g24_8 : List (ℕ × List ℕ) := decodeGroup [0xc020280c09022, 0x180405018103b021, 0x8020280c0d032, 0x100405018183b031]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_8 : ∀ m ∈ g24_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_8 all_nil (by decide +kernel)

def g24_9 : List (ℕ × List ℕ) := decodeGroup [0x40101407043, 0x8020280c3b042, 0x8020280c0d042, 0x100405018183b041]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_9 : ∀ m ∈ g24_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_9 all_nil (by decide +kernel)

def g24_10 : List (ℕ × List ℕ) := decodeGroup [0x8020280c0d052, 0x100405018183b051, 0x40101407063, 0x8020280c3b062]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_10 : ∀ m ∈ g24_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_10 all_nil (by decide +kernel)

def g24_11 : List (ℕ × List ℕ) := decodeGroup [0x8020280c0d062, 0x100405018183b061, 0xc04010740a1b2, 0x1808020e814061b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_11 : ∀ m ∈ g24_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_11 all_nil (by decide +kernel)

def g24_12 : List (ℕ × List ℕ) := decodeGroup [0x1808020e814061d1, 0x1808050e80806071, 0x1808050e80806081, 0x1808030e8080a0e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_12 : ∀ m ∈ g24_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_12 all_nil (by decide +kernel)

def g24_13 : List (ℕ × List ℕ) := decodeGroup [0x1808030e8080a0f1, 0x1804030e8100a231, 0x1004030e8180a2b1, 0x180a030e810040b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_13 : ∀ m ∈ g24_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_13 all_nil (by decide +kernel)

def g24_14 : List (ℕ × List ℕ) := decodeGroup [0x100a030e81804131, 0x80a030e81808271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_14 : ∀ m ∈ g24_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_14 all_nil (by decide +kernel)

def g24 : List (ℕ × List ℕ) := decodeGroup [0xc0401014061d3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24 : ∀ m ∈ g24, Dead 8 m.1 m.2 :=
  dead_group (g24_1 ++ (g24_2 ++ (g24_3 ++ (g24_4 ++ (g24_5 ++ (g24_6 ++ (g24_7 ++ (g24_8 ++ (g24_9 ++ (g24_10 ++ (g24_11 ++ (g24_12 ++ (g24_13 ++ g24_14))))))))))))) 6 8 g24 (all_append d24_1 (all_append d24_2 (all_append d24_3 (all_append d24_4 (all_append d24_5 (all_append d24_6 (all_append d24_7 (all_append d24_8 (all_append d24_9 (all_append d24_10 (all_append d24_11 (all_append d24_12 (all_append d24_13 d24_14))))))))))))) (by decide +kernel)

def g25_1 : List (ℕ × List ℕ) := decodeGroup [0xa0401018062e2, 0x1408020300c3c2e1, 0xa04010183c202, 0xa040101806202]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_1 : ∀ m ∈ g25_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_1 all_nil (by decide +kernel)

def g25_2 : List (ℕ × List ℕ) := decodeGroup [0x1408020300c3c201, 0xa040100c0c2e2, 0x140802018183c2e1, 0xa040100c3c212]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_2 : ∀ m ∈ g25_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_2 all_nil (by decide +kernel)

def g25_3 : List (ℕ × List ℕ) := decodeGroup [0xa040100c0c212, 0x140802018183c211, 0xa040300c04372, 0x140806018083c371]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_3 : ∀ m ∈ g25_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_3 all_nil (by decide +kernel)

def g25_4 : List (ℕ × List ℕ) := decodeGroup [0x50201807073, 0xa040300c3d072, 0xa040300c05072, 0x140806018083d071]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_4 : ∀ m ∈ g25_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_4 all_nil (by decide +kernel)

def g25_5 : List (ℕ × List ℕ) := decodeGroup [0xa040300c045b2, 0x140806018083c5b1, 0x50201807083, 0xa040300c3d082]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_5 : ∀ m ∈ g25_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_5 all_nil (by decide +kernel)

def g25_6 : List (ℕ × List ℕ) := decodeGroup [0xa040300c05082, 0x140806018083d081, 0xa020300c08c52, 0x140406018103cc51]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_6 : ∀ m ∈ g25_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_6 all_nil (by decide +kernel)

def g25_7 : List (ℕ × List ℕ) := decodeGroup [0xa020300c09092, 0x140406018103d091, 0xa020300c08d92, 0x140406018103cd91]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_7 : ∀ m ∈ g25_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_7 all_nil (by decide +kernel)

def g25_8 : List (ℕ × List ℕ) := decodeGroup [0xa020300c090a2, 0x140406018103d0a1, 0x8020300c0aeb2, 0x100406018143ceb1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_8 : ∀ m ∈ g25_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_8 all_nil (by decide +kernel)

def g25_9 : List (ℕ × List ℕ) := decodeGroup [0x8020300c0b0b2, 0x100406018143d0b1, 0x8020300c0afb2, 0x100406018143cfb1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_9 : ∀ m ∈ g25_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_9 all_nil (by decide +kernel)

def g25_10 : List (ℕ × List ℕ) := decodeGroup [0x8020300c0b0c2, 0x100406018143d0c1, 0x1408020f018061e1, 0xa0401078061f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_10 : ∀ m ∈ g25_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_10 all_nil (by decide +kernel)

def g25_11 : List (ℕ × List ℕ) := decodeGroup [0xa04010780c1f2, 0x1408020f018061f1, 0xa040107806212, 0x1408020f01806211]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_11 : ∀ m ∈ g25_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_11 all_nil (by decide +kernel)

def g25_12 : List (ℕ × List ℕ) := decodeGroup [0x1408060f00806071, 0x1408060f00806081, 0x1404060f01006171, 0x1404060f01006181]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_12 : ∀ m ∈ g25_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_12 all_nil (by decide +kernel)

def g25_13 : List (ℕ × List ℕ) := decodeGroup [0x1404060f01006191, 0x1004060f014061b1, 0x1004060f014061c1, 0x1004060f014061d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_13 : ∀ m ∈ g25_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_13 all_nil (by decide +kernel)

def g25_14 : List (ℕ × List ℕ) := decodeGroup [0x1408030f0080c121, 0xa040187804132, 0x1408030f0080c131, 0xa040187804152]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_14 : ∀ m ∈ g25_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_14 all_nil (by decide +kernel)

def g25_15 : List (ℕ × List ℕ) := decodeGroup [0x1408030f0080c151, 0x1408030f0080c141, 0x1404030f0100c261, 0xa020187808272]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_15 : ∀ m ∈ g25_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_15 all_nil (by decide +kernel)

def g25_16 : List (ℕ × List ℕ) := decodeGroup [0x1404030f0100c271, 0xa020187808292, 0x1404030f0100c291, 0x1404030f0100c281]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_16 : ∀ m ∈ g25_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_16 all_nil (by decide +kernel)

def g25_17 : List (ℕ × List ℕ) := decodeGroup [0x1004030f0140c2a1, 0x802018780a2b2, 0x1004030f0140c2b1, 0x802018780a2d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_17 : ∀ m ∈ g25_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_17 all_nil (by decide +kernel)

def g25_18 : List (ℕ × List ℕ) := decodeGroup [0x1004030f0140c2d1, 0x1004030f0140c2c1, 0x140c030f010040a1, 0x140c030f010040b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_18 : ∀ m ∈ g25_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_18 all_nil (by decide +kernel)

def g25_19 : List (ℕ × List ℕ) := decodeGroup [0x140c030f010040c1, 0x140c030f010040d1, 0x100c030f014040e1, 0x100c030f014040f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_19 : ∀ m ∈ g25_19, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_19 all_nil (by decide +kernel)

def g25_20 : List (ℕ × List ℕ) := decodeGroup [0x100c030f01404101, 0x80c030f01408221, 0x80c030f01408231, 0x80c030f01408241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_20 : ∀ m ∈ g25_20, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_20 all_nil (by decide +kernel)

def g25_21 : List (ℕ × List ℕ) := decodeGroup [0x80c030f01408251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_21 : ∀ m ∈ g25_21, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_21 all_nil (by decide +kernel)

def g25 : List (ℕ × List ℕ) := decodeGroup [0xa0401018061e3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25 : ∀ m ∈ g25, Dead 8 m.1 m.2 :=
  dead_group (g25_1 ++ (g25_2 ++ (g25_3 ++ (g25_4 ++ (g25_5 ++ (g25_6 ++ (g25_7 ++ (g25_8 ++ (g25_9 ++ (g25_10 ++ (g25_11 ++ (g25_12 ++ (g25_13 ++ (g25_14 ++ (g25_15 ++ (g25_16 ++ (g25_17 ++ (g25_18 ++ (g25_19 ++ (g25_20 ++ g25_21)))))))))))))))))))) 6 8 g25 (all_append d25_1 (all_append d25_2 (all_append d25_3 (all_append d25_4 (all_append d25_5 (all_append d25_6 (all_append d25_7 (all_append d25_8 (all_append d25_9 (all_append d25_10 (all_append d25_11 (all_append d25_12 (all_append d25_13 (all_append d25_14 (all_append d25_15 (all_append d25_16 (all_append d25_17 (all_append d25_18 (all_append d25_19 (all_append d25_20 d25_21)))))))))))))))))))) (by decide +kernel)

def g26_1 : List (ℕ × List ℕ) := decodeGroup [0xa04010183e212, 0xa040101806212, 0x1408020300c3e211, 0xa0401018062e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_1 : ∀ m ∈ g26_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_1 all_nil (by decide +kernel)

def g26_2 : List (ℕ × List ℕ) := decodeGroup [0x1408020300c3e2e1, 0xa040100c3e202, 0xa040100c0c202, 0x140802018183e201]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_2 : ∀ m ∈ g26_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_2 all_nil (by decide +kernel)

def g26_3 : List (ℕ × List ℕ) := decodeGroup [0xa040100c0c2e2, 0x140802018183e2e1, 0xa040300c050d2, 0x140806018083f0d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_3 : ∀ m ∈ g26_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_3 all_nil (by decide +kernel)

def g26_4 : List (ℕ × List ℕ) := decodeGroup [0xa040300c04442, 0x140806018083e441, 0xa040300c050e2, 0x140806018083f0e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_4 : ∀ m ∈ g26_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_4 all_nil (by decide +kernel)

def g26_5 : List (ℕ × List ℕ) := decodeGroup [0xa040300c04512, 0x140806018083e511, 0xa020300c090f2, 0x140406018103f0f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_5 : ∀ m ∈ g26_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_5 all_nil (by decide +kernel)

def g26_6 : List (ℕ × List ℕ) := decodeGroup [0xa020300c08d02, 0x140406018103ed01, 0xa020300c09102, 0x140406018103f101]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_6 : ∀ m ∈ g26_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_6 all_nil (by decide +kernel)

def g26_7 : List (ℕ × List ℕ) := decodeGroup [0xa020300c08e52, 0x140406018103ee51, 0x8020300c0b112, 0x100406018143f111]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_7 : ∀ m ∈ g26_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_7 all_nil (by decide +kernel)

def g26_8 : List (ℕ × List ℕ) := decodeGroup [0x8020300c0af42, 0x100406018143ef41, 0x8020300c0b122, 0x100406018143f121]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_8 : ∀ m ∈ g26_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_8 all_nil (by decide +kernel)

def g26_9 : List (ℕ × List ℕ) := decodeGroup [0x8020300c0b052, 0x100406018143f051, 0x1408020f818061f1, 0x1408060f80806071]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_9 : ∀ m ∈ g26_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_9 all_nil (by decide +kernel)

def g26_10 : List (ℕ × List ℕ) := decodeGroup [0x1408060f80806081, 0x1404060f81006171, 0x1404060f81006191, 0x1004060f814061b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_10 : ∀ m ∈ g26_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_10 all_nil (by decide +kernel)

def g26_11 : List (ℕ × List ℕ) := decodeGroup [0x1004060f814061d1, 0x1408030f8080c131, 0x1408030f8080c141, 0x1404030f8100c271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_11 : ∀ m ∈ g26_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_11 all_nil (by decide +kernel)

def g26_12 : List (ℕ × List ℕ) := decodeGroup [0x1404030f8100c281, 0x1004030f8140c2b1, 0x1004030f8140c2c1, 0x140c030f810040a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_12 : ∀ m ∈ g26_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_12 all_nil (by decide +kernel)

def g26_13 : List (ℕ × List ℕ) := decodeGroup [0x140c030f810040b1, 0x100c030f814040e1, 0x100c030f814040f1, 0x80c030f81408221]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_13 : ∀ m ∈ g26_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_13 all_nil (by decide +kernel)

def g26_14 : List (ℕ × List ℕ) := decodeGroup [0x80c030f81408231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_14 : ∀ m ∈ g26_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_14 all_nil (by decide +kernel)

def g26 : List (ℕ × List ℕ) := decodeGroup [0xa0401018061f3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26 : ∀ m ∈ g26, Dead 8 m.1 m.2 :=
  dead_group (g26_1 ++ (g26_2 ++ (g26_3 ++ (g26_4 ++ (g26_5 ++ (g26_6 ++ (g26_7 ++ (g26_8 ++ (g26_9 ++ (g26_10 ++ (g26_11 ++ (g26_12 ++ (g26_13 ++ g26_14))))))))))))) 6 8 g26 (all_append d26_1 (all_append d26_2 (all_append d26_3 (all_append d26_4 (all_append d26_5 (all_append d26_6 (all_append d26_7 (all_append d26_8 (all_append d26_9 (all_append d26_10 (all_append d26_11 (all_append d26_12 (all_append d26_13 d26_14))))))))))))) (by decide +kernel)

def g27_1 : List (ℕ × List ℕ) := decodeGroup [0xa0401018062e2, 0x1408020300c402e1, 0xa0401018401e2, 0xa0401018061e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_1 : ∀ m ∈ g27_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_1 all_nil (by decide +kernel)

def g27_2 : List (ℕ × List ℕ) := decodeGroup [0x1408020300c401e1, 0xa040100c0c2e2, 0x14080201818402e1, 0xa040100c401f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_2 : ∀ m ∈ g27_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_2 all_nil (by decide +kernel)

def g27_3 : List (ℕ × List ℕ) := decodeGroup [0xa040100c0c1f2, 0x14080201818401f1, 0xa040300c04392, 0x1408060180840391]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_3 : ∀ m ∈ g27_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_3 all_nil (by decide +kernel)

def g27_4 : List (ℕ × List ℕ) := decodeGroup [0xa040300c05132, 0x1408060180841131, 0xa040300c045d2, 0x14080601808405d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_4 : ∀ m ∈ g27_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_4 all_nil (by decide +kernel)

def g27_5 : List (ℕ × List ℕ) := decodeGroup [0xa040300c05142, 0x1408060180841141, 0xa020300c08c72, 0x1404060181040c71]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_5 : ∀ m ∈ g27_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_5 all_nil (by decide +kernel)

def g27_6 : List (ℕ × List ℕ) := decodeGroup [0xa020300c09152, 0x1404060181041151, 0xa020300c08db2, 0x1404060181040db1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_6 : ∀ m ∈ g27_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_6 all_nil (by decide +kernel)

def g27_7 : List (ℕ × List ℕ) := decodeGroup [0xa020300c09162, 0x1404060181041161, 0x8020300c0aed2, 0x1004060181440ed1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_7 : ∀ m ∈ g27_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_7 all_nil (by decide +kernel)

def g27_8 : List (ℕ × List ℕ) := decodeGroup [0x8020300c0b172, 0x1004060181441171, 0x8020300c0afd2, 0x1004060181440fd1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_8 : ∀ m ∈ g27_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_8 all_nil (by decide +kernel)

def g27_9 : List (ℕ × List ℕ) := decodeGroup [0x8020300c0b182, 0x1004060181441181, 0xa04010800c1e2, 0x14080210018061e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_9 : ∀ m ∈ g27_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_9 all_nil (by decide +kernel)

def g27_10 : List (ℕ × List ℕ) := decodeGroup [0xa0401080061f2, 0x14080210018061f1, 0x1408021001806201, 0xa040108006212]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_10 : ∀ m ∈ g27_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_10 all_nil (by decide +kernel)

def g27_11 : List (ℕ × List ℕ) := decodeGroup [0xa04010800c212, 0x1408021001806211, 0x1408061000806011, 0x1408061000806071]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_11 : ∀ m ∈ g27_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_11 all_nil (by decide +kernel)

def g27_12 : List (ℕ × List ℕ) := decodeGroup [0x1408061000806091, 0x1408061000806081, 0x1404061001006171, 0x1404061001006181]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_12 : ∀ m ∈ g27_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_12 all_nil (by decide +kernel)

def g27_13 : List (ℕ × List ℕ) := decodeGroup [0x1404061001006191, 0x10040610014061b1, 0x10040610014061c1, 0x10040610014061d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_13 : ∀ m ∈ g27_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_13 all_nil (by decide +kernel)

def g27_14 : List (ℕ × List ℕ) := decodeGroup [0x140803100080c121, 0xa040188004132, 0x140803100080c131, 0xa040188004152]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_14 : ∀ m ∈ g27_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_14 all_nil (by decide +kernel)

def g27_15 : List (ℕ × List ℕ) := decodeGroup [0x140803100080c151, 0x140803100080c141, 0x140403100100c261, 0xa020188008272]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_15 : ∀ m ∈ g27_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_15 all_nil (by decide +kernel)

def g27_16 : List (ℕ × List ℕ) := decodeGroup [0x140403100100c271, 0xa020188008292, 0x140403100100c291, 0x140403100100c281]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_16 : ∀ m ∈ g27_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_16 all_nil (by decide +kernel)

def g27_17 : List (ℕ × List ℕ) := decodeGroup [0x100403100140c2a1, 0x802018800a2b2, 0x100403100140c2b1, 0x802018800a2d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_17 : ∀ m ∈ g27_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_17 all_nil (by decide +kernel)

def g27_18 : List (ℕ × List ℕ) := decodeGroup [0x100403100140c2d1, 0x100403100140c2c1, 0x140c0310010040a1, 0x140c0310010040b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_18 : ∀ m ∈ g27_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_18 all_nil (by decide +kernel)

def g27_19 : List (ℕ × List ℕ) := decodeGroup [0x140c0310010040c1, 0x140c0310010040d1, 0x100c0310014040e1, 0x100c0310014040f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_19 : ∀ m ∈ g27_19, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_19 all_nil (by decide +kernel)

def g27_20 : List (ℕ × List ℕ) := decodeGroup [0x100c031001404101, 0x80c031001408221, 0x80c031001408231, 0x80c031001408241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_20 : ∀ m ∈ g27_20, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_20 all_nil (by decide +kernel)

def g27_21 : List (ℕ × List ℕ) := decodeGroup [0x80c031001408251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_21 : ∀ m ∈ g27_21, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_21 all_nil (by decide +kernel)

def g27 : List (ℕ × List ℕ) := decodeGroup [0xa040101806203]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27 : ∀ m ∈ g27, Dead 8 m.1 m.2 :=
  dead_group (g27_1 ++ (g27_2 ++ (g27_3 ++ (g27_4 ++ (g27_5 ++ (g27_6 ++ (g27_7 ++ (g27_8 ++ (g27_9 ++ (g27_10 ++ (g27_11 ++ (g27_12 ++ (g27_13 ++ (g27_14 ++ (g27_15 ++ (g27_16 ++ (g27_17 ++ (g27_18 ++ (g27_19 ++ (g27_20 ++ g27_21)))))))))))))))))))) 6 8 g27 (all_append d27_1 (all_append d27_2 (all_append d27_3 (all_append d27_4 (all_append d27_5 (all_append d27_6 (all_append d27_7 (all_append d27_8 (all_append d27_9 (all_append d27_10 (all_append d27_11 (all_append d27_12 (all_append d27_13 (all_append d27_14 (all_append d27_15 (all_append d27_16 (all_append d27_17 (all_append d27_18 (all_append d27_19 (all_append d27_20 d27_21)))))))))))))))))))) (by decide +kernel)

def g28_1 : List (ℕ × List ℕ) := decodeGroup [0xa0401018062e2, 0x1408020300c422e1, 0xa0401018421f2, 0xa0401018061f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_1 : ∀ m ∈ g28_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_1 all_nil (by decide +kernel)

def g28_2 : List (ℕ × List ℕ) := decodeGroup [0x1408020300c421f1, 0xa040100c0c2e2, 0x14080201818422e1, 0xa040100c421e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_2 : ∀ m ∈ g28_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_2 all_nil (by decide +kernel)

def g28_3 : List (ℕ × List ℕ) := decodeGroup [0xa040100c0c1e2, 0x14080201818421e1, 0xa040300c044f2, 0x14080601808424f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_3 : ∀ m ∈ g28_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_3 all_nil (by decide +kernel)

def g28_4 : List (ℕ × List ℕ) := decodeGroup [0xa040300c05192, 0x1408060180843191, 0xa040300c04462, 0x1408060180842461]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_4 : ∀ m ∈ g28_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_4 all_nil (by decide +kernel)

def g28_5 : List (ℕ × List ℕ) := decodeGroup [0xa040300c051a2, 0x14080601808431a1, 0xa020300c08e32, 0x1404060181042e31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_5 : ∀ m ∈ g28_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_5 all_nil (by decide +kernel)

def g28_6 : List (ℕ × List ℕ) := decodeGroup [0x501018071b3, 0xa020300c431b2, 0xa020300c091b2, 0x14040601810431b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_6 : ∀ m ∈ g28_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_6 all_nil (by decide +kernel)

def g28_7 : List (ℕ × List ℕ) := decodeGroup [0xa020300c08d22, 0x1404060181042d21, 0x501018071c3, 0xa020300c431c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_7 : ∀ m ∈ g28_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_7 all_nil (by decide +kernel)

def g28_8 : List (ℕ × List ℕ) := decodeGroup [0xa020300c091c2, 0x14040601810431c1, 0x8020300c0b032, 0x1004060181443031]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_8 : ∀ m ∈ g28_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_8 all_nil (by decide +kernel)

def g28_9 : List (ℕ × List ℕ) := decodeGroup [0x8020300c0b1d2, 0x10040601814431d1, 0x8020300c0af62, 0x1004060181442f61]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_9 : ∀ m ∈ g28_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_9 all_nil (by decide +kernel)

def g28_10 : List (ℕ × List ℕ) := decodeGroup [0x8020300c0b1e2, 0x10040601814431e1, 0xa04010840c1f2, 0x14080210818061f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_10 : ∀ m ∈ g28_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_10 all_nil (by decide +kernel)

def g28_11 : List (ℕ × List ℕ) := decodeGroup [0x1408021081806211, 0x1408061080806071, 0x1408061080806081, 0x1404061081006171]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_11 : ∀ m ∈ g28_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_11 all_nil (by decide +kernel)

def g28_12 : List (ℕ × List ℕ) := decodeGroup [0x1404061081006191, 0x10040610814061b1, 0x10040610814061d1, 0x140803108080c131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_12 : ∀ m ∈ g28_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_12 all_nil (by decide +kernel)

def g28_13 : List (ℕ × List ℕ) := decodeGroup [0x140803108080c141, 0x140403108100c271, 0x140403108100c281, 0x100403108140c2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_13 : ∀ m ∈ g28_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_13 all_nil (by decide +kernel)

def g28_14 : List (ℕ × List ℕ) := decodeGroup [0x100403108140c2c1, 0x140c0310810040a1, 0x140c0310810040b1, 0x100c0310814040e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_14 : ∀ m ∈ g28_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_14 all_nil (by decide +kernel)

def g28_15 : List (ℕ × List ℕ) := decodeGroup [0x100c0310814040f1, 0x80c031081408221, 0x80c031081408231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_15 : ∀ m ∈ g28_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_15 all_nil (by decide +kernel)

def g28 : List (ℕ × List ℕ) := decodeGroup [0xa040101806213]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28 : ∀ m ∈ g28, Dead 8 m.1 m.2 :=
  dead_group (g28_1 ++ (g28_2 ++ (g28_3 ++ (g28_4 ++ (g28_5 ++ (g28_6 ++ (g28_7 ++ (g28_8 ++ (g28_9 ++ (g28_10 ++ (g28_11 ++ (g28_12 ++ (g28_13 ++ (g28_14 ++ g28_15)))))))))))))) 6 8 g28 (all_append d28_1 (all_append d28_2 (all_append d28_3 (all_append d28_4 (all_append d28_5 (all_append d28_6 (all_append d28_7 (all_append d28_8 (all_append d28_9 (all_append d28_10 (all_append d28_11 (all_append d28_12 (all_append d28_13 (all_append d28_14 d28_15)))))))))))))) (by decide +kernel)

def g29_1 : List (ℕ × List ℕ) := decodeGroup [0xc0301014082e2, 0x18060202810442e1, 0xc030101444242, 0xc030101408242]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_1 : ∀ m ∈ g29_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_1 all_nil (by decide +kernel)

def g29_2 : List (ℕ × List ℕ) := decodeGroup [0x1806020281044241, 0xc03010100a2e2, 0x18060202014442e1, 0xc030101044252]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_2 : ∀ m ∈ g29_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_2 all_nil (by decide +kernel)

def g29_3 : List (ℕ × List ℕ) := decodeGroup [0xc03010100a252, 0x1806020201444251, 0xc030281004612, 0x1806050200844611]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_3 : ∀ m ∈ g29_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_3 all_nil (by decide +kernel)

def g29_4 : List (ℕ × List ℕ) := decodeGroup [0xc0302810051f2, 0x18060502008451f1, 0xc0302810047f2, 0x18060502008447f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_4 : ∀ m ∈ g29_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_4 all_nil (by decide +kernel)

def g29_5 : List (ℕ × List ℕ) := decodeGroup [0xc030281005202, 0x1806050200845201, 0xc020281006c12, 0x1804050200c44c11]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_5 : ∀ m ∈ g29_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_5 all_nil (by decide +kernel)

def g29_6 : List (ℕ × List ℕ) := decodeGroup [0xc020281007212, 0x1804050200c45211, 0xc020281006df2, 0x1804050200c44df1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_6 : ∀ m ∈ g29_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_6 all_nil (by decide +kernel)

def g29_7 : List (ℕ × List ℕ) := decodeGroup [0xc020281007222, 0x1804050200c45221, 0x602028100d232, 0xc04050201845231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_7 : ∀ m ∈ g29_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_7 all_nil (by decide +kernel)

def g29_8 : List (ℕ × List ℕ) := decodeGroup [0x30101409243, 0x6020281045242, 0x602028100d242, 0xc04050201845241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_8 : ∀ m ∈ g29_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_8 all_nil (by decide +kernel)

def g29_9 : List (ℕ × List ℕ) := decodeGroup [0x602028100d252, 0xc04050201845251, 0x30101409263, 0x6020281045262]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_9 : ∀ m ∈ g29_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_9 all_nil (by decide +kernel)

def g29_10 : List (ℕ × List ℕ) := decodeGroup [0x602028100d262, 0xc04050201845261, 0x1806021101408221, 0xc030108808232]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_10 : ∀ m ∈ g29_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_10 all_nil (by decide +kernel)

def g29_11 : List (ℕ × List ℕ) := decodeGroup [0xc03010880a232, 0x1806021101408231, 0x18060511008080a1, 0x18060511008080b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_11 : ∀ m ∈ g29_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_11 all_nil (by decide +kernel)

def g29_12 : List (ℕ × List ℕ) := decodeGroup [0x1804051100c08171, 0x1804051100c08191, 0xc04051101808271, 0xc04051101808281]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_12 : ∀ m ∈ g29_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_12 all_nil (by decide +kernel)

def g29_13 : List (ℕ × List ℕ) := decodeGroup [0x180604110080a0e1, 0x180604110080a0f1, 0x1804041100c0a1b1, 0x1804041100c0a1d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_13 : ∀ m ∈ g29_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_13 all_nil (by decide +kernel)

def g29_14 : List (ℕ × List ℕ) := decodeGroup [0xc0404110180a2b1, 0xc0404110180a2c1, 0x180a041100c04071, 0x180a041100c04081]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_14 : ∀ m ∈ g29_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_14 all_nil (by decide +kernel)

def g29_15 : List (ℕ × List ℕ) := decodeGroup [0xc0a041101804131, 0xc0a041101804141]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_15 : ∀ m ∈ g29_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_15 all_nil (by decide +kernel)

def g29 : List (ℕ × List ℕ) := decodeGroup [0xc030101408223]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29 : ∀ m ∈ g29, Dead 8 m.1 m.2 :=
  dead_group (g29_1 ++ (g29_2 ++ (g29_3 ++ (g29_4 ++ (g29_5 ++ (g29_6 ++ (g29_7 ++ (g29_8 ++ (g29_9 ++ (g29_10 ++ (g29_11 ++ (g29_12 ++ (g29_13 ++ (g29_14 ++ g29_15)))))))))))))) 6 8 g29 (all_append d29_1 (all_append d29_2 (all_append d29_3 (all_append d29_4 (all_append d29_5 (all_append d29_6 (all_append d29_7 (all_append d29_8 (all_append d29_9 (all_append d29_10 (all_append d29_11 (all_append d29_12 (all_append d29_13 (all_append d29_14 d29_15)))))))))))))) (by decide +kernel)

def g30_1 : List (ℕ × List ℕ) := decodeGroup [0xc030101446252, 0xc030101408252, 0x1806020281046251, 0xc0301014082e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_1 : ∀ m ∈ g30_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_1 all_nil (by decide +kernel)

def g30_2 : List (ℕ × List ℕ) := decodeGroup [0x18060202810462e1, 0xc030101046242, 0xc03010100a242, 0x1806020201446241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_2 : ∀ m ∈ g30_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_2 all_nil (by decide +kernel)

def g30_3 : List (ℕ × List ℕ) := decodeGroup [0xc03010100a2e2, 0x18060202014462e1, 0xc030281005272, 0x1806050200847271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_3 : ∀ m ∈ g30_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_3 all_nil (by decide +kernel)

def g30_4 : List (ℕ × List ℕ) := decodeGroup [0xc0302810046c2, 0x18060502008466c1, 0xc030281005282, 0x1806050200847281]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_4 : ∀ m ∈ g30_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_4 all_nil (by decide +kernel)

def g30_5 : List (ℕ × List ℕ) := decodeGroup [0xc030281004772, 0x1806050200846771, 0xc020281007292, 0x1804050200c47291]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_5 : ∀ m ∈ g30_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_5 all_nil (by decide +kernel)

def g30_6 : List (ℕ × List ℕ) := decodeGroup [0xc020281006cc2, 0x1804050200c46cc1, 0xc0202810072a2, 0x1804050200c472a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_6 : ∀ m ∈ g30_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_6 all_nil (by decide +kernel)

def g30_7 : List (ℕ × List ℕ) := decodeGroup [0xc020281006d72, 0x1804050200c46d71, 0x602028100d2b2, 0xc040502018472b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_7 : ∀ m ∈ g30_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_7 all_nil (by decide +kernel)

def g30_8 : List (ℕ × List ℕ) := decodeGroup [0x602028100d2c2, 0xc040502018472c1, 0x602028100d2d2, 0xc040502018472d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_8 : ∀ m ∈ g30_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_8 all_nil (by decide +kernel)

def g30_9 : List (ℕ × List ℕ) := decodeGroup [0x602028100d2e2, 0xc040502018472e1, 0x1806021181408231, 0x18060511808080b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_9 : ∀ m ∈ g30_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_9 all_nil (by decide +kernel)

def g30_10 : List (ℕ × List ℕ) := decodeGroup [0x6020288c0c272, 0xc04051181808271, 0xc030208c040f2, 0x180604118080a0f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_10 : ∀ m ∈ g30_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_10 all_nil (by decide +kernel)

def g30_11 : List (ℕ × List ℕ) := decodeGroup [0xc0404118180a2b1, 0x180a041180c04071, 0x180a041180c04081, 0xc0a041181804131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_11 : ∀ m ∈ g30_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_11 all_nil (by decide +kernel)

def g30 : List (ℕ × List ℕ) := decodeGroup [0xc030101408233]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30 : ∀ m ∈ g30, Dead 8 m.1 m.2 :=
  dead_group (g30_1 ++ (g30_2 ++ (g30_3 ++ (g30_4 ++ (g30_5 ++ (g30_6 ++ (g30_7 ++ (g30_8 ++ (g30_9 ++ (g30_10 ++ g30_11)))))))))) 6 8 g30 (all_append d30_1 (all_append d30_2 (all_append d30_3 (all_append d30_4 (all_append d30_5 (all_append d30_6 (all_append d30_7 (all_append d30_8 (all_append d30_9 (all_append d30_10 d30_11)))))))))) (by decide +kernel)

def g31_1 : List (ℕ × List ℕ) := decodeGroup [0xc0301014082e2, 0x18060202810482e1, 0xc030101448222, 0xc030101408222]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_1 : ∀ m ∈ g31_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_1 all_nil (by decide +kernel)

def g31_2 : List (ℕ × List ℕ) := decodeGroup [0x1806020281048221, 0xc03010100a2e2, 0x18060202014482e1, 0xc030101048232]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_2 : ∀ m ∈ g31_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_2 all_nil (by decide +kernel)

def g31_3 : List (ℕ × List ℕ) := decodeGroup [0xc03010100a232, 0x1806020201448231, 0xc030281004632, 0x1806050200848631]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_3 : ∀ m ∈ g31_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_3 all_nil (by decide +kernel)

def g31_4 : List (ℕ × List ℕ) := decodeGroup [0xc0302810052f2, 0x18060502008492f1, 0xc030281004812, 0x1806050200848811]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_4 : ∀ m ∈ g31_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_4 all_nil (by decide +kernel)

def g31_5 : List (ℕ × List ℕ) := decodeGroup [0xc030281005302, 0x1806050200849301, 0xc020281006c32, 0x1804050200c48c31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_5 : ∀ m ∈ g31_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_5 all_nil (by decide +kernel)

def g31_6 : List (ℕ × List ℕ) := decodeGroup [0xc020281007312, 0x1804050200c49311, 0xc020281006e12, 0x1804050200c48e11]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_6 : ∀ m ∈ g31_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_6 all_nil (by decide +kernel)

def g31_7 : List (ℕ × List ℕ) := decodeGroup [0xc020281007322, 0x1804050200c49321, 0x602028100d332, 0xc04050201849331]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_7 : ∀ m ∈ g31_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_7 all_nil (by decide +kernel)

def g31_8 : List (ℕ × List ℕ) := decodeGroup [0x602028100d342, 0xc04050201849341, 0x602028100d352, 0xc04050201849351]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_8 : ∀ m ∈ g31_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_8 all_nil (by decide +kernel)

def g31_9 : List (ℕ × List ℕ) := decodeGroup [0x602028100d362, 0xc04050201849361, 0xc03010900a222, 0x1806021201408221]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_9 : ∀ m ∈ g31_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_9 all_nil (by decide +kernel)

def g31_10 : List (ℕ × List ℕ) := decodeGroup [0xc030109008232, 0x1806021201408231, 0x1806021201408241, 0x60180848253]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_10 : ∀ m ∈ g31_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_10 all_nil (by decide +kernel)

def g31_11 : List (ℕ × List ℕ) := decodeGroup [0xc030109008252, 0xc03010900a252, 0x1806021201408251, 0x18060512008080a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_11 : ∀ m ∈ g31_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_11 all_nil (by decide +kernel)

def g31_12 : List (ℕ × List ℕ) := decodeGroup [0x18060512008080b1, 0x18060512008080c1, 0x1804051200c08171, 0x1804051200c08191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_12 : ∀ m ∈ g31_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_12 all_nil (by decide +kernel)

def g31_13 : List (ℕ × List ℕ) := decodeGroup [0x602028900c272, 0xc04051201808271, 0x602028900c282, 0xc04051201808281]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_13 : ∀ m ∈ g31_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_13 all_nil (by decide +kernel)

def g31_14 : List (ℕ × List ℕ) := decodeGroup [0xc04051201808291, 0x180604120080a0e1, 0x180604120080a0f1, 0x180604120080a101]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_14 : ∀ m ∈ g31_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_14 all_nil (by decide +kernel)

def g31_15 : List (ℕ × List ℕ) := decodeGroup [0x1804041200c0a1b1, 0x1804041200c0a1d1, 0x602020900c2a2, 0xc0404120180a2a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_15 : ∀ m ∈ g31_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_15 all_nil (by decide +kernel)

def g31_16 : List (ℕ × List ℕ) := decodeGroup [0xc0404120180a2b1, 0xc0404120180a2c1, 0x602020900c2d2, 0xc0404120180a2d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_16 : ∀ m ∈ g31_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_16 all_nil (by decide +kernel)

def g31_17 : List (ℕ × List ℕ) := decodeGroup [0x180a041200c04071, 0x180a041200c04081, 0xc0a041201804121, 0xc0a041201804131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_17 : ∀ m ∈ g31_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_17 all_nil (by decide +kernel)

def g31_18 : List (ℕ × List ℕ) := decodeGroup [0xc0a041201804141, 0x80a0412018061f1, 0x80a041201806211]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_18 : ∀ m ∈ g31_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_18 all_nil (by decide +kernel)

def g31 : List (ℕ × List ℕ) := decodeGroup [0xc030101408243]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31 : ∀ m ∈ g31, Dead 8 m.1 m.2 :=
  dead_group (g31_1 ++ (g31_2 ++ (g31_3 ++ (g31_4 ++ (g31_5 ++ (g31_6 ++ (g31_7 ++ (g31_8 ++ (g31_9 ++ (g31_10 ++ (g31_11 ++ (g31_12 ++ (g31_13 ++ (g31_14 ++ (g31_15 ++ (g31_16 ++ (g31_17 ++ g31_18))))))))))))))))) 6 8 g31 (all_append d31_1 (all_append d31_2 (all_append d31_3 (all_append d31_4 (all_append d31_5 (all_append d31_6 (all_append d31_7 (all_append d31_8 (all_append d31_9 (all_append d31_10 (all_append d31_11 (all_append d31_12 (all_append d31_13 (all_append d31_14 (all_append d31_15 (all_append d31_16 (all_append d31_17 d31_18))))))))))))))))) (by decide +kernel)

def g32_1 : List (ℕ × List ℕ) := decodeGroup [0xc0301014082e2, 0x180602028104a2e1, 0xc03010144a232, 0xc030101408232]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_1 : ∀ m ∈ g32_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_1 all_nil (by decide +kernel)

def g32_2 : List (ℕ × List ℕ) := decodeGroup [0x180602028104a231, 0xc03010100a2e2, 0x180602020144a2e1, 0xc03010104a222]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_2 : ∀ m ∈ g32_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_2 all_nil (by decide +kernel)

def g32_3 : List (ℕ × List ℕ) := decodeGroup [0xc03010100a222, 0x180602020144a221, 0xc030281004752, 0x180605020084a751]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_3 : ∀ m ∈ g32_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_3 all_nil (by decide +kernel)

def g32_4 : List (ℕ × List ℕ) := decodeGroup [0xc030281005372, 0x180605020084b371, 0xc0302810046e2, 0x180605020084a6e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_4 : ∀ m ∈ g32_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_4 all_nil (by decide +kernel)

def g32_5 : List (ℕ × List ℕ) := decodeGroup [0xc030281005382, 0x180605020084b381, 0xc020281006d52, 0x1804050200c4ad51]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_5 : ∀ m ∈ g32_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_5 all_nil (by decide +kernel)

def g32_6 : List (ℕ × List ℕ) := decodeGroup [0xc020281007392, 0x1804050200c4b391, 0xc020281006ce2, 0x1804050200c4ace1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_6 : ∀ m ∈ g32_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_6 all_nil (by decide +kernel)

def g32_7 : List (ℕ × List ℕ) := decodeGroup [0xc0202810073a2, 0x1804050200c4b3a1, 0x602028100d3b2, 0xc0405020184b3b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_7 : ∀ m ∈ g32_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_7 all_nil (by decide +kernel)

def g32_8 : List (ℕ × List ℕ) := decodeGroup [0x602028100d3c2, 0xc0405020184b3c1, 0x602028100d3d2, 0xc0405020184b3d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_8 : ∀ m ∈ g32_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_8 all_nil (by decide +kernel)

def g32_9 : List (ℕ × List ℕ) := decodeGroup [0x602028100d3e2, 0xc0405020184b3e1, 0xc030109408222, 0x1806021281408221]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_9 : ∀ m ∈ g32_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_9 all_nil (by decide +kernel)

def g32_10 : List (ℕ × List ℕ) := decodeGroup [0xc03010940a232, 0x1806021281408231, 0x1806021281408251, 0x18060512808080a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_10 : ∀ m ∈ g32_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_10 all_nil (by decide +kernel)

def g32_11 : List (ℕ × List ℕ) := decodeGroup [0x18060512808080b1, 0x18060512808080c1, 0x1804051280c08171, 0x1804051280c08191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_11 : ∀ m ∈ g32_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_11 all_nil (by decide +kernel)

def g32_12 : List (ℕ × List ℕ) := decodeGroup [0xc04051281808271, 0xc04051281808281, 0xc04051281808291, 0x180604128080a0e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_12 : ∀ m ∈ g32_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_12 all_nil (by decide +kernel)

def g32_13 : List (ℕ × List ℕ) := decodeGroup [0xc0302094040f2, 0x180604128080a0f1, 0x180604128080a101, 0x1804041280c0a1b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_13 : ∀ m ∈ g32_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_13 all_nil (by decide +kernel)

def g32_14 : List (ℕ × List ℕ) := decodeGroup [0x1804041280c0a1d1, 0xc0404128180a2b1, 0xc0404128180a2c1, 0xc0404128180a2d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_14 : ∀ m ∈ g32_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_14 all_nil (by decide +kernel)

def g32_15 : List (ℕ × List ℕ) := decodeGroup [0x180a041280c04071, 0x180a041280c04081, 0xc0a041281804121, 0xc0a041281804131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_15 : ∀ m ∈ g32_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_15 all_nil (by decide +kernel)

def g32_16 : List (ℕ × List ℕ) := decodeGroup [0xc0a041281804141, 0x80a0412818061f1, 0x80a041281806211]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_16 : ∀ m ∈ g32_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_16 all_nil (by decide +kernel)

def g32 : List (ℕ × List ℕ) := decodeGroup [0xc030101408253]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32 : ∀ m ∈ g32, Dead 8 m.1 m.2 :=
  dead_group (g32_1 ++ (g32_2 ++ (g32_3 ++ (g32_4 ++ (g32_5 ++ (g32_6 ++ (g32_7 ++ (g32_8 ++ (g32_9 ++ (g32_10 ++ (g32_11 ++ (g32_12 ++ (g32_13 ++ (g32_14 ++ (g32_15 ++ g32_16))))))))))))))) 6 8 g32 (all_append d32_1 (all_append d32_2 (all_append d32_3 (all_append d32_4 (all_append d32_5 (all_append d32_6 (all_append d32_7 (all_append d32_8 (all_append d32_9 (all_append d32_10 (all_append d32_11 (all_append d32_12 (all_append d32_13 (all_append d32_14 (all_append d32_15 d32_16))))))))))))))) (by decide +kernel)

def g33_1 : List (ℕ × List ℕ) := decodeGroup [0xa0301018082e2, 0x140602030104c2e1, 0xa03010184c282, 0xa030101808282]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_1 : ∀ m ∈ g33_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_1 all_nil (by decide +kernel)

def g33_2 : List (ℕ × List ℕ) := decodeGroup [0x140602030104c281, 0xa03010100c2e2, 0x140602020184c2e1, 0xa03010104c292]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_2 : ∀ m ∈ g33_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_2 all_nil (by decide +kernel)

def g33_3 : List (ℕ × List ℕ) := decodeGroup [0xa03010100c292, 0x140602020184c291, 0xa030301004652, 0x140606020084c651]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_3 : ∀ m ∈ g33_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_3 all_nil (by decide +kernel)

def g33_4 : List (ℕ × List ℕ) := decodeGroup [0xa0303010053f2, 0x140606020084d3f1, 0xa030301004832, 0x140606020084c831]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_4 : ∀ m ∈ g33_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_4 all_nil (by decide +kernel)

def g33_5 : List (ℕ × List ℕ) := decodeGroup [0xa030301005402, 0x140606020084d401, 0xa020301006c52, 0x1404060200c4cc51]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_5 : ∀ m ∈ g33_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_5 all_nil (by decide +kernel)

def g33_6 : List (ℕ × List ℕ) := decodeGroup [0xa020301007412, 0x1404060200c4d411, 0xa020301006e32, 0x1404060200c4ce31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_6 : ∀ m ∈ g33_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_6 all_nil (by decide +kernel)

def g33_7 : List (ℕ × List ℕ) := decodeGroup [0xa020301007422, 0x1404060200c4d421, 0x602030100b232, 0xc0406020144d231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_7 : ∀ m ∈ g33_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_7 all_nil (by decide +kernel)

def g33_8 : List (ℕ × List ℕ) := decodeGroup [0x602030100b432, 0xc0406020144d431, 0x602030100b332, 0xc0406020144d331]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_8 : ∀ m ∈ g33_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_8 all_nil (by decide +kernel)

def g33_9 : List (ℕ × List ℕ) := decodeGroup [0x602030100b442, 0xc0406020144d441, 0x1406021301808261, 0xa030109808272]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_9 : ∀ m ∈ g33_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_9 all_nil (by decide +kernel)

def g33_10 : List (ℕ × List ℕ) := decodeGroup [0xa03010980c272, 0x1406021301808271, 0xa03010980c282, 0x1406021301808281]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_10 : ∀ m ∈ g33_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_10 all_nil (by decide +kernel)

def g33_11 : List (ℕ × List ℕ) := decodeGroup [0xa030109808292, 0x1406021301808291, 0x14060613008080a1, 0x14060613008080b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_11 : ∀ m ∈ g33_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_11 all_nil (by decide +kernel)

def g33_12 : List (ℕ × List ℕ) := decodeGroup [0x14060613008080c1, 0x1404061300c08171, 0x1404061300c08191, 0xc04061301408221]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_12 : ∀ m ∈ g33_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_12 all_nil (by decide +kernel)

def g33_13 : List (ℕ × List ℕ) := decodeGroup [0xc04061301408231, 0xc04061301408241, 0xc04061301408251, 0x140604130080c121]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_13 : ∀ m ∈ g33_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_13 all_nil (by decide +kernel)

def g33_14 : List (ℕ × List ℕ) := decodeGroup [0x140604130080c131, 0x140604130080c141, 0x1404041300c0c1f1, 0x1404041300c0c211]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_14 : ∀ m ∈ g33_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_14 all_nil (by decide +kernel)

def g33_15 : List (ℕ × List ℕ) := decodeGroup [0xc0404130140c2a1, 0xc0404130140c2b1, 0xc0404130140c2d1, 0xc0404130140c2c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_15 : ∀ m ∈ g33_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_15 all_nil (by decide +kernel)

def g33_16 : List (ℕ × List ℕ) := decodeGroup [0x140c041300c04071, 0x140c041300c04081, 0xc0c0413014040e1, 0xc0c0413014040f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_16 : ∀ m ∈ g33_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_16 all_nil (by decide +kernel)

def g33_17 : List (ℕ × List ℕ) := decodeGroup [0xc0c041301404101, 0x80c0413014061b1, 0x80c0413014061d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_17 : ∀ m ∈ g33_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_17 all_nil (by decide +kernel)

def g33 : List (ℕ × List ℕ) := decodeGroup [0xa030101808263]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33 : ∀ m ∈ g33, Dead 8 m.1 m.2 :=
  dead_group (g33_1 ++ (g33_2 ++ (g33_3 ++ (g33_4 ++ (g33_5 ++ (g33_6 ++ (g33_7 ++ (g33_8 ++ (g33_9 ++ (g33_10 ++ (g33_11 ++ (g33_12 ++ (g33_13 ++ (g33_14 ++ (g33_15 ++ (g33_16 ++ g33_17)))))))))))))))) 6 8 g33 (all_append d33_1 (all_append d33_2 (all_append d33_3 (all_append d33_4 (all_append d33_5 (all_append d33_6 (all_append d33_7 (all_append d33_8 (all_append d33_9 (all_append d33_10 (all_append d33_11 (all_append d33_12 (all_append d33_13 (all_append d33_14 (all_append d33_15 (all_append d33_16 d33_17)))))))))))))))) (by decide +kernel)

def g34_1 : List (ℕ × List ℕ) := decodeGroup [0xa03010184e292, 0xa030101808292, 0x140602030104e291, 0xa0301018082e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_1 : ∀ m ∈ g34_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_1 all_nil (by decide +kernel)

def g34_2 : List (ℕ × List ℕ) := decodeGroup [0x140602030104e2e1, 0xa03010104e282, 0xa03010100c282, 0x140602020184e281]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_2 : ∀ m ∈ g34_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_2 all_nil (by decide +kernel)

def g34_3 : List (ℕ × List ℕ) := decodeGroup [0xa03010100c2e2, 0x140602020184e2e1, 0xa030301005452, 0x140606020084f451]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_3 : ∀ m ∈ g34_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_3 all_nil (by decide +kernel)

def g34_4 : List (ℕ × List ℕ) := decodeGroup [0xa030301004702, 0x140606020084e701, 0xa030301005462, 0x140606020084f461]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_4 : ∀ m ∈ g34_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_4 all_nil (by decide +kernel)

def g34_5 : List (ℕ × List ℕ) := decodeGroup [0xa0303010047b2, 0x140606020084e7b1, 0xa020301007472, 0x1404060200c4f471]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_5 : ∀ m ∈ g34_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_5 all_nil (by decide +kernel)

def g34_6 : List (ℕ × List ℕ) := decodeGroup [0xa020301006d02, 0x1404060200c4ed01, 0xa020301007482, 0x1404060200c4f481]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_6 : ∀ m ∈ g34_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_6 all_nil (by decide +kernel)

def g34_7 : List (ℕ × List ℕ) := decodeGroup [0xa020301006db2, 0x1404060200c4edb1, 0x30101809493, 0x602030104f492]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_7 : ∀ m ∈ g34_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_7 all_nil (by decide +kernel)

def g34_8 : List (ℕ × List ℕ) := decodeGroup [0x602030100b492, 0xc0406020144f491, 0x602030100b2c2, 0xc0406020144f2c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_8 : ∀ m ∈ g34_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_8 all_nil (by decide +kernel)

def g34_9 : List (ℕ × List ℕ) := decodeGroup [0x301018094a3, 0x602030104f4a2, 0x602030100b4a2, 0xc0406020144f4a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_9 : ∀ m ∈ g34_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_9 all_nil (by decide +kernel)

def g34_10 : List (ℕ × List ℕ) := decodeGroup [0x602030100b3d2, 0xc0406020144f3d1, 0x1406021381808271, 0x14060613808080b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_10 : ∀ m ∈ g34_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_10 all_nil (by decide +kernel)

def g34 : List (ℕ × List ℕ) := decodeGroup [0xa030101808273]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34 : ∀ m ∈ g34, Dead 8 m.1 m.2 :=
  dead_group (g34_1 ++ (g34_2 ++ (g34_3 ++ (g34_4 ++ (g34_5 ++ (g34_6 ++ (g34_7 ++ (g34_8 ++ (g34_9 ++ g34_10))))))))) 6 8 g34 (all_append d34_1 (all_append d34_2 (all_append d34_3 (all_append d34_4 (all_append d34_5 (all_append d34_6 (all_append d34_7 (all_append d34_8 (all_append d34_9 d34_10))))))))) (by decide +kernel)

def g35_1 : List (ℕ × List ℕ) := decodeGroup [0xa0301018082e2, 0x14060203010502e1, 0xa030101850262, 0xa030101808262]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_1 : ∀ m ∈ g35_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_1 all_nil (by decide +kernel)

def g35_2 : List (ℕ × List ℕ) := decodeGroup [0x1406020301050261, 0xa03010100c2e2, 0x14060202018502e1, 0xa030101050272]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_2 : ∀ m ∈ g35_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_2 all_nil (by decide +kernel)

def g35_3 : List (ℕ × List ℕ) := decodeGroup [0xa03010100c272, 0x1406020201850271, 0xa030301004672, 0x1406060200850671]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_3 : ∀ m ∈ g35_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_3 all_nil (by decide +kernel)

def g35_4 : List (ℕ × List ℕ) := decodeGroup [0xa0303010054b2, 0x14060602008514b1, 0xa030301004852, 0x1406060200850851]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_4 : ∀ m ∈ g35_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_4 all_nil (by decide +kernel)

def g35_5 : List (ℕ × List ℕ) := decodeGroup [0xa0303010054c2, 0x14060602008514c1, 0xa020301006c72, 0x1404060200c50c71]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_5 : ∀ m ∈ g35_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_5 all_nil (by decide +kernel)

def g35_6 : List (ℕ × List ℕ) := decodeGroup [0xa0203010074d2, 0x1404060200c514d1, 0xa020301006e52, 0x1404060200c50e51]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_6 : ∀ m ∈ g35_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_6 all_nil (by decide +kernel)

def g35_7 : List (ℕ × List ℕ) := decodeGroup [0xa0203010074e2, 0x1404060200c514e1, 0x602030100b252, 0xc04060201451251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_7 : ∀ m ∈ g35_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_7 all_nil (by decide +kernel)

def g35_8 : List (ℕ × List ℕ) := decodeGroup [0x602030100b4f2, 0xc040602014514f1, 0x602030100b352, 0xc04060201451351]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_8 : ∀ m ∈ g35_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_8 all_nil (by decide +kernel)

def g35_9 : List (ℕ × List ℕ) := decodeGroup [0x602030100b502, 0xc04060201451501, 0xa03010a008272, 0x1406021401808271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_9 : ∀ m ∈ g35_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_9 all_nil (by decide +kernel)

def g35_10 : List (ℕ × List ℕ) := decodeGroup [0x1406021401808281, 0x14060614008080a1, 0x14060614008080b1, 0x1404061400c08171]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_10 : ∀ m ∈ g35_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_10 all_nil (by decide +kernel)

def g35_11 : List (ℕ × List ℕ) := decodeGroup [0x1404061400c08191, 0x602030a00a232, 0xc04061401408231, 0x140604140080c131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_11 : ∀ m ∈ g35_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_11 all_nil (by decide +kernel)

def g35_12 : List (ℕ × List ℕ) := decodeGroup [0xc0404140140c2b1, 0x140c041400c04071, 0x140c041400c04081, 0xc0c0414014040e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_12 : ∀ m ∈ g35_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_12 all_nil (by decide +kernel)

def g35_13 : List (ℕ × List ℕ) := decodeGroup [0xc0c0414014040f1, 0x80c0414014061b1, 0x80c0414014061d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_13 : ∀ m ∈ g35_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_13 all_nil (by decide +kernel)

def g35 : List (ℕ × List ℕ) := decodeGroup [0xa030101808283]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35 : ∀ m ∈ g35, Dead 8 m.1 m.2 :=
  dead_group (g35_1 ++ (g35_2 ++ (g35_3 ++ (g35_4 ++ (g35_5 ++ (g35_6 ++ (g35_7 ++ (g35_8 ++ (g35_9 ++ (g35_10 ++ (g35_11 ++ (g35_12 ++ g35_13)))))))))))) 6 8 g35 (all_append d35_1 (all_append d35_2 (all_append d35_3 (all_append d35_4 (all_append d35_5 (all_append d35_6 (all_append d35_7 (all_append d35_8 (all_append d35_9 (all_append d35_10 (all_append d35_11 (all_append d35_12 d35_13)))))))))))) (by decide +kernel)

def g36_1 : List (ℕ × List ℕ) := decodeGroup [0xa0301018082e2, 0x14060203010522e1, 0xa030101852272, 0xa030101808272]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_1 : ∀ m ∈ g36_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_1 all_nil (by decide +kernel)

def g36_2 : List (ℕ × List ℕ) := decodeGroup [0x1406020301052271, 0xa03010100c2e2, 0x14060202018522e1, 0xa030101052262]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_2 : ∀ m ∈ g36_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_2 all_nil (by decide +kernel)

def g36_3 : List (ℕ × List ℕ) := decodeGroup [0xa03010100c262, 0x1406020201852261, 0xa030301004792, 0x1406060200852791]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_3 : ∀ m ∈ g36_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_3 all_nil (by decide +kernel)

def g36_4 : List (ℕ × List ℕ) := decodeGroup [0xa030301005512, 0x1406060200853511, 0xa030301004722, 0x1406060200852721]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_4 : ∀ m ∈ g36_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_4 all_nil (by decide +kernel)

def g36_5 : List (ℕ × List ℕ) := decodeGroup [0xa030301005522, 0x1406060200853521, 0xa020301006d92, 0x1404060200c52d91]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_5 : ∀ m ∈ g36_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_5 all_nil (by decide +kernel)

def g36_6 : List (ℕ × List ℕ) := decodeGroup [0xa020301007532, 0x1404060200c53531, 0xa020301006d22, 0x1404060200c52d21]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_6 : ∀ m ∈ g36_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_6 all_nil (by decide +kernel)

def g36_7 : List (ℕ × List ℕ) := decodeGroup [0xa020301007542, 0x1404060200c53541, 0x602030100b3b2, 0xc040602014533b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_7 : ∀ m ∈ g36_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_7 all_nil (by decide +kernel)

def g36_8 : List (ℕ × List ℕ) := decodeGroup [0x602030100b552, 0xc04060201453551, 0x602030100b2e2, 0xc040602014532e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_8 : ∀ m ∈ g36_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_8 all_nil (by decide +kernel)

def g36_9 : List (ℕ × List ℕ) := decodeGroup [0x602030100b562, 0xc04060201453561, 0xa03010a40c272, 0x1406021481808271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_9 : ∀ m ∈ g36_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_9 all_nil (by decide +kernel)

def g36_10 : List (ℕ × List ℕ) := decodeGroup [0xa03010a408282, 0xa03010a40c282, 0x1406021481808281, 0x1406021481808291]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_10 : ∀ m ∈ g36_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_10 all_nil (by decide +kernel)

def g36_11 : List (ℕ × List ℕ) := decodeGroup [0x14060614808080a1, 0x14060614808080b1, 0x14060614808080c1, 0x1404061480c08171]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_11 : ∀ m ∈ g36_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_11 all_nil (by decide +kernel)

def g36_12 : List (ℕ × List ℕ) := decodeGroup [0x1404061480c08191, 0xc04061481408221, 0xc04061481408231, 0x140604148080c121]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_12 : ∀ m ∈ g36_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_12 all_nil (by decide +kernel)

def g36_13 : List (ℕ × List ℕ) := decodeGroup [0xa03020a404132, 0x140604148080c131, 0x140604148080c141, 0x1404041480c0c1f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_13 : ∀ m ∈ g36_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_13 all_nil (by decide +kernel)

def g36_14 : List (ℕ × List ℕ) := decodeGroup [0x1404041480c0c211, 0x602020a40a2b2, 0xc0404148140c2b1, 0xc0404148140c2c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_14 : ∀ m ∈ g36_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_14 all_nil (by decide +kernel)

def g36_15 : List (ℕ × List ℕ) := decodeGroup [0x140c041480c04071, 0x140c041480c04081, 0xc0c0414814040e1, 0xc0c0414814040f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_15 : ∀ m ∈ g36_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_15 all_nil (by decide +kernel)

def g36_16 : List (ℕ × List ℕ) := decodeGroup [0x80c0414814061b1, 0x80c0414814061d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_16 : ∀ m ∈ g36_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_16 all_nil (by decide +kernel)

def g36 : List (ℕ × List ℕ) := decodeGroup [0xa030101808293]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36 : ∀ m ∈ g36, Dead 8 m.1 m.2 :=
  dead_group (g36_1 ++ (g36_2 ++ (g36_3 ++ (g36_4 ++ (g36_5 ++ (g36_6 ++ (g36_7 ++ (g36_8 ++ (g36_9 ++ (g36_10 ++ (g36_11 ++ (g36_12 ++ (g36_13 ++ (g36_14 ++ (g36_15 ++ g36_16))))))))))))))) 6 8 g36 (all_append d36_1 (all_append d36_2 (all_append d36_3 (all_append d36_4 (all_append d36_5 (all_append d36_6 (all_append d36_7 (all_append d36_8 (all_append d36_9 (all_append d36_10 (all_append d36_11 (all_append d36_12 (all_append d36_13 (all_append d36_14 (all_append d36_15 d36_16))))))))))))))) (by decide +kernel)

def g37_1 : List (ℕ × List ℕ) := decodeGroup [0x803010180a2e2, 0x10060203014542e1, 0x80301018542c2, 0x803010180a2c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_1 : ∀ m ∈ g37_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_1 all_nil (by decide +kernel)

def g37_2 : List (ℕ × List ℕ) := decodeGroup [0x10060203014542c1, 0x803010140c2e2, 0x10060202818542e1, 0x80301014542d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_2 : ∀ m ∈ g37_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_2 all_nil (by decide +kernel)

def g37_3 : List (ℕ × List ℕ) := decodeGroup [0x803010140c2d2, 0x10060202818542d1, 0x80303014048b2, 0x10060602808548b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_3 : ∀ m ∈ g37_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_3 all_nil (by decide +kernel)

def g37_4 : List (ℕ × List ℕ) := decodeGroup [0x8030301405572, 0x1006060280855571, 0x8030301404a32, 0x1006060280854a31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_4 : ∀ m ∈ g37_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_4 all_nil (by decide +kernel)

def g37_5 : List (ℕ × List ℕ) := decodeGroup [0x8030301405582, 0x1006060280855581, 0x8020301406eb2, 0x1004060280c54eb1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_5 : ∀ m ∈ g37_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_5 all_nil (by decide +kernel)

def g37_6 : List (ℕ × List ℕ) := decodeGroup [0x8020301407592, 0x1004060280c55591, 0x8020301407032, 0x1004060280c55031]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_6 : ∀ m ∈ g37_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_6 all_nil (by decide +kernel)

def g37_7 : List (ℕ × List ℕ) := decodeGroup [0x80203014075a2, 0x1004060280c555a1, 0x6020301409232, 0xc04060281055231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_7 : ∀ m ∈ g37_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_7 all_nil (by decide +kernel)

def g37_8 : List (ℕ × List ℕ) := decodeGroup [0x3010180b5b3, 0x60203014555b2, 0x60203014095b2, 0xc040602810555b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_8 : ∀ m ∈ g37_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_8 all_nil (by decide +kernel)

def g37_9 : List (ℕ × List ℕ) := decodeGroup [0x60203014093b2, 0xc040602810553b1, 0x3010180b5c3, 0x60203014555c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_9 : ∀ m ∈ g37_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_9 all_nil (by decide +kernel)

def g37_10 : List (ℕ × List ℕ) := decodeGroup [0x60203014095c2, 0xc040602810555c1, 0x100602150180a2a1, 0x803010a80a2b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_10 : ∀ m ∈ g37_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_10 all_nil (by decide +kernel)

def g37_11 : List (ℕ × List ℕ) := decodeGroup [0x803010a80c2b2, 0x100602150180a2b1, 0x803010a80c2c2, 0x100602150180a2c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_11 : ∀ m ∈ g37_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_11 all_nil (by decide +kernel)

def g37_12 : List (ℕ × List ℕ) := decodeGroup [0x803010a80a2d2, 0x100602150180a2d1, 0x100606150080a0e1, 0x803030a8040f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_12 : ∀ m ∈ g37_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_12 all_nil (by decide +kernel)

def g37_13 : List (ℕ × List ℕ) := decodeGroup [0x100606150080a0f1, 0x100606150080a101, 0x1004061500c0a1b1, 0x1004061500c0a1d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_13 : ∀ m ∈ g37_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_13 all_nil (by decide +kernel)

def g37_14 : List (ℕ × List ℕ) := decodeGroup [0x602030a808222, 0xc0406150100a221, 0xc0406150100a231, 0xc0406150100a251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_14 : ∀ m ∈ g37_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_14 all_nil (by decide +kernel)

def g37_15 : List (ℕ × List ℕ) := decodeGroup [0x100605150080c121, 0x803028a804132, 0x100605150080c131, 0x100605150080c141]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_15 : ∀ m ∈ g37_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_15 all_nil (by decide +kernel)

def g37_16 : List (ℕ × List ℕ) := decodeGroup [0x1004051500c0c1f1, 0x1004051500c0c211, 0xc0405150100c271, 0xc0405150100c291]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_16 : ∀ m ∈ g37_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_16 all_nil (by decide +kernel)

def g37_17 : List (ℕ × List ℕ) := decodeGroup [0xc0405150100c281, 0x100c051500c04071, 0x100c051500c04081, 0xc0c0515010040a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_17 : ∀ m ∈ g37_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_17 all_nil (by decide +kernel)

def g37_18 : List (ℕ × List ℕ) := decodeGroup [0xc0c0515010040b1, 0xc0c0515010040c1, 0x80c051501006171, 0x80c051501006191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_18 : ∀ m ∈ g37_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_18 all_nil (by decide +kernel)

def g37 : List (ℕ × List ℕ) := decodeGroup [0x803010180a2a3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37 : ∀ m ∈ g37, Dead 8 m.1 m.2 :=
  dead_group (g37_1 ++ (g37_2 ++ (g37_3 ++ (g37_4 ++ (g37_5 ++ (g37_6 ++ (g37_7 ++ (g37_8 ++ (g37_9 ++ (g37_10 ++ (g37_11 ++ (g37_12 ++ (g37_13 ++ (g37_14 ++ (g37_15 ++ (g37_16 ++ (g37_17 ++ g37_18))))))))))))))))) 6 8 g37 (all_append d37_1 (all_append d37_2 (all_append d37_3 (all_append d37_4 (all_append d37_5 (all_append d37_6 (all_append d37_7 (all_append d37_8 (all_append d37_9 (all_append d37_10 (all_append d37_11 (all_append d37_12 (all_append d37_13 (all_append d37_14 (all_append d37_15 (all_append d37_16 (all_append d37_17 d37_18))))))))))))))))) (by decide +kernel)

def g38_1 : List (ℕ × List ℕ) := decodeGroup [0x80301018562d2, 0x803010180a2d2, 0x10060203014562d1, 0x803010180a2e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_1 : ∀ m ∈ g38_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_1 all_nil (by decide +kernel)

def g38_2 : List (ℕ × List ℕ) := decodeGroup [0x10060203014562e1, 0x80301014562c2, 0x803010140c2c2, 0x10060202818562c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_2 : ∀ m ∈ g38_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_2 all_nil (by decide +kernel)

def g38_3 : List (ℕ × List ℕ) := decodeGroup [0x803010140c2e2, 0x10060202818562e1, 0x80303014055d2, 0x10060602808575d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_3 : ∀ m ∈ g38_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_3 all_nil (by decide +kernel)

def g38_4 : List (ℕ × List ℕ) := decodeGroup [0x8030301404942, 0x1006060280856941, 0x80303014055e2, 0x10060602808575e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_4 : ∀ m ∈ g38_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_4 all_nil (by decide +kernel)

def g38_5 : List (ℕ × List ℕ) := decodeGroup [0x80303014049d2, 0x10060602808569d1, 0x80203014075f2, 0x1004060280c575f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_5 : ∀ m ∈ g38_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_5 all_nil (by decide +kernel)

def g38_6 : List (ℕ × List ℕ) := decodeGroup [0x8020301406f42, 0x1004060280c56f41, 0x8020301407602, 0x1004060280c57601]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_6 : ∀ m ∈ g38_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_6 all_nil (by decide +kernel)

def g38_7 : List (ℕ × List ℕ) := decodeGroup [0x8020301406fd2, 0x1004060280c56fd1, 0x6020301409612, 0xc04060281057611]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_7 : ∀ m ∈ g38_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_7 all_nil (by decide +kernel)

def g38_8 : List (ℕ × List ℕ) := decodeGroup [0x60203014092c2, 0xc040602810572c1, 0x6020301409622, 0xc04060281057621]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_8 : ∀ m ∈ g38_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_8 all_nil (by decide +kernel)

def g38_9 : List (ℕ × List ℕ) := decodeGroup [0x6020301409352, 0xc04060281057351, 0x100602158180a2b1, 0x100605158080c131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_9 : ∀ m ∈ g38_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_9 all_nil (by decide +kernel)

def g38_10 : List (ℕ × List ℕ) := decodeGroup [0x602028ac08272, 0xc0405158100c271, 0xc0c0515810040b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_10 : ∀ m ∈ g38_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_10 all_nil (by decide +kernel)

def g38 : List (ℕ × List ℕ) := decodeGroup [0x803010180a2b3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38 : ∀ m ∈ g38, Dead 8 m.1 m.2 :=
  dead_group (g38_1 ++ (g38_2 ++ (g38_3 ++ (g38_4 ++ (g38_5 ++ (g38_6 ++ (g38_7 ++ (g38_8 ++ (g38_9 ++ g38_10))))))))) 6 8 g38 (all_append d38_1 (all_append d38_2 (all_append d38_3 (all_append d38_4 (all_append d38_5 (all_append d38_6 (all_append d38_7 (all_append d38_8 (all_append d38_9 d38_10))))))))) (by decide +kernel)

def g39_1 : List (ℕ × List ℕ) := decodeGroup [0x803010180a2e2, 0x10060203014582e1, 0x80301018582a2, 0x803010180a2a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_1 : ∀ m ∈ g39_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_1 all_nil (by decide +kernel)

def g39_2 : List (ℕ × List ℕ) := decodeGroup [0x10060203014582a1, 0x803010140c2e2, 0x10060202818582e1, 0x80301014582b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_2 : ∀ m ∈ g39_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_2 all_nil (by decide +kernel)

def g39_3 : List (ℕ × List ℕ) := decodeGroup [0x803010140c2b2, 0x10060202818582b1, 0x80303014048d2, 0x10060602808588d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_3 : ∀ m ∈ g39_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_3 all_nil (by decide +kernel)

def g39_4 : List (ℕ × List ℕ) := decodeGroup [0x8030301405632, 0x1006060280859631, 0x8030301404a52, 0x1006060280858a51]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_4 : ∀ m ∈ g39_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_4 all_nil (by decide +kernel)

def g39_5 : List (ℕ × List ℕ) := decodeGroup [0x8030301405642, 0x1006060280859641, 0x8020301406ed2, 0x1004060280c58ed1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_5 : ∀ m ∈ g39_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_5 all_nil (by decide +kernel)

def g39_6 : List (ℕ × List ℕ) := decodeGroup [0x8020301407652, 0x1004060280c59651, 0x8020301407052, 0x1004060280c59051]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_6 : ∀ m ∈ g39_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_6 all_nil (by decide +kernel)

def g39_7 : List (ℕ × List ℕ) := decodeGroup [0x8020301407662, 0x1004060280c59661, 0x6020301409252, 0xc04060281059251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_7 : ∀ m ∈ g39_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_7 all_nil (by decide +kernel)

def g39_8 : List (ℕ × List ℕ) := decodeGroup [0x6020301409672, 0xc04060281059671, 0x60203014093d2, 0xc040602810593d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_8 : ∀ m ∈ g39_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_8 all_nil (by decide +kernel)

def g39_9 : List (ℕ × List ℕ) := decodeGroup [0x6020301409682, 0xc04060281059681, 0x803010b00a2b2, 0x100602160180a2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_9 : ∀ m ∈ g39_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_9 all_nil (by decide +kernel)

def g39_10 : List (ℕ × List ℕ) := decodeGroup [0x100602160180a2c1, 0x100606160080a0e1, 0x100606160080a0f1, 0x1004061600c0a1b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_10 : ∀ m ∈ g39_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_10 all_nil (by decide +kernel)

def g39_11 : List (ℕ × List ℕ) := decodeGroup [0x1004061600c0a1d1, 0xc0406160100a231, 0x803028b004132, 0x100605160080c131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_11 : ∀ m ∈ g39_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_11 all_nil (by decide +kernel)

def g39_12 : List (ℕ × List ℕ) := decodeGroup [0x100605160080c141, 0xc0405160100c271, 0xc0405160100c281, 0x100c051600c04071]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_12 : ∀ m ∈ g39_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_12 all_nil (by decide +kernel)

def g39_13 : List (ℕ × List ℕ) := decodeGroup [0x100c051600c04081, 0xc0c0516010040a1, 0xc0c0516010040b1, 0x80c051601006171]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_13 : ∀ m ∈ g39_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_13 all_nil (by decide +kernel)

def g39_14 : List (ℕ × List ℕ) := decodeGroup [0x80c051601006191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_14 : ∀ m ∈ g39_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_14 all_nil (by decide +kernel)

def g39 : List (ℕ × List ℕ) := decodeGroup [0x803010180a2c3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39 : ∀ m ∈ g39, Dead 8 m.1 m.2 :=
  dead_group (g39_1 ++ (g39_2 ++ (g39_3 ++ (g39_4 ++ (g39_5 ++ (g39_6 ++ (g39_7 ++ (g39_8 ++ (g39_9 ++ (g39_10 ++ (g39_11 ++ (g39_12 ++ (g39_13 ++ g39_14))))))))))))) 6 8 g39 (all_append d39_1 (all_append d39_2 (all_append d39_3 (all_append d39_4 (all_append d39_5 (all_append d39_6 (all_append d39_7 (all_append d39_8 (all_append d39_9 (all_append d39_10 (all_append d39_11 (all_append d39_12 (all_append d39_13 d39_14))))))))))))) (by decide +kernel)

def g40_1 : List (ℕ × List ℕ) := decodeGroup [0x803010180a2e2, 0x100602030145a2e1, 0x803010185a2b2, 0x803010180a2b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_1 : ∀ m ∈ g40_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_1 all_nil (by decide +kernel)

def g40_2 : List (ℕ × List ℕ) := decodeGroup [0x100602030145a2b1, 0x803010140c2e2, 0x100602028185a2e1, 0x803010145a2a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_2 : ∀ m ∈ g40_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_2 all_nil (by decide +kernel)

def g40_3 : List (ℕ × List ℕ) := decodeGroup [0x803010140c2a2, 0x100602028185a2a1, 0x80303014049b2, 0x100606028085a9b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_3 : ∀ m ∈ g40_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_3 all_nil (by decide +kernel)

def g40_4 : List (ℕ × List ℕ) := decodeGroup [0x4018180b693, 0x803030145b692, 0x8030301405692, 0x100606028085b691]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_4 : ∀ m ∈ g40_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_4 all_nil (by decide +kernel)

def g40_5 : List (ℕ × List ℕ) := decodeGroup [0x8030301404962, 0x100606028085a961, 0x4018180b6a3, 0x803030145b6a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_5 : ∀ m ∈ g40_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_5 all_nil (by decide +kernel)

def g40_6 : List (ℕ × List ℕ) := decodeGroup [0x80303014056a2, 0x100606028085b6a1, 0x8020301406fb2, 0x1004060280c5afb1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_6 : ∀ m ∈ g40_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_6 all_nil (by decide +kernel)

def g40_7 : List (ℕ × List ℕ) := decodeGroup [0x80203014076b2, 0x1004060280c5b6b1, 0x8020301406f62, 0x1004060280c5af61]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_7 : ∀ m ∈ g40_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_7 all_nil (by decide +kernel)

def g40_8 : List (ℕ × List ℕ) := decodeGroup [0x80203014076c2, 0x1004060280c5b6c1, 0x6020301409332, 0xc0406028105b331]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_8 : ∀ m ∈ g40_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_8 all_nil (by decide +kernel)

def g40_9 : List (ℕ × List ℕ) := decodeGroup [0x60203014096d2, 0xc0406028105b6d1, 0x60203014092e2, 0xc0406028105b2e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_9 : ∀ m ∈ g40_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_9 all_nil (by decide +kernel)

def g40_10 : List (ℕ × List ℕ) := decodeGroup [0x60203014096e2, 0xc0406028105b6e1, 0x803010b40c2b2, 0x100602168180a2b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_10 : ∀ m ∈ g40_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_10 all_nil (by decide +kernel)

def g40_11 : List (ℕ × List ℕ) := decodeGroup [0x803010b40a2c2, 0x803010b40c2c2, 0x100602168180a2c1, 0x100602168180a2d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_11 : ∀ m ∈ g40_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_11 all_nil (by decide +kernel)

def g40_12 : List (ℕ × List ℕ) := decodeGroup [0x100606168080a0e1, 0x803030b4040f2, 0x100606168080a0f1, 0x1004061680c0a1b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_12 : ∀ m ∈ g40_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_12 all_nil (by decide +kernel)

def g40_13 : List (ℕ × List ℕ) := decodeGroup [0x1004061680c0a1d1, 0x602030b408222, 0xc0406168100a221, 0xc0406168100a231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_13 : ∀ m ∈ g40_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_13 all_nil (by decide +kernel)

def g40_14 : List (ℕ × List ℕ) := decodeGroup [0x100605168080c121, 0x100605168080c131, 0x100605168080c141, 0x1004051680c0c1f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_14 : ∀ m ∈ g40_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_14 all_nil (by decide +kernel)

def g40_15 : List (ℕ × List ℕ) := decodeGroup [0x1004051680c0c211, 0x602028b408272, 0xc0405168100c271, 0x602028b408292]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_15 : ∀ m ∈ g40_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_15 all_nil (by decide +kernel)

def g40_16 : List (ℕ × List ℕ) := decodeGroup [0xc0405168100c291, 0xc0405168100c281, 0x100c051680c04071, 0x100c051680c04081]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_16 : ∀ m ∈ g40_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_16 all_nil (by decide +kernel)

def g40_17 : List (ℕ × List ℕ) := decodeGroup [0xc0c0516810040a1, 0xc0c0516810040b1, 0xc0c0516810040c1, 0x80c051681006171]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_17 : ∀ m ∈ g40_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_17 all_nil (by decide +kernel)

def g40_18 : List (ℕ × List ℕ) := decodeGroup [0x80c051681006191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_18 : ∀ m ∈ g40_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_18 all_nil (by decide +kernel)

def g40 : List (ℕ × List ℕ) := decodeGroup [0x803010180a2d3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40 : ∀ m ∈ g40, Dead 8 m.1 m.2 :=
  dead_group (g40_1 ++ (g40_2 ++ (g40_3 ++ (g40_4 ++ (g40_5 ++ (g40_6 ++ (g40_7 ++ (g40_8 ++ (g40_9 ++ (g40_10 ++ (g40_11 ++ (g40_12 ++ (g40_13 ++ (g40_14 ++ (g40_15 ++ (g40_16 ++ (g40_17 ++ g40_18))))))))))))))))) 6 8 g40 (all_append d40_1 (all_append d40_2 (all_append d40_3 (all_append d40_4 (all_append d40_5 (all_append d40_6 (all_append d40_7 (all_append d40_8 (all_append d40_9 (all_append d40_10 (all_append d40_11 (all_append d40_12 (all_append d40_13 (all_append d40_14 (all_append d40_15 (all_append d40_16 (all_append d40_17 d40_18))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rejectN : searchZ 9 rowsN = false :=
  search_of_run (g1 ++ (g2 ++ (g3 ++ (g4 ++ (g5 ++ (g6 ++ (g7 ++ (g8 ++ (g9 ++ (g10 ++ (g11 ++ (g12 ++ (g13 ++ (g14 ++ (g15 ++ (g16 ++ (g17 ++ (g18 ++ (g19 ++ (g20 ++ (g21 ++ (g22 ++ (g23 ++ (g24 ++ (g25 ++ (g26 ++ (g27 ++ (g28 ++ (g29 ++ (g30 ++ (g31 ++ (g32 ++ (g33 ++ (g34 ++ (g35 ++ (g36 ++ (g37 ++ (g38 ++ (g39 ++ g40))))))))))))))))))))))))))))))))))))))) 7 9 rowsN (all_append d1 (all_append d2 (all_append d3 (all_append d4 (all_append d5 (all_append d6 (all_append d7 (all_append d8 (all_append d9 (all_append d10 (all_append d11 (all_append d12 (all_append d13 (all_append d14 (all_append d15 (all_append d16 (all_append d17 (all_append d18 (all_append d19 (all_append d20 (all_append d21 (all_append d22 (all_append d23 (all_append d24 (all_append d25 (all_append d26 (all_append d27 (all_append d28 (all_append d29 (all_append d30 (all_append d31 (all_append d32 (all_append d33 (all_append d34 (all_append d35 (all_append d36 (all_append d37 (all_append d38 (all_append d39 d40))))))))))))))))))))))))))))))))))))))) (by decide +kernel)

theorem reject : search 9 rows = false :=
  search_of_fast 9 rows (by rw [rows_nat]; exact rejectN)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 128, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

theorem cofactor_lower (gs : List Gate) (o : ℕ)
    (hg : ∀ g ∈ gs, legal g)
    (computes : ∀ x : Fin 5 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = target x) :
    9 < binaryCost gs :=
  bound_from_search rows rfl (by decide) reject sample_ok gs o hg computes

end PEqualNP.Outside.V_meta_130701__k13.Cofactor

namespace PEqualNP.Outside.V_meta_130701__k13.Restriction

open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

abbrev Stat := Sum Bool ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

noncomputable def charged (g : Gate) : Bool :=
  GateOp.rec true true false (fun _ => true) true g.op

noncomputable def cost (gs : List Gate) : ℕ := gs.countP charged

theorem step_account (op : GateOp) (m : ℕ) (ins : List ℕ)
    (M : ℕ → Stat) (u v : ℕ → Bool)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (hlen : ins.length ≤ 2) (hag : ∀ i j, M i = Sum.inr j → u i = v i) :
    let r := simplify op m (ins.map M)
    let original := cost [⟨op, ins⟩]
    cost r.1.toList ≤ original ∧
      (cost r.1.toList = original → ∀ j, r.2 = Sum.inr j →
        op.eval (ins.map u) = op.eval (ins.map v)) := by
  rcases hop with rfl | rfl | rfl <;>
    rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;>
    (try have ha := hag a; cases hma : M a) <;>
    (try have hb := hag b; cases hmb : M b) <;>
    simp_all [simplify, simpAnd, simpOr, simpNot, cost, charged, GateOp.eval]

theorem weakCost (n : ℕ) (gs : List Gate) : ∀ (acc : List Stat × List Gate),
    (∀ g ∈ gs, Ok g) → cost (elim n gs acc).2 ≤ cost acc.2 + cost gs := by
  induction gs with
  | nil => intros; simp [elim,cost]
  | cons g gs ih =>
    intro acc hok
    have hg := hok g List.mem_cons_self
    have h := (step_account g.op (n + acc.2.length) g.inputs
        (fun i => acc.1.getD i (Sum.inl false)) (fun _ => false) (fun _ => false)
        hg.1 hg.2 (fun _ _ _ => rfl)).1
    change cost (simplify g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList ≤ cost [g] at h
    have ht := ih (elimStep n acc g) (fun g' h' => hok g' (List.mem_cons_of_mem _ h'))
    show cost (elim n gs (elimStep n acc g)).2 ≤ _
    have hcons : cost (g::gs) = cost [g] + cost gs := List.countP_append
      (p := charged) (l₁ := [g]) (l₂ := gs)
    rw [hcons]
    have hadd : cost (elimStep n acc g).2 = cost acc.2 +
        cost (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList :=
      List.countP_append
    rw [hadd] at ht
    omega

theorem strictCost (n : ℕ) (gs : List Gate) (out j : ℕ) :
    ∀ (acc : List Stat × List Gate) (u v : List Bool),
      (∀ g ∈ gs, Ok g) → u.length = acc.1.length → v.length = acc.1.length →
      (∀ i k, acc.1.getD i (Sum.inl false) = Sum.inr k → u.getD i false = v.getD i false) →
      (elim n gs acc).1.getD out (Sum.inl false) = Sum.inr j →
      (wiresFrom gs u).getD out false ≠ (wiresFrom gs v).getD out false →
      cost (elim n gs acc).2 + 1 ≤ cost acc.2 + cost gs := by
  induction gs with
  | nil =>
    intro acc u v _ _ _ hag hj hdiff
    exact (hdiff (hag out j hj)).elim
  | cons g gs ih =>
    intro acc u v hok hu hv hag hj hdiff
    let M := fun i => acc.1.getD i (Sum.inl false)
    let r := simplify g.op (n + acc.2.length) (g.inputs.map M)
    have hg := hok g List.mem_cons_self
    have ha := step_account g.op (n + acc.2.length) g.inputs M
      (fun i => u.getD i false) (fun i => v.getD i false) hg.1 hg.2 hag
    change cost r.1.toList ≤ cost [g] ∧ _ at ha
    have hcost : cost (elimStep n acc g).2 = cost acc.2 + cost r.1.toList := by
      apply List.countP_append
    have hcons : cost (g::gs) = cost [g] + cost gs := List.countP_append
      (p := charged) (l₁ := [g]) (l₂ := gs)
    have htail (g' : Gate) (h' : g' ∈ gs) := hok g' (List.mem_cons_of_mem _ h')
    change cost (elim n gs (elimStep n acc g)).2 + 1 ≤ _
    rw [hcons]
    by_cases heq : cost r.1.toList = cost [g]
    · let U := g.op.eval (g.inputs.map fun i => u.getD i false)
      let V := g.op.eval (g.inputs.map fun i => v.getD i false)
      have hnext := ih (elimStep n acc g) (u ++ [U]) (v ++ [V]) htail
        (by simp [elimStep,hu]) (by simp [elimStep,hv]) (by
          intro i k h
          change (acc.1 ++ [r.2]).getD i (Sum.inl false) = Sum.inr k at h
          by_cases hi : i = acc.1.length
          · subst i
            rw [getD_snoc_eq] at h
            rw [← hu, getD_snoc_eq, hu, ← hv, getD_snoc_eq]
            exact ha.2 heq k h
          · rw [getD_snoc_ne _ _ _ _ hi] at h
            rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
            exact hag i k h) hj hdiff
      omega
    · have hweak := weakCost n gs (elimStep n acc g) htail
      omega

def pinStat {n : ℕ} (p : Fin (n+1)) : Fin (n+1) → Stat :=
  Fin.insertNth (α := fun _ => Stat) p (Sum.inl false) (fun j => Sum.inr j.val)

theorem pinStat_valid {n : ℕ} (p i : Fin (n+1)) : (pinStat p i).Valid n := by
  cases i using Fin.succAboveCases p
  · simp [pinStat, Stat.Valid]
  · rename_i j
    simpa [pinStat, Stat.Valid] using j.isLt

theorem pinStat_val {n : ℕ} (p i : Fin (n+1)) (y : Fin n → Bool) :
    (pinStat p i).val (List.ofFn y) = Fin.insertNth (α := fun _ => Bool) p false y i := by
  cases i using Fin.succAboveCases p
  · simp [pinStat, Stat.val]
  · rename_i j
    simp only [pinStat, Fin.insertNth_apply_succAbove, Stat.val]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),List.getElem_ofFn]

theorem getMap {α β : Type*} (f : α → β) (l : List α) (i : ℕ) (d : β) :
    (l.map f).getD i d = if h : i < l.length then f l[i] else d := by
  by_cases h : i < l.length
  · rw [dite_eq_left h,List.getD_eq_getElem _ _ (by simpa using h),List.getElem_map]
  · rw [dite_eq_right h,List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)]

theorem pinValid {n : ℕ} (p : Fin (n+1)) (l : List (Fin (n+1))) (k : ℕ) :
    ((l.map (pinStat p)).getD k (Sum.inl false)).Valid n := by
  rw [getMap]; split
  · exact pinStat_valid _ _
  · trivial

theorem pinMap {n : ℕ} (p : Fin (n+1)) (l : List (Fin (n+1))) (y : Fin n → Bool) (k : ℕ) :
    ((l.map (pinStat p)).getD k (Sum.inl false)).val (List.ofFn y) =
      (l.map (Fin.insertNth (α := fun _ => Bool) p false y)).getD k false := by
  rw [getMap,getMap]; split
  · exact pinStat_val _ _ _
  · rfl

theorem pinAgree {n : ℕ} (p : Fin (n+1)) (l : List (Fin (n+1))) (x : Fin (n+1) → Bool) (k j : ℕ)
    (h : (l.map (pinStat p)).getD k (Sum.inl false) = Sum.inr j) :
    (l.map (Function.update x p true)).getD k false = (l.map (Function.update x p false)).getD k false := by
  rw [getMap] at h
  rw [getMap,getMap]
  by_cases hk : k < l.length
  · simp only [dite_eq_left hk] at h ⊢
    have e : l[k] ≠ p := by
      intro e
      simp [e,pinStat] at h
    simp [Function.update_of_ne e]
  · simp [hk]

theorem restrict2958 : have x1 : List PEqualNP.CircuitLowerBounds.Gate → ℕ := fun (x1 : List PEqualNP.CircuitLowerBounds.Gate) => List.countP (fun (x2 : PEqualNP.CircuitLowerBounds.Gate) => PEqualNP.CircuitLowerBounds.GateOp.rec Bool.true Bool.true Bool.false (fun (x3 : ℕ) => Bool.true) Bool.true x2.op) x1; ∀ (x2 : ℕ) (x3 : Fin (x2 + (1 : ℕ))) (x4 : PEqualNP.CircuitLowerBounds.Circuit) (x5 : List (Fin (x2 + (1 : ℕ)))),   PEqualNP.MetaComplexity.FanInTwo x4 →     have x7 : (Fin (x2 + (1 : ℕ)) → Bool) → Bool := fun (x7 : Fin (x2 + (1 : ℕ)) → Bool) => x4.eval (List.map x7 x5);     (∃ (x8 : Fin (x2 + (1 : ℕ)) → Bool), x7 (Function.update x8 x3 Bool.true) ≠ x7 (Function.update x8 x3 Bool.false)) → (∃ (x9 : Fin x2 → Bool) (x10 : Fin x2 → Bool), x7 (x3.insertNth Bool.false x9) ≠ x7 (x3.insertNth Bool.false x10)) → ∃ (x10 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo x10 ∧ x1 x10.gates + (1 : ℕ) ≤ x1 x4.gates ∧ PEqualNP.MetaComplexity.circuitFun x2 x10 = fun (x11 : Fin x2 → Bool) => x7 (x3.insertNth Bool.false x11) := by
  dsimp only
  intro n p C l hfan
  intro hprobe hnc
  obtain ⟨x, hx⟩ := hprobe
  let M := l.map (pinStat p)
  let gs := C.gates
  let acc := elim n gs (M,[])
  have hok (g) (hg : g ∈ gs) : Ok g := hfan g hg
  have hval (y : Fin n → Bool) : (acc.1.getD C.output (Sum.inl false)).val
      (wiresFrom acc.2 (List.ofFn y)) = C.eval (l.map (p.insertNth false y)) := by
    let z := l.map (p.insertNth false y)
    have hi : Inv n (List.ofFn y) z (M,[]) := by
      refine ⟨by simp [M,z],?_⟩
      intro k
      exact ⟨pinValid p l k,pinMap p l y k⟩
    have he := ((inv_elim n (List.ofFn y) (by simp) gs z (M,[]) hok hi).2 C.output).2
    exact he
  cases ho : acc.1.getD C.output (Sum.inl false) with
  | inl b =>
    obtain ⟨a,c,hac⟩ := hnc
    exact (hac (by rw [← hval a, ← hval c, ho]; rfl)).elim
  | inr j =>
    let u := l.map (Function.update x p true)
    let v := l.map (Function.update x p false)
    have hdiff : (wiresFrom gs u).getD C.output false ≠ (wiresFrom gs v).getD C.output false := by
      exact hx
    have hs := strictCost n gs C.output j (M,[]) u v hok
      (by simp [u,M]) (by simp [v,M]) (pinAgree p l x) ho hdiff
    refine ⟨⟨acc.2,j⟩, elim_ok n gs (M,[]) (by simp), ?_, ?_⟩
    · change cost acc.2 + 1 ≤ cost gs
      simpa only [show cost [] = 0 from rfl, Nat.zero_add] using hs
    · funext y
      have h := hval y
      rw [ho] at h
      exact h

end PEqualNP.Outside.V_meta_130701__k13.Restriction

namespace PEqualNP.Outside.V_meta_130701__k13

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Cofactor (binaryCost isBinary legal)

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def tableSix (x : Fin 6 → Bool) : Bool :=
  (15987164951533900161 : ℕ).testBit (tableIndex x)

theorem restrictionCount (gs : List Gate) : Restriction.cost gs = binaryCost gs := by
  have charged_eq : Restriction.charged = isBinary := by
    funext g
    cases e : g.op <;> simp [Restriction.charged, isBinary, e]
  rw [Restriction.cost, binaryCost, charged_eq, List.countP_eq_length_filter]

def setPin (x : Fin 5 → Bool) : Fin 6 → Bool := (5 : Fin 6).insertNth false x

theorem tablePinned (x : Fin 5 → Bool) : tableSix (setPin x) = Cofactor.target x := by
  revert x
  decide +kernel

def inputList : List (Fin 6) := List.ofFn id

theorem inputList_map (x : Fin 6 → Bool) : inputList.map x = List.ofFn x := by
  simp [inputList]

theorem pinEssential : ∃ x : Fin 6 → Bool,
    tableSix (Function.update x (5 : Fin 6) true) ≠
      tableSix (Function.update x (5 : Fin 6) false) := by
  decide +kernel

theorem pinNonconstant : ∃ x y : Fin 5 → Bool,
    tableSix (setPin x) ≠ tableSix (setPin y) := by
  decide +kernel

theorem binaryFloor
    (lowerCofactor : ∀ (gs : List Gate) (o : ℕ),
      (∀ g ∈ gs, legal g) →
      (∀ x : Fin 5 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Cofactor.target x) →
      9 < binaryCost gs)
    (gs : List Gate) (o : ℕ) (fits : FanInTwo ⟨gs, o⟩)
    (computes : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = tableSix x) :
    11 ≤ binaryCost gs := by
  have hsem (x : Fin 6 → Bool) : Circuit.eval ⟨gs, o⟩ (inputList.map x) = tableSix x := by
    rw [inputList_map, computes]
  have he : ∃ x : Fin 6 → Bool,
      Circuit.eval ⟨gs, o⟩ (inputList.map (Function.update x (5 : Fin 6) true)) ≠
        Circuit.eval ⟨gs, o⟩ (inputList.map (Function.update x (5 : Fin 6) false)) := by
    obtain ⟨x, hx⟩ := pinEssential
    exact ⟨x, by simpa only [hsem] using hx⟩
  have hn : ∃ x y : Fin 5 → Bool,
      Circuit.eval ⟨gs, o⟩ (inputList.map (setPin x)) ≠
        Circuit.eval ⟨gs, o⟩ (inputList.map (setPin y)) := by
    obtain ⟨x, y, hxy⟩ := pinNonconstant
    exact ⟨x, y, by simpa only [hsem] using hxy⟩
  obtain ⟨restricted, hfan, hr, hm⟩ := Restriction.restrict2958 5 (5 : Fin 6)
    ⟨gs, o⟩ inputList fits he hn
  change Restriction.cost restricted.gates + 1 ≤ Restriction.cost gs at hr
  rw [restrictionCount, restrictionCount] at hr
  have hlegal : ∀ g ∈ restricted.gates, legal g := hfan
  have htarget (x : Fin 5 → Bool) :
      Circuit.eval restricted (List.ofFn x) = Cofactor.target x := by
    change circuitFun 5 restricted x = Cofactor.target x
    rw [hm]
    exact (hsem (setPin x)).trans (tablePinned x)
  have hsmall := lowerCofactor restricted.gates restricted.output hlegal htarget
  omega

def p1 : Fin 6 → Bool := fun j => Nat.testBit 0 j.val
def p2 : Fin 6 → Bool := fun j => Nat.testBit 4 j.val
def p3 : Fin 6 → Bool := fun j => Nat.testBit 12 j.val
def p4 : Fin 6 → Bool := fun j => Nat.testBit 13 j.val

theorem v1 : tableSix p1 = true := by decide +kernel
theorem v2 : tableSix p2 = false := by decide +kernel
theorem v3 : tableSix p3 = true := by decide +kernel
theorem v4 : tableSix p4 = false := by decide +kernel
theorem le12 : ∀ j, p1 j = true → p2 j = true := by decide
theorem le23 : ∀ j, p2 j = true → p3 j = true := by decide
theorem le34 : ∀ j, p3 j = true → p4 j = true := by decide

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

theorem lowerFromCofactor
    (low : ∀ (gs : List Gate) (o : ℕ),
      (∀ g ∈ gs, legal g) →
      (∀ x : Fin 5 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Cofactor.target x) →
      9 < binaryCost gs)
    (s : ℕ) : HasCircuitSize 6 tableSix s → 13 ≤ s := by
  rintro ⟨⟨gs, o⟩, fits, size, computes⟩
  have lowerBinary := binaryFloor low gs o fits computes
  have e1 := (computes p1).trans v1
  have e2 := (computes p2).trans v2
  have e3 := (computes p3).trans v3
  have e4 := (computes p4).trans v4
  change gs.length ≤ s at size
  rcases split_not gs fits with h0 | ⟨_, pre, g, post, eq, hg, hpre, hpost⟩ | h2
  · have e := no_not gs o h0 p1 p2 le12 e1
    exact (Bool.false_ne_true (e2.symm.trans e)).elim
  · exact (two_drops pre post g o hg hpre hpost p1 p2 p3 p4 le12 le23 le34
      (by simpa [eq] using e1) (by simpa [eq] using e2) (by simpa [eq] using e3)
      (by simpa [eq] using e4)).elim
  · omega

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 4]⟩,
  ⟨.and, [1, 2]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [2, 4]⟩,
  ⟨.or, [1, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [12, 15]⟩,
  ⟨.or, [14, 16]⟩, ⟨.and, [7, 17]⟩], 18⟩

theorem upper : HasCircuitSize 6 tableSix 13 := by
  refine ⟨witness, by simp [FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end PEqualNP.Outside.V_meta_130701__k13

theorem PEqualNP.Outside.V_meta_130701__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987164951533900161 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987164951533900161 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130701__k13.upper,
    PEqualNP.Outside.V_meta_130701__k13.lowerFromCofactor PEqualNP.Outside.V_meta_130701__k13.Cofactor.cofactor_lower⟩
