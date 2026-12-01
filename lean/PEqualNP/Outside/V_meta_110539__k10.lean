import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_110539__k10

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

section canon

def Step (s : Finset W) (a b z : W) (s' : Finset W) : Prop :=
  a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ z ∈ basicOps a b ∧ z ∉ s ∧
    ∃ rest : Finset W, s = insert a (insert b rest) ∧ s' = insert z rest

def okc (c : W × W × W) (a b z : W) : Prop :=
  c.2.2.toNat ≤ z.toNat ∨ a = c.2.2 ∨ b = c.2.2 ∨ z = c.1 ∨ z = c.2.1

def liveC (g : W) : ℕ → W × W × W → Finset W → Prop
  | 0, _, s => s = {g}
  | k + 1, c, s => s = {g} ∨ ∃ a b z s', Step s a b z s' ∧ okc c a b z ∧ liveC g k (a, b, z) s'

theorem liveC_mono {g : W} : ∀ (k : ℕ) (c : W × W × W) (s : Finset W), liveC g k c s → liveC g (k + 1) c s
  | 0, _, _, h => Or.inl h
  | k + 1, _, _, h => by
    rcases h with h | ⟨a, b, z, s', hs, ho, ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, z, s', hs, ho, liveC_mono k _ _ ht⟩

theorem okc_swap {c : W × W × W} {a b z : W} (h : okc c a b z) : okc c b a z := by
  unfold okc at h ⊢; tauto

theorem liveC_swap {g : W} {k : ℕ} {a b z : W} {s : Finset W} (h : liveC g k (a, b, z) s) :
    liveC g k (b, a, z) s := by
  cases k with
  | zero => exact h
  | succ k =>
    rcases h with h | ⟨x, y, w, s', hs, ho, ht⟩
    · exact Or.inl h
    · refine Or.inr ⟨x, y, w, s', hs, ?_, ht⟩
      unfold okc at ho ⊢; dsimp only at ho ⊢; tauto

theorem step_swap {s s1 s2 : Finset W} {a b z a' b' z' : W}
    (h1 : Step s a b z s1) (h2 : Step s1 a' b' z' s2) (hn : ¬ okc (a, b, z) a' b' z') :
    ∃ t, Step s a' b' z' t ∧ Step t a b z s2 := by
  obtain ⟨ha, hb, hab, hz, hzs, r1, rfl, rfl⟩ := h1
  obtain ⟨ha', hb', hab', hz', hzs', r2, e2, rfl⟩ := h2
  simp only [okc, not_or, not_le] at hn
  obtain ⟨hlt, n1, n2, n3, n4⟩ := hn
  have hzz : z' ≠ z := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  have m2 : ∀ u, (u = z ∨ u ∈ r1) ↔ (u = a' ∨ u = b' ∨ u ∈ r2) := fun u => by
    simpa only [Finset.mem_insert] using Finset.ext_iff.mp e2 u
  simp only [Finset.mem_insert, not_or] at ha' hb' hzs hzs'
  have zr2 : z ∈ r2 := ((m2 z).mp (.inl rfl)).resolve_left (Ne.symm n1) |>.resolve_left (Ne.symm n2)
  refine ⟨insert z' ((insert a (insert b r1)).filter
      (fun u => (u ≠ a' ∧ u ≠ b') ∨ u = a ∨ u = b ∨ u ∈ insert z' r2)), ⟨?_, ?_, hab', hz', ?_, _, ?_, rfl⟩,
    ⟨?_, ?_, hab, hz, ?_, (insert z' r2).erase z, ?_, ?_⟩⟩
  · simp only [Finset.mem_insert]; right; right; exact ha'.resolve_left n1
  · simp only [Finset.mem_insert]; right; right; exact hb'.resolve_left n2
  · simp only [Finset.mem_insert, not_or]; exact ⟨n3, n4, hzs'.2⟩
  · ext u
    simp only [Finset.mem_insert, Finset.mem_filter]
    have := m2 u
    grind
  · simp [Finset.mem_insert, Finset.mem_filter]
  · simp [Finset.mem_insert, Finset.mem_filter]
  · simp only [Finset.mem_insert, Finset.mem_filter, not_or]
    exact ⟨Ne.symm hzz, fun h => by rcases h.1 with e | e | e; exacts [hzs.1 e, hzs.2.1 e, hzs.2.2 e]⟩
  · ext u
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
    have := m2 u
    grind
  · rw [Finset.insert_erase (Finset.mem_insert_of_mem zr2)]

theorem ins {g : W} : ∀ (k : ℕ) (c : W × W × W) (a b z : W) (s s' : Finset W),
    Step s a b z s' → okc c a b z → liveC g k c s' → liveC g (k + 1) c s := by
  intro k
  induction k with
  | zero => intro c a b z s s' hs ho h; exact Or.inr ⟨a, b, z, s', hs, ho, h⟩
  | succ k ih =>
    intro c a b z s s' hs ho h
    rcases h with h | ⟨a', b', z', s'', hs', ho', ht⟩
    · exact Or.inr ⟨a, b, z, s', hs, ho, Or.inl h⟩
    · by_cases hk : okc (a, b, z) a' b' z'
      · exact Or.inr ⟨a, b, z, s', hs, ho, Or.inr ⟨a', b', z', s'', hs', hk, ht⟩⟩
      · obtain ⟨t, h1, h2⟩ := step_swap hs hs' hk
        have hle : okc (a', b', z') a b z := by
          simp only [okc, not_or, not_le] at hk
          exact Or.inl hk.1.le
        exact Or.inr ⟨a', b', z', t, h1, ho', ih _ a b z t s'' h2 hle ht⟩

theorem canon {g : W} : ∀ (k : ℕ) (s : Finset W), live basicOps g k s → liveC g k (0, 0, 0) s := by
  intro k
  induction k with
  | zero => intro s h; exact h
  | succ k ih =>
    intro s h
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, ht⟩
    · exact liveC_mono k _ s (ih s h)
    · exact ins k (0, 0, 0) a b z s (insert z rest) ⟨ha, hb, hab, hz, hout, rest, hs, rfl⟩
        (Or.inl (by simp)) (ih _ ht)

theorem live_goal {g : W} : ∀ k, live basicOps g k {g}
  | 0 => rfl
  | k + 1 => Or.inl (live_goal k)

theorem forget {g : W} : ∀ (k : ℕ) (c : W × W × W) (s : Finset W), liveC g k c s → live basicOps g k s
  | 0, _, _, h => h
  | k + 1, _, s, h => by
    rcases h with h | ⟨a, b, z, s', ⟨ha, hb, hab, hz, hout, rest, hs, rfl⟩, -, ht⟩
    · subst h; exact live_goal (k + 1)
    · exact Or.inr ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, forget k _ _ ht⟩

end canon

def guard (c : W × W × W) (a b w : W) : Bool :=
  (decide (c.2.2.toNat ≤ w.toNat) || a == c.2.2 || b == c.2.2 || w == c.1 || w == c.2.1) && !(w == a) && !(w == b)

def dispatch (extra : ℕ) (c : W × W × W) (next : ℕ → W × W × W → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w => guard c a b w && (
    let v := sep w ||| base
    ((v == -1) && next extra (a, b, w) (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (a, b, w) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (a, b, w) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (a, b, w) (w :: a :: b :: r)))

def optimized : ℕ → ℕ → W × W × W → List W → Bool
  | 0, _, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, c, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra c (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {c : W × W × W} {a b z : W} {r kept : List W}
    (next : ℕ → W × W × W → List W → Bool)
    (hz : z ∈ basicOps a b) (hgd : guard c a b z = true) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (a, b, z) (z :: kept) = true) :
    dispatch extra c next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp only [hgd, Bool.true_and]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem guard_of {c : W × W × W} {a b z : W} (ho : okc c a b z) (h1 : z ≠ a) (h2 : z ≠ b) :
    guard c a b z = true := by
  have h1' : (z == a) = false := beq_eq_false_iff_ne.mpr h1
  have h2' : (z == b) = false := beq_eq_false_iff_ne.mpr h2
  have ho' : (decide (c.2.2.toNat ≤ z.toNat) || a == c.2.2 || b == c.2.2 || z == c.1 || z == c.2.1) = true := by
    unfold okc at ho; simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]; tauto
  simp only [guard, h1', h2', ho', Bool.not_false, Bool.and_true]

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ)
    (c : W × W × W) (hn : ws.Nodup) (room : extra + ws.length = n + 1) (h : liveC g n c ws.toFinset) :
    optimized n extra c ws = true := by
  induction n generalizing ws extra c with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases h with done | ⟨a, b, z, s', ⟨ha, hb, hab, hz, hout, needed, hs, rfl⟩, hok, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have hzw : z ∉ ws := fun h => hout (List.mem_toFinset.mpr h)
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) (hok : okc c a b z)
          (tail : liveC g k (a, b, z) (insert z needed)) :
          dispatch extra c (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : liveC g k (a, b, z) (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card (forget _ _ _ hl)
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        have hzr : z ∉ a :: b :: r := fun h => hzw (perm.mem_iff.mpr h)
        simp only [List.mem_cons, not_or] at hzr
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop (guard_of hok hzr.1 hzr.2.1)
          hk (by omega) (by omega) (cuts_full hg (forget _ _ _ hl))
        apply ih _ _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz hok tail⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)
          (okc_swap hok) (liveC_swap tail)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) (0, 0, 0) ws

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
  have ho := optimized_complete hg n ws _ _ hnd (by omega : n+1-ws.length+ws.length=n+1) (canon n _ hl')
  exact List.any_eq_true.mpr ⟨ws, List.mem_sublists.mpr (List.filter_sublist ..), by
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨decide_eq_true sz, beq_iff_eq.mpr (cuts_full hg hl')⟩, ho⟩⟩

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

def target (x : Fin 8 → Bool) : Bool :=
  Nat.testBit (115790322363291058989674234097190094852005038321479785162538208697276872523776) (∑ i : Fin 8, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 8)
    (nd : inputs.Nodup) (reject : search 9 inputs = false)
    (sample : ∀ k : Fin 256,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    9 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 256) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 8) : Bool := bit k (inputs.getD i.val 0)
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

section fast

def PM : ℕ := 2 ^ 128
def MK : ℕ := (BitVec.allOnes 128).toNat
def FK : ℕ := (BitVec.allOnes 256).toNat
def GT : ℕ := goal.toNat
def GN : ℕ := (~~~goal).toNat

def bor (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a
def cif {α : Type} (c : Bool) (x : α) (l : List α) : List α := Bool.rec (motive := fun _ => List α) l (x :: l) c
def anyL {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ r => bor (p x) r) l
def mapL {α β : Type} (f : α → β) (l : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun x _ r => f x :: r) l
def sepF (x : ℕ) : ℕ := Nat.mod (Nat.xor (Nat.shiftRight x 128) x) PM
def cutsF (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (sepF w) ih) l
def fullF (v : ℕ) : Bool := Nat.beq v MK
def isGF (l : List ℕ) : Bool := List.rec (motive := fun _ => Bool) false
  (fun w t _ => List.rec (motive := fun _ => Bool) (bor (Nat.beq w GT) (Nat.beq w GN)) (fun _ _ _ => false) t) l
def singlesF (l : List ℕ) : List (ℕ × List ℕ) := List.rec (motive := fun _ => List (ℕ × List ℕ)) []
  (fun a rest ih => (a, rest) :: mapL (fun p => (p.1, a :: p.2)) ih) l
def pairsF (l : List ℕ) : List (ℕ × ℕ × List ℕ) := List.rec (motive := fun _ => List (ℕ × ℕ × List ℕ)) []
  (fun a rest ih => List.rec (motive := fun _ => List (ℕ × ℕ × List ℕ)) (mapL (fun p => (p.1, p.2.1, a :: p.2.2)) ih)
    (fun p _ r => (a, p.1, p.2) :: r) (singlesF rest)) l
def band (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
def bnot (a : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false a

def guardF (c : ℕ × ℕ × ℕ) (a b w : ℕ) : Bool :=
  band (bor (Nat.ble c.2.2 w) (bor (Nat.beq a c.2.2) (bor (Nat.beq b c.2.2) (bor (Nat.beq w c.1) (Nat.beq w c.2.1)))))
    (band (bnot (Nat.beq w a)) (bnot (Nat.beq w b)))

abbrev St := ℕ × (ℕ × ℕ × ℕ) × List ℕ

def kidW (e : ℕ) (c : ℕ × ℕ × ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) (t : List St) : List St :=
  Bool.rec (motive := fun _ => List St) t
    ((fun v => cif (fullF v) (e, (a, b, w), w :: r)
      (cif (Nat.ble 1 e && fullF (Nat.lor v sa)) (Nat.sub e 1, (a, b, w), w :: a :: r)
        (cif (Nat.ble 1 e && fullF (Nat.lor v sb)) (Nat.sub e 1, (a, b, w), w :: b :: r)
          (cif (Nat.ble 2 e && fullF (Nat.lor (Nat.lor v sa) sb)) (Nat.sub e 2, (a, b, w), w :: a :: b :: r) t))))
      (Nat.lor (sepF w) base))
    (guardF c a b w)
def kidsF (e : ℕ) (c : ℕ × ℕ × ℕ) (a b : ℕ) (r : List ℕ) : List St :=
  (fun sa sb base => kidW e c a b sa sb base r (Nat.land a b) (kidW e c a b sa sb base r (Nat.lor a b)
    (kidW e c a b sa sb base r (Nat.land a (Nat.sub FK b)) (kidW e c a b sa sb base r (Nat.land b (Nat.sub FK a)) []))))
    (sepF a) (sepF b) (cutsF r)
def optF (k : ℕ) : ℕ → ℕ × ℕ × ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ × ℕ → List ℕ → Bool) (fun _ _ ws => isGF ws)
    (fun _ ih e c ws => bor (isGF ws) (anyL (fun t => anyL (fun x => ih x.1 x.2.1 x.2.2) (kidsF e c t.1 t.2.1 t.2.2))
      (pairsF ws))) k

theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl
theorem anyL_eq {α : Type} (p : α → Bool) (l : List α) : anyL p l = l.any p := by
  induction l with
  | nil => rfl
  | cons x t ih => simp only [anyL, List.any_cons, ← ih]; exact bor_eq _ _
theorem mapL_eq {α β : Type} (f : α → β) (l : List α) : mapL f l = l.map f := by
  induction l with
  | nil => rfl
  | cons x t ih => simp only [mapL, List.map_cons, ← ih]
theorem mem_cif {α : Type} {c : Bool} {x y : α} {l : List α} : y ∈ cif c x l ↔ (c = true ∧ y = x) ∨ y ∈ l := by
  cases c <;> simp [cif]

theorem sep_toNat (w : W) : (sep w).toNat = sepF w.toNat := by
  rw [sep, BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ushiftRight]; rfl
theorem cuts_toNat (ws : List W) : (cuts ws).toNat = cutsF (ws.map BitVec.toNat) := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    change (sep w ||| cuts t).toNat = Nat.lor (sepF w.toNat) (cutsF (t.map BitVec.toNat))
    rw [BitVec.toNat_or, sep_toNat, ih]; rfl
theorem full_toNat (v : BitVec 128) : (v == -1) = fullF v.toNat := by
  have hm : (-1 : BitVec 128) = BitVec.allOnes 128 := BitVec.neg_one_eq_allOnes
  rw [fullF, MK, hm, Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, BitVec.toNat_inj]
theorem notb_toNat (b : W) : (~~~b).toNat = Nat.sub FK b.toNat := by
  rw [BitVec.toNat_not, FK, BitVec.toNat_allOnes]; rfl

theorem singles_map (l : List W) :
    singlesF (l.map BitVec.toNat) = (singles l).map (fun p => (p.1.toNat, p.2.map BitVec.toNat)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, singles]
    change (a.toNat, t.map BitVec.toNat) :: mapL _ (singlesF (t.map BitVec.toNat)) = _
    rw [mapL_eq, ih]; simp [Function.comp_def]
theorem pairs_map (l : List W) :
    pairsF (l.map BitVec.toNat) = (pairs l).map (fun p => (p.1.toNat, p.2.1.toNat, p.2.2.map BitVec.toNat)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, pairs]
    change List.rec (motive := fun _ => List (ℕ × ℕ × List ℕ)) (mapL _ (pairsF (t.map BitVec.toNat)))
      (fun p _ r => (a.toNat, p.1, p.2) :: r) (singlesF (t.map BitVec.toNat)) = _
    rw [singles_map, mapL_eq, ih, List.map_append, List.map_map, List.map_map, List.map_map]
    generalize singles t = s
    induction s with
    | nil => simp [Function.comp_def]
    | cons p s ih2 => simp only [List.map_cons, List.cons_append] at ih2 ⊢; rw [← ih2]; rfl

theorem isG_toNat (ws : List W) (h : ws = [goal] ∨ ws = [~~~goal]) : isGF (ws.map BitVec.toNat) = true := by
  rcases h with rfl | rfl
  · simp [isGF, GT, bor]
  · simp [isGF, GN, bor_eq]

theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl
theorem bnot_eq (a : Bool) : bnot a = !a := by cases a <;> rfl
theorem beq_toNat (x y : W) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, BitVec.toNat_inj]
theorem ble_toNat (x y : W) : Nat.ble x.toNat y.toNat = decide (x.toNat ≤ y.toNat) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
def cN (c : W × W × W) : ℕ × ℕ × ℕ := (c.1.toNat, c.2.1.toNat, c.2.2.toNat)
theorem cN_zero : cN (0, 0, 0) = (0, 0, 0) := by simp [cN]

theorem guard_toNat (c : W × W × W) (a b w : W) :
    guardF (cN c) a.toNat b.toNat w.toNat = guard c a b w := by
  simp only [guardF, guard, cN, band_eq, bor_eq, bnot_eq, beq_toNat, ble_toNat, Bool.and_assoc, Bool.or_assoc]

theorem kid_mem {e : ℕ} {c : W × W × W} {a b : W} {r : List W} {w : W} {next : ℕ → W × W × W → List W → Bool}
    (h : (guard c a b w && ((((sep w ||| cuts r) == -1) && next e (a, b, w) (w :: r)) ||
      ((e != 0) && ((((sep w ||| cuts r) ||| sep a == -1) && next (e - 1) (a, b, w) (w :: a :: r)) ||
        (((sep w ||| cuts r) ||| sep b == -1) && next (e - 1) (a, b, w) (w :: b :: r)))) ||
      ((e ≥ 2) && ((sep w ||| cuts r) ||| sep a ||| sep b == -1) && next (e - 2) (a, b, w) (w :: a :: b :: r)))) = true) :
    ∃ x : ℕ × (W × W × W) × List W, next x.1 x.2.1 x.2.2 = true ∧ ∀ y t, y = w.toNat →
      (x.1, cN x.2.1, x.2.2.map BitVec.toNat) ∈ kidW e (cN c) a.toNat b.toNat (sepF a.toNat) (sepF b.toNat)
        (cutsF (r.map BitVec.toNat)) (r.map BitVec.toNat) y t := by
  rw [Bool.and_eq_true] at h
  obtain ⟨hg, h⟩ := h
  have fv : ∀ x : BitVec 128, (x == -1) = fullF x.toNat := full_toNat
  have tv : (sep w ||| cuts r).toNat = Nat.lor (sepF w.toNat) (cutsF (r.map BitVec.toNat)) := by
    rw [BitVec.toNat_or, sep_toNat, cuts_toNat]; rfl
  have ta : ((sep w ||| cuts r) ||| sep a).toNat = Nat.lor (Nat.lor (sepF w.toNat) (cutsF (r.map BitVec.toNat))) (sepF a.toNat) := by
    rw [BitVec.toNat_or, tv, sep_toNat]; rfl
  have tb : ((sep w ||| cuts r) ||| sep b).toNat = Nat.lor (Nat.lor (sepF w.toNat) (cutsF (r.map BitVec.toNat))) (sepF b.toNat) := by
    rw [BitVec.toNat_or, tv, sep_toNat]; rfl
  have tab : ((sep w ||| cuts r) ||| sep a ||| sep b).toNat =
      Nat.lor (Nat.lor (Nat.lor (sepF w.toNat) (cutsF (r.map BitVec.toNat))) (sepF a.toNat)) (sepF b.toNat) := by
    rw [BitVec.toNat_or, ta, sep_toNat]; rfl
  simp only [fv, tv, ta, tb, tab, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  have e1 : ∀ e : ℕ, ¬ e = 0 → Nat.ble 1 e = true := fun e he => Nat.ble_eq_true_of_le (by omega)
  have e2 : ∀ e : ℕ, e ≥ 2 → Nat.ble 2 e = true := fun e he => Nat.ble_eq_true_of_le he
  have hg' := (guard_toNat c a b w).trans hg
  rcases h with ((⟨h1, h2⟩ | ⟨h0, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩) | ⟨⟨h0, h1⟩, h2⟩)
  · exact ⟨(e, (a, b, w), w :: r), h2, fun _ _ hx => by
      subst hx; simp only [kidW, hg', mem_cif, Bool.and_eq_true]; exact .inl ⟨h1, rfl⟩⟩
  · exact ⟨(e - 1, (a, b, w), w :: a :: r), h2, fun _ _ hx => by
      subst hx; simp only [kidW, hg', mem_cif, Bool.and_eq_true]; exact .inr (.inl ⟨⟨e1 e h0, h1⟩, rfl⟩)⟩
  · exact ⟨(e - 1, (a, b, w), w :: b :: r), h2, fun _ _ hx => by
      subst hx; simp only [kidW, hg', mem_cif, Bool.and_eq_true]; exact .inr (.inr (.inl ⟨⟨e1 e h0, h1⟩, rfl⟩))⟩
  · exact ⟨(e - 2, (a, b, w), w :: a :: b :: r), h2, fun _ _ hx => by
      subst hx; simp only [kidW, hg', mem_cif, Bool.and_eq_true]
      exact .inr (.inr (.inr (.inl ⟨⟨e2 e h0, h1⟩, rfl⟩)))⟩

theorem kidW_sub {e : ℕ} {c : ℕ × ℕ × ℕ} {x y sa sb base : ℕ} {r : List ℕ} {w : ℕ} {t : List St} {u : St}
    (h : u ∈ t) : u ∈ kidW e c x y sa sb base r w t := by
  unfold kidW
  cases guardF c x y w
  · exact h
  · simp only [mem_cif]; tauto

theorem dispatch_fast {e : ℕ} {c : W × W × W} {a b : W} {r : List W} {next : ℕ → W × W × W → List W → Bool}
    (h : dispatch e c next a b r = true) :
    ∃ x : ℕ × (W × W × W) × List W, next x.1 x.2.1 x.2.2 = true ∧
      (x.1, cN x.2.1, x.2.2.map BitVec.toNat) ∈ kidsF e (cN c) a.toNat b.toNat (r.map BitVec.toNat) := by
  unfold dispatch at h
  obtain ⟨w, hw, h⟩ := List.any_eq_true.mp h
  dsimp only at h
  obtain ⟨x, hx, hm⟩ := kid_mem h
  refine ⟨x, hx, ?_⟩
  simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hw
  simp only [kidsF]
  rcases hw with rfl | rfl | rfl | rfl
  · exact hm _ _ (BitVec.toNat_and _ _).symm
  · exact kidW_sub (hm _ _ (BitVec.toNat_or _ _).symm)
  · exact kidW_sub (kidW_sub (hm _ _ (by rw [BitVec.toNat_and, notb_toNat]; rfl)))
  · exact kidW_sub (kidW_sub (kidW_sub (hm _ _ (by rw [BitVec.toNat_and, notb_toNat]; rfl))))

theorem opt_fast : ∀ (k e : ℕ) (c : W × W × W) (ws : List W), optimized k e c ws = true →
    optF k e (cN c) (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero => intro e c ws h; exact isG_toNat ws (by simpa [optimized] using h)
  | succ k ih =>
    intro e c ws h
    change bor (isGF (ws.map BitVec.toNat)) (anyL (fun t => anyL (fun x => optF k x.1 x.2.1 x.2.2)
      (kidsF e (cN c) t.1 t.2.1 t.2.2)) (pairsF (ws.map BitVec.toNat))) = true
    simp only [optimized, Bool.or_eq_true, List.any_eq_true] at h
    rw [bor_eq, Bool.or_eq_true]
    rcases h with (h | h) | ⟨⟨a, b, r⟩, hm, hd⟩
    · exact .inl (isG_toNat ws (.inl (beq_iff_eq.mp h)))
    · exact .inl (isG_toNat ws (.inr (beq_iff_eq.mp h)))
    · right
      obtain ⟨x, hx, hk⟩ := dispatch_fast hd
      rw [anyL_eq, List.any_eq_true, pairs_map]
      refine ⟨(a.toNat, b.toNat, r.map BitVec.toNat), List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩, ?_⟩
      rw [anyL_eq, List.any_eq_true]
      exact ⟨_, hk, ih x.1 x.2.1 x.2.2 hx⟩

end fast

section cut

def kidsAll (x : St) : List St := (pairsF x.2.2).flatMap (fun t => kidsF x.1 x.2.1 t.1 t.2.1 t.2.2)
def expand (L : List St) : List St := L.flatMap kidsAll
def frontF : ℕ → List St → List St
  | 0, L => L
  | d + 1, L => frontF d (expand L)
def goalsF : ℕ → List St → Bool
  | 0, _ => false
  | d + 1, L => L.any (fun x => isGF x.2.2) || goalsF d (expand L)
def rootsF (n : ℕ) (inputs : List W) : List St :=
  (inputs.sublists.filter (fun ws => decide (ws.length ≤ n + 1) && (cuts ws == -1))).map
    (fun ws => (n + 1 - ws.length, (0, 0, 0), ws.map BitVec.toNat))
def segs {α : Type} : List ℕ → List α → List (List α)
  | [], _ => []
  | m :: ms, L => L.take m :: segs ms (L.drop m)

theorem step_any (k : ℕ) (L : List St) (h : L.any (fun x => optF (k + 1) x.1 x.2.1 x.2.2) = true) :
    L.any (fun x => isGF x.2.2) = true ∨ (expand L).any (fun x => optF k x.1 x.2.1 x.2.2) = true := by
  obtain ⟨c, hc, h⟩ := List.any_eq_true.mp h
  change bor (isGF c.2.2) (anyL (fun t => anyL (fun x => optF k x.1 x.2.1 x.2.2) (kidsF c.1 c.2.1 t.1 t.2.1 t.2.2))
    (pairsF c.2.2)) = true at h
  rw [bor_eq, Bool.or_eq_true, anyL_eq, List.any_eq_true] at h
  rcases h with h | ⟨t, ht, h⟩
  · exact .inl (List.any_eq_true.mpr ⟨c, hc, h⟩)
  · rw [anyL_eq, List.any_eq_true] at h
    obtain ⟨c', hc', h⟩ := h
    exact .inr (List.any_eq_true.mpr ⟨c', List.mem_flatMap.mpr ⟨c, hc, List.mem_flatMap.mpr ⟨t, ht, hc'⟩⟩, h⟩)

theorem front_any : ∀ (d k : ℕ) (L : List St), L.any (fun x => optF (k + d) x.1 x.2.1 x.2.2) = true →
    goalsF d L = true ∨ (frontF d L).any (fun x => optF k x.1 x.2.1 x.2.2) = true := by
  intro d
  induction d with
  | zero => intro k L h; exact .inr h
  | succ d ih =>
    intro k L h
    rcases step_any (k + d) L h with h | h
    · left; simp [goalsF, h]
    · rcases ih k (expand L) h with h | h
      · left; simp [goalsF, h]
      · exact .inr h

theorem roots_any (n : ℕ) (inputs : List W) (h : search n inputs = true) :
    (rootsF n inputs).any (fun x => optF n x.1 x.2.1 x.2.2) = true := by
  simp only [search, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨ws, hm, ⟨h1, h2⟩, h3⟩ := h
  have h4 := opt_fast _ _ _ _ h3
  rw [cN_zero] at h4
  refine List.any_eq_true.mpr ⟨(n + 1 - ws.length, (0, 0, 0), ws.map BitVec.toNat), ?_, h4⟩
  exact List.mem_map.mpr ⟨ws, List.mem_filter.mpr ⟨hm, by
    show (decide (ws.length ≤ n + 1) && (cuts ws == -1)) = true
    rw [h1, h2]; rfl⟩, rfl⟩

theorem all_segs {α : Type} (p : α → Bool) : ∀ (ms : List ℕ) (L : List α), L.length ≤ ms.sum →
    (∀ j < ms.length, ((segs ms L).getD j []).all p = true) → L.all p = true := by
  intro ms
  induction ms with
  | nil => intro L hl _; simp at hl; simp [hl]
  | cons m ms ih =>
    intro L hl h
    rw [← List.take_append_drop m L, List.all_append, Bool.and_eq_true]
    refine ⟨h 0 (by simp), ih (L.drop m) (by simp at hl ⊢; omega) fun j hj => ?_⟩
    simpa [segs] using h (j + 1) (by simp; omega)

theorem upto_zero (Q : ℕ → Prop) : ∀ j < 0, Q j := fun _ h => absurd h (Nat.not_lt_zero _)
theorem upto_succ {Q : ℕ → Prop} {J : ℕ} (h : ∀ j < J, Q j) (hJ : Q J) : ∀ j < J + 1, Q j := fun j hj =>
  (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h j) (fun e => e ▸ hJ)

theorem search_cut (n d : ℕ) (inputs : List W) (ms : List ℕ) (hd : d ≤ n)
    (hg : goalsF d (rootsF n inputs) = false)
    (hl : (frontF d (rootsF n inputs)).length ≤ ms.sum)
    (hs : ∀ j < ms.length, ((segs ms (frontF d (rootsF n inputs))).getD j []).all
      (fun c => !optF (n - d) c.1 c.2.1 c.2.2) = true) :
    search n inputs = false := by
  by_contra hne
  have h0 := roots_any n inputs (by simpa using hne)
  have h : (rootsF n inputs).any (fun c => optF ((n - d) + d) c.1 c.2.1 c.2.2) = true := by
    rwa [Nat.sub_add_cancel hd]
  rcases front_any d (n - d) _ h with h | h
  · rw [hg] at h; exact Bool.false_ne_true h
  · have ha := all_segs _ ms _ hl hs
    obtain ⟨c, hc, h⟩ := List.any_eq_true.mp h
    have := List.all_eq_true.mp ha c hc
    rw [h] at this; exact Bool.false_ne_true this

end cut

def rows : List W := [(0x9124020002eab0d949d1a3ad2b51a1109124460403fff1d949d1a7ad2b51a#256 : BitVec 256), (0x1e1c58122a1a6606d8a6528064de51223e1c78922a5a6626d8e65380e4de53#256 : BitVec 256), (0x101e8012b29c78071d07980078c79444501f8113b39c78471f079c0378e79c#256 : BitVec 256), (0x1f600014381f8007e007e0007e07e0889fe0021c3c1f8087e007e00c7f07e0#256 : BitVec 256), (0xf0e00003e0056000f80000055f80000af0e00003e03fe000f80007ffff8007ff#256 : BitVec 256), (0xff000003e9400000f80248000f812000ff000003ffc00000fffff8000ffff800#256 : BitVec 256), (0xfffbb7ec00000000f7fff7ffe0000000fffffffc00000000fffffffff0000000#256 : BitVec 256), (0xffe4c937dfffd1540000000000000000ffffffffffffffff0000000000000000#256 : BitVec 256)]
def witness : Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [16, 14]⟩], 17⟩
def MS : List ℕ := [38, 26, 68]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem gz : goalsF 1 (rootsF 9 rows) = false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lz : (frontF 1 (rootsF 9 rows)).length ≤ MS.sum := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c0 : ((segs MS (frontF 1 (rootsF 9 rows))).getD 0 []).all (fun c => !optF 8 c.1 c.2.1 c.2.2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c1 : ((segs MS (frontF 1 (rootsF 9 rows))).getD 1 []).all (fun c => !optF 8 c.1 c.2.1 c.2.2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c2 : ((segs MS (frontF 1 (rootsF 9 rows))).getD 2 []).all (fun c => !optF 8 c.1 c.2.1 c.2.2) = true := by decide +kernel
theorem reject : search 9 rows = false :=
  search_cut 9 1 rows MS (by omega) gz lz (upto_succ (upto_succ (upto_succ (upto_zero _) c0) c1) c2)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 8 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 256, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

namespace Inv
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def W (gs : List Gate) (x : List Bool) : List Bool := gs.foldl stp x

def Good (g : Gate) : Prop := (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = stp (W gs x) g := by simp [W]

theorem W_len (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_snoc, stp]; simp [ih]; omega

theorem getD_lt (l : List Bool) (b : Bool) (i : ℕ) (h : i < l.length) :
    (l ++ [b]).getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_len (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_big (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem mono (gs : List Gate) : (∀ g ∈ gs, Good g) → ∀ x y : List Bool, x.length = y.length →
    (∀ i, x.getD i false = true → y.getD i false = true) →
    ∀ i, (W gs x).getD i false = true → (W gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => intro _ x y _ h i hi; exact h i hi
  | append_singleton gs g ih =>
    intro hg x y hxy h i hi
    have IH := ih (fun g' h => hg g' (by simp [h])) x y hxy h
    have hgg : Good g := hg g (by simp)
    have hL : (W gs x).length = (W gs y).length := by rw [W_len, W_len, hxy]
    rw [W_snoc, stp] at hi ⊢
    rcases lt_trichotomy i (W gs x).length with h1 | h1 | h1
    · rw [getD_lt _ _ _ h1] at hi
      rw [getD_lt _ _ _ (hL ▸ h1)]
      exact IH i hi
    · rw [h1, getD_len] at hi
      rw [h1, hL, getD_len]
      rcases hgg.1 with ho | ho
      · rw [ho] at hi ⊢
        simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id] at hi ⊢
        exact fun j hj => IH j (hi j hj)
      · rw [ho] at hi ⊢
        simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id] at hi ⊢
        obtain ⟨j, hj, hj'⟩ := hi
        exact ⟨j, hj, IH j hj'⟩
    · rw [getD_big _ _ (by simp; omega)] at hi
      exact absurd hi (by simp)

theorem needsNot (n : Nat) (C : Circuit) (fan : FanInTwo C)
    (lo : C.eval (List.ofFn (fun _ : Fin n => false)) = true)
    (hi : C.eval (List.ofFn (fun _ : Fin n => true)) = false) :
    ∃ g ∈ C.gates, g.op = GateOp.not := by
  by_contra! no
  have good (g : Gate) (hg : g ∈ C.gates) : Good g := by
    obtain ⟨op,cap⟩ := fan g hg
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    exact ⟨op.elim Or.inl (fun h => h.elim Or.inr (fun e => (no g hg e).elim)),cap⟩
  have both := mono C.gates good (List.ofFn (fun _ : Fin n => false))
      (List.ofFn (fun _ : Fin n => true)) (by simp) (by
        intro i e
        by_cases h : i < n <;> simp [List.getD_eq_getElem?_getD,h] at e)
      C.output lo
  change C.eval (List.ofFn (fun _ : Fin n => true)) = true at both
  rw [hi] at both
  contradiction
end Inv
theorem checked : PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFEFFFEFFFEFFFEFFFEFFFEFFFEAAAAFFFEFFFEFFFE0000FFFCFFFCFFFC0000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFEFFFEFFFEFFFEFFFEFFFEFFFEAAAAFFFEFFFEFFFE0000FFFCFFFCFFFC0000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
  constructor
  · exact ⟨witness, by simp [FanInTwo,witness], by decide, witness_ok⟩
  · intro s hs
    obtain ⟨C,fan,size,computes⟩ := hs
    have low := bound_from_search rows rfl (by decide) reject sample_ok C.gates C.output fan computes
    have cap : binaryCost C.gates ≤ C.gates.length := List.length_filter_le _ _
    change C.gates.length ≤ s at size
    omega
end PEqualNP.Outside.V_meta_110539__k10
theorem PEqualNP.Outside.V_meta_110539__k10 : PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFEFFFEFFFEFFFEFFFEFFFEFFFEAAAAFFFEFFFEFFFE0000FFFCFFFCFFFC0000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFEFFFEFFFEFFFEFFFEFFFEFFFEAAAAFFFEFFFEFFFE0000FFFCFFFCFFFC0000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := PEqualNP.Outside.V_meta_110539__k10.checked
