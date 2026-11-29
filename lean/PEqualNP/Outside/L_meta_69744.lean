import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_69744.Base.Packed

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

abbrev W := BitVec 312

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 156 := ((x >>> 156) &&& ~~~x).setWidth 156

def cuts (ws : List W) : BitVec 156 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 156) ++ (0 : BitVec 156)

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

def differs (i : Fin 156) (w : W) : Prop :=
  w.getLsbD (156 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 156) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (156 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (156 + i.val) <;> cases b.getLsbD i.val <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem goal_differs : ∀ i : Fin 156, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 156) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 312 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 156)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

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

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps goal n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · simp [optimized, singleton_list hn done]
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
        have hl : live basicOps goal k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def rowPin : Array W := #[
(BitVec.ofNat 312 0),
(BitVec.ofNat 312 ((0xffffff0070070 * 2^64 + 0x700700700700700) * 2^64 + 0x7007007007007007)),
(BitVec.ofNat 312 (((0xfff * 2^64 + 0xfff0000000380380) * 2^64 + 0x3803803803803803) * 2^64 + 0x8038038038038038)),
(BitVec.ofNat 312 (((0xfff * 2^64 + 0xfffffffff03f03f0) * 2^64 + 0x3f03f03f03f03f03) * 2^64 + 0xf03f03f03f03f03f)),
(BitVec.ofNat 312 (((0xfffffffff000 * 2^64 + 0xc00c00) * 2^64 + 0xc00c00c00c00c00c) * 2^64 + 0xc00c00c00c00c0)),
(BitVec.ofNat 312 (((0xfffffffff000 * 2^64 + 0xffffff0c70c70) * 2^64 + 0xc70c70c70c70c70c) * 2^64 + 0x70c70c70c70c70c7)),
(BitVec.ofNat 312 (((0xffffffffffff * 2^64 + 0xfff0000000f80f80) * 2^64 + 0xf80f80f80f80f80f) * 2^64 + 0x80f80f80f80f80f8)),
(BitVec.ofNat 312 (((0xffffffffffff * 2^64 + 0xfffffffff0ff0ff0) * 2^64 + 0xff0ff0ff0ff0ff0f) * 2^64 + 0xf0ff0ff0ff0ff0ff)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xffff000000000000) * 2^64 + 0x3003003) * 2^64 + 0x30030030030030) * 2^64 + 0x300300300300300)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xffff000000000000) * 2^64 + 0xffffff3073073) * 2^64 + 0x730730730730730) * 2^64 + 0x7307307307307307)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xffff000000000fff) * 2^64 + 0xfff0000003383383) * 2^64 + 0x3833833833833833) * 2^64 + 0x8338338338338338)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xffff000000000fff) * 2^64 + 0xfffffffff33f33f3) * 2^64 + 0x3f33f33f33f33f33) * 2^64 + 0xf33f33f33f33f33f)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xfffffffffffff000) * 2^64 + 0x3c03c03) * 2^64 + 0xc03c03c03c03c03c) * 2^64 + 0x3c03c03c03c03c0)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xfffffffffffff000) * 2^64 + 0xffffff3c73c73) * 2^64 + 0xc73c73c73c73c73c) * 2^64 + 0x73c73c73c73c73c7)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfff0000003f83f83) * 2^64 + 0xf83f83f83f83f83f) * 2^64 + 0x83f83f83f83f83f8)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfffffffff3ff3ff3) * 2^64 + 0xff3ff3ff3ff3ff3f) * 2^64 + 0xf3ff3ff3ff3ff3ff)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0x0) * 2^64 + 0xc00c00c) * 2^64 + 0xc00c00c00c00c0) * 2^64 + 0xc00c00c00c00c00)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0x0) * 2^64 + 0xffffffc07c07c) * 2^64 + 0x7c07c07c07c07c0) * 2^64 + 0x7c07c07c07c07c07)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0xfff) * 2^64 + 0xfff000000c38c38c) * 2^64 + 0x38c38c38c38c38c3) * 2^64 + 0x8c38c38c38c38c38)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0xfff) * 2^64 + 0xfffffffffc3fc3fc) * 2^64 + 0x3fc3fc3fc3fc3fc3) * 2^64 + 0xfc3fc3fc3fc3fc3f)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0xfffffffff000) * 2^64 + 0xcc0cc0c) * 2^64 + 0xc0cc0cc0cc0cc0cc) * 2^64 + 0xcc0cc0cc0cc0cc0)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0xfffffffff000) * 2^64 + 0xffffffcc7cc7c) * 2^64 + 0xc7cc7cc7cc7cc7cc) * 2^64 + 0x7cc7cc7cc7cc7cc7)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0xffffffffffff) * 2^64 + 0xfff000000cf8cf8c) * 2^64 + 0xf8cf8cf8cf8cf8cf) * 2^64 + 0x8cf8cf8cf8cf8cf8)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0xffffffffffff) * 2^64 + 0xfffffffffcffcffc) * 2^64 + 0xffcffcffcffcffcf) * 2^64 + 0xfcffcffcffcffcff)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xffff000000000000) * 2^64 + 0xf00f00f) * 2^64 + 0xf00f00f00f00f0) * 2^64 + 0xf00f00f00f00f00)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xffff000000000000) * 2^64 + 0xfffffff07f07f) * 2^64 + 0x7f07f07f07f07f0) * 2^64 + 0x7f07f07f07f07f07)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xffff000000000fff) * 2^64 + 0xfff000000f38f38f) * 2^64 + 0x38f38f38f38f38f3) * 2^64 + 0x8f38f38f38f38f38)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xffff000000000fff) * 2^64 + 0xffffffffff3ff3ff) * 2^64 + 0x3ff3ff3ff3ff3ff3) * 2^64 + 0xff3ff3ff3ff3ff3f)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xfffffffffffff000) * 2^64 + 0xfc0fc0f) * 2^64 + 0xc0fc0fc0fc0fc0fc) * 2^64 + 0xfc0fc0fc0fc0fc0)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xfffffffffffff000) * 2^64 + 0xfffffffc7fc7f) * 2^64 + 0xc7fc7fc7fc7fc7fc) * 2^64 + 0x7fc7fc7fc7fc7fc7)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfff000000ff8ff8f) * 2^64 + 0xf8ff8ff8ff8ff8ff) * 2^64 + 0x8ff8ff8ff8ff8ff8)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xffffffffffffffff) * 2^64 + 0xffffffffffffffff) * 2^64 + 0xffffffffffffffff) * 2^64 + 0xffffffffffffffff))]
def colPin : Array W := #[
(BitVec.ofNat 312 0),
(BitVec.ofNat 312 ((((0xfff00000 * 2^64 + 0xfff000) * 2^64 + 0xfff1081081) * 2^64 + 0x810810810810810) * 2^64 + 0x8108108108108108)),
(BitVec.ofNat 312 (((0xfff000000000000 * 2^64 + 0xfff0004504504) * 2^64 + 0x5045045045045045) * 2^64 + 0x450450450450450)),
(BitVec.ofNat 312 ((((0xfff00000 * 2^64 + 0xfff000000fff000) * 2^64 + 0xffffff5585585) * 2^64 + 0x5855855855855855) * 2^64 + 0x8558558558558558)),
(BitVec.ofNat 312 ((((0xff * 2^64 + 0xf000000fff000000) * 2^64 + 0xfff0000008018018) * 2^64 + 0x180180180180180) * 2^64 + 0x1801801801801801)),
(BitVec.ofNat 312 ((((0xfff000ff * 2^64 + 0xf000000ffffff000) * 2^64 + 0xfff000fff9099099) * 2^64 + 0x990990990990990) * 2^64 + 0x9909909909909909)),
(BitVec.ofNat 312 ((((0xff * 2^64 + 0xffff000fff000000) * 2^64 + 0xffffff000c51c51c) * 2^64 + 0x51c51c51c51c51c5) * 2^64 + 0x1c51c51c51c51c51)),
(BitVec.ofNat 312 ((((0xfff000ff * 2^64 + 0xffff000ffffff000) * 2^64 + 0xfffffffffd59d59d) * 2^64 + 0x59d59d59d59d59d5) * 2^64 + 0x9d59d59d59d59d59)),
(BitVec.ofNat 312 ((((0xfff00000000 * 2^64 + 0xfff) * 2^64 + 0x2822822) * 2^64 + 0x8228228228228228) * 2^64 + 0x2282282282282282)),
(BitVec.ofNat 312 ((((0xffffff00000 * 2^64 + 0xffffff) * 2^64 + 0xfff38a38a3) * 2^64 + 0x8a38a38a38a38a38) * 2^64 + 0xa38a38a38a38a38a)),
(BitVec.ofNat 312 ((((0xfff00000000 * 2^64 + 0xfff000000000fff) * 2^64 + 0xfff0006d26d26) * 2^64 + 0xd26d26d26d26d26d) * 2^64 + 0x26d26d26d26d26d2)),
(BitVec.ofNat 312 ((((0xffffff00000 * 2^64 + 0xfff000000ffffff) * 2^64 + 0xffffff7da7da7) * 2^64 + 0xda7da7da7da7da7d) * 2^64 + 0xa7da7da7da7da7da)),
(BitVec.ofNat 312 ((((0xfff000000ff * 2^64 + 0xf000000fff000fff) * 2^64 + 0xfff000000a83a83a) * 2^64 + 0x83a83a83a83a83a8) * 2^64 + 0x3a83a83a83a83a83)),
(BitVec.ofNat 312 ((((0xffffff000ff * 2^64 + 0xf000000fffffffff) * 2^64 + 0xfff000fffb8bb8bb) * 2^64 + 0x8bb8bb8bb8bb8bb8) * 2^64 + 0xbb8bb8bb8bb8bb8b)),
(BitVec.ofNat 312 ((((0xfff000000ff * 2^64 + 0xffff000fff000fff) * 2^64 + 0xffffff000ed3ed3e) * 2^64 + 0xd3ed3ed3ed3ed3ed) * 2^64 + 0x3ed3ed3ed3ed3ed3)),
(BitVec.ofNat 312 ((((0xffffff000ff * 2^64 + 0xffff000fffffffff) * 2^64 + 0xffffffffffdbfdbf) * 2^64 + 0xdbfdbfdbfdbfdbfd) * 2^64 + 0xbfdbfdbfdbfdbfdb)),
(BitVec.ofNat 312 ((((0xfff000000fff00 * 2^64 + 0xfff000000000) * 2^64 + 0x240240) * 2^64 + 0x2402402402402402) * 2^64 + 0x4024024024024024)),
(BitVec.ofNat 312 ((((0xfff000ffffff00 * 2^64 + 0xfff000fff000) * 2^64 + 0xfff12c12c1) * 2^64 + 0x2c12c12c12c12c12) * 2^64 + 0xc12c12c12c12c12c)),
(BitVec.ofNat 312 ((((0xfff000000fff00 * 2^64 + 0xffffff000000000) * 2^64 + 0xfff0004744744) * 2^64 + 0x7447447447447447) * 2^64 + 0x4474474474474474)),
(BitVec.ofNat 312 ((((0xfff000ffffff00 * 2^64 + 0xffffff000fff000) * 2^64 + 0xffffff57c57c5) * 2^64 + 0x7c57c57c57c57c57) * 2^64 + 0xc57c57c57c57c57c)),
(BitVec.ofNat 312 ((((0xfff000000fffff * 2^64 + 0xf000ffffff000000) * 2^64 + 0xfff0000008258258) * 2^64 + 0x2582582582582582) * 2^64 + 0x5825825825825825)),
(BitVec.ofNat 312 ((((0xfff000ffffffff * 2^64 + 0xf000fffffffff000) * 2^64 + 0xfff000fff92d92d9) * 2^64 + 0x2d92d92d92d92d92) * 2^64 + 0xd92d92d92d92d92d)),
(BitVec.ofNat 312 ((((0xfff000000fffff * 2^64 + 0xffffffffff000000) * 2^64 + 0xffffff000c75c75c) * 2^64 + 0x75c75c75c75c75c7) * 2^64 + 0x5c75c75c75c75c75)),
(BitVec.ofNat 312 ((((0xfff000ffffffff * 2^64 + 0xfffffffffffff000) * 2^64 + 0xfffffffffd7dd7dd) * 2^64 + 0x7dd7dd7dd7dd7dd7) * 2^64 + 0xdd7dd7dd7dd7dd7d)),
(BitVec.ofNat 312 ((((0xffffff000fff00 * 2^64 + 0xfff000000fff) * 2^64 + 0x2a62a62) * 2^64 + 0xa62a62a62a62a62a) * 2^64 + 0x62a62a62a62a62a6)),
(BitVec.ofNat 312 ((((0xffffffffffff00 * 2^64 + 0xfff000ffffff) * 2^64 + 0xfff3ae3ae3) * 2^64 + 0xae3ae3ae3ae3ae3a) * 2^64 + 0xe3ae3ae3ae3ae3ae)),
(BitVec.ofNat 312 ((((0xffffff000fff00 * 2^64 + 0xffffff000000fff) * 2^64 + 0xfff0006f66f66) * 2^64 + 0xf66f66f66f66f66f) * 2^64 + 0x66f66f66f66f66f6)),
(BitVec.ofNat 312 ((((0xffffffffffff00 * 2^64 + 0xffffff000ffffff) * 2^64 + 0xffffff7fe7fe7) * 2^64 + 0xfe7fe7fe7fe7fe7f) * 2^64 + 0xe7fe7fe7fe7fe7fe)),
(BitVec.ofNat 312 ((((0xffffff000fffff * 2^64 + 0xf000ffffff000fff) * 2^64 + 0xfff000000aa7aa7a) * 2^64 + 0xa7aa7aa7aa7aa7aa) * 2^64 + 0x7aa7aa7aa7aa7aa7)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xf000ffffffffffff) * 2^64 + 0xfff000fffbafbafb) * 2^64 + 0xafbafbafbafbafba) * 2^64 + 0xfbafbafbafbafbaf)),
(BitVec.ofNat 312 ((((0xffffff000fffff * 2^64 + 0xffffffffff000fff) * 2^64 + 0xffffff000ef7ef7e) * 2^64 + 0xf7ef7ef7ef7ef7ef) * 2^64 + 0x7ef7ef7ef7ef7ef7)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xffffffffffffffff) * 2^64 + 0xffffffffffffffff) * 2^64 + 0xffffffffffffffff) * 2^64 + 0xffffffffffffffff))]
def bank (v : Array W) (ms : List Nat) := ms.map fun j => v[j]!
def posPts : Array (Fin 5 × Fin 5) := #[(0,0),(0,1),(1,2),(1,3),(2,0),(2,2),(2,4),(3,1),(3,2),(3,4),(4,0),(4,3),(4,4)]
def negPts : Array (Fin 5 × Fin 5) := #[(0,2),(0,3),(0,4),(1,0),(1,1),(1,4),(2,1),(2,3),(3,0),(3,3),(4,1),(4,2)]
def sample (i : Fin 312) : Fin 5 × Fin 5 :=
  if i.val < 156 then negPts[i.val % 12]! else posPts[(i.val-156)/12]!
abbrev Pt := Fin 5 × Fin 5
abbrev Wire := Set Pt
abbrev G := Wire × Wire × Bool
def init : Set Wire := {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨
    (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}
def step (A : Set Wire) (g : G) : Set Wire := A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧
   z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
def target : Wire := {p | (26957187 : Nat).testBit (5*p.1.val+p.2.val) = true}

def bitsOf {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem bitsOf_get {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (bitsOf f).getLsbD i.val = f i := by
  simp only [bitsOf, BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [i.isLt]
noncomputable def pack (w : Wire) : W := by classical exact bitsOf (fun i => decide (sample i ∈ w))

theorem packedOp (a b : Wire) (o : Bool) :
    pack (if o then a ∩ b else a ∪ b) = (if o then pack a &&& pack b else pack a ||| pack b) := by
  classical
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have read (w : Wire) : (pack w).getLsbD i = decide (sample ⟨i,hi⟩ ∈ w) := bitsOf_get _ ⟨i,hi⟩
  cases o <;> simp only [Bool.false_eq_true,if_false,if_true,BitVec.getLsbD_and,BitVec.getLsbD_or,read]
  · simp
  · simp

def isMember (m : Nat) (i : Fin 5) := m.testBit i.val
theorem rawRead (s : Bool) (m : Fin 32) (i : Fin 312) :
    ((if s then rowPin else colPin)[m.val]!).getLsbD i.val =
    isMember m.val (if s then (sample i).1 else (sample i).2) := by
  revert s m i
  decide +kernel
theorem memberIndex (a : Set (Fin 5)) : ∃ m : Fin 32, ∀ i : Fin 5, isMember m.val i = true ↔ i ∈ a := by
  classical
  let t := bitsOf (fun i : Fin 5 => decide (i ∈ a))
  refine ⟨t.toFin,?_⟩
  intro i
  have eq := bitsOf_get (fun j : Fin 5 => decide (j ∈ a)) i
  change t.getLsbD i.val = true ↔ _
  rw [show t.getLsbD i.val = decide (i ∈ a) from eq]
  exact decide_eq_true_iff

def rowIds : List Nat := List.range 32
def colIds : List Nat := (List.range 32).filter (fun i => i != 0 && i != 31)
def seedStock : List W := bank rowPin rowIds ++ bank colPin colIds
theorem universe_nd : seedStock.Nodup := by decide +kernel
theorem allSeeds : ∀ (s : Bool) (m : Fin 32),
    (if s then rowPin else colPin)[m.val]! ∈ seedStock := by decide +kernel
theorem free_mem (s : Wire) (hs : s ∈ init) : pack s ∈ seedStock := by
  classical
  rcases hs with ⟨a,rfl⟩ | ⟨a,rfl⟩
  all_goals obtain ⟨m,hm⟩ := memberIndex a
  · suffices e : pack {p | p.1 ∈ a} = rowPin[m.val]! by rw [e]; exact allSeeds true m
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    rw [show (rowPin[m.val]!).getLsbD i = isMember m.val (sample ⟨i,h⟩).1 from rawRead true m ⟨i,h⟩]
    rw [show (pack {p | p.1 ∈ a}).getLsbD i = decide ((sample ⟨i,h⟩).1 ∈ a) from bitsOf_get _ ⟨i,h⟩]
    by_cases hh : (sample ⟨i,h⟩).1 ∈ a
    · simp [hh,(hm _).mpr hh]
    · have hn : isMember m.val (sample ⟨i,h⟩).1 = false := by cases he : isMember m.val (sample ⟨i,h⟩).1 <;> simp_all [hm]
      simp [hh,hn]
  · suffices e : pack {p | p.2 ∈ a} = colPin[m.val]! by rw [e]; exact allSeeds false m
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    rw [show (colPin[m.val]!).getLsbD i = isMember m.val (sample ⟨i,h⟩).2 from rawRead false m ⟨i,h⟩]
    rw [show (pack {p | p.2 ∈ a}).getLsbD i = decide ((sample ⟨i,h⟩).2 ∈ a) from bitsOf_get _ ⟨i,h⟩]
    by_cases hh : (sample ⟨i,h⟩).2 ∈ a
    · simp [hh,(hm _).mpr hh]
    · have hn : isMember m.val (sample ⟨i,h⟩).2 = false := by cases he : isMember m.val (sample ⟨i,h⟩).2 <;> simp_all [hm]
      simp [hh,hn]

theorem decideFromBit {p : Prop} [Decidable p] (b : Bool) (h : p ↔ b = true) : decide p = b := by
  cases b with
  | false =>
    have no : ¬p := by intro hp; exact Bool.noConfusion (h.mp hp)
    simp [no]
  | true => exact decide_eq_true (h.mpr rfl)

theorem packedGoal : pack target = goal := by
  classical
  have finite : ∀ i : Fin 312, goal.getLsbD i.val = (26957187 : Nat).testBit (5*(sample i).1.val+(sample i).2.val) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show goal.getLsbD i = _ from finite ⟨i,hi⟩]
  rw [show (pack target).getLsbD i = decide (sample ⟨i,hi⟩ ∈ target) from bitsOf_get _ ⟨i,hi⟩]
  have hs : sample ⟨i,hi⟩ ∈ target ↔ (26957187 : Nat).testBit (5*(sample ⟨i,hi⟩).1.val+(sample ⟨i,hi⟩).2.val) = true := Iff.rfl
  exact decideFromBit _ hs

theorem physical (gs : List G) (A : Set Wire) (av : Finset W)
    (cover : ∀ w ∈ A, pack w ∈ av) (h : target ∈ gs.foldl step A) : build basicOps goal gs.length av := by
  classical
  induction gs generalizing A av with
  | nil => rw [← packedGoal]; exact cover _ h
  | cons g gs ih =>
    rcases g with ⟨a,b,o⟩
    let z := if o then a ∩ b else a ∪ b
    by_cases ready : a ∈ A ∧ b ∈ A
    · have ha := cover a ready.1
      have hb := cover b ready.2
      have op : pack z ∈ basicOps (pack a) (pack b) := by
        rw [show pack z = _ from packedOp a b o]
        cases o <;> simp [basicOps,ops]
      by_cases present : pack z ∈ av
      · apply Or.inl
        apply ih (step A (a,b,o)) av _ h
        rintro w (hw | ⟨_,_,rfl⟩)
        · exact cover _ hw
        · exact present
      · have neq : pack a ≠ pack b := by
          intro eq
          apply present
          rw [show pack z = _ from packedOp a b o, eq]
          cases o <;> simpa using hb
        refine Or.inr ⟨_,ha,_,hb,neq,_,op,ih (step A (a,b,o)) (insert (pack z) av) ?_ h⟩
        rintro w (hw | ⟨_,_,rfl⟩)
        · exact Finset.mem_insert_of_mem (cover _ hw)
        · exact Finset.mem_insert_self _ _
    · apply Or.inl
      apply ih (step A (a,b,o)) av _ h
      rintro w (hw | ⟨aa,bb,_⟩)
      · exact cover _ hw
      · exact (ready ⟨aa,bb⟩).elim

def combos : List Nat → Nat → List (List Nat)
  | [], 0 => [[]]
  | [], _+1 => []
  | a::as, n => combos as n ++ (match n with
    | 0 => []
    | m+1 => (combos as m).map (a :: ·))
theorem filter_combo (xs : List Nat) (p : Nat → Bool) :
    xs.filter p ∈ combos xs (xs.filter p).length := by
  induction xs with
  | nil => simp [combos]
  | cons x xs ih =>
    cases h : p x
    · simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,combos]
      exact List.mem_append_left _ ih
    · simp only [List.filter_cons,h,ite_true,List.length_cons,combos]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def pen (r : Bool) := if r then rowPin else colPin
def ids (r : Bool) := if r then rowIds else colIds
def sideOK (r : Bool) (s : List Nat) : Bool :=
  (cuts (bank (pen r) s) ||| cuts (bank (pen (!r)) (ids (!r)))) == -1
def valid (r : Bool) (n : Nat) : List (List Nat) :=
  (combos (ids r) n).filter (sideOK r)
def checkedPair (r c : List Nat) : Bool :=
  let ws := bank rowPin r ++ bank colPin c
  !optimized 8 (9-ws.length) ws
def checkedAll (r c : Nat) : Bool := (valid true r).all fun a => (valid false c).all (checkedPair a)

theorem cutAppend (a b : List W) : cuts (a++b) = cuts a ||| cuts b := by
  induction a with
  | nil => simp [cuts]
  | cons w ws ih =>
    change (sep w ||| cuts (ws++b)) = (sep w ||| cuts ws) ||| cuts b
    rw [ih,BitVec.or_assoc]

theorem extendFull {ys zs : List W} (ss : ys ⊆ zs) (full : cuts ys = -1) : cuts zs = -1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have on : (-1 : BitVec 156).getLsbD j = true := by
    change (BitVec.allOnes 156).getLsbD j = true
    rw [BitVec.getLsbD_eq_getElem hj,BitVec.getElem_allOnes]
  have hit : (cuts ys).getLsbD j = true := by rw [full]; exact on
  obtain ⟨w,hw,d⟩ := (cuts_spec ys ⟨j,hj⟩).mp hit
  have yes := (cuts_spec zs ⟨j,hj⟩).mpr ⟨w,ss hw,d⟩
  exact yes.trans on.symm

theorem bank_filter (a : Array W) (ls : List Nat) (S : Finset W) :
    bank a (ls.filter (fun j => decide (a[j]! ∈ S))) = (bank a ls).filter (fun w => decide (w ∈ S)) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : a[x]! ∈ S <;> simp_all [bank]

def row4 : List (List Nat) := [
[11, 12, 18, 21],
[11, 12, 17, 22],
[10, 13, 19, 20],
[10, 13, 17, 22],
[9, 14, 19, 20],
[9, 14, 18, 21],
[7, 12, 18, 25],
[7, 12, 17, 26],
[7, 10, 20, 25],
[7, 10, 17, 28],
[7, 9, 20, 26],
[7, 9, 18, 28],
[6, 13, 19, 24],
[6, 13, 17, 26],
[6, 11, 21, 24],
[6, 11, 17, 28],
[6, 9, 21, 26],
[6, 9, 19, 28],
[5, 14, 19, 24],
[5, 14, 18, 25],
[5, 11, 22, 24],
[5, 11, 18, 28],
[5, 10, 22, 25],
[5, 10, 19, 28],
[3, 14, 21, 24],
[3, 14, 20, 25],
[3, 13, 22, 24],
[3, 13, 20, 26],
[3, 12, 22, 25],
[3, 12, 21, 26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row4Eq : valid true 4 = row4 := by decide +kernel
def col4 : List (List Nat) := [
[11, 12, 18, 21],
[11, 12, 17, 22],
[10, 13, 19, 20],
[10, 13, 17, 22],
[9, 14, 19, 20],
[9, 14, 18, 21],
[7, 12, 18, 25],
[7, 12, 17, 26],
[7, 10, 20, 25],
[7, 10, 17, 28],
[7, 9, 20, 26],
[7, 9, 18, 28],
[6, 13, 19, 24],
[6, 13, 17, 26],
[6, 11, 21, 24],
[6, 11, 17, 28],
[6, 9, 21, 26],
[6, 9, 19, 28],
[5, 14, 19, 24],
[5, 14, 18, 25],
[5, 11, 22, 24],
[5, 11, 18, 28],
[5, 10, 22, 25],
[5, 10, 19, 28],
[3, 14, 21, 24],
[3, 14, 20, 25],
[3, 13, 22, 24],
[3, 13, 20, 26],
[3, 12, 22, 25],
[3, 12, 21, 26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem col4Eq : valid false 4 = col4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem short_true0 : valid true 0 = [] := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem short_true1 : valid true 1 = [] := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem short_true2 : valid true 2 = [] := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem short_true3 : valid true 3 = [] := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem short_false0 : valid false 0 = [] := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem short_false1 : valid false 1 = [] := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem short_false2 : valid false 2 = [] := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem short_false3 : valid false 3 = [] := by decide +kernel
theorem shorts : ∀ (b : Bool) (k : Fin 4), valid b k.val = [] := by
  intro b k
  cases b <;> fin_cases k
  · exact short_false0
  · exact short_false1
  · exact short_false2
  · exact short_false3
  · exact short_true0
  · exact short_true1
  · exact short_true2
  · exact short_true3
def chunk44_0 : List (List Nat) := [[11, 12, 18, 21],[11, 12, 17, 22],[10, 13, 19, 20],[10, 13, 17, 22],[9, 14, 19, 20],[9, 14, 18, 21],[7, 12, 18, 25],[7, 12, 17, 26],[7, 10, 20, 25],[7, 10, 17, 28],[7, 9, 20, 26],[7, 9, 18, 28],[6, 13, 19, 24],[6, 13, 17, 26],[6, 11, 21, 24],[6, 11, 17, 28],[6, 9, 21, 26],[6, 9, 19, 28],[5, 14, 19, 24],[5, 14, 18, 25],[5, 11, 22, 24],[5, 11, 18, 28],[5, 10, 22, 25],[5, 10, 19, 28],[3, 14, 21, 24],[3, 14, 20, 25],[3, 13, 22, 24],[3, 13, 20, 26],[3, 12, 22, 25],[3, 12, 21, 26]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem chunks44 : col4 = chunk44_0 := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_0_0 : chunk44_0.all (checkedPair [11, 12, 18, 21]) = true := by decide +kernel
theorem B44_0 : col4.all (checkedPair [11, 12, 18, 21]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_0_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_1_0 : chunk44_0.all (checkedPair [11, 12, 17, 22]) = true := by decide +kernel
theorem B44_1 : col4.all (checkedPair [11, 12, 17, 22]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_1_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_2_0 : chunk44_0.all (checkedPair [10, 13, 19, 20]) = true := by decide +kernel
theorem B44_2 : col4.all (checkedPair [10, 13, 19, 20]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_2_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_3_0 : chunk44_0.all (checkedPair [10, 13, 17, 22]) = true := by decide +kernel
theorem B44_3 : col4.all (checkedPair [10, 13, 17, 22]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_3_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_4_0 : chunk44_0.all (checkedPair [9, 14, 19, 20]) = true := by decide +kernel
theorem B44_4 : col4.all (checkedPair [9, 14, 19, 20]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_4_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_5_0 : chunk44_0.all (checkedPair [9, 14, 18, 21]) = true := by decide +kernel
theorem B44_5 : col4.all (checkedPair [9, 14, 18, 21]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_5_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_6_0 : chunk44_0.all (checkedPair [7, 12, 18, 25]) = true := by decide +kernel
theorem B44_6 : col4.all (checkedPair [7, 12, 18, 25]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_6_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_7_0 : chunk44_0.all (checkedPair [7, 12, 17, 26]) = true := by decide +kernel
theorem B44_7 : col4.all (checkedPair [7, 12, 17, 26]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_7_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_8_0 : chunk44_0.all (checkedPair [7, 10, 20, 25]) = true := by decide +kernel
theorem B44_8 : col4.all (checkedPair [7, 10, 20, 25]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_8_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_9_0 : chunk44_0.all (checkedPair [7, 10, 17, 28]) = true := by decide +kernel
theorem B44_9 : col4.all (checkedPair [7, 10, 17, 28]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_9_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_10_0 : chunk44_0.all (checkedPair [7, 9, 20, 26]) = true := by decide +kernel
theorem B44_10 : col4.all (checkedPair [7, 9, 20, 26]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_10_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_11_0 : chunk44_0.all (checkedPair [7, 9, 18, 28]) = true := by decide +kernel
theorem B44_11 : col4.all (checkedPair [7, 9, 18, 28]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_11_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_12_0 : chunk44_0.all (checkedPair [6, 13, 19, 24]) = true := by decide +kernel
theorem B44_12 : col4.all (checkedPair [6, 13, 19, 24]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_12_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_13_0 : chunk44_0.all (checkedPair [6, 13, 17, 26]) = true := by decide +kernel
theorem B44_13 : col4.all (checkedPair [6, 13, 17, 26]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_13_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_14_0 : chunk44_0.all (checkedPair [6, 11, 21, 24]) = true := by decide +kernel
theorem B44_14 : col4.all (checkedPair [6, 11, 21, 24]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_14_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_15_0 : chunk44_0.all (checkedPair [6, 11, 17, 28]) = true := by decide +kernel
theorem B44_15 : col4.all (checkedPair [6, 11, 17, 28]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_15_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_16_0 : chunk44_0.all (checkedPair [6, 9, 21, 26]) = true := by decide +kernel
theorem B44_16 : col4.all (checkedPair [6, 9, 21, 26]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_16_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_17_0 : chunk44_0.all (checkedPair [6, 9, 19, 28]) = true := by decide +kernel
theorem B44_17 : col4.all (checkedPair [6, 9, 19, 28]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_17_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_18_0 : chunk44_0.all (checkedPair [5, 14, 19, 24]) = true := by decide +kernel
theorem B44_18 : col4.all (checkedPair [5, 14, 19, 24]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_18_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_19_0 : chunk44_0.all (checkedPair [5, 14, 18, 25]) = true := by decide +kernel
theorem B44_19 : col4.all (checkedPair [5, 14, 18, 25]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_19_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_20_0 : chunk44_0.all (checkedPair [5, 11, 22, 24]) = true := by decide +kernel
theorem B44_20 : col4.all (checkedPair [5, 11, 22, 24]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_20_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_21_0 : chunk44_0.all (checkedPair [5, 11, 18, 28]) = true := by decide +kernel
theorem B44_21 : col4.all (checkedPair [5, 11, 18, 28]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_21_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_22_0 : chunk44_0.all (checkedPair [5, 10, 22, 25]) = true := by decide +kernel
theorem B44_22 : col4.all (checkedPair [5, 10, 22, 25]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_22_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_23_0 : chunk44_0.all (checkedPair [5, 10, 19, 28]) = true := by decide +kernel
theorem B44_23 : col4.all (checkedPair [5, 10, 19, 28]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_23_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_24_0 : chunk44_0.all (checkedPair [3, 14, 21, 24]) = true := by decide +kernel
theorem B44_24 : col4.all (checkedPair [3, 14, 21, 24]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_24_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_25_0 : chunk44_0.all (checkedPair [3, 14, 20, 25]) = true := by decide +kernel
theorem B44_25 : col4.all (checkedPair [3, 14, 20, 25]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_25_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_26_0 : chunk44_0.all (checkedPair [3, 13, 22, 24]) = true := by decide +kernel
theorem B44_26 : col4.all (checkedPair [3, 13, 22, 24]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_26_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_27_0 : chunk44_0.all (checkedPair [3, 13, 20, 26]) = true := by decide +kernel
theorem B44_27 : col4.all (checkedPair [3, 13, 20, 26]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_27_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_28_0 : chunk44_0.all (checkedPair [3, 12, 22, 25]) = true := by decide +kernel
theorem B44_28 : col4.all (checkedPair [3, 12, 22, 25]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_28_0,Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem A44_29_0 : chunk44_0.all (checkedPair [3, 12, 21, 26]) = true := by decide +kernel
theorem B44_29 : col4.all (checkedPair [3, 12, 21, 26]) = true := by
  rw [chunks44]
  simp only [List.all_append,A44_29_0,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem page44 : row4.all (fun r => col4.all (checkedPair r)) = true := by
  simp only [row4,List.all_cons,List.all_nil,B44_0,B44_1,B44_2,B44_3,B44_4,B44_5,B44_6,B44_7,B44_8,B44_9,B44_10,B44_11,B44_12,B44_13,B44_14,B44_15,B44_16,B44_17,B44_18,B44_19,B44_20,B44_21,B44_22,B44_23,B44_24,B44_25,B44_26,B44_27,B44_28,B44_29,Bool.and_self]
theorem complete44 : checkedAll 4 4 = true := by
  unfold checkedAll
  rw [row4Eq,col4Eq]
  exact page44

end PEqualNP.Outside.L_meta_69744.Base.Packed
namespace PEqualNP.Outside.L_meta_69744.Base.Lower
open PEqualNP.Outside.L_meta_69744.Base.Packed (live live_card)
inductive Tree (α : Type)
  | atom (x : α)
  | pair (o : Bool) (a b : Tree α)

namespace Tree
variable {α : Type} [DecidableEq α]
def value (f : Bool → α → α → α) : Tree α → α
  | .atom x => x
  | .pair o a b => f o (value f a) (value f b)
def count (w : α) : Tree α → Nat
  | .atom x => if x = w then 1 else 0
  | .pair _ a b => count w a + count w b
def replace (z : α) (g : Tree α) : Tree α → Tree α
  | .atom x => if x = z then g else .atom x
  | .pair o a b => .pair o (replace z g a) (replace z g b)
theorem val_replace (f : Bool → α → α → α) (z : α) (g t : Tree α) (hg : value f g = z) :
    value f (replace z g t) = value f t := by
  induction t with
  | atom x => by_cases h : x = z <;> simp [replace,value,h,hg]
  | pair o a b ia ib => simp [replace,value,ia,ib]
theorem count_replace (z w : α) (g t : Tree α) : count w (replace z g t) =
    (if w = z then 0 else count w t) + count z t * count w g := by
  induction t with
  | atom x =>
    by_cases hx : x = z
    · subst x
      by_cases hw : w = z
      · subst w; simp [replace,count]
      · simp [replace,count,hw,Ne.symm hw]
    · by_cases hw : w = z
      · subst w; simp [replace,count,hx]
      · simp [replace,count,hx,hw]
  | pair o a b ia ib =>
    simp only [replace,count,ia,ib,Nat.add_mul]
    by_cases hw : w = z
    · simp only [if_pos hw,Nat.zero_add]
    · simp only [if_neg hw]; ac_rfl

theorem saturated (f : Bool → α → α → α) (target : α) (k : Nat) (s : Finset α)
    (h : live (fun a b => {f false a b,f true a b}) target k s)
    (size : s.card = k+1) : ∃ t : Tree α, value f t = target ∧
    ∀ w : α, count w t = (if w ∈ s then 1 else 0) := by
  induction k generalizing s with
  | zero =>
    change s = {target} at h
    subst s
    refine ⟨.atom target,rfl,?_⟩
    intro w
    by_cases e : target = w <;> simp_all [count,eq_comm]
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,hout,rest,rfl,tail⟩
    · have less := live_card skip
      omega
    · have zr : z ∉ rest := fun h => hout (by simp [h])
      have up := live_card tail
      rw [Finset.card_insert_of_notMem zr] at up
      have ins1 := Finset.card_insert_le b rest
      have ins2 := Finset.card_insert_le a (insert b rest)
      have na : a ∉ insert b rest := by
        intro p
        rw [Finset.insert_eq_of_mem p] at size
        omega
      have nb : b ∉ rest := by
        intro p
        rw [Finset.insert_eq_of_mem p] at size
        have li := Finset.card_insert_le a rest
        omega
      have ar : a ∉ rest := fun h => na (Finset.mem_insert_of_mem h)
      rw [Finset.card_insert_of_notMem na,Finset.card_insert_of_notMem nb] at size
      have ts : (insert z rest).card = k+1 := by rw [Finset.card_insert_of_notMem zr]; omega
      obtain ⟨t,eval,tick⟩ := ih _ tail ts
      obtain ⟨o,eq⟩ : ∃ o : Bool, f o a b = z := by
        rcases (by simpa using hz : z = f false a b ∨ z = f true a b) with e|e
        · exact ⟨false,e.symm⟩
        · exact ⟨true,e.symm⟩
      let g : Tree α := .pair o (.atom a) (.atom b)
      refine ⟨replace z g t,(val_replace f z g t eq).trans eval,?_⟩
      intro w
      rw [count_replace,tick,tick]
      have za : z ≠ a := fun e => hout (e ▸ ha)
      have zb : z ≠ b := fun e => hout (e ▸ hb)
      by_cases wa : w = a <;> by_cases wb : w = b <;> by_cases wz : w = z <;> by_cases wr : w ∈ rest <;>
        simp_all [g,count,eq_comm]
end Tree
end PEqualNP.Outside.L_meta_69744.Base.Lower
namespace PEqualNP.Outside.L_meta_69744.Base.Spectrum
def fixed : Array Nat := #[3, 12, 21, 26]
def table : Array (List Nat) := #[
[],
[2147483649],
[2147483649],
[2147483649],
[2147483649],
[2147483649],
[8],
[2147483656, 9],
[2147483657],
[2147483657],
[2147483657],
[2147483657],
[4096],
[2147487744, 4097],
[2147487745],
[2147487745],
[2147487745],
[2147487745],
[32768, 1],
[2147516416, 32769, 2147483649, 4097, 36864, 32776, 9],
[2147487753, 36873, 2147516417, 2147520512, 2147516424],
[2147520521],
[2147520521],
[2147520521],
[2097152],
[2149580800, 2097153],
[2149580801],
[2149580801],
[2149580801],
[2149580801],
[8388608, 2],
[2155872256, 8388609, 2147483650, 3, 2097154, 10485760, 8388616, 10],
[2149580810, 10485769, 2155872257, 2147483651, 2097155, 2157969408, 2155872264, 11],
[2157969417, 2149580811],
[2157969417, 2149580811],
[2157969417, 2149580811],
[536870912, 16],
[2684354560, 536870913, 536875008, 538968064, 4112, 2147483664, 17, 2097168],
[538972161, 2149584912, 2684354561, 2684358656, 2686451712, 4113, 2147483665, 2097169],
[2686455809, 2149584913],
[2686455809, 2149584913],
[2686455809, 2149584913],
[2147483648, 1, 2, 128, 8192, 32, 2097152, 16],
[2147483649, 2147483650, 3, 2147483776, 129, 2147491840, 8193, 2149580800, 2097153, 10, 2147483656, 2155872256, 9, 2147483664, 17, 536870914, 144, 4112, 12288, 536879104, 8388624, 8388736, 2684354560, 2147483680, 33, 32800, 4097, 2097184, 34, 2147516416, 136, 40960, 48, 2147487744, 32896, 8194, 538968064, 10485760],
[2097171, 2147483673, 8388633, 2155905032, 2684354569, 32810, 36912, 2684354570, 10485769, 51, 2149613569, 2155905152, 2155876353, 536875011, 37008, 10485904, 2147487747, 153, 2149613600, 538972161, 2684391424, 2155876368, 2684395520, 538976258, 40970, 2694840320, 12291, 2147491841, 11, 4113, 2147483681, 32801, 2097185, 2147483682, 2147483696, 2097200, 2147483777, 8388737, 2147483784, 32904, 32897, 8388744, 2147483792, 2097186, 536879105, 40961, 2147491842, 2147495936, 536883200, 45056],
[2694877193, 2149584923, 36923, 2158006416, 2686492682, 2155876377, 37017, 10485913, 2684358667, 2149613610, 2149617712, 538980355, 45067, 2149613601, 2147483699, 2155905153, 2147483801, 2155905160, 2097203, 2684395521, 2684399616, 2147495939],
[2149617723, 2158006425, 2686496779, 2694877193],
[2686496779, 2149617723, 2158006425, 2694877193],
[67108864],
[2214592512, 67108865],
[2214592513],
[2214592513],
[2214592513],
[2214592513],
[134217728, 4],
[2281701376, 134217729, 201326592, 2147483652, 5, 67108868, 134217736, 12],
[2214592524, 201326601, 2281701377, 2348810240, 2147483653, 67108869, 2281701384, 13],
[2348810249, 2214592525],
[2348810249, 2214592525],
[2348810249, 2214592525],
[1073741824, 256],
[3221225472, 1073741825, 4352, 2147483904, 257, 1073745920, 67109120, 1140850688],
[2214596864, 1140854785, 3221225473, 4353, 2147483905, 3221229568, 3288334336, 67109121],
[2214596865, 3288338433],
[2214596865, 3288338433],
[2214596865, 3288338433],
[2147483648, 2048, 1, 256, 4, 16384, 1024, 67108864],
[2147483649, 2147485696, 2049, 2147483904, 257, 2147483652, 5, 2147500032, 16385, 2214592512, 67108865, 12, 2147483656, 9, 2056, 4352, 2147487744, 1073741828, 1073758208, 16388, 20480, 2281701376, 3221225472, 2147484672, 33792, 4097, 67109888, 1140850688, 1025, 2147516416, 201326592, 1280, 134217984, 1028, 49152, 34816, 134219776, 2304],
[3221225484, 49164, 1140867076, 2281734152, 3221225481, 201326601, 3221274624, 2214625281, 2281736192, 33804, 3221262336, 2281705473, 1140854785, 1073745925, 2147487749, 20485, 2214626304, 2147483913, 67109125, 2313, 134217993, 1285, 201328896, 3422552064, 2281705728, 38144, 39168, 2147485697, 2147500033, 13, 2147500036, 2147484673, 33793, 67109889, 1073758209, 2147484676, 67109892, 34817, 134219777, 49153, 2147485704, 34824, 134219784, 2147504128, 1073762304, 53248, 4353, 2147484928, 67110144, 2147485952],
[3422588937, 3288383500, 2214596877, 38157, 2348849408, 2214626316, 3221229581, 53261, 1140871173, 201328905, 2214630656, 2281705737, 39177, 3221274625, 2281736193, 2214626305, 2281736200, 2147504133, 3221278720, 2147484933, 2147485961, 67110149],
[3288387597, 2214630669, 2348849417, 3422588937],
[3288387597, 2348849417, 2214630669, 3422588937],
[2147483648, 65536],
[2147483649, 2162688, 2147549184, 65537, 2149580800, 67174400, 2214592512],
[2216755200, 2216689665, 2147549185, 2162689, 67174401],
[2216755201],
[2216755201],
[2216755201],
[2147483648, 131072, 524288, 1, 8388608, 262144, 134217728, 8],
[2147483649, 2148007936, 2147614720, 131073, 524289, 2155872256, 8388609, 2147745792, 262145, 2281701376, 134217729, 2147483656, 9, 8912896, 3, 524296, 10, 12, 131074, 8388612, 262148, 5, 2097153, 2214592512, 67108865, 134348800, 201326592, 8650752, 67371008, 134742016, 134217730, 589824, 196608, 327680, 65537, 2149580800, 10485760, 2228224],
[67174405, 2290089992, 2147549193, 589833, 2149580810, 134348810, 2283798530, 2214592524, 8650764, 11075584, 201916416, 15, 2214592515, 201326595, 2222981124, 2149580805, 10485765, 2283929600, 2162691, 201523200, 2283798529, 2223243264, 196611, 2290614272, 10813440, 2222981121, 327685, 2148007937, 2147614721, 2147745793, 2147745796, 8912897, 2348810240, 134742017, 2148007944, 8912904, 134742024, 2148073472, 134348801, 2228225, 2147614722, 2228226, 2147680256, 2293760, 8650753, 67371009, 2147811328, 67436544, 2157969408, 67371012],
[2216755215, 2359296009, 201523211, 10813453, 2359885824, 2283929610, 2223243276, 2350907395, 2225078277, 2351104000, 11075593, 201916425, 2225405952, 2148073481, 2290614273, 2290614280, 2283929601, 2147680259, 2293763, 2223243265, 2147811333, 67436549],
[2225405965, 2359885833, 2351104011, 2216755215],
[2359885833, 2351104011, 2225405965, 2216755215],
[2147483648, 4096, 1048576, 268435456, 1, 536870912, 16777216, 1073741824],
[2147483649, 2147487744, 4097, 2148532224, 1048577, 2415919104, 268435457, 2684354560, 536870913, 2164260864, 16777217, 3221225472, 1073741825, 805306368, 268439552, 17, 4112, 257, 1048592, 1073741840, 1342177280, 2097153, 553648128, 83886080, 2214592512, 67108865, 1140850688, 536871168, 16777472, 4352, 1074790400, 268500992, 1114112, 16842752, 65537, 2149580800, 538968064, 3145728],
[2149584912, 2162705, 1114129, 4026531840, 807469056, 1409351680, 1141964800, 555810816, 3223322640, 2214592529, 1140850705, 3224371200, 3758100480, 2147553281, 268505089, 2751463425, 1074794512, 3223322625, 2768240640, 67174657, 2214596864, 2149581057, 2751463680, 538968321, 16843009, 4369, 553652480, 2148532225, 2415919105, 2164260865, 2148532240, 553648129, 83886081, 805306369, 2415984640, 2148597760, 2164326400, 3211264, 83951616, 3145744, 2686451712, 2415923200, 805310464, 1342181376, 1342177281, 1074790401, 3288334336, 3145729, 2164261120, 83886336],
[2216759569, 4095803392, 3827306497, 1141968913, 555815169, 3291545600, 2770403328, 3290431505, 3224375312, 807473153, 1409355777, 2753560833, 2768244992, 4026531841, 3224371201, 2148597777, 2768240641, 3211281, 2415988737, 4026535936, 2164326657, 83951873],
[3291549713, 4095807489, 2770407681, 2216759569],
[4095807489, 3291549713, 2770407681, 2216759569],
[2147483648, 8388608, 32768, 1, 2, 134217728, 4, 4096, 8, 536870912, 1073741824, 256, 2097152, 4194304, 33554432, 67108864, 16, 512, 64, 65536],
[2147483649, 2147516416, 2155872256, 8388609, 32769, 2147483650, 3, 2281701376, 134217729, 2147483652, 5, 2147483656, 9, 16777217, 2147483664, 17, 2147484160, 10, 513, 1073741828, 4112, 2147500032, 1073758208, 8388612, 514, 4194308, 67108868, 67108865, 268435457, 536870913, 2684354560, 3221225472, 1073741825, 2097153, 4194305, 2181038080, 32776, 8388616, 134217736, 524296, 1025, 2148007936, 134742016, 48, 1028, 49152, 8448, 536870914, 2097154, 33554434, 134217730, 12, 2147483712, 65, 2147485696, 134219776, 34816, 1073741888, 2147549184, 2162688, 67174400, 268500992, 589824, 1114112, 2050, 68, 16842752, 80, 8388624, 2097168, 1048592, 16400, 4194320, 134218240, 536871424, 2560, 1073741840, 2149580800, 65537, 538968064, 2056, 3145728, 8388736, 2147487744, 2147483776, 36864, 536875008, 1073745920, 4097, 32896, 136, 20480, 268439552, 537001984, 2228224, 33685504, 132, 33554433, 2151677952, 131073, 1077936128, 32800, 2097184, 2147483680, 33, 2147484672, 67109888, 524289, 34, 131074, 1048577, 570425344, 5242880, 192, 196608, 33792, 50331648, 2214592512, 1140850688, 83886080, 2147483904, 257, 4352, 536879104, 40960, 2147491840, 134217984, 1074003968, 536871168, 4456448, 33554688, 67109120, 67371008, 16777472, 8704, 768, 262145, 1280, 150994944, 8912896, 167772160, 9437184, 16448, 8388672, 327680, 201326592, 10485760, 262148, 12288, 2415919104, 805306368, 1342177280, 12582912],
[2148532233, 2415919113, 2684354570, 3221225484, 8912913, 8650769, 2228241, 134744072, 2155874312, 1073741845, 8388629, 3229614084, 4194325, 8913032, 2281701512, 37008, 9437328, 3221225616, 149, 153, 2162721, 2228258, 2147487753, 201326595, 2214592545, 2281701410, 3221225664, 49344, 805502976, 33825, 2214626304, 201523200, 50528256, 204, 2155876368, 2149584912, 1077940240, 2216689665, 2164260873, 2684354569, 150994953, 3221225481, 10485769, 201326601, 3229614096, 3145776, 3221225520, 2313, 537010178, 3229876224, 2281709570, 4369, 196611, 2818572290, 83887360, 2818572544, 2214592524, 12582924, 2214592515, 1285, 3229614144, 1342504960, 2149581057, 538968321, 2155872513, 10813440, 84213760, 1140850756, 2694840320, 1409351680, 2149582849, 2149582850, 15, 3221237760, 805318656, 16843009, 12291, 10485840, 805306371, 3229614081, 3221225475, 3233808384, 2216755200, 807469056, 85, 2281701393, 2214592529, 1140850705, 327685, 33685761, 39168, 134350850, 2290614272, 2149597185, 2570, 2818572800, 2147483669, 2155888644, 1074020356, 538968578, 2835349504, 2768240640, 2416508928, 151584768, 11075584, 201916416, 2149597200, 1074806800, 2684357120, 16405, 1342197760, 2684375040, 2214592641, 1342177285, 2684354565, 20485, 2214592644, 8650884, 2155876353, 2281705473, 538972161, 1140854785, 2818703360, 4456465, 2149580805, 268505089, 2283929600, 13056, 771, 201327360, 2281710080, 2147618817, 537006081, 589833, 2155888704, 553648131, 555810816, 2147749889, 1074008065, 10485765, 3230662656, 2147581953, 33804, 3224371200, 15728640, 20560, 2148040712, 67175425, 2149581825, 2155873284, 67372036, 2281736192, 1141964800, 3145731, 2415955968, 1074790405, 5242885, 33924, 83886085, 2148012033, 2149613600, 36873, 3342336, 32810, 9437193, 34850, 2684395520, 38144, 2684355840, 51, 134349057, 67371265, 134742273, 536871171, 134217987, 2147483907, 33554691, 2214600705, 40970, 2149580810, 5570560, 2684356864, 150997248, 2307, 3422552064, 36912, 2281705728, 2214596864, 2818572289, 570429696, 167772170, 1145307136, 1114129, 3221274624, 2214600960, 553656576, 8451, 251658240, 2223243264, 42240, 49164, 10027008, 2155905152, 572653568, 34952, 49200, 2852126720, 43520, 61440, 50331651, 4026531840, 2151677956, 12582913, 2181038082, 2147483713, 134219777, 2147483716, 2164326400, 2147483728, 1077936132, 8388737, 2147614722, 33685506, 193, 8388800, 2147680256, 208, 536879105, 2151940096, 2151677953, 1077936129, 50331904, 167772416, 2147811328, 1073741889, 8388673, 8388676, 2147745796, 4456452, 1073741904, 2151677968, 12582928, 2147484161, 2147484162, 1073758209, 134218241, 536871425, 134218242, 134220288, 2561, 2147484416, 536871680, 2816, 536879616, 8705, 8706, 1073758272, 16449, 16452, 2152726528, 34817, 2148597760, 2181038081, 570425345, 167772161, 1078984704, 40961, 2181038336, 2164261120, 570425346, 2148532240, 5242896, 49153, 2197815296, 587202560, 32897, 2181169152, 167903232, 12845056],
[2751463695, 2283802899, 39219, 2694841605, 11075737, 4026531855, 2768240655, 2779054080, 3342387, 2835388672, 3424649235, 2846425088, 3422552115, 1141981205, 3430940697, 2694860805, 2223277188, 3959427075, 10813589, 2223277068, 3758100495, 3223322655, 3768586245, 805515267, 4228055040, 2216789025, 2416545801, 3425894400, 39321, 2283962410, 2283964450, 2761949445, 2818744330, 2829058313, 10027161, 1409372165, 201525507, 3224408112, 201918729, 2694842633, 151587081, 3224371215, 2768278784, 2283933969, 2223247633, 2290618641, 2222985493, 2290094361, 555819267, 2768282880, 3229925388, 3432579072, 1342525445, 42255, 2290649224, 3224420400, 3422552217, 807481347, 49215, 3230699664, 38293, 4026593280, 84215045, 4037345280, 61455, 3422564355, 1141968913, 2214596877, 4095803392, 2348849408, 201523211, 2963865600, 3691577344, 2359885824, 251658251, 3288334540, 33839, 2157989968, 2686454282, 2149584923, 38193, 2686492682, 1145311249, 15728653, 3827306497, 572657921, 36923, 2359296009, 38157, 10813453, 3288383500, 555815169, 2348823296, 2158006416, 2214592541, 221, 1074794517, 2885681161, 3231711241, 2835349513, 2149584917, 3233808396, 50528513, 3296723012, 1140850773, 10485845, 3221274816, 2155921600, 251854848, 589496320, 49356, 2149597205, 3296739332, 53456, 2820673537, 3231711376, 12582941, 2214592661, 2818707457, 13059, 50528259, 3229880321, 2852131072, 8650781, 3233812496, 1077940245, 47872, 3230662665, 2820669954, 20565, 2149581067, 134349067, 2820677634, 167772427, 16056320, 1146421248, 2885683456, 2149583107, 553652483, 2214596867, 570429699, 5570565, 3236954112, 2214600963, 2936012800, 3296727041, 3301179392, 2854354944, 5570577, 2885681920, 201327363, 538968835, 2281744896, 2684398080, 43530, 2827, 2852126730, 3231711312, 3233808385, 2147811333, 2151677973, 3229614145, 2155888705, 2147483733, 134350858, 2148532249, 2155905153, 572653570, 3221225665, 49345, 2198011904, 2164326657, 2147680259, 2164326409, 1145307140, 50331907, 34858, 1078988816, 167903489, 33685763, 2818572801, 2281710081, 2684357121, 3223339009, 12845068, 218693632, 2151940113, 12845073, 8650892, 1074810896, 11534480, 2147484419, 2818580992, 4456469, 2281710082, 538976770, 3229630528, 2147618819, 1140867140, 2155888708, 2147684353, 1141129220, 167903242, 2818574848, 587206912, 3229614272, 2147815425, 251658496, 1073762384, 3221225680, 10485968, 2147749893, 2281736193, 2149615617, 2152726533, 33932, 134220298, 2852126721, 2222981249, 2684395521, 2181169409, 2181038339, 2148597769, 2751471617, 2164261129, 2153054208, 218106112, 8388812, 15728656, 539107330, 2148597777, 3221274625, 5242901, 12124160, 2149629953, 1409613824, 2214633473, 2214625409, 553660672, 46336, 2283800577, 1078984709, 536883968, 43521, 201329408, 2684357376, 53296, 2197815299, 587202563, 807600128, 2181169154, 8388801, 2151940100, 134220289, 536879617, 1073758273, 2197815552, 2152726544],
[3425931323, 2779092237, 2359925145, 4095864847, 2770445583, 4228100107, 3291594815, 3432616089, 2225444245, 2846464265, 2351143219, 4037398541, 2216789039, 2216759583, 3969945609, 2216793393, 2963902473, 3691614217, 3433037977, 2896169225, 3224375327, 2768245007, 2283933979, 2223247645, 3961532419, 4238934016, 3835711493, 38207, 4230152192, 3288334557, 2936012811, 3298820181, 2938306560, 2223277196, 3304390656, 3233812509, 2854359297, 3297034252, 2283964458, 16056333, 218695945, 201525515, 807612419, 12124313, 2686454539, 10813597, 589500673, 2768286976, 2887779075, 3224424496, 53311, 2157989973, 3232796816, 3301183505, 53469, 4104454144, 3288383692, 2913533952, 2348823299, 46351, 2820841482, 38301, 2852131083, 3434676224, 2686495242, 251854859, 1146425361, 2902497536, 39227, 2158022864, 1409634309, 1141985301, 2348858112, 47883, 3236954125, 555823363, 10485981, 251658507, 572657923, 16056337, 201329419, 2854354954, 1140871253, 1145311253, 3301179404, 2155921612, 3236958224, 2820672010, 2885694208, 538981123, 3296723148, 3231731792, 2936017152, 2281744906, 589496323, 3221278928, 2684402432, 251855105, 1146421253, 15728669, 2153054225, 3221274817, 2155921601, 2198012161, 3296739396, 3231711440, 2153054213, 5570581, 3229663424, 2281744897, 2684398081, 2885683968, 2820678146, 1078988821, 12845085, 167903499, 587206915, 2818615808, 2198011907, 50528515, 2151940117, 2152726549, 3229614273, 3229630529, 2197815555, 2818574849, 2818580993, 2181169411],
[4230197259, 4095864847, 3425931323, 3291598911, 3434713241, 2779092237, 2770449679, 2225444253, 2913573129, 2351143227, 2359925145, 4104507405, 2216793407, 4238970889, 3304390669, 2938310913, 3288387805, 2158022877, 2938306571, 3304394769, 2348858123, 2686499595, 3298820317, 2854359307, 3301183517, 3298840661, 3236958237, 2887791363, 2936017163, 2887781131, 16056349, 589500675, 3296772300, 2820712970, 1146425365, 3231764688, 2885729024, 251855115, 2153054229, 3229663425, 2818615809, 2198012163]]

def entry (u k : Nat) : List Nat := table[u*6+k]!
def vals (f : Nat) : List Nat := (List.range 32).filter (fun x => f.testBit x)
def merge (o : Bool) (x y : Nat) := if o then x &&& y else x ||| y
def image (o : Bool) (a b : Nat) : List Nat :=
  (vals a).flatMap (fun x => (vals b).map (merge o x))
def check (l c r d : Nat) : Bool :=
  (entry l c).all fun a => (entry r d).all fun b => [true,false].all fun o =>
    let outs := image o a b
    (entry (l ||| r) (c+d)).any (fun w => outs.all (fun t => w.testBit t))

theorem glue {l c r d a b : Nat} (checked : check l c r d = true)
    (ha : a ∈ entry l c) (hb : b ∈ entry r d) (o : Bool) :
    ∃ w ∈ entry (l ||| r) (c+d), ∀ x ∈ vals a, ∀ y ∈ vals b, w.testBit (merge o x y) = true := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked a ha) b hb) o
    (by cases o <;> simp)
  obtain ⟨w,hw,h⟩ := List.any_eq_true.mp H
  refine ⟨w,hw,?_⟩
  intro x hx y hy
  exact List.all_eq_true.mp h _ (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩)

inductive Form : Nat → Nat → (Fin 5 → Nat) → Prop
  | row (i : Fin 4) : Form (2^i.val) 0 (fun _ => fixed[i.val]!)
  | col (b : Fin 5 → Bool) : Form 0 1 (fun j => if b j then 31 else 0)
  | node {l c r d x y} (o : Bool) (disj : l &&& r = 0) (a : Form l c x) (b : Form r d y) :
      Form (l ||| r) (c+d) (fun j => merge o (x j) (y j))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part0 : ∀ (r : Fin 16) (c d : Fin 6), 0 &&& r.val = 0 → c.val + d.val ≤ 5 → check 0 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part1 : ∀ (r : Fin 16) (c d : Fin 6), 1 &&& r.val = 0 → c.val + d.val ≤ 5 → check 1 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part2 : ∀ (r : Fin 16) (c d : Fin 6), 2 &&& r.val = 0 → c.val + d.val ≤ 5 → check 2 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3 : ∀ (r : Fin 16) (c d : Fin 6), 3 &&& r.val = 0 → c.val + d.val ≤ 5 → check 3 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part4 : ∀ (r : Fin 16) (c d : Fin 6), 4 &&& r.val = 0 → c.val + d.val ≤ 5 → check 4 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part5 : ∀ (r : Fin 16) (c d : Fin 6), 5 &&& r.val = 0 → c.val + d.val ≤ 5 → check 5 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part6 : ∀ (r : Fin 16) (c d : Fin 6), 6 &&& r.val = 0 → c.val + d.val ≤ 5 → check 6 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part7 : ∀ (r : Fin 16) (c d : Fin 6), 7 &&& r.val = 0 → c.val + d.val ≤ 5 → check 7 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part8 : ∀ (r : Fin 16) (c d : Fin 6), 8 &&& r.val = 0 → c.val + d.val ≤ 5 → check 8 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part9 : ∀ (r : Fin 16) (c d : Fin 6), 9 &&& r.val = 0 → c.val + d.val ≤ 5 → check 9 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part10 : ∀ (r : Fin 16) (c d : Fin 6), 10 &&& r.val = 0 → c.val + d.val ≤ 5 → check 10 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part11 : ∀ (r : Fin 16) (c d : Fin 6), 11 &&& r.val = 0 → c.val + d.val ≤ 5 → check 11 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part12 : ∀ (r : Fin 16) (c d : Fin 6), 12 &&& r.val = 0 → c.val + d.val ≤ 5 → check 12 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part13 : ∀ (r : Fin 16) (c d : Fin 6), 13 &&& r.val = 0 → c.val + d.val ≤ 5 → check 13 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part14 : ∀ (r : Fin 16) (c d : Fin 6), 14 &&& r.val = 0 → c.val + d.val ≤ 5 → check 14 c.val r.val d.val = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part15 : ∀ (r : Fin 16) (c d : Fin 6), 15 &&& r.val = 0 → c.val + d.val ≤ 5 → check 15 c.val r.val d.val = true := by decide +kernel

theorem checked {l c r d : Nat} (hl : l < 16) (hr : r < 16) (hk : c+d ≤ 5) (h : l &&& r = 0) :
    check l c r d = true := by
  suffices F : ∀ (i : Fin 16), ∀ (j : Fin 16) (u v : Fin 6), i.val &&& j.val = 0 →
      u.val+v.val ≤ 5 → check i.val u.val j.val v.val = true from
    F ⟨l,hl⟩ ⟨r,hr⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ h hk
  intro i
  fin_cases i
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15

theorem leafRow : ∀ i : Fin 4, ∃ m ∈ entry (2^i.val) 0, fixed[i.val]! ∈ vals m := by
  intro i
  refine ⟨2^(fixed[i.val]!),?_⟩
  fin_cases i <;> decide +kernel
theorem leafCol : ∃ m ∈ entry 0 1, 0 ∈ vals m ∧ 31 ∈ vals m := by
  exact ⟨2147483649,by decide +kernel⟩

theorem contained {u k f} (t : Form u k f) (bound : k ≤ 5) :
    u < 16 ∧ ∃ m ∈ entry u k, ∀ j, f j ∈ vals m := by
  induction t with
  | row i =>
    obtain ⟨m,hm,h⟩ := leafRow i
    exact ⟨(by fin_cases i <;> decide),m,hm,fun _ => h⟩
  | col b =>
    obtain ⟨m,hm,h0,h1⟩ := leafCol
    exact ⟨by decide,m,hm,fun j => by cases h : b j <;> simp [h,h0,h1]⟩
  | @node l c r d x y o disj a b ia ib =>
    obtain ⟨hl,m,hm,hx⟩ := ia (by omega)
    obtain ⟨hr,n,hn,hy⟩ := ib (by omega)
    obtain ⟨w,hw,C⟩ := glue (checked hl hr bound disj) hm hn o
    have small : ∀ s t : Fin 16, (s.val ||| t.val) < 16 := by decide
    have valSmall : ∀ op : Bool, ∀ v w : Fin 32, merge op v.val w.val < 32 := by decide +kernel
    refine ⟨small ⟨l,hl⟩ ⟨r,hr⟩,w,hw,?_⟩
    intro j
    have X := hx j
    have Y := hy j
    have hxc : x j < 32 := List.mem_range.mp (List.mem_filter.mp X).1
    have hyc : y j < 32 := List.mem_range.mp (List.mem_filter.mp Y).1
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (valSmall o ⟨_,hxc⟩ ⟨_,hyc⟩),C _ X _ Y⟩
def bad : List (List Nat) := [
[3, 12, 21, 22, 25],
[3, 12, 21, 22, 26],
[3, 12, 21, 25, 26],
[3, 12, 22, 25, 26],
[3, 13, 14, 20, 25],
[3, 13, 14, 20, 26],
[3, 13, 14, 21, 24],
[3, 13, 14, 22, 24],
[3, 13, 20, 25, 26],
[3, 13, 21, 22, 24],
[3, 14, 20, 25, 26],
[3, 14, 21, 22, 24],
[5, 10, 19, 22, 25],
[5, 10, 19, 22, 28],
[5, 10, 19, 25, 28],
[5, 10, 22, 25, 28],
[5, 11, 14, 18, 25],
[5, 11, 14, 18, 28],
[5, 11, 14, 19, 24],
[5, 11, 14, 22, 24],
[5, 11, 18, 25, 28],
[5, 11, 19, 22, 24],
[5, 14, 18, 25, 28],
[5, 14, 19, 22, 24],
[6, 9, 19, 21, 26],
[6, 9, 19, 21, 28],
[6, 9, 19, 26, 28],
[6, 9, 21, 26, 28],
[6, 11, 13, 17, 26],
[6, 11, 13, 17, 28],
[6, 11, 13, 19, 24],
[6, 11, 13, 21, 24],
[6, 11, 17, 26, 28],
[6, 11, 19, 21, 24],
[6, 13, 17, 26, 28],
[6, 13, 19, 21, 24],
[7, 9, 14, 18, 21],
[7, 9, 14, 18, 28],
[7, 9, 14, 19, 20],
[7, 9, 14, 20, 26],
[7, 9, 18, 21, 28],
[7, 9, 19, 20, 26],
[7, 10, 13, 17, 22],
[7, 10, 13, 17, 28],
[7, 10, 13, 19, 20],
[7, 10, 13, 20, 25],
[7, 10, 17, 22, 28],
[7, 10, 19, 20, 25],
[7, 11, 12, 17, 22],
[7, 11, 12, 17, 26],
[7, 11, 12, 18, 21],
[7, 11, 12, 18, 25],
[7, 12, 17, 22, 26],
[7, 12, 18, 21, 25],
[9, 14, 18, 21, 28],
[9, 14, 19, 20, 26],
[10, 13, 17, 22, 28],
[10, 13, 19, 20, 25],
[11, 12, 17, 22, 26],
[11, 12, 18, 21, 25]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem finalCheck : (entry 15 5).all (fun m => bad.all (fun t => !(t.all (fun v => m.testBit v)))) = true :=
  by decide +kernel

theorem impossible {f : Fin 5 → Nat} {g : List Nat} (hg : g ∈ bad) (rows : ∀ v ∈ g, ∃ j, f j = v)
    (tree : Form 15 5 f) : False := by
  obtain ⟨_,m,hm,each⟩ := contained tree (by decide)
  have veto := List.all_eq_true.mp (List.all_eq_true.mp finalCheck m hm) g hg
  have all : g.all (fun v => m.testBit v) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨j,rfl⟩ := rows v hv
    exact (List.mem_filter.mp (each j)).2
  simp [all] at veto
end PEqualNP.Outside.L_meta_69744.Base.Spectrum
namespace PEqualNP.Outside.L_meta_69744.Base.Lower.Tree
open PEqualNP.Outside.L_meta_69744.Base.Spectrum
variable {α : Type} [DecidableEq α]

def rowSet (label : α → Option (Fin 4)) : Tree α → Finset (Fin 4)
  | .atom x => (label x).toFinset
  | .pair _ a b => rowSet label a ∪ rowSet label b
def rowUse (label : α → Option (Fin 4)) (i : Fin 4) : Tree α → Nat
  | .atom x => if label x = some i then 1 else 0
  | .pair _ a b => rowUse label i a + rowUse label i b
def colsUsed (label : α → Option (Fin 4)) : Tree α → Nat
  | .atom x => if (label x).isSome then 0 else 1
  | .pair _ a b => colsUsed label a + colsUsed label b
def readTree (input : α → Fin 5 → Nat) : Tree α → Fin 5 → Nat
  | .atom x => input x
  | .pair o a b => fun j => merge o (readTree input a j) (readTree input b j)
def code (s : Finset (Fin 4)) : Nat := s.sum (fun i => 2^i.val)
theorem code_union : ∀ a b : Finset (Fin 4), code (a ∪ b) = code a ||| code b := by decide +kernel
theorem code_disjoint : ∀ a b : Finset (Fin 4), Disjoint a b → code a &&& code b = 0 := by decide +kernel

theorem rowSet_use (label : α → Option (Fin 4)) (i : Fin 4) (t : Tree α) :
    i ∈ rowSet label t ↔ 0 < rowUse label i t := by
  induction t with
  | atom x => cases h : label x with
    | none => simp [rowSet,rowUse,h]
    | some y => by_cases e : y = i <;> simp_all [rowSet,rowUse,eq_comm]
  | pair o a b ia ib =>
    simp only [rowSet,Finset.mem_union,ia,ib,rowUse]
    omega

theorem translate (label : α → Option (Fin 4)) (input : α → Fin 5 → Nat) (t : Tree α)
    (linear : ∀ i, rowUse label i t ≤ 1)
    (atom : ∀ x, 0 < count x t →
      Form (code ((label x).toFinset)) (if (label x).isSome then 0 else 1) (input x)) :
    Form (code (rowSet label t)) (colsUsed label t) (readTree input t) := by
  induction t with
  | atom w => exact atom w (by simp [count])
  | pair o a b ia ib =>
    have left (i) : rowUse label i a ≤ 1 := by have h := linear i; change _ + _ ≤ 1 at h; omega
    have right (i) : rowUse label i b ≤ 1 := by have h := linear i; change _ + _ ≤ 1 at h; omega
    have dl : Disjoint (rowSet label a) (rowSet label b) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have aPos := (rowSet_use label i a).mp hi
      have bPos := (rowSet_use label i b).mp hj
      have bound := linear i
      change _ + _ ≤ 1 at bound
      omega
    have la := ia left (fun x hx => atom x (by change 0 < _ + _; omega))
    have lb := ib right (fun x hx => atom x (by change 0 < _ + _; omega))
    simpa only [rowSet,code_union,colsUsed,readTree] using Form.node o (code_disjoint _ _ dl) la lb

theorem use_of_unique (label : α → Option (Fin 4)) (keys : Fin 4 → α)
    (codeEq : ∀ x i, label x = some i ↔ x = keys i) (t : Tree α) (i : Fin 4) :
    rowUse label i t = count (keys i) t := by
  induction t with
  | atom x => simp [rowUse,count,codeEq]
  | pair o a b ia ib => simp [rowUse,count,ia,ib]

end PEqualNP.Outside.L_meta_69744.Base.Lower.Tree
namespace PEqualNP.Outside.L_meta_69744.Base.Lower.Tree
open PEqualNP.Outside.L_meta_69744.Base.Spectrum
open PEqualNP.Outside.L_meta_69744.Base.Packed (live)
variable {α : Type} [DecidableEq α]

theorem col_sum (label : α → Option (Fin 4)) (t : Tree α) (C : Finset α)
    (part : ∀ x, 0 < count x t → (label x = none ↔ x ∈ C)) :
    colsUsed label t = C.sum (fun w => count w t) := by
  induction t with
  | atom x =>
    have rule := part x (by simp [count])
    cases h : label x with
    | none =>
      have hc := rule.mp h
      simp [colsUsed,h,count,eq_comm,hc]
    | some i =>
      have hc : x ∉ C := fun e => by have := rule.mpr e; simp_all
      simp [colsUsed,h,count,eq_comm,hc]
  | pair o a b ia ib =>
    rw [colsUsed,ia (fun x hx => part x (by change 0 < _ + _; omega)),
        ib (fun x hx => part x (by change 0 < _ + _; omega))]
    simp [count,Finset.sum_add_distrib]

theorem eval_read (f : Bool → α → α → α) (obs : α → Fin 5 → Nat)
    (hom : ∀ o a b j, obs (f o a b) j = merge o (obs a j) (obs b j)) (t : Tree α) (j : Fin 5) :
    readTree obs t j = obs (value f t) j := by
  induction t with
  | atom x => rfl
  | pair o a b ia ib => simp [readTree,value,hom,ia,ib]

theorem branch (f : Bool → α → α → α) (target : α) (s C : Finset α)
    (run : live (fun a b => {f false a b,f true a b}) target 8 s) (mass : s.card = 9)
    (label : α → Option (Fin 4)) (keys : Fin 4 → α)
    (keyEq : ∀ x i, label x = some i ↔ x = keys i) (keyMem : ∀ i, keys i ∈ s)
    (part : ∀ w ∈ s, label w = none ↔ w ∈ C) (Csub : C ⊆ s) (Ccard : C.card = 5)
    (obs : α → Fin 5 → Nat) (hom : ∀ o a b j, obs (f o a b) j = merge o (obs a j) (obs b j))
    (atomForm : ∀ w ∈ s, Form (code ((label w).toFinset)) (if (label w).isSome then 0 else 1) (obs w))
    (badRows : ∃ g ∈ bad, ∀ v ∈ g, ∃ j, obs target j = v) : False := by
  obtain ⟨t,ht,ticks⟩ := saturated f target 8 s run mass
  have present (w) (occ : 0 < count w t) : w ∈ s := by
    by_contra no
    simp [ticks,no] at occ
  have rows (i : Fin 4) : rowUse label i t = 1 := by
    rw [use_of_unique label keys keyEq t i,ticks]
    simp [keyMem]
  have full : rowSet label t = Finset.univ := by
    ext i
    simp [rowSet_use,rows]
  have cCount : colsUsed label t = 5 := by
    rw [col_sum label t C (fun w hw => part w (present w hw))]
    calc
      C.sum (fun w => count w t) = C.sum (fun _ => 1) := by
        apply Finset.sum_congr rfl
        intro w hw
        simp [ticks,Csub hw]
      _ = 5 := by simpa using Ccard
  obtain ⟨g,hg,all⟩ := badRows
  have family := translate label obs t (fun i => Nat.le_of_eq (rows i)) (fun w h => atomForm w (present w h))
  rw [full,cCount,show code Finset.univ = 15 by decide] at family
  apply impossible hg _ family
  intro v hv
  obtain ⟨j,hit⟩ := all v hv
  exact ⟨j,by rw [eval_read f obs hom t j,ht,hit]⟩
end PEqualNP.Outside.L_meta_69744.Base.Lower.Tree

namespace PEqualNP.Outside.L_meta_69744.Base.Packed
structure Chart where
  dir : Bool
  ids : List Nat
  points : Array (Fin 5)
  labels : Array Nat
  deriving Inhabited
def charts : List Chart := [
⟨true,[3, 12, 21, 26],#[0, 1, 2, 3, 4],#[3, 12, 21, 26]⟩,
⟨true,[3, 12, 22, 25],#[0, 1, 3, 2, 4],#[3, 12, 25, 22]⟩,
⟨true,[3, 13, 20, 26],#[0, 1, 2, 4, 3],#[3, 20, 13, 26]⟩,
⟨true,[3, 13, 22, 24],#[0, 1, 3, 4, 2],#[3, 24, 13, 22]⟩,
⟨true,[3, 14, 20, 25],#[0, 1, 4, 2, 3],#[3, 20, 25, 14]⟩,
⟨true,[3, 14, 21, 24],#[0, 1, 4, 3, 2],#[3, 24, 21, 14]⟩,
⟨true,[5, 10, 19, 28],#[0, 2, 1, 3, 4],#[5, 10, 19, 28]⟩,
⟨true,[5, 10, 22, 25],#[0, 2, 3, 1, 4],#[5, 10, 25, 22]⟩,
⟨true,[5, 11, 18, 28],#[0, 2, 1, 4, 3],#[5, 18, 11, 28]⟩,
⟨true,[5, 11, 22, 24],#[0, 2, 3, 4, 1],#[5, 24, 11, 22]⟩,
⟨true,[5, 14, 18, 25],#[0, 2, 4, 1, 3],#[5, 18, 25, 14]⟩,
⟨true,[5, 14, 19, 24],#[0, 2, 4, 3, 1],#[5, 24, 19, 14]⟩,
⟨true,[6, 9, 19, 28],#[0, 3, 1, 2, 4],#[9, 6, 19, 28]⟩,
⟨true,[6, 9, 21, 26],#[0, 3, 2, 1, 4],#[9, 6, 21, 26]⟩,
⟨true,[6, 11, 17, 28],#[0, 4, 1, 2, 3],#[17, 6, 11, 28]⟩,
⟨true,[6, 11, 21, 24],#[1, 2, 3, 4, 0],#[6, 24, 11, 21]⟩,
⟨true,[6, 13, 17, 26],#[0, 4, 2, 1, 3],#[17, 6, 13, 26]⟩,
⟨true,[6, 13, 19, 24],#[1, 2, 4, 3, 0],#[6, 24, 19, 13]⟩,
⟨true,[7, 9, 18, 28],#[0, 3, 1, 4, 2],#[9, 18, 7, 28]⟩,
⟨true,[7, 9, 20, 26],#[0, 3, 2, 4, 1],#[9, 20, 7, 26]⟩,
⟨true,[7, 10, 17, 28],#[0, 4, 1, 3, 2],#[17, 10, 7, 28]⟩,
⟨true,[7, 10, 20, 25],#[1, 3, 2, 4, 0],#[10, 20, 7, 25]⟩,
⟨true,[7, 12, 17, 26],#[0, 4, 2, 3, 1],#[17, 12, 7, 26]⟩,
⟨true,[7, 12, 18, 25],#[1, 4, 2, 3, 0],#[18, 12, 7, 25]⟩,
⟨true,[9, 14, 18, 21],#[0, 3, 4, 1, 2],#[9, 18, 21, 14]⟩,
⟨true,[9, 14, 19, 20],#[0, 3, 4, 2, 1],#[9, 20, 19, 14]⟩,
⟨true,[10, 13, 17, 22],#[0, 4, 3, 1, 2],#[17, 10, 13, 22]⟩,
⟨true,[10, 13, 19, 20],#[1, 3, 4, 2, 0],#[10, 20, 19, 13]⟩,
⟨true,[11, 12, 17, 22],#[0, 4, 3, 2, 1],#[17, 12, 11, 22]⟩,
⟨true,[11, 12, 18, 21],#[1, 4, 3, 2, 0],#[18, 12, 11, 21]⟩,
⟨false,[3, 12, 21, 26],#[0, 1, 2, 3, 4],#[3, 12, 21, 26]⟩,
⟨false,[3, 12, 22, 25],#[0, 1, 3, 2, 4],#[3, 12, 25, 22]⟩,
⟨false,[3, 13, 20, 26],#[0, 1, 2, 4, 3],#[3, 20, 13, 26]⟩,
⟨false,[3, 13, 22, 24],#[0, 1, 3, 4, 2],#[3, 24, 13, 22]⟩,
⟨false,[3, 14, 20, 25],#[0, 1, 4, 2, 3],#[3, 20, 25, 14]⟩,
⟨false,[3, 14, 21, 24],#[0, 1, 4, 3, 2],#[3, 24, 21, 14]⟩,
⟨false,[5, 10, 19, 28],#[0, 2, 1, 3, 4],#[5, 10, 19, 28]⟩,
⟨false,[5, 10, 22, 25],#[0, 2, 3, 1, 4],#[5, 10, 25, 22]⟩,
⟨false,[5, 11, 18, 28],#[0, 2, 1, 4, 3],#[5, 18, 11, 28]⟩,
⟨false,[5, 11, 22, 24],#[0, 2, 3, 4, 1],#[5, 24, 11, 22]⟩,
⟨false,[5, 14, 18, 25],#[0, 2, 4, 1, 3],#[5, 18, 25, 14]⟩,
⟨false,[5, 14, 19, 24],#[0, 2, 4, 3, 1],#[5, 24, 19, 14]⟩,
⟨false,[6, 9, 19, 28],#[0, 3, 1, 2, 4],#[9, 6, 19, 28]⟩,
⟨false,[6, 9, 21, 26],#[0, 3, 2, 1, 4],#[9, 6, 21, 26]⟩,
⟨false,[6, 11, 17, 28],#[0, 4, 1, 2, 3],#[17, 6, 11, 28]⟩,
⟨false,[6, 11, 21, 24],#[1, 2, 3, 4, 0],#[6, 24, 11, 21]⟩,
⟨false,[6, 13, 17, 26],#[0, 4, 2, 1, 3],#[17, 6, 13, 26]⟩,
⟨false,[6, 13, 19, 24],#[1, 2, 4, 3, 0],#[6, 24, 19, 13]⟩,
⟨false,[7, 9, 18, 28],#[0, 3, 1, 4, 2],#[9, 18, 7, 28]⟩,
⟨false,[7, 9, 20, 26],#[0, 3, 2, 4, 1],#[9, 20, 7, 26]⟩,
⟨false,[7, 10, 17, 28],#[0, 4, 1, 3, 2],#[17, 10, 7, 28]⟩,
⟨false,[7, 10, 20, 25],#[1, 3, 2, 4, 0],#[10, 20, 7, 25]⟩,
⟨false,[7, 12, 17, 26],#[0, 4, 2, 3, 1],#[17, 12, 7, 26]⟩,
⟨false,[7, 12, 18, 25],#[1, 4, 2, 3, 0],#[18, 12, 7, 25]⟩,
⟨false,[9, 14, 18, 21],#[0, 3, 4, 1, 2],#[9, 18, 21, 14]⟩,
⟨false,[9, 14, 19, 20],#[0, 3, 4, 2, 1],#[9, 20, 19, 14]⟩,
⟨false,[10, 13, 17, 22],#[0, 4, 3, 1, 2],#[17, 10, 13, 22]⟩,
⟨false,[10, 13, 19, 20],#[1, 3, 4, 2, 0],#[10, 20, 19, 13]⟩,
⟨false,[11, 12, 17, 22],#[0, 4, 3, 2, 1],#[17, 12, 11, 22]⟩,
⟨false,[11, 12, 18, 21],#[1, 4, 3, 2, 0],#[18, 12, 11, 21]⟩]
def cellIndex : Array Nat := #[156, 168, 0, 1, 2, 3, 4, 180, 192, 5, 204, 6, 216, 7, 228, 8, 240, 252, 9, 264, 276, 10, 11, 288, 300]

def key (q : Chart) (i : Fin 4) : W :=
  (if q.dir then rowPin else colPin)[q.labels[i.val]!]!
def opposite (q : Chart) (m : Fin 32) : W := (if q.dir then colPin else rowPin)[m.val]!
def ix (q : Chart) (i j : Fin 5) : Nat :=
  let t := q.points[i.val]!
  cellIndex[(if q.dir then 5*t.val+j.val else 5*j.val+t.val)]!
def readCell (q : Chart) (w : W) (j : Fin 5) : Nat :=
  (bitsOf (fun i => w.getLsbD (ix q i j))).toNat
def combine (o : Bool) (a b : Nat) := if o then a &&& b else a ||| b
theorem bitsAnd {n : Nat} (f g : Fin n → Bool) : bitsOf (fun i => f i && g i) = bitsOf f &&& bitsOf g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (bitsOf_get _ ⟨i,hi⟩).trans (by rw [BitVec.getLsbD_and,bitsOf_get f ⟨i,hi⟩,bitsOf_get g ⟨i,hi⟩])
theorem bitsOr {n : Nat} (f g : Fin n → Bool) : bitsOf (fun i => f i || g i) = bitsOf f ||| bitsOf g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (bitsOf_get _ ⟨i,hi⟩).trans (by rw [BitVec.getLsbD_or,bitsOf_get f ⟨i,hi⟩,bitsOf_get g ⟨i,hi⟩])
theorem readStep (q : Chart) (a b : W) (o : Bool) (j : Fin 5) :
    readCell q (if o then a &&& b else a ||| b) j = combine o (readCell q a j) (readCell q b j) := by
  cases o
  · simp only [Bool.false_eq_true,ite_false,combine,readCell,BitVec.getLsbD_or,bitsOr]
    rfl
  · simp only [ite_true,combine,readCell,BitVec.getLsbD_and,bitsAnd]
    rfl
def targetRows : List (List Nat) := [
[3, 12, 21, 22, 25],
[3, 12, 21, 22, 26],
[3, 12, 21, 25, 26],
[3, 12, 22, 25, 26],
[3, 13, 14, 20, 25],
[3, 13, 14, 20, 26],
[3, 13, 14, 21, 24],
[3, 13, 14, 22, 24],
[3, 13, 20, 25, 26],
[3, 13, 21, 22, 24],
[3, 14, 20, 25, 26],
[3, 14, 21, 22, 24],
[5, 10, 19, 22, 25],
[5, 10, 19, 22, 28],
[5, 10, 19, 25, 28],
[5, 10, 22, 25, 28],
[5, 11, 14, 18, 25],
[5, 11, 14, 18, 28],
[5, 11, 14, 19, 24],
[5, 11, 14, 22, 24],
[5, 11, 18, 25, 28],
[5, 11, 19, 22, 24],
[5, 14, 18, 25, 28],
[5, 14, 19, 22, 24],
[6, 9, 19, 21, 26],
[6, 9, 19, 21, 28],
[6, 9, 19, 26, 28],
[6, 9, 21, 26, 28],
[6, 11, 13, 17, 26],
[6, 11, 13, 17, 28],
[6, 11, 13, 19, 24],
[6, 11, 13, 21, 24],
[6, 11, 17, 26, 28],
[6, 11, 19, 21, 24],
[6, 13, 17, 26, 28],
[6, 13, 19, 21, 24],
[7, 9, 14, 18, 21],
[7, 9, 14, 18, 28],
[7, 9, 14, 19, 20],
[7, 9, 14, 20, 26],
[7, 9, 18, 21, 28],
[7, 9, 19, 20, 26],
[7, 10, 13, 17, 22],
[7, 10, 13, 17, 28],
[7, 10, 13, 19, 20],
[7, 10, 13, 20, 25],
[7, 10, 17, 22, 28],
[7, 10, 19, 20, 25],
[7, 11, 12, 17, 22],
[7, 11, 12, 17, 26],
[7, 11, 12, 18, 21],
[7, 11, 12, 18, 25],
[7, 12, 17, 22, 26],
[7, 12, 18, 21, 25],
[9, 14, 18, 21, 28],
[9, 14, 19, 20, 26],
[10, 13, 17, 22, 28],
[10, 13, 19, 20, 25],
[11, 12, 17, 22, 26],
[11, 12, 18, 21, 25]]

def fixed : Array Nat := #[3, 12, 21, 26]
def banks4 : List (List Nat) := [[3, 12, 21, 26],[3, 12, 22, 25],[3, 13, 20, 26],[3, 13, 22, 24],[3, 14, 20, 25],[3, 14, 21, 24],[5, 10, 19, 28],[5, 10, 22, 25],[5, 11, 18, 28],[5, 11, 22, 24],[5, 14, 18, 25],[5, 14, 19, 24],[6, 9, 19, 28],[6, 9, 21, 26],[6, 11, 17, 28],[6, 11, 21, 24],[6, 13, 17, 26],[6, 13, 19, 24],[7, 9, 18, 28],[7, 9, 20, 26],[7, 10, 17, 28],[7, 10, 20, 25],[7, 12, 17, 26],[7, 12, 18, 25],[9, 14, 18, 21],[9, 14, 19, 20],[10, 13, 17, 22],[10, 13, 19, 20],[11, 12, 17, 22],[11, 12, 18, 21]]

def geo (q : Chart) : Bool :=
  (List.finRange 4).all (fun i =>
    (List.finRange 5).all (fun j => readCell q (key q i) j == fixed[i.val]!) &&
    (List.finRange 4).all (fun v => decide (v = i) == (key q v == key q i)) &&
    (List.finRange 32).all (fun m => opposite q m != key q i)) &&
  (List.finRange 32).all (fun m => (List.finRange 5).all (fun j =>
    let x := readCell q (opposite q m) j
    (x==0) || (x==31))) &&
  targetRows.any (fun ts => ts.all (fun t => (List.finRange 5).any (fun j => readCell q goal j == t)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem chartsGood : charts.all geo = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem chartsCover : ∀ dir : Bool, banks4.all (fun r => charts.any (fun q => q.dir == dir && q.ids == r)) = true := by decide +kernel

end PEqualNP.Outside.L_meta_69744.Base.Packed
namespace PEqualNP.Outside.L_meta_69744.Base.Packed
open PEqualNP.Outside.L_meta_69744.Base.Lower.Tree
open PEqualNP.Outside.L_meta_69744.Base.Spectrum

noncomputable def nameKey (q : Chart) (w : W) : Option (Fin 4) := by
  classical
  exact if h : ∃ i : Fin 4, w = key q i then some h.choose else none
theorem name_iff (q : Chart) (single : Function.Injective (key q)) (w : W) (i : Fin 4) :
    nameKey q w = some i ↔ w = key q i := by
  classical
  unfold nameKey
  split
  next h =>
    have hk := h.choose_spec
    simp only [Option.some.injEq]
    exact ⟨fun eq => by simpa [eq] using hk,fun eq => single (hk.symm.trans eq)⟩
  next h =>
    constructor
    · intro e; cases e
    · intro e; exact (h ⟨i,e⟩).elim

theorem info (q : Chart) (ok : geo q = true) :
    (∀ i j, readCell q (key q i) j = Packed.fixed[i.val]!) ∧ Function.Injective (key q) ∧
    (∀ m i, opposite q m ≠ key q i) ∧
    (∀ m j, readCell q (opposite q m) j = 0 ∨ readCell q (opposite q m) j = 31) ∧
    ∃ g ∈ Spectrum.bad, ∀ v ∈ g, ∃ j, readCell q goal j = v := by
  simp only [geo,List.all_eq_true,Bool.and_eq_true,List.any_eq_true,Bool.or_eq_true,
              List.mem_finRange,forall_const,exists_true_left,true_implies, true_and,
              beq_iff_eq,bne_iff_ne] at ok
  rcases ok with ⟨⟨A,B⟩,H⟩
  refine ⟨fun i => (A i).1.1,?_,fun m i => (A i).2 m,B,H⟩
  intro i j eq
  have p := (A j).1.2 i
  exact of_decide_eq_true (p.trans (beq_iff_eq.mpr eq))

theorem keySetsCheck : charts.all (fun q => decide
    ((bank (pen q.dir) q.ids).toFinset = Finset.univ.image (key q))) = true := by decide +kernel

theorem normalized (q : Chart) (member : q ∈ charts) (s C : Finset W)
    (hstock : s = Finset.univ.image (key q) ∪ C)
    (opps : ∀ w ∈ C, ∃ m, w = opposite q m)
    (csz : C.card = 5) (size : s.card = 9) (run : live basicOps goal 8 s) : False := by
  classical
  obtain ⟨small,inject,apart,colObs,goalObs⟩ := info q (List.all_eq_true.mp chartsGood q member)
  let f := fun (o : Bool) (a b : W) => if o then a &&& b else a ||| b
  have opsEq : basicOps = fun a b => ({f false a b,f true a b} : Finset W) := by
    funext a b; ext w; simp [basicOps,ops,f,or_comm]
  rw [opsEq] at run
  have inc : C ⊆ s := hstock ▸ Finset.subset_union_right
  have isNone (w : W) (hw : w ∈ s) : nameKey q w = none ↔ w ∈ C := by
    constructor
    · intro hn
      rw [hstock] at hw
      rcases Finset.mem_union.mp hw with inkey|done
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inkey
        have e := (name_iff q inject _ i).mpr rfl
        simp [hn] at e
      · exact done
    · intro hc
      obtain ⟨m,rfl⟩ := opps w hc
      cases h : nameKey q (opposite q m) with
      | none => rfl
      | some i => exact (apart m i ((name_iff q inject _ i).mp h)).elim
  apply branch f goal s C run size (nameKey q) (key q) (name_iff q inject)
    (fun i => hstock ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    isNone inc csz (readCell q) (fun o a b j => readStep q a b o j) _ goalObs
  intro w hw
  cases hn : nameKey q w with
  | none =>
    obtain ⟨m,rfl⟩ := opps w ((isNone _ hw).mp hn)
    let b := fun j => decide (readCell q (opposite q m) j = 31)
    have eq : (fun j => if b j then 31 else 0) = readCell q (opposite q m) := by
      funext j
      rcases colObs m j with e|e <;> simp [b,e]
    simpa [Lower.Tree.code,eq] using Form.col b
  | some i =>
    obtain rfl := (name_iff q inject _ i).mp hn
    have e : (fun _ : Fin 5 => Spectrum.fixed[i.val]!) = readCell q (key q i) := by
      funext j; exact (small i j).symm
    simpa [Lower.Tree.code,e] using Form.row i
end PEqualNP.Outside.L_meta_69744.Base.Packed
namespace PEqualNP.Outside.L_meta_69744.Base.Packed
theorem largeCase (dir : Bool) (r c : List Nat) (r4 : r ∈ banks4)
    (smallC : ∀ m ∈ c, m < 32) (len : c.length = 5)
    (unique : (bank (pen (!dir)) c).Nodup)
    (s : Finset W) (sz : s.card = 9)
    (eq : s = (bank (pen dir) r ++ bank (pen (!dir)) c).toFinset) (run : live basicOps goal 8 s) : False := by
  obtain ⟨q,hq,H⟩ := List.any_eq_true.mp (List.all_eq_true.mp (chartsCover dir) r r4)
  obtain ⟨eqDir,eqIds⟩ : q.dir = dir ∧ q.ids = r := by simpa using H
  have ready : (bank (pen q.dir) q.ids).toFinset = Finset.univ.image (key q) :=
    of_decide_eq_true (List.all_eq_true.mp keySetsCheck q hq)
  rw [eqDir,eqIds] at ready
  apply normalized q hq s (bank (pen (!dir)) c).toFinset _ _ _ sz run
  · rw [eq,List.toFinset_append,ready]
  · intro w hw
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    refine ⟨⟨m,smallC m hm⟩,?_⟩
    cases hd : q.dir <;> simp_all [opposite,pen]
  · rw [List.toFinset_card_of_nodup unique]
    simpa [bank] using len

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rowFourIn : row4.all (fun t => t ∈ banks4) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem colFourIn : col4.all (fun t => t ∈ banks4) = true := by decide +kernel
theorem extendN {m n : Nat} {s : Finset W} (mn : m ≤ n) (h : live basicOps goal m s) : live basicOps goal n s := by
  induction mn with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem finish
    (gs : List G) (hs : gs.length ≤ 8) (hg : target ∈ gs.foldl step init) : False := by
  have run := physical gs init seedStock.toFinset (fun w h => List.mem_toFinset.mpr (free_mem w h)) hg
  obtain ⟨s,ss,hl⟩ := compress run
  have hl8 : live basicOps goal 8 s := extendN hs hl
  let r := rowIds.filter (fun j => decide (rowPin[j]! ∈ s))
  let c := colIds.filter (fun j => decide (colPin[j]! ∈ s))
  let ws := bank rowPin r ++ bank colPin c
  have eq : ws = seedStock.filter (fun w => decide (w∈s)) := by
    rw [show ws = bank rowPin r ++ bank colPin c from rfl,seedStock,List.filter_append,←bank_filter,←bank_filter]
  have nd : ws.Nodup := eq ▸ universe_nd.filter _
  have fin : ws.toFinset = s := by
    ext w
    rw [eq]
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    constructor
    · exact (·.2)
    · intro h; exact ⟨List.mem_toFinset.mp (ss h),h⟩
  have liveWs : live basicOps goal 8 ws.toFinset := fin ▸ hl8
  have sz := live_card liveWs
  rw [List.toFinset_card_of_nodup nd] at sz
  have lens : ws.length = r.length + c.length := by simp [ws,bank]
  have rIn : r ∈ valid true r.length := by
    apply List.mem_filter.mpr
    refine ⟨filter_combo _ _,?_⟩
    change (cuts (bank rowPin r) ||| cuts (bank colPin colIds) == -1) = true
    rw [←cutAppend,beq_iff_eq]
    apply extendFull (ys:=ws) _ (cuts_full liveWs)
    intro w hw
    rcases List.mem_append.mp (show w ∈ bank rowPin r ++ bank colPin c from hw) with hr|hc
    · exact List.mem_append_left _ hr
    · apply List.mem_append_right
      rw [show bank colPin c = _ from bank_filter colPin colIds s] at hc
      exact (List.mem_filter.mp hc).1
  have cIn : c ∈ valid false c.length := by
    apply List.mem_filter.mpr
    refine ⟨filter_combo _ _,?_⟩
    change (cuts (bank colPin c) ||| cuts (bank rowPin rowIds) == -1) = true
    rw [←cutAppend,beq_iff_eq]
    apply extendFull (ys:=ws) _ (cuts_full liveWs)
    intro w hw
    rcases List.mem_append.mp (show w ∈ bank rowPin r ++ bank colPin c from hw) with hr|hc
    · apply List.mem_append_right
      rw [show bank rowPin r = _ from bank_filter rowPin rowIds s] at hr
      exact (List.mem_filter.mp hr).1
    · exact List.mem_append_left _ hc
  have rmin : 4 ≤ r.length := by
    by_contra! h
    rw [shorts true ⟨r.length,h⟩] at rIn
    exact List.not_mem_nil rIn
  have cmin : 4 ≤ c.length := by
    by_contra! h
    rw [shorts false ⟨c.length,h⟩] at cIn
    exact List.not_mem_nil cIn

  have nodeCard : s.card = ws.length := by rw [←fin,List.toFinset_card_of_nodup nd]
  have rBound (m) (h : m ∈ r) : m < 32 := List.mem_range.mp (List.mem_filter.mp h).1
  have cBound (m) (h : m ∈ c) : m < 32 := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp h).1).1
  obtain ⟨rnd,cnd,_⟩ := (List.nodup_append.mp (show (bank rowPin r ++ bank colPin c).Nodup from nd))
  have casesR : (r.length=4 ∧ c.length=4) ∨ (r.length=4 ∧ c.length=5) ∨ (r.length=5 ∧ c.length=4) := by omega
  rcases casesR with h|h|h
  · have ok : checkedAll r.length c.length = true := by simpa [h.1,h.2] using complete44
    have stop := List.all_eq_true.mp (List.all_eq_true.mp ok r rIn) c cIn
    have yes := optimized_complete 8 ws (9-ws.length) nd (by omega) liveWs
    change (!optimized 8 (9-ws.length) ws) = true at stop
    simp [yes] at stop
  · rw [h.1,row4Eq] at rIn
    have sm : r ∈ banks4 := of_decide_eq_true (List.all_eq_true.mp rowFourIn r rIn)
    exact largeCase true r c sm cBound h.2 cnd s (by omega) fin.symm hl8
  · rw [h.2,col4Eq] at cIn
    have sm : c ∈ banks4 := of_decide_eq_true (List.all_eq_true.mp colFourIn c cIn)
    apply largeCase false c r sm rBound h.1 rnd s (by omega) _ hl8
    rw [←fin]
    change (bank rowPin r ++ bank colPin c).toFinset = (bank colPin c ++ bank rowPin r).toFinset
    simp [Finset.union_comm]
end PEqualNP.Outside.L_meta_69744.Base.Packed

namespace PEqualNP.Outside.L_meta_69744.Base

theorem baseImpossible : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 8 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 26957187 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs,hs,hg⟩
  exact PEqualNP.Outside.L_meta_69744.Base.Packed.finish gs hs hg

end PEqualNP.Outside.L_meta_69744.Base

namespace PEqualNP.Outside.L_meta_69744.Transport

abbrev Cell := Fin 5 × Fin 5
abbrev Tab := Set Cell
abbrev Gate := Tab × Tab × Bool

def val (g : Gate) : Tab := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def advance (A : Set Tab) (g : Gate) : Set Tab :=
  A ∪ {s | g.1 ∈ A ∧ g.2.1 ∈ A ∧ s = val g}

def bank : Set Tab := {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨
    ∃ a : Set (Fin 5), t = {p | p.2 ∈ a}}

def dual (r c : Fin 5 → Fin 5) (s : Tab) : Tab := {p | (r p.1, c p.2) ∉ s}

def dualGate (r c : Fin 5 → Fin 5) (g : Gate) : Gate :=
  (dual r c g.1, dual r c g.2.1, !g.2.2)

theorem dual_val (r c : Fin 5 → Fin 5) (g : Gate) :
    dual r c (val g) = val (dualGate r c g) := by
  classical
  rcases g with ⟨a, b, j⟩
  cases j <;> ext x <;> simp [val, dualGate, dual]; tauto

theorem dual_bank (r c : Fin 5 → Fin 5) {s : Tab} (h : s ∈ bank) : dual r c s ∈ bank := by
  rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl ⟨{i | r i ∉ a}, rfl⟩
  · exact Or.inr ⟨{i | c i ∉ a}, rfl⟩

theorem run (r c : Fin 5 → Fin 5) (gs : List Gate) (A B : Set Tab)
    (h : ∀ s ∈ A, dual r c s ∈ B) :
    ∀ s ∈ gs.foldl advance A, dual r c s ∈ (gs.map (dualGate r c)).foldl advance B := by
  induction gs generalizing A B with
  | nil => exact h
  | cons g gs ih =>
    apply ih (advance A g) (advance B (dualGate r c g))
    intro s hs
    rcases hs with hs | ⟨ha, hb, rfl⟩
    · exact Or.inl (h _ hs)
    · exact Or.inr ⟨h _ ha, h _ hb, dual_val r c g⟩

def mat (m : Nat) : Tab := {p | m.testBit (5*p.1.val+p.2.val) = true}

def doable (k m : Nat) : Prop := ∃ gs : List Gate, gs.length ≤ k ∧ mat m ∈ gs.foldl advance bank

theorem move {k m n : Nat} (r c : Fin 5 → Fin 5)
    (eqv : ∀ i j : Fin 5, n.testBit (5*i.val+j.val) = !(m.testBit (5*(r i).val+(c j).val)))
    (w : doable k m) : doable k n := by
  obtain ⟨gs, len, ok⟩ := w
  refine ⟨gs.map (dualGate r c), by simpa using len, ?_⟩
  have he : mat n = dual r c (mat m) := by
    ext p
    simp [mat, dual, eqv p.1 p.2]
  rw [he]
  exact run r c gs bank bank (fun _ hs => dual_bank r c hs) _ ok

theorem casePair {k : Nat} : doable k 26945699 → doable k 26957187 := by
  apply move (fun i => if i = 0 then 3 else if i = 1 then 4 else if i = 2 then 0 else if i = 3 then 2 else 1) (fun i => if i = 0 then 3 else if i = 1 then 0 else if i = 2 then 2 else if i = 3 then 1 else 4)
  decide +kernel

end PEqualNP.Outside.L_meta_69744.Transport

theorem PEqualNP.Outside.L_meta_69744 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 8 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 26945699 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  intro h
  exact PEqualNP.Outside.L_meta_69744.Base.baseImpossible (PEqualNP.Outside.L_meta_69744.Transport.casePair h)
