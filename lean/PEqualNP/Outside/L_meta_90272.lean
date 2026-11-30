import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_90272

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
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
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

abbrev W := BitVec 48

def ops (x y : W) : List W := [x &&& y, x ||| y]
def sep (x : W) : BitVec 24 := ((x >>> 24) &&& ~~~x).setWidth 24
def cuts (ws : List W) : BitVec 24 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 24) ++ (0 : BitVec 24)

def initU : List W := [
  0x000fff111111#48,
  0x0ff00f222222#48,
  0xf0f0f0444444#48,
  0xff0f00888888#48,
  0x00000f000000#48,
  0x0fffff333333#48,
  0xf00000444444#48,
  0xf00000cccccc#48,
  0x0ffff0333333#48,
  0xf0000fcccccc#48
]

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

def differs (i : Fin 24) (w : W) : Prop :=
  w.getLsbD (24 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 24) (a b z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hd with ⟨hd1, hd2⟩
  rcases hz with rfl | rfl
  · simp only [BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hd1 hd2
    rcases hd2 with hb | hb
    · exact Or.inl ⟨hd1.1, hb⟩
    · exact Or.inr ⟨hd1.2, hb⟩
  · simp only [BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hd1 hd2
    rcases hd1 with ha | ha
    · exact Or.inl ⟨ha, hd2.1⟩
    · exact Or.inr ⟨ha, hd2.2⟩

theorem cuts_spec (ws : List W) (i : Fin 24) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    simp [sep, i.isLt, differs, Nat.add_comm]

theorem goal_differs : ∀ i : Fin 24, differs i goal := by
  unfold differs
  decide +kernel

theorem cuts_full {k : ℕ} {ws : List W}
    (h : live basicOps goal k ws.toFinset) : cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 24)[j]
  rw [BitVec.getElem_allOnes]
  exact (BitVec.getLsbD_eq_getElem hj).symm.trans hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]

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
  | k + 1, extra, ws => (ws == [goal]) ||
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

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n + 1) && (cuts ws == -1) && optimized n (n + 1 - ws.length) ws

theorem search_complete (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps goal n inputs.toFinset) : search n inputs = true := by
  obtain ⟨s, hs, hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hsub : ws ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hnd : ws.Nodup := hn.filter _
  have hcard : ws.length ≤ n + 1 := by
    rw [← List.toFinset_card_of_nodup hnd, eq]
    exact live_card hl
  have hcuts : cuts ws = -1 := cuts_full (eq ▸ hl)
  have hopt : optimized n (n + 1 - ws.length) ws = true :=
    optimized_complete n ws (n + 1 - ws.length) hnd (by omega) (eq ▸ hl)
  unfold search
  rw [List.any_eq_true]
  exact ⟨ws, hsub, by simp [hcard, hcuts, hopt]⟩

theorem search_false : search 4 initU = false := by decide +kernel

theorem no_four (h : build basicOps goal 4 initU.toFinset) : False := by
  have nd : initU.Nodup := by decide +kernel
  exact Bool.noConfusion (search_false.symm.trans (search_complete 4 initU nd h))

def tableList : List Nat :=
  [2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280,
   4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632,
   2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736,
   4278118632]

def ptVec (m : Nat) : Fin 5 → Bool := fun i => m.testBit i.val

def onesIdx : Fin 6 → Nat
  | 0 => 3
  | 1 => 5
  | 2 => 17
  | 3 => 6
  | 4 => 18
  | 5 => 20

def zerosIdx : Fin 4 → Nat
  | 0 => 9
  | 1 => 10
  | 2 => 12
  | 3 => 24

def ones (p : Fin 6) : Fin 5 → Bool := ptVec (onesIdx p)
def zeros (q : Fin 4) : Fin 5 → Bool := ptVec (zerosIdx q)

def mk24 (f : Nat → Bool) : Nat → BitVec 24
  | 0 => 0#24
  | n + 1 => (if f n then (1#24 <<< n) else 0#24) ||| mk24 f n

theorem mk24_high_zero (f : Nat → Bool) (n j : Nat) (hnj : n ≤ j) :
    (mk24 f n).getLsbD j = false := by
  induction n with
  | zero => simp [mk24]
  | succ k ih =>
    rw [mk24, BitVec.getLsbD_or, ih (by omega), Bool.or_false]
    split_ifs
    · have hne : j - k ≠ 0 := by omega
      simp [BitVec.getLsbD_shiftLeft, hne]
    · simp

theorem mk24_getLsbD (f : Nat → Bool) (n i : Nat) (hi : i < n) (hn : n ≤ 24) :
    (mk24 f n).getLsbD i = f i := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [mk24, BitVec.getLsbD_or]
    by_cases heq : i = k
    · subst heq
      rw [mk24_high_zero f i i (le_refl _), Bool.or_false]
      have hi24 : i < 24 := by omega
      split_ifs with hf
      · simp [hi24, hf]
      · simp [hf]
    · have hik : i < k := by omega
      have h0 : (if f k = true then 1#24 <<< k else 0#24).getLsbD i = false := by
        split_ifs
        · have hki : ¬ k ≤ i := by omega
          simp [BitVec.getLsbD_shiftLeft, hki]
        · simp
      rw [h0, Bool.false_or, ih hik (by omega)]

def halfHi (g : (Fin 5 → Bool) → Bool) : BitVec 24 :=
  mk24 (fun i => if h : i < 24 then g (ones ⟨i / 4, by omega⟩) else false) 24

def halfLo (g : (Fin 5 → Bool) → Bool) : BitVec 24 :=
  mk24 (fun i => if h : i < 24 then g (zeros ⟨i % 4, by omega⟩) else false) 24

def enc48 (g : (Fin 5 → Bool) → Bool) : W := halfHi g ++ halfLo g

theorem enc48_getLsbD_hi (g : (Fin 5 → Bool) → Bool) (i : Nat) (hi : i < 24) :
    (enc48 g).getLsbD (24 + i) = g (ones ⟨i / 4, by omega⟩) := by
  have h1 : (enc48 g).getLsbD (24 + i) = (halfHi g).getLsbD i := by
    rw [enc48, BitVec.getLsbD_append]
    have hnot : ¬ (24 + i < 24) := by omega
    have hsub : 24 + i - 24 = i := by omega
    simp only [hnot, ↓reduceIte, hsub]
  rw [h1, halfHi, mk24_getLsbD _ 24 i hi (le_refl _)]
  simp [hi]

theorem enc48_getLsbD_lo (g : (Fin 5 → Bool) → Bool) (i : Nat) (hi : i < 24) :
    (enc48 g).getLsbD i = g (zeros ⟨i % 4, by omega⟩) := by
  have h1 : (enc48 g).getLsbD i = (halfLo g).getLsbD i := by
    rw [enc48, BitVec.getLsbD_append]
    simp only [hi, ↓reduceIte]
  rw [h1, halfLo, mk24_getLsbD _ 24 i hi (le_refl _)]
  simp [hi]

theorem eq_of_getLsbD_48 {u v : W} (h : ∀ i : Nat, i < 48 → u.getLsbD i = v.getLsbD i) :
    u = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  exact h i hi

theorem enc48_and (g1 g2 : (Fin 5 → Bool) → Bool) :
    enc48 (fun x => g1 x && g2 x) = enc48 g1 &&& enc48 g2 := by
  apply eq_of_getLsbD_48
  intro i hi
  rw [BitVec.getLsbD_and]
  by_cases h24 : i < 24
  · simp [enc48_getLsbD_lo _ i h24]
  · have h24' : i - 24 < 24 := by omega
    have heq : 24 + (i - 24) = i := by omega
    rw [← heq, enc48_getLsbD_hi _ _ h24', enc48_getLsbD_hi _ _ h24', enc48_getLsbD_hi _ _ h24']

theorem enc48_or (g1 g2 : (Fin 5 → Bool) → Bool) :
    enc48 (fun x => g1 x || g2 x) = enc48 g1 ||| enc48 g2 := by
  apply eq_of_getLsbD_48
  intro i hi
  rw [BitVec.getLsbD_or]
  by_cases h24 : i < 24
  · simp [enc48_getLsbD_lo _ i h24]
  · have h24' : i - 24 < 24 := by omega
    have heq : 24 + (i - 24) = i := by omega
    rw [← heq, enc48_getLsbD_hi _ _ h24', enc48_getLsbD_hi _ _ h24', enc48_getLsbD_hi _ _ h24']

theorem enc48_false : enc48 (fun _ => false) = 0#48 := by
  apply eq_of_getLsbD_48
  intro i hi
  rw [BitVec.getLsbD_zero]
  by_cases h24 : i < 24
  · exact enc48_getLsbD_lo _ i h24
  · have h24' : i - 24 < 24 := by omega
    have heq : 24 + (i - 24) = i := by omega
    rw [← heq, enc48_getLsbD_hi _ _ h24']

theorem enc48_true : enc48 (fun _ => true) = -1#48 := by
  apply eq_of_getLsbD_48
  intro i hi
  have hones : (-1#48 : W).getLsbD i = true := by
    have : (-1#48 : W) = BitVec.allOnes 48 := rfl
    rw [this, BitVec.getLsbD_eq_getElem hi, BitVec.getElem_allOnes]
  rw [hones]
  by_cases h24 : i < 24
  · exact enc48_getLsbD_lo _ i h24
  · have h24' : i - 24 < 24 := by omega
    have heq : 24 + (i - 24) = i := by omega
    rw [← heq, enc48_getLsbD_hi _ _ h24']

def Dom (u v : W) : Prop :=
  ∀ i : Fin 24, (u.getLsbD (24 + i.val) = true → v.getLsbD (24 + i.val) = true) ∧ (v.getLsbD i.val = true → u.getLsbD i.val = true)

theorem dom_refl (u : W) : Dom u u := fun _ => ⟨id, id⟩

theorem dom_and {u1 v1 u2 v2 : W} (h1 : Dom u1 v1) (h2 : Dom u2 v2) :
    Dom (u1 &&& u2) (v1 &&& v2) := by
  intro i
  simp only [BitVec.getLsbD_and, Bool.and_eq_true]
  exact ⟨fun ⟨a, b⟩ => ⟨(h1 i).1 a, (h2 i).1 b⟩, fun ⟨a, b⟩ => ⟨(h1 i).2 a, (h2 i).2 b⟩⟩

theorem dom_or {u1 v1 u2 v2 : W} (h1 : Dom u1 v1) (h2 : Dom u2 v2) :
    Dom (u1 ||| u2) (v1 ||| v2) := by
  intro i
  simp only [BitVec.getLsbD_or, Bool.or_eq_true]
  refine ⟨fun h => h.elim (fun a => Or.inl ((h1 i).1 a)) (fun b => Or.inr ((h2 i).1 b)),
    fun h => h.elim (fun a => Or.inl ((h1 i).2 a)) (fun b => Or.inr ((h2 i).2 b))⟩

theorem dom_and_zl {u1 u2 : W} (h1 : Dom u1 0#48) : Dom (u1 &&& u2) 0#48 := by
  have h := dom_and h1 (dom_refl u2)
  rwa [BitVec.zero_and] at h

theorem dom_and_zr {u1 u2 : W} (h2 : Dom u2 0#48) : Dom (u1 &&& u2) 0#48 := by
  have h := dom_and (dom_refl u1) h2
  rwa [BitVec.and_zero] at h

theorem getLsbD_neg_one_48 {i : Nat} (hi : i < 48) : (-1#48 : W).getLsbD i = true := by
  have : (-1#48 : W) = BitVec.allOnes 48 := rfl
  rw [this, BitVec.getLsbD_eq_getElem hi, BitVec.getElem_allOnes]

theorem neg_one_and_48 (v : W) : (-1#48 : W) &&& v = v := by
  apply eq_of_getLsbD_48
  intro i hi
  rw [BitVec.getLsbD_and, getLsbD_neg_one_48 hi, Bool.true_and]

theorem and_neg_one_48 (v : W) : v &&& (-1#48 : W) = v := by
  apply eq_of_getLsbD_48
  intro i hi
  rw [BitVec.getLsbD_and, getLsbD_neg_one_48 hi, Bool.and_true]

theorem neg_one_or_48 (v : W) : (-1#48 : W) ||| v = (-1#48 : W) := by
  apply eq_of_getLsbD_48
  intro i hi
  rw [BitVec.getLsbD_or, getLsbD_neg_one_48 hi, Bool.true_or]

theorem or_neg_one_48 (v : W) : v ||| (-1#48 : W) = (-1#48 : W) := by
  apply eq_of_getLsbD_48
  intro i hi
  rw [BitVec.getLsbD_or, getLsbD_neg_one_48 hi, Bool.or_true]

theorem dom_and_ol {u1 u2 v2 : W} (h1 : Dom u1 (-1#48)) (h2 : Dom u2 v2) : Dom (u1 &&& u2) v2 := by
  have h := dom_and h1 h2
  rwa [neg_one_and_48] at h

theorem dom_and_or {u1 v1 u2 : W} (h1 : Dom u1 v1) (h2 : Dom u2 (-1#48)) : Dom (u1 &&& u2) v1 := by
  have h := dom_and h1 h2
  rwa [and_neg_one_48] at h

theorem dom_or_zl {u1 u2 v2 : W} (h1 : Dom u1 0#48) (h2 : Dom u2 v2) : Dom (u1 ||| u2) v2 := by
  have h := dom_or h1 h2
  rwa [BitVec.zero_or] at h

theorem dom_or_zr {u1 v1 u2 : W} (h1 : Dom u1 v1) (h2 : Dom u2 0#48) : Dom (u1 ||| u2) v1 := by
  have h := dom_or h1 h2
  rwa [BitVec.or_zero] at h

theorem dom_or_ol {u1 u2 : W} (h1 : Dom u1 (-1#48)) : Dom (u1 ||| u2) (-1#48) := by
  have h := dom_or h1 (dom_refl u2)
  rwa [neg_one_or_48] at h

theorem dom_or_or {u1 u2 : W} (h2 : Dom u2 (-1#48)) : Dom (u1 ||| u2) (-1#48) := by
  have h := dom_or (dom_refl u1) h2
  rwa [or_neg_one_48] at h

theorem dom_zero_check (u : W) (h : ((u >>> 24).setWidth 24 == 0#24) = true) : Dom u 0#48 := by
  have heq : (u >>> 24).setWidth 24 = 0#24 := beq_iff_eq.mp h
  intro i
  refine ⟨fun h1 => ?_, fun h0 => by simp at h0⟩
  have hbit : ((u >>> 24).setWidth 24).getLsbD i.val = false := by rw [heq]; simp
  simp [i.isLt] at hbit
  rw [hbit] at h1
  cases h1

theorem dom_ones_check (u : W) (h : (u.setWidth 24 == (-1#24 : BitVec 24)) = true) : Dom u (-1#48) := by
  have heq : u.setWidth 24 = (-1#24 : BitVec 24) := beq_iff_eq.mp h
  intro i
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · have : (-1#48 : W) = BitVec.allOnes 48 := rfl
    have h48 : 24 + i.val < 48 := by omega
    rw [this, BitVec.getLsbD_eq_getElem h48, BitVec.getElem_allOnes]
  · have hbit : (u.setWidth 24).getLsbD i.val = true := by
      rw [heq]
      have : (-1#24 : BitVec 24) = BitVec.allOnes 24 := rfl
      rw [this, BitVec.getLsbD_eq_getElem i.isLt, BitVec.getElem_allOnes]
    simpa [BitVec.getLsbD_setWidth, i.isLt] using hbit

theorem dom_goal {v : W} (h : Dom goal v) : v = goal := by
  apply eq_of_getLsbD_48
  intro i hi
  by_cases h24 : i < 24
  · have hg : goal.getLsbD i = false := (goal_differs ⟨i, h24⟩).2
    rw [hg]
    by_contra hv
    have hv1 : v.getLsbD i = true := by revert hv; cases v.getLsbD i <;> simp
    have hu := (h ⟨i, h24⟩).2 hv1
    simp [hg] at hu
  · have h24' : i - 24 < 24 := by omega
    have hidx : 24 + (i - 24) = i := by omega
    have hg' : goal.getLsbD (24 + (i - 24)) = true := (goal_differs ⟨i - 24, h24'⟩).1
    have hg : goal.getLsbD i = true := by simpa [hidx] using hg'
    rw [hg]
    simpa [hidx] using (h ⟨i - 24, h24'⟩).1 hg'

def tblIdx (x : Fin 5 → Bool) : Nat :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
  (if x 3 then 8 else 0) + (if x 4 then 16 else 0)

def tblFun (n : Nat) (x : Fin 5 → Bool) : Bool :=
  Nat.testBit n (tblIdx x)

theorem sum_eq_tblIdx (x : Fin 5 → Bool) :
    (Finset.sum Finset.univ (fun i : Fin 5 => if x i = true then 2 ^ (i : ℕ) else 0)) = tblIdx x := by
  simp [Fin.sum_univ_five, tblIdx]

theorem enc48_goal_18 : enc48 (tblFun 4278118632) = goal := by decide +kernel

theorem enc48_inps (i : Fin 5) :
    Dom (enc48 (fun x => x i)) 0#48 ∨ Dom (enc48 (fun x => x i)) (-1#48) ∨ enc48 (fun x => x i) ∈ initU := by
  fin_cases i
  · right; right; decide +kernel
  · right; right; decide +kernel
  · right; right; decide +kernel
  · left; exact dom_zero_check _ (by decide +kernel)
  · right; right; decide +kernel

theorem enc48_tables18 (j : Fin 18) :
    let w := enc48 (tblFun (tableList.getD j.val 0))
    Dom w 0#48 ∨ Dom w (-1#48) ∨ w ∈ initU := by
  fin_cases j <;> (first
    | exact Or.inl (dom_zero_check _ (by decide +kernel))
    | exact Or.inr (Or.inl (dom_ones_check _ (by decide +kernel)))
    | exact Or.inr (Or.inr (by decide +kernel)))

def differsOnSome (g1 g2 : (Fin 5 → Bool) → Bool) : Bool :=
  (List.range 32).any (fun m => g1 (ptVec m) != g2 (ptVec m))

theorem ne_of_differsOnSome {g1 g2 : (Fin 5 → Bool) → Bool}
    (h : differsOnSome g1 g2 = true) : g1 ≠ g2 := by
  intro heq
  rw [differsOnSome, List.any_eq_true] at h
  obtain ⟨m, _, hm⟩ := h
  rw [heq] at hm
  simp at hm

theorem tables_not_zero_bool :
    ∀ j : Fin 18, differsOnSome (tblFun (tableList.getD j.val 0)) (fun _ => false) = true := by
  decide +kernel

theorem tables_not_inp_bool :
    ∀ (j : Fin 18) (i : Fin 5), differsOnSome (tblFun (tableList.getD j.val 0)) (fun x => x i) = true := by
  decide +kernel

theorem tables_distinct_bool :
    ∀ (j1 j2 : Fin 18), j1 ≠ j2 →
      differsOnSome (tblFun (tableList.getD j1.val 0)) (tblFun (tableList.getD j2.val 0)) = true := by
  decide +kernel

theorem tables_not_zero_or_inp (j : Fin 18) :
    tblFun (tableList.getD j.val 0) ≠ (fun _ => false) ∧
    ∀ i : Fin 5, tblFun (tableList.getD j.val 0) ≠ (fun x => x i) :=
  ⟨ne_of_differsOnSome (tables_not_zero_bool j), fun i => ne_of_differsOnSome (tables_not_inp_bool j i)⟩

theorem tables_distinct (j1 j2 : Fin 18) (hne : j1 ≠ j2) :
    tblFun (tableList.getD j1.val 0) ≠ tblFun (tableList.getD j2.val 0) :=
  ne_of_differsOnSome (tables_distinct_bool j1 j2 hne)

def stp (w : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem foldl_stp_len (gs : List PEqualNP.CircuitLowerBounds.Gate) (x : List Bool) :
    (gs.foldl stp x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih => simp [List.foldl_append, stp, ih]; omega

theorem getD_append_lt {l1 l2 : List Bool} {k : ℕ} (hk : k < l1.length) :
    (l1 ++ l2).getD k false = l1.getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem foldl_stp_stable (gs1 gs2 : List PEqualNP.CircuitLowerBounds.Gate) (x : List Bool)
    {k : ℕ} (hk : k < x.length + gs1.length) :
    ((gs1 ++ gs2).foldl stp x).getD k false = (gs1.foldl stp x).getD k false := by
  induction gs2 using List.reverseRecOn with
  | nil => simp
  | append_singleton gs2 g ih =>
    rw [← List.append_assoc, List.foldl_append, List.foldl_cons, List.foldl_nil, stp]
    have hlen : k < ((gs1 ++ gs2).foldl stp x).length := by
      rw [foldl_stp_len]
      simp only [List.length_append]
      omega
    rw [getD_append_lt hlen, ih]

def HasBuild (k : ℕ) (S : Finset W) : Prop :=
  ∀ m : ℕ, build basicOps goal m S → build basicOps goal (m + k) initU.toFinset

theorem hasBuild_zero : HasBuild 0 initU.toFinset := fun _ h => h

theorem hasBuild_step {k : ℕ} {S : Finset W} (hk : HasBuild k S) : HasBuild (k + 1) S := by
  intro m hm
  exact Or.inl (hk m hm)

theorem hasBuild_add {k : ℕ} {S : Finset W} {a b z : W} (hk : HasBuild k S)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hz : z ∈ basicOps a b) :
    HasBuild (k + 1) (insert z S) := by
  intro m hm
  have h1 : build basicOps goal (m + 1) S := Or.inr ⟨a, ha, b, hb, hab, z, hz, hm⟩
  have h2 := hk (m + 1) h1
  rwa [Nat.add_right_comm] at h2

theorem build_mono_budget {k n : ℕ} (hkn : k ≤ n) (h : build basicOps goal k initU.toFinset) :
    build basicOps goal n initU.toFinset := by
  induction hkn with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem prefix_sim (gates : List PEqualNP.CircuitLowerBounds.Gate)
    (h_ops : ∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2)
    (freeIdx : Finset ℕ)
    (h_free : ∀ t ∈ freeIdx, ∃ j : Fin 18,
      ∀ x : Fin 5 → Bool, ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD (5 + t) false = tblFun (tableList.getD j.val 0) x)
    (t : ℕ) (ht : t ≤ gates.length) :
    ∃ S : Finset W, initU.toFinset ⊆ S ∧ HasBuild ((Finset.range t \ freeIdx).card) S ∧
      ∀ m : ℕ, m < 5 + t →
        let wf : (Fin 5 → Bool) → Bool := fun x => ((gates.take t).foldl stp (List.ofFn x)).getD m false
        Dom (enc48 wf) 0#48 ∨ Dom (enc48 wf) (-1#48) ∨ ∃ v ∈ S, Dom (enc48 wf) v := by
  induction t with
  | zero =>
    refine ⟨initU.toFinset, Finset.Subset.refl _, ?_, ?_⟩
    · convert hasBuild_zero; simp
    · intro m hm
      have hm5 : m < 5 := by omega
      let i : Fin 5 := ⟨m, hm5⟩
      have hwf : (fun x : Fin 5 → Bool => ((gates.take 0).foldl stp (List.ofFn x)).getD m false) = (fun x => x i) := by
        funext x
        simp only [List.take_zero, List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hm5, ↓reduceDIte, Option.getD_some]
        rfl
      dsimp only
      rw [hwf]
      rcases enc48_inps i with h0 | h1 | hu
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨enc48 (fun x => x i), List.mem_toFinset.mpr hu, dom_refl _⟩)
  | succ t ih =>
    have ht0 : t ≤ gates.length := by omega
    obtain ⟨S, hSub, hBuild, hWires⟩ := ih ht0
    have ht_lt : t < gates.length := by omega
    let g := gates[t]'ht_lt
    have hg_mem : g ∈ gates := List.getElem_mem ht_lt
    have hg_ok := h_ops g hg_mem
    have htake : gates.take (t + 1) = gates.take t ++ [g] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht_lt]
      rfl
    have htake_len : (gates.take t).length = t := List.length_take_of_le ht0
    have hprev (m : ℕ) (hm : m < 5 + t) (x : Fin 5 → Bool) :
        ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD m false =
        ((gates.take t).foldl stp (List.ofFn x)).getD m false := by
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, stp]
      have hlen : m < ((gates.take t).foldl stp (List.ofFn x)).length := by
        rw [foldl_stp_len, htake_len, List.length_ofFn]
        omega
      exact getD_append_lt hlen
    have hwire_dom (a : ℕ) :
        let wa : (Fin 5 → Bool) → Bool := fun x => ((gates.take t).foldl stp (List.ofFn x)).getD a false
        Dom (enc48 wa) 0#48 ∨ Dom (enc48 wa) (-1#48) ∨ ∃ v ∈ S, Dom (enc48 wa) v := by
      by_cases ha : a < 5 + t
      · exact hWires a ha
      · have hzero : (fun x : Fin 5 → Bool => ((gates.take t).foldl stp (List.ofFn x)).getD a false) = (fun _ => false) := by
          funext x
          have hlen : ((gates.take t).foldl stp (List.ofFn x)).length ≤ a := by
            rw [foldl_stp_len, htake_len, List.length_ofFn]
            omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
          rfl
        dsimp only
        rw [hzero, enc48_false]
        exact Or.inl (dom_refl 0#48)
    have lift_wires (S' : Finset W) (hSS' : S ⊆ S')
        (hnew : let wn : (Fin 5 → Bool) → Bool := fun x => ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD (5 + t) false
                Dom (enc48 wn) 0#48 ∨ Dom (enc48 wn) (-1#48) ∨ ∃ v ∈ S', Dom (enc48 wn) v) :
        ∀ m : ℕ, m < 5 + (t + 1) →
          let wf : (Fin 5 → Bool) → Bool := fun x => ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD m false
          Dom (enc48 wf) 0#48 ∨ Dom (enc48 wf) (-1#48) ∨ ∃ v ∈ S', Dom (enc48 wf) v := by
      intro m hm
      by_cases hm2 : m < 5 + t
      · have heq : (fun x => ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD m false) =
            (fun x => ((gates.take t).foldl stp (List.ofFn x)).getD m false) := funext (hprev m hm2)
        dsimp only
        rw [heq]
        rcases hWires m hm2 with h0 | h1 | ⟨v, hv, hd⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨v, hSS' hv, hd⟩)
      · have hm_eq : m = 5 + t := by omega
        subst hm_eq
        exact hnew
    by_cases htf : t ∈ freeIdx
    · have hcard : (Finset.range (t + 1) \ freeIdx).card = (Finset.range t \ freeIdx).card := by
        rw [Finset.range_add_one, Finset.insert_sdiff_of_mem _ htf]
      rw [hcard]
      refine ⟨S, hSub, hBuild, lift_wires S (Finset.Subset.refl _) ?_⟩
      obtain ⟨j, hj⟩ := h_free t htf
      have heq : (fun x => ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD (5 + t) false) =
          tblFun (tableList.getD j.val 0) := funext hj
      dsimp only
      rw [heq]
      rcases enc48_tables18 j with h0 | h1 | hu
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨_, hSub (List.mem_toFinset.mpr hu), dom_refl _⟩)
    · have hcard : (Finset.range (t + 1) \ freeIdx).card = (Finset.range t \ freeIdx).card + 1 := by
        rw [Finset.range_add_one, Finset.insert_sdiff_of_notMem _ htf, Finset.card_insert_of_notMem]
        simp
      rw [hcard]
      have hnew_val (x : Fin 5 → Bool) :
          ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD (5 + t) false =
          g.op.eval (g.inputs.map fun i => ((gates.take t).foldl stp (List.ofFn x)).getD i false) := by
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, stp]
        have hlen : ((gates.take t).foldl stp (List.ofFn x)).length = 5 + t := by
          rw [foldl_stp_len, htake_len, List.length_ofFn]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        rfl
      have handle_gate : ∃ S' : Finset W, S ⊆ S' ∧ HasBuild ((Finset.range t \ freeIdx).card + 1) S' ∧
          (let wn : (Fin 5 → Bool) → Bool := fun x => ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD (5 + t) false
           Dom (enc48 wn) 0#48 ∨ Dom (enc48 wn) (-1#48) ∨ ∃ v ∈ S', Dom (enc48 wn) v) := by
        rcases h_in : g.inputs with _ | ⟨a, rest⟩
        · rcases hg_ok.1 with hop | hop
          · have heq : (fun x : Fin 5 → Bool => ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD (5 + t) false) = (fun _ => true) := by
              funext x; rw [hnew_val x, h_in, hop]; rfl
            refine ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, ?_⟩
            dsimp only; rw [heq, enc48_true]; exact Or.inr (Or.inl (dom_refl _))
          · have heq : (fun x : Fin 5 → Bool => ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD (5 + t) false) = (fun _ => false) := by
              funext x; rw [hnew_val x, h_in, hop]; rfl
            refine ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, ?_⟩
            dsimp only; rw [heq, enc48_false]; exact Or.inl (dom_refl _)
        · rcases h_rest : rest with _ | ⟨b, rest2⟩
          · have heq : (fun x : Fin 5 → Bool => ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD (5 + t) false) =
                (fun x => ((gates.take t).foldl stp (List.ofFn x)).getD a false) := by
              funext x; rw [hnew_val x, h_in, h_rest]
              rcases hg_ok.1 with hop | hop <;> simp [hop, PEqualNP.CircuitLowerBounds.GateOp.eval]
            refine ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, ?_⟩
            dsimp only; rw [heq]; exact hwire_dom a
          · have hrest2 : rest2 = [] := by
              have hlen := hg_ok.2
              rw [h_in, h_rest] at hlen
              cases rest2 with
              | nil => rfl
              | cons _ _ => simp at hlen
            subst hrest2
            let wa : (Fin 5 → Bool) → Bool := fun x => ((gates.take t).foldl stp (List.ofFn x)).getD a false
            let wb : (Fin 5 → Bool) → Bool := fun x => ((gates.take t).foldl stp (List.ofFn x)).getD b false
            rcases hg_ok.1 with hop | hop
            · have heq : (fun x => ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD (5 + t) false) =
                  (fun x => wa x && wb x) := by
                funext x; rw [hnew_val x, h_in, h_rest, hop]; simp [PEqualNP.CircuitLowerBounds.GateOp.eval, wa, wb]
              dsimp only
              rw [heq, enc48_and]
              rcases hwire_dom a with ha0 | ha1 | ⟨va, hva, hda⟩ <;> rcases hwire_dom b with hb0 | hb1 | ⟨vb, hvb, hdb⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inl (dom_and_zl ha0)⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inl (dom_and_zl ha0)⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inl (dom_and_zl ha0)⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inl (dom_and_zr hb0)⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inr (Or.inl (dom_and_ol ha1 hb1))⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inr (Or.inr ⟨vb, hvb, dom_and_ol ha1 hdb⟩)⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inl (dom_and_zr hb0)⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inr (Or.inr ⟨va, hva, dom_and_or hda hb1⟩)⟩
              · by_cases hveq : va = vb
                · subst hveq
                  have hdv : Dom (enc48 wa &&& enc48 wb) va := by
                    have h := dom_and hda hdb
                    rwa [BitVec.and_self] at h
                  exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inr (Or.inr ⟨va, hva, hdv⟩)⟩
                · let z := va &&& vb
                  have hz_dom : Dom (enc48 wa &&& enc48 wb) z := dom_and hda hdb
                  by_cases hzs : z ∈ S
                  · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inr (Or.inr ⟨z, hzs, hz_dom⟩)⟩
                  · have hz_op : z ∈ basicOps va vb := by simp [basicOps, ops, z]
                    refine ⟨insert z S, Finset.subset_insert z S, hasBuild_add hBuild hva hvb hveq hz_op, ?_⟩
                    exact Or.inr (Or.inr ⟨z, Finset.mem_insert_self z S, hz_dom⟩)
            · have heq : (fun x => ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD (5 + t) false) =
                  (fun x => wa x || wb x) := by
                funext x; rw [hnew_val x, h_in, h_rest, hop]; simp [PEqualNP.CircuitLowerBounds.GateOp.eval, wa, wb]
              dsimp only
              rw [heq, enc48_or]
              rcases hwire_dom a with ha0 | ha1 | ⟨va, hva, hda⟩ <;> rcases hwire_dom b with hb0 | hb1 | ⟨vb, hvb, hdb⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inl (dom_or_zl ha0 hb0)⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inr (Or.inl (dom_or_or hb1))⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inr (Or.inr ⟨vb, hvb, dom_or_zl ha0 hdb⟩)⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inr (Or.inl (dom_or_ol ha1))⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inr (Or.inl (dom_or_ol ha1))⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inr (Or.inl (dom_or_ol ha1))⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inr (Or.inr ⟨va, hva, dom_or_zr hda hb0⟩)⟩
              · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inr (Or.inl (dom_or_or hb1))⟩
              · by_cases hveq : va = vb
                · subst hveq
                  have hdv : Dom (enc48 wa ||| enc48 wb) va := by
                    have h := dom_or hda hdb
                    rwa [BitVec.or_self] at h
                  exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inr (Or.inr ⟨va, hva, hdv⟩)⟩
                · let z := va ||| vb
                  have hz_dom : Dom (enc48 wa ||| enc48 wb) z := dom_or hda hdb
                  by_cases hzs : z ∈ S
                  · exact ⟨S, Finset.Subset.refl _, hasBuild_step hBuild, Or.inr (Or.inr ⟨z, hzs, hz_dom⟩)⟩
                  · have hz_op : z ∈ basicOps va vb := by simp [basicOps, ops, z]
                    refine ⟨insert z S, Finset.subset_insert z S, hasBuild_add hBuild hva hvb hveq hz_op, ?_⟩
                    exact Or.inr (Or.inr ⟨z, Finset.mem_insert_self z S, hz_dom⟩)
      obtain ⟨S', hSS', hBuild', hnew'⟩ := handle_gate
      exact ⟨S', Finset.Subset.trans hSub hSS', hBuild', lift_wires S' hSS' hnew'⟩

theorem t18_pt3_true : tblFun 4278118632 (ptVec 3) = true := by decide +kernel
theorem zero_ne_goal : (0#48 : W) ≠ goal := by decide +kernel
theorem neg_one_ne_goal : (-1#48 : W) ≠ goal := by decide +kernel

theorem finish_no_four {k : ℕ} {S : Finset W} (hb : HasBuild k S) (hk : k ≤ 4)
    (hv : goal ∈ S) : False := by
  have h1 := hb 0 hv
  rw [Nat.zero_add] at h1
  exact no_four (build_mono_budget hk h1)

theorem contradiction_of_freeIdx (gates : List PEqualNP.CircuitLowerBounds.Gate) (out18 : ℕ)
    (hlen : gates.length ≤ 22)
    (hops : ∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2)
    (freeIdx : Finset ℕ) (hfree_sub : freeIdx ⊆ Finset.range gates.length) (hfree_card : freeIdx.card = 18)
    (hfree_spec : ∀ t ∈ freeIdx, ∃ j : Fin 18,
      ∀ x : Fin 5 → Bool, ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD (5 + t) false = tblFun (tableList.getD j.val 0) x)
    (h18_eval : ∀ x : Fin 5 → Bool, (gates.foldl stp (List.ofFn x)).getD out18 false = tblFun 4278118632 x) :
    False := by
  obtain ⟨S, _, hBuild, hWires⟩ := prefix_sim gates hops freeIdx hfree_spec gates.length (le_refl _)
  have hnonfree : (Finset.range gates.length \ freeIdx).card ≤ 4 := by
    have hs := Finset.card_sdiff_add_card_eq_card hfree_sub
    rw [Finset.card_range, hfree_card] at hs
    omega
  have h18_lt : out18 < 5 + gates.length := by
    by_contra hge
    have hlen_w : (gates.foldl stp (List.ofFn (ptVec 3))).length ≤ out18 := by
      rw [foldl_stp_len, List.length_ofFn]; omega
    have h1 := h18_eval (ptVec 3)
    have h2 : (gates.foldl stp (List.ofFn (ptVec 3))).getD out18 false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen_w]; rfl
    rw [h2, t18_pt3_true] at h1
    cases h1
  have hgoal_wire : (fun x => ((gates.take gates.length).foldl stp (List.ofFn x)).getD out18 false) = tblFun 4278118632 := by
    funext x
    rw [List.take_length]
    exact h18_eval x
  rcases hWires out18 h18_lt with h0 | h1 | ⟨v, hv, hd⟩
  · rw [hgoal_wire, enc48_goal_18] at h0
    exact zero_ne_goal (dom_goal h0)
  · rw [hgoal_wire, enc48_goal_18] at h1
    exact neg_one_ne_goal (dom_goal h1)
  · rw [hgoal_wire, enc48_goal_18] at hd
    have hvg := dom_goal hd
    subst hvg
    exact finish_no_four hBuild hnonfree hv

end PEqualNP.Outside.L_meta_90272

open PEqualNP.Outside.L_meta_90272 in
theorem PEqualNP.Outside.L_meta_90272 :
    ∀ f : Fin 19 → (Fin 5 → Bool) → Bool, (∀ (j : Fin 19) (x : Fin 5 → Bool), f j x = Nat.testBit ([2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280, 4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632, 2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736, 4278118632].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 5 => if x i = true then 2 ^ (i : ℕ) else 0))) → ¬ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 19 → ℕ), gates.length ≤ 22 ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ (∀ (j : Fin 19) (x : Fin 5 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x) := by
  intro f hf
  rintro ⟨gates, out, hlen, hops, heval⟩
  have heval_tf : ∀ (j : Fin 19) (x : Fin 5 → Bool),
      (gates.foldl stp (List.ofFn x)).getD (out j) false = tblFun (tableList.getD j.val 0) x := by
    intro j x
    have h1 := heval j x
    have h2 := hf j x
    change (gates.foldl stp (List.ofFn x)).getD (out j) false = f j x at h1
    rw [h1, h2, tblFun, sum_eq_tblIdx]
    rfl
  have heval_tf18 (j : Fin 18) (x : Fin 5 → Bool) :
      (gates.foldl stp (List.ofFn x)).getD (out j.castSucc) false = tblFun (tableList.getD j.val 0) x := by
    simpa [Fin.val_castSucc] using heval_tf j.castSucc x
  have hout_ge : ∀ j : Fin 18, 5 ≤ out j.castSucc := by
    intro j
    by_contra hlt
    have hj5 : out j.castSucc < 5 := by omega
    have hinp : tblFun (tableList.getD j.val 0) = (fun x : Fin 5 → Bool => x ⟨out j.castSucc, hj5⟩) := by
      funext x
      have h0 := (heval_tf18 j x).symm
      rw [h0]
      have hzero : gates.foldl stp (List.ofFn x) = (List.nil ++ gates).foldl stp (List.ofFn x) := rfl
      rw [hzero]
      have hstab := foldl_stp_stable List.nil gates (List.ofFn x) (k := out j.castSucc) (by rw [List.length_ofFn]; omega)
      simp only [List.foldl_nil] at hstab
      rw [hstab]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj5, ↓reduceDIte, Option.getD_some]
    exact (tables_not_zero_or_inp j).2 ⟨out j.castSucc, hj5⟩ hinp
  have hout_lt : ∀ j : Fin 18, out j.castSucc < 5 + gates.length := by
    intro j
    by_contra hge
    have hge' : 5 + gates.length ≤ out j.castSucc := by omega
    have hzero : tblFun (tableList.getD j.val 0) = (fun _ : Fin 5 → Bool => false) := by
      funext x
      rw [← heval_tf18 j x]
      have hlen_w : (gates.foldl stp (List.ofFn x)).length ≤ out j.castSucc := by
        rw [foldl_stp_len, List.length_ofFn]
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen_w]
      rfl
    exact (tables_not_zero_or_inp j).1 hzero
  let idxFn : Fin 18 → ℕ := fun j => out j.castSucc - 5
  have hidx_lt : ∀ j : Fin 18, idxFn j < gates.length := by
    intro j; have := hout_ge j; have := hout_lt j; dsimp only [idxFn]; omega
  have hidx_inj : Function.Injective idxFn := by
    intro j1 j2 heq
    by_contra hne
    have hout_eq : out j1.castSucc = out j2.castSucc := by
      have h1 := hout_ge j1; have h2 := hout_ge j2
      dsimp only [idxFn] at heq; omega
    apply tables_distinct j1 j2 hne
    funext x
    rw [← heval_tf18 j1 x, ← heval_tf18 j2 x, hout_eq]
  let freeIdx : Finset ℕ := Finset.univ.image idxFn
  have hfree_sub : freeIdx ⊆ Finset.range gates.length := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨j, _, rfl⟩ := ht
    exact Finset.mem_range.mpr (hidx_lt j)
  have hfree_card : freeIdx.card = 18 := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin]
  have hfree_spec : ∀ t ∈ freeIdx, ∃ j : Fin 18,
      ∀ x : Fin 5 → Bool, ((gates.take (t + 1)).foldl stp (List.ofFn x)).getD (5 + t) false = tblFun (tableList.getD j.val 0) x := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨j, _, rfl⟩ := ht
    refine ⟨j, fun x => ?_⟩
    have htake_eq : gates = gates.take (idxFn j + 1) ++ gates.drop (idxFn j + 1) := (List.take_append_drop _ _).symm
    have h5t : 5 + idxFn j = out j.castSucc := by have := hout_ge j; dsimp only [idxFn]; omega
    have hlt_len : 5 + idxFn j < (List.ofFn x).length + (gates.take (idxFn j + 1)).length := by
      rw [List.length_ofFn, List.length_take]; have := hidx_lt j; omega
    have hst := foldl_stp_stable (gates.take (idxFn j + 1)) (gates.drop (idxFn j + 1)) (List.ofFn x) hlt_len
    rw [← htake_eq] at hst
    rw [← hst, h5t]
    exact heval_tf18 j x
  exact contradiction_of_freeIdx gates (out 18) hlen hops freeIdx hfree_sub hfree_card hfree_spec (fun x => heval_tf 18 x)
