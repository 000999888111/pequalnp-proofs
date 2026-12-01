import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_117815

open PEqualNP.CircuitLowerBounds

def edges : List ℕ := [0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7]

def target (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < edges.length / 2,
    (List.ofFn x).getD (edges.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (edges.getD (2 * i + 1) 0) false = true)

def witness : List Gate :=
  [⟨.or, [1, 2]⟩,
   ⟨.or, [8, 3]⟩,
   ⟨.or, [4, 5]⟩,
   ⟨.and, [0, 10]⟩,
   ⟨.and, [8, 5]⟩,
   ⟨.or, [6, 7]⟩,
   ⟨.and, [9, 13]⟩,
   ⟨.or, [4, 6]⟩,
   ⟨.and, [7, 15]⟩,
   ⟨.or, [11, 12]⟩,
   ⟨.or, [14, 16]⟩,
   ⟨.or, [17, 18]⟩]

theorem witness_basis :
    ∀ g ∈ witness, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  simp [witness]

def withPrefix (a b c : Bool) (x : Fin 5 → Bool) : Fin 8 → Bool :=
  Fin.cons a (Fin.cons b (Fin.cons c x))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem witness_case_0 :
    ∀ x : Fin 5 → Bool,
      Circuit.eval ⟨witness, 19⟩ (List.ofFn (withPrefix false false false x)) =
        target (withPrefix false false false x) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem witness_case_1 :
    ∀ x : Fin 5 → Bool,
      Circuit.eval ⟨witness, 19⟩ (List.ofFn (withPrefix false false true x)) =
        target (withPrefix false false true x) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem witness_case_2 :
    ∀ x : Fin 5 → Bool,
      Circuit.eval ⟨witness, 19⟩ (List.ofFn (withPrefix false true false x)) =
        target (withPrefix false true false x) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem witness_case_3 :
    ∀ x : Fin 5 → Bool,
      Circuit.eval ⟨witness, 19⟩ (List.ofFn (withPrefix false true true x)) =
        target (withPrefix false true true x) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem witness_case_4 :
    ∀ x : Fin 5 → Bool,
      Circuit.eval ⟨witness, 19⟩ (List.ofFn (withPrefix true false false x)) =
        target (withPrefix true false false x) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem witness_case_5 :
    ∀ x : Fin 5 → Bool,
      Circuit.eval ⟨witness, 19⟩ (List.ofFn (withPrefix true false true x)) =
        target (withPrefix true false true x) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem witness_case_6 :
    ∀ x : Fin 5 → Bool,
      Circuit.eval ⟨witness, 19⟩ (List.ofFn (withPrefix true true false x)) =
        target (withPrefix true true false x) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem witness_case_7 :
    ∀ x : Fin 5 → Bool,
      Circuit.eval ⟨witness, 19⟩ (List.ofFn (withPrefix true true true x)) =
        target (withPrefix true true true x) := by
  decide +kernel

theorem witness_correct :
    ∀ x : Fin 8 → Bool, Circuit.eval ⟨witness, 19⟩ (List.ofFn x) = target x := by
  intro x
  let tail : Fin 5 → Bool := fun i => x (i.natAdd 3)
  have rebuild : withPrefix (x 0) (x 1) (x 2) tail = x := by
    funext i
    fin_cases i <;> rfl
  rw [← rebuild]
  cases x 0 <;> cases x 1 <;> cases x 2
  · exact witness_case_0 tail
  · exact witness_case_1 tail
  · exact witness_case_2 tail
  · exact witness_case_3 tail
  · exact witness_case_4 tail
  · exact witness_case_5 tail
  · exact witness_case_6 tail
  · exact witness_case_7 tail

theorem finish
    (gates : List Gate) (o : ℕ)
    (basis : ∀ g ∈ gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (computes : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = target x)
    (lower : (∃ g ∈ gates, g.op = .not) → 12 ≤ gates.length) :
    ∃ (gates' : List Gate) (o' : ℕ),
      (∀ g ∈ gates', (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      gates'.length ≤ gates.length ∧
      ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = target x := by
  by_cases h : ∃ g ∈ gates, g.op = .not
  · exact ⟨witness, 19, witness_basis, lower h, witness_correct⟩
  · refine ⟨gates, o, ?_, le_rfl, computes⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := basis g hg
    exact ⟨hop.imp_right (fun hor => hor.resolve_right (fun hn => h ⟨g, hg, hn⟩)), hlen⟩

end PEqualNP.Outside.L_meta_117815

namespace PEqualNP.Outside.L_meta_117815.Signed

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

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

abbrev W := BitVec 96
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 48 := ((x >>> 48) ^^^ x).setWidth 48
def cuts (ws : List W) : BitVec 48 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 48) ++ (0 : BitVec 48)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

def differs (i : Fin 48) (w : W) : Prop :=
  w.getLsbD (48+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 100000 in
theorem ops_differs (i : Fin 48) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 48+i.val < 96 := by omega
  have hi' : i.val < 96 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

set_option maxRecDepth 100000 in
theorem cuts_spec (ws : List W) (i : Fin 48) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

set_option maxRecDepth 100000 in
theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 48)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

set_option maxRecDepth 100000 in
theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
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
    !(a :: b :: r).contains w &&
      (((v == -1) && next extra (w :: r)) ||
       ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                        ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
       ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r)))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

set_option maxRecDepth 100000 in
theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hf : z ∉ a :: b :: r) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, Bool.and_eq_true_iff.mpr ⟨by simpa using hf, ?_⟩⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

set_option maxRecDepth 100000 in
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
        have hf : z ∉ a :: b :: r := fun mem => hout (List.mem_toFinset.mpr (perm.mem_iff.mpr mem))
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hf hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

set_option maxRecDepth 100000 in
theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

set_option maxRecDepth 100000 in
theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 100000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 96 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 96)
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

set_option maxRecDepth 100000 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 96) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 96) :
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

set_option maxRecDepth 100000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 96) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#96)[k.val] = false; simp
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

set_option maxRecDepth 100000 in
theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : goal ≠ 0) zero)
    · exact False.elim ((by decide : goal ≠ ~~~0) ones)
    · exact ⟨t, .inl eq.symm, ht⟩
    · exact ⟨t, .inr (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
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

def rows : List ℕ := [1, 1, 2, 2, 2, 3, 3, 3, 3, 16, 16, 18, 18, 18, 18, 32, 32, 48, 48, 48, 64, 64, 65, 65, 65, 65, 80, 80, 80, 96, 96, 96, 112, 112, 112, 128, 128, 128, 129, 129, 129, 129, 160, 160, 160, 160, 32, 64, 17, 33, 34, 66, 130, 19, 35, 67, 131, 17, 144, 19, 50, 82, 146, 33, 34, 49, 50, 176, 66, 192, 67, 81, 97, 193, 81, 82, 208, 97, 98, 224, 113, 114, 240, 130, 144, 192, 131, 145, 161, 193, 161, 162, 176, 224, 36, 72]

def assignment (j : Fin 96) : Fin 8 → Bool :=
  fun i => (rows.getD j.val 0).testBit i.val

def input (i : Fin 8) : W :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 96 => assignment j i))).cast List.length_ofFn

def inputs : List W := List.ofFn input

def source (j : Nat) : Nat :=
  if j = 46 ∨ j = 47 then 0
  else if j = 94 ∨ j = 95 then 48
  else j

def project (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 96 => w.getLsbD (source j.val)))).cast List.length_ofFn

def packed (lo hi : Nat) : W :=
  BitVec.ofNat 96 (lo + (hi <<< 48))

def core : List W :=
  [packed 215229464052195 219632409676771,
   packed 31228 9115134163452,
   packed 30535482880 229347437739553,
   packed 66004521549824 67104049958982,
   packed 34358689792 37555192995976,
   packed 70334384439296 70354016421136]

theorem core_nodup : core.Nodup := by decide +kernel

def firstPair (i : Nat) : Bool :=
  match (pairs core)[i]? with
  | none => false
  | some (a, b, rest) => dispatch 3 (optimized 7) a b rest

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_0 : firstPair 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_1 : firstPair 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_2 : firstPair 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_3 : firstPair 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_4 : firstPair 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_5 : firstPair 5 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_6 : firstPair 6 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_7 : firstPair 7 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_8 : firstPair 8 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_9 : firstPair 9 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_10 : firstPair 10 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_11 : firstPair 11 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_12 : firstPair 12 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_13 : firstPair 13 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pair_14 : firstPair 14 = false := by decide +kernel

theorem reject_pairs (i : Fin 15) : firstPair i.val = false := by
  fin_cases i
  · exact reject_pair_0
  · exact reject_pair_1
  · exact reject_pair_2
  · exact reject_pair_3
  · exact reject_pair_4
  · exact reject_pair_5
  · exact reject_pair_6
  · exact reject_pair_7
  · exact reject_pair_8
  · exact reject_pair_9
  · exact reject_pair_10
  · exact reject_pair_11
  · exact reject_pair_12
  · exact reject_pair_13
  · exact reject_pair_14

theorem only_full_cover :
    core.sublists.filter (fun w => cuts w == -1) = [core] := by
  decide +kernel

theorem reject_core : search 8 core = false := by
  cases eq : search 8 core
  · rfl
  · obtain ⟨w, hw, run⟩ := List.any_eq_true.mp eq
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at run
    have inFilter : w ∈ core.sublists.filter (fun w => cuts w == -1) :=
      List.mem_filter.mpr ⟨hw, by simp [run.1.2]⟩
    rw [only_full_cover, List.mem_singleton] at inFilter
    subst w
    have extra : 8 + 1 - core.length = 3 := by decide
    have notDone : ¬ (core == [goal] || core == [~~~goal]) = true := by decide
    rw [extra, optimized] at run
    rcases Bool.or_eq_true_iff.mp run.2 with done | branch
    · exact False.elim (notDone done)
    · obtain ⟨⟨a, b, rest⟩, mem, accepts⟩ := List.any_eq_true.mp branch
      obtain ⟨i, hi, elt⟩ := List.mem_iff_getElem.mp mem
      have size : (pairs core).length = 15 := by decide
      have denied := reject_pairs ⟨i, size ▸ hi⟩
      have opt : (pairs core)[i]? = some (a, b, rest) :=
        (List.getElem?_eq_getElem hi).trans (congrArg some elt)
      simp only [firstPair, opt] at denied
      change dispatch 3 (optimized 7) a b rest = true at accepts
      rw [denied] at accepts
      cases accepts

theorem source_lt (j : Nat) (hj : j < 96) : source j < 96 := by
  unfold source
  split <;> first | split <;> omega | omega

theorem project_bit (i : Nat) (w : W) (hi : i < 96) :
    (project w).getLsbD i = w.getLsbD (source i) := by
  rw [project, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_ofFn, dite_eq_left hi, Option.getD_some]

theorem project_and (a b : W) : project (a &&& b) = project a &&& project b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [project_bit i _ hi, BitVec.getLsbD_and]

theorem project_or (a b : W) : project (a ||| b) = project a ||| project b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [project_bit i _ hi, BitVec.getLsbD_or]

theorem project_not (a : W) : project (~~~a) = ~~~project a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [project_bit i _ hi, BitVec.getLsbD_not, source_lt i hi, hi, decide_true, Bool.true_and]

theorem project_ops {a b c : W} (h : c ∈ basicOps a b) :
    project c ∈ basicOps (project a) (project b) := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> simp [project_and, project_or, project_not]

theorem ops_zero {a c : W} (h : c ∈ basicOps 0 a) : c = 0 ∨ c = a := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · exact Or.inl (h.trans BitVec.zero_and)
  · exact Or.inr (h.trans BitVec.zero_or)
  · exact Or.inl (h.trans BitVec.zero_and)
  · exact Or.inr (h.trans BitVec.and_allOnes)

theorem ops_same {a c : W} (h : c ∈ basicOps a a) : c = 0 ∨ c = a := by
  simpa [basicOps, ops, BitVec.and_not_self, or_comm] using h

def avail (S : Finset W) := (S.image project).erase 0

def lost (S : Finset W) := (S.filter fun x => project x = 0).card

theorem avail_mem {S : Finset W} {x : W} :
    x ∈ avail S ↔ x ≠ 0 ∧ ∃ a ∈ S, project a = x := by
  simp [avail]

theorem lost_insert (c : W) (S : Finset W) :
    lost (insert c S) = lost S + (if project c = 0 ∧ c ∉ S then 1 else 0) := by
  by_cases mem : c ∈ S
  · rw [Finset.insert_eq_of_mem mem, ite_eq_right (fun q => q.2 mem), Nat.add_zero]
  · by_cases h : project c = 0
    · rw [ite_eq_left ⟨h, mem⟩]
      unfold lost
      rw [Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem]
      exact fun q => mem (Finset.mem_filter.mp q).1
    · rw [ite_eq_right (fun q => h q.1), Nat.add_zero]
      unfold lost
      rw [Finset.filter_insert, ite_eq_right h]

theorem build_weaken {t : W} {k : Nat} {S T : Finset W}
    (h : build basicOps t k S) (sub : S ⊆ T) : build basicOps t k T := by
  induction k generalizing S T with
  | zero => exact sub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, ne, c, hc, tail⟩
    · exact Or.inl (ih skip sub)
    · refine Or.inr ⟨a, sub ha, b, sub hb, ne, c, hc, ih tail ?_⟩
      intro x hx
      exact (Finset.mem_insert.mp hx).elim (fun eq => Finset.mem_insert.mpr (.inl eq))
        (fun old => Finset.mem_insert.mpr (.inr (sub old)))

theorem build_budget {t : W} {k l : Nat} {S : Finset W}
    (h : build basicOps t k S) (le : k ≤ l) : build basicOps t l S := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem project_run {t : W} (stable : project t = t) (nonzero : t ≠ 0)
    {k : Nat} {S : Finset W} (h : live basicOps t k S) :
    ∃ k', k' + lost S ≤ k ∧ build basicOps t k' (avail S) := by
  induction k generalizing S with
  | zero =>
    change S = {t} at h
    subst S
    refine ⟨0, by simpa [lost, stable] using nonzero, ?_⟩
    exact avail_mem.mpr ⟨nonzero, t, by simp, stable⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, c, hc, fresh, rest, rfl, tail⟩
    · obtain ⟨l, hl, run⟩ := ih skip
      exact ⟨l, by omega, run⟩
    obtain ⟨l, hl, run⟩ := ih tail
    let before := insert a (insert b rest)
    have freshRest : c ∉ rest := fun hm => fresh (by simp [hm])
    have hc' := project_ops hc
    have both (ha0 : project a = 0) (hb0 : project b = 0) : project c = 0 := by
      rw [ha0, hb0] at hc'
      exact (ops_zero hc').elim id id
    have skipCost : lost before ≤ lost (insert c rest) + 1 := by
      simp only [before, lost_insert]
      split_ifs <;> grind
    have avail_sub :
        avail (insert c rest) ⊆ insert (project c) (avail before) := by
      intro w hw
      obtain ⟨nz, y, hy, eq⟩ := avail_mem.mp hw
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_insert.mpr (.inl eq.symm)
      · exact Finset.mem_insert.mpr (.inr (avail_mem.mpr ⟨nz, y, by simp [before, hy], eq⟩))
    by_cases useful : project c ≠ 0 ∧ project c ∉ avail before
    · have pa (nz : project a ≠ 0) : project a ∈ avail before :=
        avail_mem.mpr ⟨nz, a, ha, rfl⟩
      have pb (nz : project b ≠ 0) : project b ∈ avail before :=
        avail_mem.mpr ⟨nz, b, hb, rfl⟩
      have notA : project c ≠ project a := by
        intro eq
        exact useful.2 (eq ▸ pa (eq ▸ useful.1))
      have notB : project c ≠ project b := by
        intro eq
        exact useful.2 (eq ▸ pb (eq ▸ useful.1))
      have aNz : project a ≠ 0 := by
        intro e
        rw [e] at hc'
        exact (ops_zero hc').elim useful.1 notB
      have bNz : project b ≠ 0 := by
        intro e
        rw [e] at hc'
        rw [ops_swap] at hc'
        exact (ops_zero hc').elim useful.1 notA
      have ne : project a ≠ project b := by
        intro e
        rw [e] at hc'
        exact (ops_same hc').elim useful.1 notB
      have cost : lost before ≤ lost (insert c rest) := by
        simp only [before, lost_insert, aNz, bNz, false_and, ite_false, Nat.add_zero]
        omega
      exact ⟨l+1, by change l+1+lost before ≤ k+1; omega, Or.inr ⟨project a, pa aNz, project b, pb bNz, ne,
        project c, hc', build_weaken run avail_sub⟩⟩
    · refine ⟨l, by change l + lost before ≤ k+1; omega, build_weaken run ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp (avail_sub hw) with rfl | old
      · exact Classical.byContradiction (fun miss => useful ⟨(avail_mem.mp hw).1, miss⟩)
      · exact old

theorem inputs_bits (j : Fin 96) : inputs.map (bit j) = List.ofFn (assignment j) := by
  have eq (i : Fin 8) : bit j (input i) = assignment j i := by
    change (input i).getLsbD j.val = assignment j i
    rw [input, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
    simp only [List.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some]
  simp only [inputs, List.map_ofFn]
  exact congrArg List.ofFn (funext eq)

set_option maxHeartbeats 0 in
theorem target_bits :
    ∀ j : Fin 96, PEqualNP.Outside.L_meta_117815.target (assignment j) = bit j goal := by
  decide +kernel

theorem private_input :
    ∀ i : Fin 8, ∃ j : Fin 48, ∀ p : Fin 8, differs j (input p) → p = i := by
  unfold differs
  decide +kernel

theorem full_stock {t : W} (ht : t = goal ∨ t = ~~~goal) {k : Nat} {S : Finset W}
    (sub : S ⊆ inputs.toFinset) (h : live basicOps t k S) : S = inputs.toFinset := by
  apply Finset.Subset.antisymm sub
  intro w hw
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hw)
  obtain ⟨j, priv⟩ := private_input i
  have hd : differs j t := by
    have sep : ∀ j : Fin 48, differs j goal ∧ differs j (~~~goal) := by unfold differs; decide +kernel
    rcases ht with rfl | rfl
    · exact (sep j).1
    · exact (sep j).2
  obtain ⟨u, hu, hdu⟩ := live_separates (differs j) hd (ops_differs j) h
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp (sub hu))
  rwa [priv p hdu] at hu

theorem binary_lt (gs : List Gate) (hasNot : ∃ g ∈ gs, g.op = .not) :
    binaryCost gs < gs.length := by
  induction gs with
  | nil => simp at hasNot
  | cons a gs ih =>
    obtain ⟨g, hg, hn⟩ := hasNot
    rcases List.mem_cons.mp hg with rfl | hg
    · have le := List.length_filter_le (p := isBinary) gs
      simpa [binaryCost, isBinary, hn] using Nat.lt_succ_of_le le
    · have lt := ih ⟨g, hg, hn⟩
      unfold binaryCost at lt ⊢
      rw [List.filter_cons]
      split <;> simp only [List.length_cons] <;> omega

theorem lower (gs : List Gate) (o : Nat) (hg : ∀ g ∈ gs, legal g)
    (ev : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) =
      PEqualNP.Outside.L_meta_117815.target x)
    (hasNot : ∃ g ∈ gs, g.op = .not) :
    12 ≤ gs.length := by
  by_contra! small
  have n : binaryCost gs ≤ 10 := by have h := binary_lt gs hasNot; omega
  have he (j : Fin 96) : (gs.foldl step (inputs.map (bit j))).getD o false = bit j goal := by
    rw [inputs_bits, ← target_bits]
    exact ev _
  obtain ⟨t, ht, built⟩ := compile gs o hg inputs inputs.toFinset (fun u hu =>
    Or.inr (Or.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)) he
  obtain ⟨S, sub, hl⟩ := compress built
  rw [full_stock ht sub hl] at hl
  have stable : project t = t := by
    rcases ht with rfl | rfl <;> decide +kernel
  have nz : t ≠ 0 := by
    rcases ht with rfl | rfl <;> decide +kernel
  obtain ⟨l, cap, run⟩ := project_run stable nz hl
  have loss : lost inputs.toFinset = 2 := by decide +kernel
  have stock : avail inputs.toFinset = core.toFinset := by decide +kernel
  rw [loss] at cap
  rw [stock] at run
  have check := search_complete ht 8 core core_nodup (build_budget run (by omega))
  rw [reject_core] at check
  cases check

end PEqualNP.Outside.L_meta_117815.Signed

theorem PEqualNP.Outside.L_meta_117815 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o basis oneNot computes
  apply PEqualNP.Outside.L_meta_117815.finish gates o basis computes
  exact PEqualNP.Outside.L_meta_117815.Signed.lower gates o basis computes
