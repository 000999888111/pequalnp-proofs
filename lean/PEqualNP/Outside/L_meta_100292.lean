import PEqualNP.Defs
import Mathlib.Tactic.Convert

namespace PEqualNP.Outside.L_meta_100292

section
namespace AIGFour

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

abbrev W := BitVec 110

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]

def sep (x : W) : BitVec 55 := ((x >>> 55) ^^^ x).setWidth 55

def cuts (ws : List W) : BitVec 55 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 55) ++ (0 : BitVec 55)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0x3e0f83e0ffc1ff88421084210842, 0x3ff003ff07fe0f90842108421084, 0x3ffffc0007fff021084210842108, 0x3ffffffff8000042108421084210, 0]

def inputs : List W := rawInputs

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

def differs (i : Fin 55) (w : W) : Prop :=
  w.getLsbD (55 + i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 55) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  have h₁ : 55 + i.val < 110 := by omega
  have h₂ : i.val < 110 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, h₁, h₂, decide_true, Bool.true_and] <;>
    cases a.getLsbD (55 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (55 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 55, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 55) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 110 := by omega
    simp only [sep, BitVec.getLsbD_setWidth, i.isLt, decide_true, Bool.true_and,
      BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, differs, List.exists_mem_cons_iff]
    cases a.getLsbD i.val <;> cases a.getLsbD (55+i.val) <;> simp_all [Nat.add_comm]


theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 55)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm, or_comm, or_left_comm, or_assoc]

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
    (!(w == a || w == b || r.contains w)) && (
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r)))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (hnew : z ∉ a :: b :: r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simpa [and_assoc] using hnew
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
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by
          intro hm
          exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hm))) (by omega) (by omega) (cuts_full hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩


end AIGFour
end

section
namespace MajFive
open AIGFour
abbrev V := BitVec 32

def fiveOps (a b : V) : Finset V := {a &&& b, a ||| b, a &&& ~~~b, b &&& ~~~a}
def fiveGoal : V := 4276676736
def fiveInputs : List V := [0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000]

def layouts : List (List (Fin 32)) := [[30, 28, 26, 22, 14, 30, 28, 26, 22, 14, 30, 28, 26, 22, 14, 30, 28, 26, 22, 14, 30, 28, 26, 22, 14, 30, 28, 26, 22, 14, 30, 28, 26, 22, 14, 30, 28, 26, 22, 14, 30, 28, 26, 22, 14, 30, 28, 26, 22, 14, 30, 28, 26, 22, 14, 24, 24, 24, 24, 24, 20, 20, 20, 20, 20, 18, 18, 18, 18, 18, 16, 16, 16, 16, 16, 12, 12, 12, 12, 12, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0], [1, 3, 5, 9, 17, 1, 3, 5, 9, 17, 1, 3, 5, 9, 17, 1, 3, 5, 9, 17, 1, 3, 5, 9, 17, 1, 3, 5, 9, 17, 1, 3, 5, 9, 17, 1, 3, 5, 9, 17, 1, 3, 5, 9, 17, 1, 3, 5, 9, 17, 1, 3, 5, 9, 17, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 15, 15, 15, 15, 15, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 31, 31, 31, 31, 31], [29, 28, 25, 21, 13, 29, 28, 25, 21, 13, 29, 28, 25, 21, 13, 29, 28, 25, 21, 13, 29, 28, 25, 21, 13, 29, 28, 25, 21, 13, 29, 28, 25, 21, 13, 29, 28, 25, 21, 13, 29, 28, 25, 21, 13, 29, 28, 25, 21, 13, 29, 28, 25, 21, 13, 24, 24, 24, 24, 24, 20, 20, 20, 20, 20, 17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 12, 12, 12, 12, 12, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0], [2, 3, 6, 10, 18, 2, 3, 6, 10, 18, 2, 3, 6, 10, 18, 2, 3, 6, 10, 18, 2, 3, 6, 10, 18, 2, 3, 6, 10, 18, 2, 3, 6, 10, 18, 2, 3, 6, 10, 18, 2, 3, 6, 10, 18, 2, 3, 6, 10, 18, 2, 3, 6, 10, 18, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31], [27, 26, 25, 19, 11, 27, 26, 25, 19, 11, 27, 26, 25, 19, 11, 27, 26, 25, 19, 11, 27, 26, 25, 19, 11, 27, 26, 25, 19, 11, 27, 26, 25, 19, 11, 27, 26, 25, 19, 11, 27, 26, 25, 19, 11, 27, 26, 25, 19, 11, 27, 26, 25, 19, 11, 24, 24, 24, 24, 24, 18, 18, 18, 18, 18, 17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0], [4, 5, 6, 12, 20, 4, 5, 6, 12, 20, 4, 5, 6, 12, 20, 4, 5, 6, 12, 20, 4, 5, 6, 12, 20, 4, 5, 6, 12, 20, 4, 5, 6, 12, 20, 4, 5, 6, 12, 20, 4, 5, 6, 12, 20, 4, 5, 6, 12, 20, 4, 5, 6, 12, 20, 7, 7, 7, 7, 7, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31], [23, 22, 21, 19, 7, 23, 22, 21, 19, 7, 23, 22, 21, 19, 7, 23, 22, 21, 19, 7, 23, 22, 21, 19, 7, 23, 22, 21, 19, 7, 23, 22, 21, 19, 7, 23, 22, 21, 19, 7, 23, 22, 21, 19, 7, 23, 22, 21, 19, 7, 23, 22, 21, 19, 7, 20, 20, 20, 20, 20, 18, 18, 18, 18, 18, 17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0], [8, 9, 10, 12, 24, 8, 9, 10, 12, 24, 8, 9, 10, 12, 24, 8, 9, 10, 12, 24, 8, 9, 10, 12, 24, 8, 9, 10, 12, 24, 8, 9, 10, 12, 24, 8, 9, 10, 12, 24, 8, 9, 10, 12, 24, 8, 9, 10, 12, 24, 8, 9, 10, 12, 24, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31], [15, 14, 13, 11, 7, 15, 14, 13, 11, 7, 15, 14, 13, 11, 7, 15, 14, 13, 11, 7, 15, 14, 13, 11, 7, 15, 14, 13, 11, 7, 15, 14, 13, 11, 7, 15, 14, 13, 11, 7, 15, 14, 13, 11, 7, 15, 14, 13, 11, 7, 15, 14, 13, 11, 7, 12, 12, 12, 12, 12, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0], [16, 17, 18, 20, 24, 16, 17, 18, 20, 24, 16, 17, 18, 20, 24, 16, 17, 18, 20, 24, 16, 17, 18, 20, 24, 16, 17, 18, 20, 24, 16, 17, 18, 20, 24, 16, 17, 18, 20, 24, 16, 17, 18, 20, 24, 16, 17, 18, 20, 24, 16, 17, 18, 20, 24, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31]]
def anchors : List (Fin 32) := [30, 1, 29, 2, 27, 4, 23, 8, 15, 16]
def point (d : Fin 10) (i : Fin 110) : Fin 32 := (layouts.getD d.val []).getD i.val 0
def anchor (d : Fin 10) : Fin 32 := anchors.getD d.val 0

def gather (d : Fin 10) (w : V) : W :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 110 => w.getLsbD (point d i).val))).setWidth 110

set_option maxRecDepth 6000 in
theorem gather_bit (d : Fin 10) (w : V) (i : Fin 110) :
    (gather d w).getLsbD i.val = w.getLsbD (point d i).val := by
  simp only [gather, BitVec.getLsbD_setWidth, i.isLt, decide_true,Bool.true_and,
    BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact i.isLt)]
  simp only [Option.getD_some,List.getElem_ofFn]

theorem gather_and (d : Fin 10) (a b : V) : gather d (a &&& b) = gather d a &&& gather d b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change (gather d (a &&& b)).getLsbD i = (gather d a &&& gather d b).getLsbD i
  simp only [BitVec.getLsbD_and,gather_bit d _ ⟨i,hi⟩]

theorem gather_or (d : Fin 10) (a b : V) : gather d (a ||| b) = gather d a ||| gather d b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change (gather d (a ||| b)).getLsbD i = (gather d a ||| gather d b).getLsbD i
  simp only [BitVec.getLsbD_or,gather_bit d _ ⟨i,hi⟩]

theorem gather_not (d : Fin 10) (a : V) : gather d (~~~a) = ~~~(gather d a) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change (gather d (~~~a)).getLsbD i = (~~~(gather d a)).getLsbD i
  simp only [BitVec.getLsbD_not, hi, decide_true,Bool.true_and,gather_bit d _ ⟨i,hi⟩,
    (point d ⟨i,hi⟩).isLt]

def pin (d : Fin 10) (w : V) : W :=
  if w.getLsbD (anchor d).val then ~~~(gather d w) else gather d w

set_option maxHeartbeats 3000000 in
theorem compatible (d : Fin 10) (a b z : V) (h : z ∈ fiveOps a b) :
    pin d z ∈ basicOps (pin d a) (pin d b) := by
  simp only [fiveOps,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [pin,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,(anchor d).isLt,
      decide_true,Bool.true_and,gather_and,gather_or,gather_not,basicOps,ops,List.mem_toFinset,
      List.mem_cons,List.not_mem_nil,or_false] <;>
    cases a.getLsbD (anchor d).val <;> cases b.getLsbD (anchor d).val <;>
    simp only [Bool.and_false,Bool.and_true,Bool.or_false,Bool.or_true,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> simp [BitVec.not_and,BitVec.not_or,BitVec.not_not,BitVec.and_comm,BitVec.or_comm]

set_option maxRecDepth 6000 in
theorem pinned_goal : ∀ d : Fin 10, pin d fiveGoal=AIGFour.goal := by decide +kernel

end MajFive
end

section
namespace MajFive
open AIGFour

def raw (i : Fin 5) : V := fiveInputs.getD i.val 0
def operation (t : Fin 4) (a b : V) : V :=
  match t.val with | 0 => a &&& b | 1 => a ||| b | 2 => a &&& ~~~b | _ => b &&& ~~~a

def separates (i j : Fin 32) (w : V) := w.getLsbD i.val ≠ w.getLsbD j.val

def records : List (Fin 10 × Fin 10 × Fin 32 × Fin 32) := [(0,0,0,0),
  (0,0,0,0),
  (0,0,0,0),
  (0,0,0,0),
  (0,2,12,13),
  (1,3,5,7),
  (0,3,4,7),
  (1,2,4,7),
  (0,4,10,11),
  (1,5,3,7),
  (0,5,2,7),
  (1,4,2,7),
  (0,6,6,7),
  (1,7,3,11),
  (0,7,2,11),
  (1,6,2,11),
  (0,8,6,7),
  (1,9,3,19),
  (0,9,2,19),
  (1,8,2,19),
  (2,0,12,13),
  (3,1,5,7),
  (2,1,4,7),
  (3,0,4,7),
  (0,0,0,0),
  (0,0,0,0),
  (0,0,0,0),
  (0,0,0,0),
  (2,4,9,11),
  (3,5,3,7),
  (2,5,1,7),
  (3,4,1,7),
  (2,6,5,7),
  (3,7,3,11),
  (2,7,1,11),
  (3,6,1,11),
  (2,8,5,7),
  (3,9,3,19),
  (2,9,1,19),
  (3,8,1,19),
  (4,0,10,11),
  (5,1,3,7),
  (4,1,2,7),
  (5,0,2,7),
  (4,2,9,11),
  (5,3,3,7),
  (4,3,1,7),
  (5,2,1,7),
  (0,0,0,0),
  (0,0,0,0),
  (0,0,0,0),
  (0,0,0,0),
  (4,6,3,7),
  (5,7,5,13),
  (4,7,1,13),
  (5,6,1,13),
  (4,8,3,7),
  (5,9,5,21),
  (4,9,1,21),
  (5,8,1,21),
  (6,0,6,7),
  (7,1,3,11),
  (6,1,2,11),
  (7,0,2,11),
  (6,2,5,7),
  (7,3,3,11),
  (6,3,1,11),
  (7,2,1,11),
  (6,4,3,7),
  (7,5,5,13),
  (6,5,1,13),
  (7,4,1,13),
  (0,0,0,0),
  (0,0,0,0),
  (0,0,0,0),
  (0,0,0,0),
  (6,8,3,11),
  (7,9,9,25),
  (6,9,1,25),
  (7,8,1,25),
  (8,0,6,7),
  (9,1,3,19),
  (8,1,2,19),
  (9,0,2,19),
  (8,2,5,7),
  (9,3,3,19),
  (8,3,1,19),
  (9,2,1,19),
  (8,4,3,7),
  (9,5,5,21),
  (8,5,1,21),
  (9,4,1,21),
  (8,6,3,11),
  (9,7,9,25),
  (8,7,1,25),
  (9,6,1,25),
  (0,0,0,0),
  (0,0,0,0),
  (0,0,0,0),
  (0,0,0,0)]
def record (i j : Fin 5) (o : Fin 4) := records.getD (20*i.val+4*j.val+o.val) (0,0,0,0)

set_option maxRecDepth 4000 in
theorem raw_maps : ∀ d : Fin 10, ∀ k : Fin 5,
    pin d (raw k) ∈ AIGFour.inputs.toFinset := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
theorem data_checked : ∀ i j : Fin 5, i≠j → ∀ o : Fin 4,
    let (l,r,u,v) := record i j o
    let z := operation o (raw i) (raw j)
    (pin l (raw i)=0 ∧ pin l z=0) ∧ (pin r (raw j)=0 ∧ pin r z=0) ∧
    (separates u v fiveGoal ∧ ¬separates u v z ∧
      ∀ k : Fin 5, k≠i → k≠j → ¬separates u v (raw k)) := by
  unfold separates
  decide +kernel

theorem raw_mem {x : V} (hx : x ∈ fiveInputs.toFinset) : ∃ k : Fin 5, x=raw k := by
  simp only [List.mem_toFinset,fiveInputs,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩

theorem operation_mem {a b z : V} (h : z∈fiveOps a b) : ∃ o : Fin 4, z=operation o a b := by
  simp only [fiveOps,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
end MajFive
end

section
namespace AIGFour
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def root4 : List W := [0x3e0f83e0ffc1ff88421084210842,0x3ff003ff07fe0f90842108421084,0x3ffffc0007fff021084210842108,0x3ffffffff8000042108421084210]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair4_0_1 : dispatch 3 (optimized 5) 0x3e0f83e0ffc1ff88421084210842 0x3ff003ff07fe0f90842108421084 [0x3ffffc0007fff021084210842108,0x3ffffffff8000042108421084210] = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair4_0_2 : dispatch 3 (optimized 5) 0x3e0f83e0ffc1ff88421084210842 0x3ffffc0007fff021084210842108 [0x3ff003ff07fe0f90842108421084,0x3ffffffff8000042108421084210] = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair4_0_3 : dispatch 3 (optimized 5) 0x3e0f83e0ffc1ff88421084210842 0x3ffffffff8000042108421084210 [0x3ff003ff07fe0f90842108421084,0x3ffffc0007fff021084210842108] = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair4_1_2 : dispatch 3 (optimized 5) 0x3ff003ff07fe0f90842108421084 0x3ffffc0007fff021084210842108 [0x3e0f83e0ffc1ff88421084210842,0x3ffffffff8000042108421084210] = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair4_1_3 : dispatch 3 (optimized 5) 0x3ff003ff07fe0f90842108421084 0x3ffffffff8000042108421084210 [0x3e0f83e0ffc1ff88421084210842,0x3ffffc0007fff021084210842108] = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair4_2_3 : dispatch 3 (optimized 5) 0x3ffffc0007fff021084210842108 0x3ffffffff8000042108421084210 [0x3e0f83e0ffc1ff88421084210842,0x3ff003ff07fe0f90842108421084] = false := by decide +kernel
theorem root4_false : optimized 6 3 root4=false := by
  change (false || (dispatch 3 (optimized 5) 0x3e0f83e0ffc1ff88421084210842 0x3ff003ff07fe0f90842108421084 [0x3ffffc0007fff021084210842108,0x3ffffffff8000042108421084210] || (dispatch 3 (optimized 5) 0x3e0f83e0ffc1ff88421084210842 0x3ffffc0007fff021084210842108 [0x3ff003ff07fe0f90842108421084,0x3ffffffff8000042108421084210] || (dispatch 3 (optimized 5) 0x3e0f83e0ffc1ff88421084210842 0x3ffffffff8000042108421084210 [0x3ff003ff07fe0f90842108421084,0x3ffffc0007fff021084210842108] || (dispatch 3 (optimized 5) 0x3ff003ff07fe0f90842108421084 0x3ffffc0007fff021084210842108 [0x3e0f83e0ffc1ff88421084210842,0x3ffffffff8000042108421084210] || (dispatch 3 (optimized 5) 0x3ff003ff07fe0f90842108421084 0x3ffffffff8000042108421084210 [0x3e0f83e0ffc1ff88421084210842,0x3ffffc0007fff021084210842108] || (dispatch 3 (optimized 5) 0x3ffffc0007fff021084210842108 0x3ffffffff8000042108421084210 [0x3e0f83e0ffc1ff88421084210842,0x3ff003ff07fe0f90842108421084] || false)))))))=false
  rw [pair4_0_1, pair4_0_2, pair4_0_3, pair4_1_2, pair4_1_3, pair4_2_3]
  rfl
def root5 : List W := [0x3e0f83e0ffc1ff88421084210842,0x3ff003ff07fe0f90842108421084,0x3ffffc0007fff021084210842108,0x3ffffffff8000042108421084210,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair5_0_1 : dispatch 2 (optimized 5) 0x3e0f83e0ffc1ff88421084210842 0x3ff003ff07fe0f90842108421084 [0x3ffffc0007fff021084210842108,0x3ffffffff8000042108421084210,0] = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair5_0_2 : dispatch 2 (optimized 5) 0x3e0f83e0ffc1ff88421084210842 0x3ffffc0007fff021084210842108 [0x3ff003ff07fe0f90842108421084,0x3ffffffff8000042108421084210,0] = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair5_0_3 : dispatch 2 (optimized 5) 0x3e0f83e0ffc1ff88421084210842 0x3ffffffff8000042108421084210 [0x3ff003ff07fe0f90842108421084,0x3ffffc0007fff021084210842108,0] = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair5_0_4 : dispatch 2 (optimized 5) 0x3e0f83e0ffc1ff88421084210842 0 [0x3ff003ff07fe0f90842108421084,0x3ffffc0007fff021084210842108,0x3ffffffff8000042108421084210] = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair5_1_2 : dispatch 2 (optimized 5) 0x3ff003ff07fe0f90842108421084 0x3ffffc0007fff021084210842108 [0x3e0f83e0ffc1ff88421084210842,0x3ffffffff8000042108421084210,0] = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair5_1_3 : dispatch 2 (optimized 5) 0x3ff003ff07fe0f90842108421084 0x3ffffffff8000042108421084210 [0x3e0f83e0ffc1ff88421084210842,0x3ffffc0007fff021084210842108,0] = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair5_1_4 : dispatch 2 (optimized 5) 0x3ff003ff07fe0f90842108421084 0 [0x3e0f83e0ffc1ff88421084210842,0x3ffffc0007fff021084210842108,0x3ffffffff8000042108421084210] = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair5_2_3 : dispatch 2 (optimized 5) 0x3ffffc0007fff021084210842108 0x3ffffffff8000042108421084210 [0x3e0f83e0ffc1ff88421084210842,0x3ff003ff07fe0f90842108421084,0] = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair5_2_4 : dispatch 2 (optimized 5) 0x3ffffc0007fff021084210842108 0 [0x3e0f83e0ffc1ff88421084210842,0x3ff003ff07fe0f90842108421084,0x3ffffffff8000042108421084210] = false := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem pair5_3_4 : dispatch 2 (optimized 5) 0x3ffffffff8000042108421084210 0 [0x3e0f83e0ffc1ff88421084210842,0x3ff003ff07fe0f90842108421084,0x3ffffc0007fff021084210842108] = false := by decide +kernel
theorem root5_false : optimized 6 2 root5=false := by
  change (false || (dispatch 2 (optimized 5) 0x3e0f83e0ffc1ff88421084210842 0x3ff003ff07fe0f90842108421084 [0x3ffffc0007fff021084210842108,0x3ffffffff8000042108421084210,0] || (dispatch 2 (optimized 5) 0x3e0f83e0ffc1ff88421084210842 0x3ffffc0007fff021084210842108 [0x3ff003ff07fe0f90842108421084,0x3ffffffff8000042108421084210,0] || (dispatch 2 (optimized 5) 0x3e0f83e0ffc1ff88421084210842 0x3ffffffff8000042108421084210 [0x3ff003ff07fe0f90842108421084,0x3ffffc0007fff021084210842108,0] || (dispatch 2 (optimized 5) 0x3e0f83e0ffc1ff88421084210842 0 [0x3ff003ff07fe0f90842108421084,0x3ffffc0007fff021084210842108,0x3ffffffff8000042108421084210] || (dispatch 2 (optimized 5) 0x3ff003ff07fe0f90842108421084 0x3ffffc0007fff021084210842108 [0x3e0f83e0ffc1ff88421084210842,0x3ffffffff8000042108421084210,0] || (dispatch 2 (optimized 5) 0x3ff003ff07fe0f90842108421084 0x3ffffffff8000042108421084210 [0x3e0f83e0ffc1ff88421084210842,0x3ffffc0007fff021084210842108,0] || (dispatch 2 (optimized 5) 0x3ff003ff07fe0f90842108421084 0 [0x3e0f83e0ffc1ff88421084210842,0x3ffffc0007fff021084210842108,0x3ffffffff8000042108421084210] || (dispatch 2 (optimized 5) 0x3ffffc0007fff021084210842108 0x3ffffffff8000042108421084210 [0x3e0f83e0ffc1ff88421084210842,0x3ff003ff07fe0f90842108421084,0] || (dispatch 2 (optimized 5) 0x3ffffc0007fff021084210842108 0 [0x3e0f83e0ffc1ff88421084210842,0x3ff003ff07fe0f90842108421084,0x3ffffffff8000042108421084210] || (dispatch 2 (optimized 5) 0x3ffffffff8000042108421084210 0 [0x3e0f83e0ffc1ff88421084210842,0x3ff003ff07fe0f90842108421084,0x3ffffc0007fff021084210842108] || false)))))))))))=false
  rw [pair5_0_1, pair5_0_2, pair5_0_3, pair5_0_4, pair5_1_2, pair5_1_3, pair5_1_4, pair5_2_3, pair5_2_4, pair5_3_4]
  rfl

private theorem covered : inputs.sublists.all (fun l =>
    (l == root4) || (l == root5) || (cuts l != -1)) = true := by decide +kernel

theorem all_front : inputs.sublists.all
    (fun l => decide (7 < l.length) || (cuts l != -1) || !(optimized 6 (7-l.length) l)) = true := by
  apply List.all_eq_true.mpr
  intro l hl
  have row := List.all_eq_true.mp covered l hl
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at row
  rcases row with (rfl|rfl)|nc
  · rw [show 7-root4.length=3 by decide,root4_false]; simp
  · rw [show 7-root5.length=2 by decide,root5_false]; simp
  · simp only [Bool.or_eq_true,bne_iff_ne]; exact Or.inl (Or.inr nc)

theorem no_small (h : build basicOps goal 6 inputs.toFinset) : False := by
  obtain ⟨S, hsub, hl3⟩ := compress h
  have inputs_nodup : inputs.Nodup := by decide +kernel
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := live_card hl3
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hsearch := optimized_complete 6 l (7 - l.length) hnd (by omega) (hlS ▸ hl3)
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have h4 : decide (7 < l.length) = false := by simp; omega
  have hfull : cuts l = -1 := cuts_full (hlS ▸ hl3)
  rw [h4,hfull,hsearch] at hrow
  simp at hrow


end AIGFour
end

section
namespace AIGFour
namespace Restriction

theorem weaken {α : Type} [DecidableEq α] {op : α → α → Finset α}
    {goal : α} {k : Nat} {A B : Finset α} (sub : A ⊆ B) (h : build op goal k A) :
    build op goal k B := by
  induction k generalizing A B with
  | zero => exact sub h
  | succ k ih =>
    rcases h with h | ⟨a,ha,b,hb,ne,z,hz,tail⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr ⟨a,sub ha,b,sub hb,ne,z,hz,ih (Finset.insert_subset_insert _ sub) tail⟩

theorem pad {α : Type} [DecidableEq α] {op : α → α → Finset α}
    {g : α} {k l : Nat} {S : Finset α} (h : build op g k S) (le : k ≤ l) : build op g l S := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

variable {α : Type} [DecidableEq α]
variable (φ : α → W)

def available (S : Finset α) := insert 0 (S.image φ)
def lost (S : Finset α) := (S.filter (fun w => φ w = 0)).card

theorem lost_insert_le (v : α) (S : Finset α) :
    lost φ (insert v S) ≤ lost φ S + (if φ v = 0 then 1 else 0) := by
  by_cases hv : φ v = 0
  · simpa [lost, Finset.filter_insert, hv] using Finset.card_insert_le v (S.filter (fun w => φ w = 0))
  · simp only [lost, Finset.filter_insert, if_neg hv, Nat.add_zero, le_refl]

theorem lost_new {v : α} {S : Finset α} (out : v ∉ S) :
    lost φ (insert v S) = lost φ S + (if φ v = 0 then 1 else 0) := by
  by_cases hv : φ v = 0
  · simp only [lost,Finset.filter_insert,if_pos hv,Finset.card_insert_of_notMem (show v ∉ S.filter (fun w => φ w = 0) by simp [out])]
  · simp only [lost,Finset.filter_insert,if_neg hv,Nat.add_zero]

private theorem zero_left {v z : W} (h : z ∈ basicOps 0 v) : z=0 ∨ z=v := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h
  · exact .inl (h.trans BitVec.zero_and)
  · exact .inr (h.trans BitVec.zero_or)
  · exact .inl (h.trans BitVec.zero_and)
  · exact .inr (h.trans (by rw [show ~~~(0 : W) = BitVec.allOnes 110 from BitVec.not_zero,BitVec.and_allOnes]))

private theorem same_op {v z : W} (h : z ∈ basicOps v v) : z=0 ∨ z=v := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h
  · exact .inr (h.trans BitVec.and_self)
  · exact .inr (h.trans BitVec.or_self)
  · exact .inl (h.trans (BitVec.and_not_self _))
  · exact .inl (h.trans (BitVec.and_not_self _))

set_option maxHeartbeats 1500000 in
theorem project {op : α → α → Finset α} {g : α}
    (compatible : ∀ a b z, z ∈ op a b → φ z ∈ basicOps (φ a) (φ b))
    (nonzero : φ g ≠ 0) {k : Nat} {S : Finset α} (run : live op g k S) :
    ∃ t, t + lost φ S ≤ k ∧ build basicOps (φ g) t (available φ S) := by
  induction k generalizing S with
  | zero =>
    change S = {g} at run
    subst S
    exact ⟨0,by simp [lost,nonzero] <;> exact nonzero,by change φ g ∈ available φ {g}; simp [available]⟩
  | succ k ih =>
    rcases run with skip | ⟨a,ha,b,hb,ab,z,hz,hout,R,rfl,tail⟩
    · obtain ⟨t,ht,hb⟩ := ih skip
      exact ⟨t, by omega, hb⟩
    · let S := insert a (insert b R)
      have hr : z ∉ R := fun h => hout (by simp [h])
      obtain ⟨t,ht,chain⟩ := ih tail
      have eqn := lost_new φ hr
      have A := lost_insert_le φ a (insert b R)
      have B := lost_insert_le φ b R
      have opmem := compatible a b z hz
      have hza : φ a = 0 → φ z = 0 ∨ φ z = φ b := fun h => zero_left (by simpa [h] using opmem)
      have hzb : φ b = 0 → φ z = 0 ∨ φ z = φ a := by
        intro h
        apply zero_left
        rw [ops_swap]
        simpa only [h] using opmem
      have eS : φ a ∈ available φ S ∧ φ b ∈ available φ S := by simp [available,S]
      have rz : available φ (insert z R) ⊆ insert (φ z) (available φ S) := by
        intro x h
        simp only [available,Finset.mem_insert,Finset.image_insert] at h
        rcases h with rfl|rfl|h
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          apply Finset.mem_insert_of_mem
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
          exact Finset.mem_image.mpr ⟨y,by simp [S,hy],rfl⟩
      by_cases hzmem : φ z ∈ available φ S
      · have sub : available φ (insert z R) ⊆ available φ S := by
          simpa [Finset.insert_eq_of_mem hzmem] using rz
        refine ⟨t, ?_, weaken sub chain⟩
        have both (xa : φ a=0) (xb : φ b=0) : φ z=0 := (hza xa).elim id (fun h => h.trans xb)
        by_cases xa : φ a=0 <;> by_cases xb : φ b=0 <;> by_cases xz : φ z=0 <;>
          first | exact False.elim (xz (both xa xb)) | (simp only [xa,xb,xz,eq_self,ite_true,ite_false,add_zero] at A B eqn; omega)
      · have nz0 : φ z ≠ 0 := by intro h; apply hzmem; simp [available,h]
        have nza : φ z ≠ φ a := fun h => hzmem (h ▸ eS.1)
        have nzb : φ z ≠ φ b := fun h => hzmem (h ▸ eS.2)
        have xa : φ a ≠ 0 := fun h => ((hza h).elim nz0 nzb)
        have xb : φ b ≠ 0 := fun h => ((hzb h).elim nz0 nza)
        have ne : φ a ≠ φ b := fun h => (same_op (by simpa only [h] using opmem)).elim nz0 nzb
        refine ⟨t+1, ?_, Or.inr ⟨_,eS.1,_,eS.2,ne,_,opmem,weaken rz chain⟩⟩
        simp only [if_neg xa,if_neg xb,if_neg nz0,add_zero] at A B eqn
        omega
end Restriction
end AIGFour
end

section
namespace MajFive
open AIGFour AIGFour.Restriction

theorem live_split {s : Finset V} {k : Nat} (h : live fiveOps fiveGoal k s)
    (i j : Fin 32) (hg : separates i j fiveGoal) : ∃w∈s, separates i j w := by
  apply live_separates (separates i j) hg _ h
  intro a b z hz hsep
  simp only [fiveOps,Finset.mem_insert,Finset.mem_singleton] at hz
  unfold separates at *
  by_contra! hn
  apply hsep
  rcases hz with rfl|rfl|rfl|rfl <;>
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,j.isLt,
      decide_true,Bool.true_and,hn.1,hn.2]

private theorem two_lost (d : Fin 10) {a z : V} {r : Finset V} (ha : a∈r) (hz : z∉r)
    (pa : pin d a=0) (pz : pin d z=0) : 2 ≤ lost (pin d) (insert z r) := by
  have ne : z≠a := fun e => hz (e ▸ ha)
  have pairSub : ({z,a} : Finset V) ⊆ (insert z r).filter (fun w => pin d w=0) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|ha'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,pz⟩
    · obtain rfl := Finset.mem_singleton.mp ha'
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ha,pa⟩
  simpa only [lost,Finset.card_pair ne] using Finset.card_le_card pairSub

private theorem pin_subset (d : Fin 10) {r : Finset V} {z : V} (p : pin d z=0)
    (rs : r ⊆ fiveInputs.toFinset) : available (pin d) (insert z r) ⊆ AIGFour.inputs.toFinset := by
  intro x hx
  have zero : (0 : W) ∈ AIGFour.inputs.toFinset := by decide +kernel
  rcases Finset.mem_insert.mp hx with rfl|h
  · exact zero
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
  rcases Finset.mem_insert.mp hw with rfl|hr
  · rw [p];exact zero
  · obtain ⟨k,rfl⟩ := raw_mem (rs hr)
    exact raw_maps d k

private theorem pin_contradiction {z a : V} {r : Finset V} (d : Fin 10) (mem : a∈r) (hz : z∉r)
    (rs : r ⊆ fiveInputs.toFinset) (pa : pin d a=0) (pz : pin d z=0)
    (tail : live fiveOps fiveGoal 8 (insert z r)) : False := by
  have loss := two_lost d mem hz pa pz
  obtain ⟨t,ht,h⟩ := project (pin d) (compatible d) (by rw [pinned_goal];decide) tail
  rw [pinned_goal] at h
  exact no_small (pad (weaken (pin_subset d pz rs) h) (by omega))

theorem no_nine (h : build fiveOps fiveGoal 9 fiveInputs.toFinset) : False := by
  obtain ⟨s,ss,hl⟩ := compress h
  rcases first_live hl with done | ⟨a,ha,b,hb,ab,z,hz,new,r,hs,tail⟩
  · have : fiveGoal ∈ fiveInputs.toFinset := ss (by simp [done])
    exact (by decide : fiveGoal ∉ fiveInputs.toFinset) this
  · have sub : r ⊆ s := by intro v hv; rw [hs]; simp [hv]
    have rs : r ⊆ fiveInputs.toFinset := fun _ hm => ss (sub hm)
    have nz : z ∉ r := fun hm => new (sub hm)
    obtain ⟨i,rfl⟩ := raw_mem (ss ha)
    obtain ⟨j,rfl⟩ := raw_mem (ss hb)
    obtain ⟨o,rfl⟩ := operation_mem hz
    have ij : i≠j := fun h => ab (congrArg raw h)
    rcases hrec : record i j o with ⟨l,rp,u,v⟩
    have info := data_checked i j ij o
    rw [hrec] at info
    obtain ⟨⟨la,lz⟩,⟨rb,rz⟩,diff,same,rest⟩ := info
    by_cases pi : raw i ∈ r
    · exact pin_contradiction l pi nz rs la lz tail
    by_cases pj : raw j ∈ r
    · exact pin_contradiction rp pj nz rs rb rz tail
    obtain ⟨w,hw,cut⟩ := live_split tail u v diff
    rcases Finset.mem_insert.mp hw with rfl|hm
    · exact same cut
    · obtain ⟨k,rfl⟩ := raw_mem (rs hm)
      exact rest k (fun e => pi (e ▸ hm)) (fun e => pj (e ▸ hm)) cut
end MajFive
end

section
namespace MajFive
open AIGFour PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def norm (a : V) := if a.getLsbD 0 then ~~~a else a

private theorem norm_inv (a : V) : norm (~~~a)=norm a := by
  unfold norm
  simp only [BitVec.getLsbD_not]
  cases a.getLsbD 0 <;> simp

private theorem norm_pair (a b : V) :
    norm (a &&& b) ∈ fiveOps (norm a) (norm b) ∧
    norm (a ||| b) ∈ fiveOps (norm a) (norm b) := by
  simp only [norm,fiveOps,Finset.mem_insert,Finset.mem_singleton,BitVec.getLsbD_and,BitVec.getLsbD_or]
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> simp <;> simp [BitVec.not_and,BitVec.not_or,BitVec.not_not,BitVec.and_comm,BitVec.or_comm]

def old (S : Finset V) (z : V) := z=0 ∨ z∈S
def pair (S : Finset V) (z : V) :=
  ∃ a∈S, ∃ b∈S, a≠b ∧ z ∈ fiveOps a b

private theorem degenerate (a b z : V) (h : z ∈ fiveOps a b)
    (h' : a=0 ∨ b=0 ∨ a=b) : z=0 ∨ z=a ∨ z=b := by
  have ones (x : V) : x &&& 4294967295 = x := BitVec.and_allOnes
  simp only [fiveOps,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h' with rfl|rfl|rfl <;> rcases h with rfl|rfl|rfl|rfl <;> simp [BitVec.not_and,BitVec.not_or,BitVec.not_not,BitVec.and_comm,BitVec.or_comm]
  all_goals first | exact Or.inr (ones _) | exact Or.inr (Or.inl (ones _))

private theorem classifyPair {S : Finset V} {a b z : V} (ha : old S a) (hb : old S b)
    (hz : z ∈ fiveOps a b) : old S z ∨ pair S z := by
  by_cases hd : a=0 ∨ b=0 ∨ a=b
  · rcases degenerate _ _ _ hz hd with h|rfl|rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl ha
    · exact Or.inl hb
  · exact Or.inr ⟨a,ha.resolve_left (fun h => hd (.inl h)),b,
      hb.resolve_left (fun h => hd (.inr (.inl h))),fun h => hd (.inr (.inr h)),hz⟩

def cost (g : Gate) : Nat := match g.op with | .not => 0 | _ => 1

def table (ws : List V) : Gate → V
  | ⟨.not,[]⟩ | ⟨.and,[]⟩ => -1
  | ⟨.not,i::_⟩ => ~~~(ws.getD i 0)
  | ⟨.and,[i]⟩ | ⟨.or,[i]⟩ => ws.getD i 0
  | ⟨.and,i::j::_⟩ => ws.getD i 0 &&& ws.getD j 0
  | ⟨.or,i::j::_⟩ => ws.getD i 0 ||| ws.getD j 0
  | _ => 0

def bit (i : Fin 32) (v : V) := v.getLsbD i.val
def legal (g : Gate) := g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2
def step (x : List Bool) (g : Gate) := x ++ [g.op.eval (g.inputs.map (fun i => x.getD i false))]

private theorem read_bit (w : List V) (i : Nat) (k : Fin 32) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_none (Nat.le_of_not_gt h),bit]

private theorem read_old {S : Finset V} {w : List V} (hw : ∀v∈w, old S (norm v)) (i : Nat) :
    old S (norm (w.getD i 0)) := by
  by_cases h : i<w.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    exact hw _ (List.getElem_mem _)
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)]
    exact Or.inl rfl

private theorem table_step (g : Gate) (hg : legal g) (ws : List V) (k : Fin 32) :
    step (ws.map (bit k)) g = (ws++[table ws g]).map (bit k) := by
  rcases g with ⟨op,ins⟩
  obtain ⟨hop,hlen⟩ := hg
  change op=.and ∨ op=.or ∨ op=.not at hop
  change ins.length≤2 at hlen
  have topbit : bit k (-1)=true := (by decide : ∀ j : Fin 32, bit j (-1)=true) k
  rcases hop with rfl|rfl|rfl <;> rcases ins with _|⟨i,rest⟩ <;>
    (try rcases rest with _|⟨j,tail⟩) <;> (try rcases tail with _|⟨q,tail⟩) <;>
    (try simp at hlen) <;>
    simp only [step,table,List.map_append,List.map_cons,List.map_nil,read_bit,topbit] <;>
    simp [GateOp.eval,bit,k.isLt]

private theorem table_class (g : Gate) (hg : legal g) (ws : List V) (S : Finset V)
    (hw : ∀v∈ws, old S (norm v)) :
    old S (norm (table ws g)) ∨ (cost g=1 ∧ pair S (norm (table ws g))) := by
  rcases g with ⟨op,ins⟩
  obtain ⟨hop,hlen⟩ := hg
  change op=.and ∨ op=.or ∨ op=.not at hop
  rcases hop with rfl|rfl|rfl
  · rcases ins with _|⟨i,rest⟩
    · exact .inl (.inl (by simp only [table]; decide))
    rcases rest with _|⟨j,tail⟩
    · exact .inl (read_old hw _)
    exact (classifyPair (read_old hw _) (read_old hw _) (norm_pair _ _).1).imp_right (fun hp => ⟨rfl,hp⟩)
  · rcases ins with _|⟨i,rest⟩
    · exact .inl (.inl (by simp only [table]; decide))
    rcases rest with _|⟨j,tail⟩
    · exact .inl (read_old hw _)
    exact (classifyPair (read_old hw _) (read_old hw _) (norm_pair _ _).2).imp_right (fun hp => ⟨rfl,hp⟩)
  · rcases ins with _|⟨i,rest⟩
    · exact .inl (.inl (by simp only [table]; decide))
    exact .inl (by simpa only [table,norm_inv] using read_old hw i)

private theorem compile (gs : List Gate) (out : Nat) (hg : ∀g∈gs,legal g)
    (ws : List V) (S : Finset V) (hw : ∀v∈ws,old S (norm v))
    (he : ∀ k, (gs.foldl step (ws.map (bit k))).getD out false = bit k fiveGoal) :
    build fiveOps fiveGoal (gs.map cost).sum S := by
  induction gs generalizing ws S with
  | nil =>
    have eq : ws.getD out 0=fiveGoal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil,read_bit,bit,BitVec.getLsbD_eq_getElem hi] using he ⟨i,hi⟩
    have oldGoal := read_old hw out
    rw [eq, show norm fiveGoal=fiveGoal by decide] at oldGoal
    exact oldGoal.resolve_left (by decide)
  | cons g gs ih =>
    have gg:=hg g (by simp)
    let z := table ws g
    have tail := ih (fun q hq => hg q (List.mem_cons_of_mem _ hq)) (ws++[z])
    have he' : ∀ k, (gs.foldl step ((ws++[z]).map (bit k))).getD out false = bit k fiveGoal :=
      fun k => by simpa only [List.foldl_cons,table_step g gg ws k,z] using he k
    rcases table_class g gg ws S hw with ho|⟨hc,a,ha,b,hb,ne,hz⟩
    · refine Restriction.pad (tail S ?_ he') ?_
      · intro v hv
        rcases List.mem_append.mp hv with h|h
        · exact hw _ h
        · simpa only [List.mem_singleton.mp h,z] using ho
      · simp only [List.map_cons,List.sum_cons]; omega
    · simp only [List.map_cons,List.sum_cons,hc,Nat.add_comm 1]
      refine Or.inr ⟨a,ha,b,hb,ne,norm z,hz,tail (insert (norm z) S) ?_ he'⟩
      intro v hv
      rcases List.mem_append.mp hv with h|h
      · exact (hw _ h).imp_right (Finset.mem_insert_of_mem ·)
      · exact .inr (by rw [List.mem_singleton.mp h]; exact Finset.mem_insert_self _ _)

private theorem total_le (gs : List Gate) : (gs.map cost).sum ≤ gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih => cases g with | mk op ins => cases op <;> simp_all [cost] <;> omega

theorem total_lt (gs : List Gate) (h : ∃g∈gs,g.op=.not) : (gs.map cost).sum < gs.length := by
  induction gs with
  | nil => simp at h
  | cons a gs ih =>
    obtain ⟨g,hg,hop⟩ := h
    rcases List.mem_cons.mp hg with rfl|hm
    · have := total_le gs
      simp [cost,hop]; omega
    · have := ih ⟨g,hm,hop⟩
      cases a with | mk op ins => cases op <;> simp_all [cost] <;> omega

def coords (k : Fin 32) (j : Fin 5) := k.val.testBit j.val

theorem input_bits : ∀ k : Fin 32, fiveInputs.map (bit k) = List.ofFn (coords k) := by decide +kernel
theorem output_bits : ∀ k : Fin 32, bit k fiveGoal =
    Nat.testBit 4276676736 (∑ j : Fin 5, if coords k j then 2^j.val else 0) := by decide +kernel

theorem circuit_build (C : Circuit) (hc : FanInTwo C) (hn : ∃g∈C.gates,g.op=.not)
    (hs : C.size ≤ 10) (he : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) =
      Nat.testBit 4276676736 (∑ j : Fin 5, if x j then 2^j.val else 0)) :
    build fiveOps fiveGoal 9 fiveInputs.toFinset := by
  refine Restriction.pad (compile C.gates C.output hc fiveInputs fiveInputs.toFinset ?_ ?_) ?_
  · intro v hv
    have normed : norm v=v := by
      simp only [fiveInputs,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl <;> decide
    rw [normed]
    exact Or.inr (List.mem_toFinset.mpr hv)
  · intro k
    rw [input_bits,output_bits]
    exact he (coords k)
  · have := total_lt _ hn
    change C.gates.length ≤ 10 at hs
    omega

end MajFive
end

section
namespace Majority17974

theorem posted_false : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ (∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ g.inputs.length = 1) ∧ (∀ j : ℕ, j < C.gates.length → C.output = 5 + j ∨ ∃ k : ℕ, k < C.gates.length ∧ j < k ∧ 5 + j ∈ (C.gates.getD k ⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩).inputs) ∧ C.size ≤ 10 ∧ ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = Nat.testBit 4276676736 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) := by
  rintro ⟨C, hc, ⟨g,hg,notGate,one⟩, live, size, computes⟩
  exact MajFive.no_nine (MajFive.circuit_build C hc ⟨g,hg,notGate⟩ size computes)
end Majority17974
end

end PEqualNP.Outside.L_meta_100292

theorem PEqualNP.Outside.L_meta_100292 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ (∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ g.inputs.length = 1) ∧ (∀ j : ℕ, j < C.gates.length → C.output = 5 + j ∨ ∃ k : ℕ, k < C.gates.length ∧ j < k ∧ 5 + j ∈ (C.gates.getD k ⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩).inputs) ∧ C.size ≤ 10 ∧ ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = Nat.testBit 4276676736 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0))) :=
  PEqualNP.Outside.L_meta_100292.Majority17974.posted_false
