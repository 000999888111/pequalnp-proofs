import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_meta_61275

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def bigNat_0 : Nat := 2^154-1
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def bigNat_1 : Nat := 2^154

section Live

variable {α : Type} [DecidableEq α]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev W := BitVec 308
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def ops (x y : W) : List W := [x &&& y, x ||| y]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def sep (x : W) : BitVec 154 := x.setWidth 154 &&& ~~~((x >>> 154).setWidth 154)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def cuts (ws : List W) : BitVec 154 := ws.foldr (fun w v => sep w ||| v) 0
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def target : W := (0 : BitVec 154) ++ (-1 : BitVec 154)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def differs (i : Fin 154) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (154 + i.val) = false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ops_differs (i : Fin 154) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl
  · simp only [BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨ha, hb⟩, hf⟩ := hd
    rcases hf with hf | hf
    · exact .inl ⟨ha, hf⟩
    · exact .inr ⟨hb, hf⟩
  · simp only [BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hd
    obtain ⟨ht, hfa, hfb⟩ := hd
    rcases ht with ht | ht
    · exact .inl ⟨ht, hfa⟩
    · exact .inr ⟨ht, hfb⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sep_spec (a : W) (i : Fin 154) : (sep a).getLsbD i.val = true ↔ differs i a := by
  have hi : i.val < 154 := i.isLt
  simp [sep, differs, hi, Nat.add_comm]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cuts_spec (ws : List W) (i : Fin 154) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih, sep_spec]
    simp

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cuts_full {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by subst hg; unfold differs; decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 154)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

noncomputable section Fast

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def M60 : ℕ := bigNat_0
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def P60 : ℕ := bigNat_1

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def nsep (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 154) P60))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq w M60) (fun _ _ _ => false) t) ws

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def orB (x y : Bool) : Bool := Bool.rec y true x

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M60)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (one0 next base pre mid post (Nat.land a b))
    (one0 next base pre mid post (Nat.lor a b))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def oneG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    Bool :=
  frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
    orB (Bool.rec false (insK w2 r (fun c => call next c))
      (Nat.beq (Nat.lor (nsep w2) base) M60))
    (orB (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60))
    (orB (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60))
      (Bool.rec false
        (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c))))
        (Nat.ble 2 extra)))))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (oneG next extra a b sa sb base pre mid post (Nat.land a b))
    (oneG next extra a b sa sb base pre mid post (Nat.lor a b))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def outerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (ws pre : List ℕ)
    (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep a))) true
        (innerAux P a (nsep a) pre preCut rest [] 0))
    ws pre preCut

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (outerAux (pairG next (Nat.sub (Nat.succ (Nat.succ k1)) (len ws))) ws [] 0)
      (outerAux (pair0 next) ws [] 0) (Nat.beq (len ws) (Nat.succ (Nat.succ k1))))
    true (nisGoal ws)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def nopt (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => stepF k1 ih ws) k ws

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def cutR (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep x)) 0

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def baseOf (pre mid post : List ℕ) : ℕ := Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def opsN (a b : ℕ) : List ℕ :=
  [Nat.land a b, Nat.lor a b]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev Split := List ℕ × ℕ × List ℕ × ℕ × List ℕ

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List Split
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def outerS : List ℕ → List ℕ → List Split
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def kids0 (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def kidsG (extra a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  (if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true then [ins w (ins a r)] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true then [ins w (ins b r)] else []) ++
   (if Nat.ble 2 extra = true then [ins w (ins a (ins b r))] else [])))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def kidsPair0 (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap (kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def kidsPairG (extra : ℕ) (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsG extra t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
      (rOf t.1 t.2.2.1 t.2.2.2.2))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  if Nat.beq (len ws) (Nat.succ (Nat.succ k1)) = true then (outerS ws []).flatMap kidsPair0
  else (outerS ws []).flatMap (kidsPairG (Nat.sub (Nat.succ (Nat.succ k1)) (len ws)))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]
    simp

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call
  cases next c <;> rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem one0_eq (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    one0 next base pre mid post w = (kids0 base (rOf pre mid post) w).any next := by
  unfold one0 kids0 rOf
  rw [brec]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c
  cases c <;> simp [frc_eq, revK_eq, insK_eq, call_eq]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem oneG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ)
    (w : ℕ) :
    oneG next extra a b sa sb base pre mid post w =
      (kidsG extra a b sa sb base (rOf pre mid post) w).any next := by
  unfold oneG kidsG rOf
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec, List.any_append]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c1
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = c2
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = c3
  generalize Nat.ble 2 extra = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem pair0_eq (next : List ℕ → Bool) (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pair0 next a b sa sb base pre mid post =
      ((opsN a b).flatMap (kids0 base (rOf pre mid post))).any next := by
  unfold pair0 opsN
  simp only [orB_eq, one0_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN
  simp only [orB_eq, oneG_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def HP (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : Split) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem innerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a : ℕ)
    (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux P a (nsep a) pre (cutR pre) rest mid (cutR mid) =
      (innerS pre a rest mid).any (HP P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux P a (nsep a) pre (cutR pre) (b :: post) mid (cutR mid) =
        Bool.rec (innerAux P a (nsep a) pre (cutR pre) post (b :: mid)
            (Nat.lor (cutR mid) (nsep b)))
          true (P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
            pre mid post) := rfl
    have c : Nat.lor (cutR mid) (nsep b) = cutR (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOf]
    cases P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
      pre mid post <;> simp

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem outerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux P ws pre (cutR pre) = (outerS ws pre).any (HP P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux P (a :: rest) pre (cutR pre) =
        Bool.rec (outerAux P rest (a :: pre) (Nat.lor (cutR pre) (nsep a))) true
          (innerAux P a (nsep a) pre (cutR pre) rest [] 0) := rfl
    have c : Nat.lor (cutR pre) (nsep a) = cutR (a :: pre) := rfl
    have z : (0 : ℕ) = cutR [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP P) <;> simp

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem HP_pair0 (next : List ℕ → Bool) :
    HP (pair0 next) = fun t => (kidsPair0 t).any next := by
  funext t
  simp only [HP, pair0_eq, kidsPair0]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem HP_pairG (next : List ℕ → Bool) (extra : ℕ) :
    HP (pairG next extra) = fun t => (kidsPairG extra t).any next := by
  funext t
  simp only [HP, pairG_eq, kidsPairG]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = (nisGoal ws || (kidsL k1 ws).any next) := by
  have z : (0 : ℕ) = cutR [] := rfl
  unfold stepF kidsL
  rw [brec, brec, z, outerAux_eq, outerAux_eq, HP_pair0, HP_pairG]
  cases nisGoal ws
  · cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;> simp [List.any_flatMap]
  · simp

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem nopt_zero (ws : List ℕ) : nopt 0 ws = nisGoal ws := rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem nopt_succ (k : ℕ) (ws : List ℕ) :
    nopt (k + 1) ws = (nisGoal ws || (kidsL k ws).any (nopt k)) := by
  rw [← stepF_eq]
  rfl

end Fast

noncomputable section Bridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem negOne60 : (-1 : BitVec 154).toNat = M60 := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight]
  rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ncuts_cons (w : ℕ) (ws : List ℕ) : ncuts (w :: ws) = Nat.lor (nsep w) (ncuts ws) := rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cuts_cons (a : W) (l : List W) : cuts (a :: l) = sep a ||| cuts l := rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ncuts_map (l : List W) : ncuts (l.map BitVec.toNat) = (cuts l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cuts_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ncuts_append (l1 l2 : List ℕ) : ncuts (l1 ++ l2) = Nat.lor (ncuts l1) (ncuts l2) := by
  induction l1 with
  | nil =>
    have e : ncuts ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cutR_eq (l : List ℕ) : cutR l = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR (a :: l) = Nat.lor (cutR l) (nsep a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ncuts_reverse (l : List ℕ) : ncuts l.reverse = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts [a] = nsep a ||| 0 := rfl
    have e2 : ncuts (a :: l) = nsep a ||| ncuts l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts l ||| (nsep a ||| 0)) = (nsep a ||| ncuts l)
    rw [Nat.or_zero, Nat.or_comm]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem baseOf_map (xs ys zs : List W) :
    baseOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cuts (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOf
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem opsN_map (a b : W) : opsN a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [opsN, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or]
  rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]
    rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem mem_outerS (a b : ℕ) (ys zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, ys.reverse, b, zs) ∈ outerS (xs ++ a :: (ys ++ b :: zs)) pre := by
  intro xs
  induction xs with
  | nil =>
    intro pre
    simp only [List.nil_append, List.reverse_nil, outerS]
    exact List.mem_append_left _ (by simpa using mem_innerS pre a b zs ys [])
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, outerS, List.reverse_cons, List.append_assoc]
    exact List.mem_append_right _ (ih (x :: pre))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem split_two {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ xs ys zs, l = xs ++ a :: (ys ++ b :: zs)) ∨ (∃ xs ys zs, l = xs ++ b :: (ys ++ a :: zs)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h
    exact .inr ⟨s1, s2, t, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem h
      exact .inl ⟨s, t1, t2, rfl⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem nisGoal_goal {g : W} (hg : g = target) : nisGoal [g.toNat] = true := by
  subst hg
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem mem_kids0 {base w : ℕ} {r : List ℕ} (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kids0 base r w := by
  unfold kids0
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem mem_kidsG1 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_left _ ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem mem_kidsG2 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true) :
    ins w (ins a r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem mem_kidsG3 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true) :
    ins w (ins b r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem mem_kidsG4 {extra a b sa sb base w : ℕ} {r : List ℕ} (h : Nat.ble 2 extra = true) :
    ins w (ins a (ins b r)) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem mem_kidsL {k : ℕ} {wsN : List ℕ} {t : Split} {w : ℕ} {c : List ℕ}
    (ht : t ∈ outerS wsN []) (hw : w ∈ opsN t.2.1 t.2.2.2.1)
    (h0 : Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w)
    (hG : ¬ Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kidsG (Nat.sub (Nat.succ (Nat.succ k)) (len wsN)) t.2.1 t.2.2.2.1 (nsep t.2.1)
        (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w) :
    c ∈ kidsL k wsN := by
  unfold kidsL
  split_ifs with hd
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, h0 hd⟩⟩
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, hG hd⟩⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem guard1 {z : W} {r : List W} (h : cuts (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep z.toNat) (cuts r).toNat) M60 = true := by
  rw [cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOne60] at e
  exact beq_of_eq e

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem guard2 {z a : W} {r : List W} (h : cuts (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep z.toNat) (cuts r).toNat) (nsep a.toNat)) M60 = true := by
  rw [cuts_cons, cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOne60] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep z.toNat ||| (cuts r).toNat ||| nsep a.toNat) =
    (nsep z.toNat ||| (nsep a.toNat ||| (cuts r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cuts r).toNat]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem child_of_split {g : W} (hg : g = target) {k : ℕ} {ws xs ys zs : List W}
    {a b z : W} {needed : Finset W} (hn : ws.Nodup)
    (hsplit : ws = xs ++ a :: (ys ++ b :: zs)) (hz : z ∈ basicOps a b) (hout : z ∉ ws.toFinset)
    (hs : ws.toFinset = insert a (insert b needed))
    (tail : live basicOps g k (insert z needed)) :
    ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hs
  have hznew : z ∉ kept := by
    intro hu
    apply hout
    rw [hs]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : live basicOps g k (z :: kept).toFinset := by
    simpa [hfin] using tail
  have hc := live_card hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
  have hcut := cuts_full hg hl2
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]
    simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := by
    rw [opsN_map]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hz)
  have hr : rOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse
      (zs.map BitVec.toNat) = (xs ++ (ys ++ zs)).map BitVec.toNat := by
    simp [rOf]
  have hbase := baseOf_map xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by
    rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) :
      cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_, ?_⟩
    · rw [hp.length_eq, List.length_cons]
      exact hc
    · have e : cW.toFinset = (z :: kept).toFinset := List.toFinset_eq_of_perm _ _ hp
      rw [e]
      exact hl2
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2.1,
      (live_of _ (insW_perm _ _)).2.2, ?_⟩
    rw [insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro _
      simp only [hr, hbase]
      exact mem_kids0 (guard1 hcut)
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG1 (guard1 hcut)
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG2 (guard2 hcut)
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG3 (guard2 hcut)
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    simp only [List.length_cons] at hc
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      omega
    · intro _
      simp only [hr]
      refine mem_kidsG4 ?_
      rw [hlenN]
      apply Nat.ble_eq_true_of_le
      change 2 ≤ k + 2 - ws.length
      omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem child_exists {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (hl : live basicOps g (k + 1) ws.toFinset) :
    ws = [g] ∨ ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact .inl (singleton_list hn done)
  · right
    rcases split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab with
      ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
    · exact child_of_split hg hn e hz hout hs tail
    · exact child_of_split hg hn e (ops_swap a b ▸ hz) hout
        (by rw [hs, Finset.insert_comm]) tail

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem nopt_complete {g : W} (hg : g = target) : ∀ (k : ℕ) (ws : List W),
    ws.Nodup → live basicOps g k ws.toFinset → nopt k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn h
    have e := singleton_list hn h
    rw [e]
    exact nisGoal_goal hg
  | succ k ih =>
    intro ws hn hl
    rw [nopt_succ]
    rcases child_exists hg hn hl with e | ⟨cW, hcn, _, hcl, hmem⟩
    · rw [e]
      have := nisGoal_goal hg
      simp only [List.map_cons, List.map_nil, this, Bool.true_or]
    · have := ih cW hcn hcl
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨_, hmem, this⟩)

end Bridge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev Pt := Fin 5 × Fin 5
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev Sig := Set Pt
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev SGate := Sig × Sig × Bool

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def posCells : List Nat := [0, 6, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def negCells : List Nat := [1, 2, 3, 4, 5, 7, 8, 9, 14, 18, 22]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def point (n : Nat) : Pt := (⟨n / 5 % 5, Nat.mod_lt _ (by decide)⟩, ⟨n % 5, Nat.mod_lt _ (by decide)⟩)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def sample (k : Fin 308) : Pt :=
  if k.val < 154 then point (posCells.getD (k.val / 11) 0)
  else point (negCells.getD ((k.val - 154) % 11) 0)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pack (f : Fin 308 → Bool) : W :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem pack_get (f : Fin 308 → Bool) (k : Fin 308) :
    (pack f).getLsbD k.val = f k := by
  unfold pack
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, dite_true, Option.getD_some]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
noncomputable def encode (s : Sig) : W := by
  classical
  exact pack (fun k => decide (sample k ∈ s))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem encode_get (s : Sig) (k : Fin 308) :
    (encode s).getLsbD k.val = true ↔ sample k ∈ s := by
  classical
  unfold encode
  rw [pack_get]
  exact decide_eq_true_iff

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem encode_inter (a b : Sig) : encode (a ∩ b) = encode a &&& encode b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h := encode_get (a ∩ b) ⟨i,hi⟩
  simp only [Set.mem_inter_iff, ← encode_get a ⟨i,hi⟩, ← encode_get b ⟨i,hi⟩] at h
  rw [BitVec.getElem_and]
  apply Bool.eq_iff_iff.mpr
  simpa only [BitVec.getLsbD_eq_getElem hi, Bool.and_eq_true] using h

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem encode_union (a b : Sig) : encode (a ∪ b) = encode a ||| encode b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h := encode_get (a ∪ b) ⟨i,hi⟩
  simp only [Set.mem_union, ← encode_get a ⟨i,hi⟩, ← encode_get b ⟨i,hi⟩] at h
  rw [BitVec.getElem_or]
  apply Bool.eq_iff_iff.mpr
  simpa only [BitVec.getLsbD_eq_getElem hi, Bool.or_eq_true] using h

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def rowWord (m : Nat) : W := pack (fun k => m.testBit (sample k).1.val)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def colWord (m : Nat) : W := pack (fun k => m.testBit (sample k).2.val)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def rows : List W := (List.range 32).map rowWord
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def cols : List W := (List.range' 1 30).map colWord
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def inputs : List W := rows ++ cols

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem mask_cover : ∀ b : Fin 5 → Bool, ∃ m : Fin 32,
    ∀ i : Fin 5, m.val.testBit i.val = b i := by
  intro b
  have h : ∀ b0 b1 b2 b3 b4 : Bool, ∃ m : Fin 32,
      m.val.testBit 0 = b0 ∧ m.val.testBit 1 = b1 ∧ m.val.testBit 2 = b2 ∧ m.val.testBit 3 = b3 ∧ m.val.testBit 4 = b4 := by decide +kernel
  obtain ⟨m, h0,h1,h2,h3,h4⟩ := h (b 0) (b 1) (b 2) (b 3) (b 4)
  exact ⟨m, fun i => by fin_cases i <;> assumption⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def base : Set Sig :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem encode_base {s : Sig} (hs : s ∈ base) : encode s ∈ inputs.toFinset := by
  classical
  rcases hs with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · obtain ⟨m,hm⟩ := mask_cover (fun i => decide (i ∈ a))
    have he : encode {p | p.1 ∈ a} = rowWord m.val := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have h := hm (sample ⟨i,hi⟩).1
      have h1 := pack_get (fun k => decide ((sample k).1 ∈ a)) ⟨i,hi⟩
      have h2 := pack_get (fun k => m.val.testBit (sample k).1.val) ⟨i,hi⟩
      simpa only [encode, rowWord, Set.mem_setOf_eq, BitVec.getLsbD_eq_getElem hi] using h1.trans (h.symm.trans h2.symm)
    rw [he, List.mem_toFinset]
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨m.val, List.mem_range.mpr m.isLt, rfl⟩
  · obtain ⟨m,hm⟩ := mask_cover (fun i => decide (i ∈ a))
    have he : encode {p | p.2 ∈ a} = colWord m.val := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have h := hm (sample ⟨i,hi⟩).2
      have h1 := pack_get (fun k => decide ((sample k).2 ∈ a)) ⟨i,hi⟩
      have h2 := pack_get (fun k => m.val.testBit (sample k).2.val) ⟨i,hi⟩
      simpa only [encode, colWord, Set.mem_setOf_eq, BitVec.getLsbD_eq_getElem hi] using h1.trans (h.symm.trans h2.symm)
    rw [he, List.mem_toFinset]
    by_cases h0 : m.val = 0
    · have hc : colWord 0 = rowWord 0 := by decide +kernel
      rw [h0, hc]
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨0, by decide, rfl⟩
    by_cases h31 : m.val = 31
    · have hc : colWord 31 = rowWord 31 := by decide +kernel
      rw [h31, hc]
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨31, by decide, rfl⟩
    · apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨m.val, ?_, rfl⟩
      have := m.isLt
      change m.val ∈ List.range' 1 30
      apply List.mem_range'.mpr
      refine ⟨m.val - 1, by omega, by omega⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def table : Sig := {p | Nat.testBit 29080641 (5 * p.1.val + p.2.val) = true}

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sample_hit : ∀ k : Fin 308,
    Nat.testBit 29080641 (5 * (sample k).1.val + (sample k).2.val) = decide (k.val < 154) := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem encode_table : encode table = target := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hh := sample_hit ⟨i,hi⟩
  have he := encode_get table ⟨i,hi⟩
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.getLsbD_eq_getElem hi] at he
  rw [he]
  change Nat.testBit 29080641 (5 * (sample ⟨i,hi⟩).1.val + (sample ⟨i,hi⟩).2.val) = true ↔ _
  rw [hh]
  have ht : ∀ j : Fin 308, target.getLsbD j.val = decide (j.val < 154) := by decide +kernel
  rw [← BitVec.getLsbD_eq_getElem hi, ht ⟨i,hi⟩]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def sOut (g : SGate) : Sig := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def sStep (A : Set Sig) (g : SGate) : Set Sig :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = sOut g}

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem encode_out (g : SGate) : encode (sOut g) ∈ basicOps (encode g.1) (encode g.2.1) := by
  unfold sOut
  cases h : g.2.2 <;> simp [h, encode_inter, encode_union, basicOps, ops]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem compile_sets (gs : List SGate) (A : Set Sig) (av : Finset W)
    (ha : ∀ s ∈ A, encode s ∈ av) (goal : Sig) (ht : goal ∈ gs.foldl sStep A) :
    build basicOps (encode goal) gs.length av := by
  classical
  induction gs generalizing A av with
  | nil => exact ha goal ht
  | cons g gs ih =>
    change build basicOps (encode goal) (gs.length + 1) av
    change goal ∈ gs.foldl sStep (sStep A g) at ht
    by_cases hv : g.1 ∈ A ∧ g.2.1 ∈ A
    · have hga := ha _ hv.1
      have hgb := ha _ hv.2
      have hz := encode_out g
      by_cases he : encode g.1 = encode g.2.1
      · have hout : encode (sOut g) = encode g.1 := by
          simpa [he, basicOps, ops] using hz
        apply Or.inl
        apply ih (sStep A g) av ?_ ht
        intro s hs
        rcases hs with hs | ⟨_,_,rfl⟩
        · exact ha s hs
        · exact hout ▸ hga
      · apply Or.inr
        refine ⟨_,hga,_,hgb,he,_,hz,?_⟩
        apply ih (sStep A g) (insert (encode (sOut g)) av) ?_ ht
        intro s hs
        rcases hs with hs | ⟨_,_,rfl⟩
        · exact Finset.mem_insert_of_mem (ha s hs)
        · exact Finset.mem_insert_self _ _
    · apply Or.inl
      apply ih (sStep A g) av ?_ ht
      intro s hs
      rcases hs with hs | ⟨h1,h2,_⟩
      · exact ha s hs
      · exact False.elim (hv ⟨h1,h2⟩)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem build_le {a b : Nat} {av : Finset W} (hab : a ≤ b)
    (h : build basicOps target a av) : build basicOps target b av := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact h
  | succ d ih => exact Or.inl (ih (by omega))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R0 : W := 0
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R1 : W := 3821308328834600181373146772590137830208909932259235835951807012245645118917114860289394687
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R2 : W := 61140933261353602901970348361442205283342558916147773375228912195930321902673837764634474496
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R3 : W := 64962241590188203083343495134032343113551468848407009211180719208175967021590952624923869183
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R4 : W := 65216995478777176428768371585538352302232062843890958266910839675659010103305736577106313216
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R5 : W := 69038303807611776610141518358128490132440972776150194102862646687904655222222851437395707903
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R6 : W := 126357928740130779330738719946980557585574621760038731642139751871589332005979574341740787712
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R7 : W := 130179237068965379512111866719570695415783531692297967478091558883834977124896689202030182399
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R8 : W := 130433990957554352857536743171076704604464125687781916533822977425532653692157676893788700672
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R9 : W := 134255299286388953038909889943666842434673035620041152369774784437778298811074791754078095359
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R10 : W := 191574924218907955759507091532518909887806684603929689909051889621462975594831514658423175168
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R11 : W := 195396232547742555940880238305109047718015594536188925745003696633708620713748629518712569855
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R12 : W := 195650986436331529286305114756615056906696188531672874800733817101191663795463413470895013888
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R13 : W := 199472294765166129467678261529205194736905098463932110636685624113437308914380528331184408575
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R14 : W := 256791919697685132188275463118057262190038747447820648175962729297121985698137251235529488384
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R15 : W := 260613228026519732369648609890647400020247657380079884011914536309367630817054366095818883071
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R16 : W := 260867981915108705715073486342153409208928251398399796150937418725353981922359830687130845184
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R17 : W := 264689290243943305896446633114743547039137161330659031986889225737599627041276945547420239871
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R18 : W := 322008915176462308617043834703595614492270810314547569526166330921284303825033668451765319680
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R19 : W := 325830223505296908798416981476185752322479720246806805362118137933529948943950783312054714367
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R20 : W := 326084977393885882143841857927691761511160314242290754417848258401012992025665567264237158400
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R21 : W := 329906285722720482325215004700281899341369224174549990253800065413258637144582682124526553087
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R22 : W := 387225910655239485045812206289133966794502873158438527793077170596943313928339405028871632896
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R23 : W := 391047218984074085227185353061724104624711783090697763629028977609188959047256519889161027583
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R24 : W := 391301972872663058572610229513230113813392377086181712684760396150886635614517507580919545856
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R25 : W := 395123281201497658753983376285820251643601287018440948520712203163132280733434622441208940543
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R26 : W := 452442906134016661474580577874672319096734936002329486059989308346816957517191345345554020352
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R27 : W := 456264214462851261655953724647262456926943845934588721895941115359062602636108460205843415039
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R28 : W := 456518968351440235001378601098768466115624439930072670951671235826545645717823244158025859072
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R29 : W := 460340276680274835182751747871358603945833349862331906787623042838791290836740359018315253759
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R30 : W := 517659901612793837903348949460210671398966998846220444326900148022475967620497081922660333568
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def R31 : W := 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728255
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def bankR : List W := [R0,R1,R2,R3,R4,R5,R6,R7,R8,R9,R10,R11,R12,R13,R14,R15,R16,R17,R18,R19,R20,R21,R22,R23,R24,R25,R26,R27,R28,R29,R30,R31]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C1 : W := 4076062217423573526798023224096147018889503927743184894339085397084037207685879556514777087
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C2 : W := 254753888588973345424876451506009188680593995483954497589535211237960570207823268761565184
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C3 : W := 4330816106012546872222899675602156207570097923227139391928620608321997777893702825276342271
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C4 : W := 269529614127133799459519285693357721624068447222018100962467455230575317491949868363538235392
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C5 : W := 273605676344557372986317308917453868642957951149761285856806540627659354699635747920053012479
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C6 : W := 269784368015722772804944162144863730812749041217502055460056990441813278062157691632299800576
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C7 : W := 273860430233146346331742185368959877831638545145245240354396075838897315269843571188814577663
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C8 : W := 147757255381604540346428341873485329434744517380701597251551265716720297117021994034804031488
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C9 : W := 151833317599028113873226365097581476453634021308444782145890351113804334324707873591318808575
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C10 : W := 148012009270193513691853218324991338623425111376185551749140800927958257687229817303565596672
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C11 : W := 152088071487617087218651241549087485642314615303928736643479886325042294894915696860080373759
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C12 : W := 417286869508738339805947627566843051058812964602719698214018720947295614608971862398342266880
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C13 : W := 421362931726161913332745650790939198077702468530462883108357806344379651816657741954857043967
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C14 : W := 417541623397327313151372504018349060247493558598203652711608256158533575179179685667103832064
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C15 : W := 421617685614750886678170527242445207266383062525946837605947341555617612386865565223618609151
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C16 : W := 99863524326877551406551568990355601962792846252532842556904613479104000352548631559331119104
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C17 : W := 103939586544301124933349592214451748981682350180276027451243698876188037560234511115845896191
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C18 : W := 100118278215466524751976445441861611151473440248016797054494148690341960922756454828092684288
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C19 : W := 104194340432890098278774468665957758170362944175759981948833234087425998130442334384607461375
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C20 : W := 369393138454011350866070854683713323586861293474550943519372068709679317844498499922869354496
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C21 : W := 373469200671434924392868877907809470605750797402294128413711154106763355052184379479384131583
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C22 : W := 369647892342600324211495731135219332775541887470034898016961603920917278414706323191630919680
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C23 : W := 373723954560023897738293754359315479794431391397778082911300689318001315622392202748145696767
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C24 : W := 247620779708482091752979910863840931397537363633234439808455879195824297469570625594135150592
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C25 : W := 251696841925905665279777934087937078416426867560977624702794964592908334677256505150649927679
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C26 : W := 247875533597071065098404787315346940586217957628718394306045414407062258039778448862896715776
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C27 : W := 251951595814494638625202810539443087605107461556461579200384499804146295247464328419411492863
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C28 : W := 517150393835615891212499196557198653021605810855252540770923334426399614961520493957673385984
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C29 : W := 521226456053039464739297219781294800040495314782995725665262419823483652169206373514188163071
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def C30 : W := 517405147724204864557924073008704662210286404850736495268512869637637575531728317226434951168
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def bankC : List W := [C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,C17,C18,C19,C20,C21,C22,C23,C24,C25,C26,C27,C28,C29,C30]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem bankR_eq : bankR = rows := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem bankC_eq : bankC = cols := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def rowOK (ws : List W) : Bool := (Nat.lor (ncuts (ws.map BitVec.toNat)) (ncuts (bankC.map BitVec.toNat))) == M60
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def colOK (ws : List W) : Bool := (Nat.lor (ncuts (bankR.map BitVec.toNat)) (ncuts (ws.map BitVec.toNat))) == M60
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def rowChoices (n : Nat) : List (List W) := (bankR.sublistsLen n).filter rowOK
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def colChoices (n : Nat) : List (List W) := (bankC.sublistsLen n).filter colOK
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def choicesR0 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem choicesR0_eq : rowChoices 0 = choicesR0 := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def choicesC0 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem choicesC0_eq : colChoices 0 = choicesC0 := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def choicesR1 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem choicesR1_eq : rowChoices 1 = choicesR1 := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def choicesC1 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem choicesC1_eq : colChoices 1 = choicesC1 := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def choicesR2 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem choicesR2_eq : rowChoices 2 = choicesR2 := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def choicesC2 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem choicesC2_eq : colChoices 2 = choicesC2 := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def choicesR3 : List (List W) := [[R14,R21,R24],[R14,R20,R25],[R13,R22,R24],[R13,R20,R26],[R12,R22,R25],[R12,R21,R26]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem choicesR3_eq : rowChoices 3 = choicesR3 := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def choicesC3 : List (List W) := [[C7,C10,C17],[C7,C9,C18],[C6,C11,C17],[C6,C9,C19],[C5,C11,C18],[C5,C10,C19]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem choicesC3_eq : colChoices 3 = choicesC3 := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def choicesR4 : List (List W) := [[R15,R22,R26,R29],[R15,R22,R25,R28],[R15,R22,R24,R29],[R15,R21,R26,R28],[R15,R21,R25,R30],[R15,R21,R24,R30],[R15,R21,R22,R24],[R15,R20,R26,R29],[R15,R20,R25,R30],[R15,R20,R25,R26],[R14,R23,R26,R29],[R14,R23,R25,R28],[R14,R23,R24,R29],[R14,R22,R27,R29],[R14,R22,R26,R29],[R14,R22,R25,R29],[R14,R22,R25,R28],[R14,R22,R24,R29],[R14,R21,R27,R28],[R14,R21,R26,R29],[R14,R21,R26,R28],[R14,R21,R25,R30],[R14,R21,R25,R28],[R14,R21,R25,R26],[R14,R21,R24,R31],[R14,R21,R24,R30],[R14,R21,R24,R29],[R14,R21,R24,R28],[R14,R21,R24,R27],[R14,R21,R24,R26],[R14,R21,R24,R25],[R14,R21,R23,R24],[R14,R21,R22,R25],[R14,R21,R22,R24],[R14,R20,R27,R29],[R14,R20,R26,R29],[R14,R20,R25,R31],[R14,R20,R25,R30],[R14,R20,R25,R29],[R14,R20,R25,R28],[R14,R20,R25,R27],[R14,R20,R25,R26],[R14,R20,R24,R29],[R14,R20,R24,R25],[R14,R20,R23,R25],[R14,R20,R22,R25],[R14,R20,R21,R25],[R14,R20,R21,R24],[R14,R19,R21,R24],[R14,R19,R20,R25],[R14,R18,R21,R25],[R14,R18,R21,R24],[R14,R18,R20,R25],[R14,R17,R21,R24],[R14,R17,R20,R25],[R14,R17,R20,R24],[R14,R16,R21,R25],[R14,R16,R21,R24],[R14,R16,R20,R25],[R14,R15,R21,R24],[R14,R15,R20,R25],[R13,R23,R26,R28],[R13,R23,R25,R30],[R13,R23,R24,R30],[R13,R22,R27,R28],[R13,R22,R26,R29],[R13,R22,R26,R28],[R13,R22,R25,R30],[R13,R22,R25,R28],[R13,R22,R25,R26],[R13,R22,R24,R31],[R13,R22,R24,R30],[R13,R22,R24,R29],[R13,R22,R24,R28],[R13,R22,R24,R27],[R13,R22,R24,R26],[R13,R22,R24,R25],[R13,R22,R23,R24],[R13,R21,R27,R30],[R13,R21,R26,R30],[R13,R21,R26,R28],[R13,R21,R25,R30],[R13,R21,R24,R30],[R13,R21,R22,R26],[R13,R21,R22,R24],[R13,R20,R27,R30],[R13,R20,R26,R31],[R13,R20,R26,R30],[R13,R20,R26,R29],[R13,R20,R26,R28],[R13,R20,R26,R27],[R13,R20,R25,R30],[R13,R20,R25,R26],[R13,R20,R24,R30],[R13,R20,R24,R26],[R13,R20,R23,R26],[R13,R20,R22,R26],[R13,R20,R22,R24],[R13,R20,R21,R26],[R13,R19,R22,R24],[R13,R19,R20,R26],[R13,R18,R22,R24],[R13,R18,R20,R26],[R13,R18,R20,R24],[R13,R17,R22,R26],[R13,R17,R22,R24],[R13,R17,R20,R26],[R13,R16,R22,R26],[R13,R16,R22,R24],[R13,R16,R20,R26],[R13,R15,R22,R24],[R13,R15,R20,R26],[R13,R14,R23,R24],[R13,R14,R22,R25],[R13,R14,R22,R24],[R13,R14,R21,R26],[R13,R14,R21,R24],[R13,R14,R20,R27],[R13,R14,R20,R26],[R13,R14,R20,R25],[R13,R14,R20,R24],[R12,R23,R26,R29],[R12,R23,R25,R30],[R12,R23,R25,R26],[R12,R22,R27,R29],[R12,R22,R26,R29],[R12,R22,R25,R31],[R12,R22,R25,R30],[R12,R22,R25,R29],[R12,R22,R25,R28],[R12,R22,R25,R27],[R12,R22,R25,R26],[R12,R22,R24,R29],[R12,R22,R24,R25],[R12,R22,R23,R25],[R12,R21,R27,R30],[R12,R21,R26,R31],[R12,R21,R26,R30],[R12,R21,R26,R29],[R12,R21,R26,R28],[R12,R21,R26,R27],[R12,R21,R25,R30],[R12,R21,R25,R26],[R12,R21,R24,R30],[R12,R21,R24,R26],[R12,R21,R23,R26],[R12,R21,R22,R27],[R12,R21,R22,R26],[R12,R21,R22,R25],[R12,R21,R22,R24],[R12,R20,R26,R29],[R12,R20,R25,R30],[R12,R20,R25,R26],[R12,R20,R22,R25],[R12,R20,R21,R26],[R12,R19,R22,R25],[R12,R19,R21,R26],[R12,R18,R23,R25],[R12,R18,R22,R25],[R12,R18,R21,R27],[R12,R18,R21,R26],[R12,R18,R21,R25],[R12,R18,R21,R24],[R12,R18,R20,R25],[R12,R17,R23,R26],[R12,R17,R22,R27],[R12,R17,R22,R26],[R12,R17,R22,R25],[R12,R17,R22,R24],[R12,R17,R21,R26],[R12,R17,R20,R26],[R12,R16,R22,R25],[R12,R16,R21,R26],[R12,R15,R22,R25],[R12,R15,R21,R26],[R12,R14,R22,R25],[R12,R14,R21,R26],[R12,R14,R21,R24],[R12,R14,R20,R25],[R12,R13,R22,R25],[R12,R13,R22,R24],[R12,R13,R21,R26],[R12,R13,R20,R26],[R11,R14,R21,R24],[R11,R14,R20,R25],[R11,R13,R22,R24],[R11,R13,R20,R26],[R11,R12,R22,R25],[R11,R12,R21,R26],[R11,R12,R18,R21],[R11,R12,R17,R22],[R10,R15,R20,R25],[R10,R14,R21,R24],[R10,R14,R20,R25],[R10,R13,R22,R25],[R10,R13,R22,R24],[R10,R13,R20,R27],[R10,R13,R20,R26],[R10,R13,R20,R25],[R10,R13,R20,R24],[R10,R13,R19,R20],[R10,R13,R18,R20],[R10,R13,R17,R22],[R10,R13,R17,R20],[R10,R13,R16,R22],[R10,R13,R16,R20],[R10,R12,R22,R25],[R10,R12,R21,R26],[R10,R12,R21,R24],[R10,R12,R20,R25],[R10,R12,R18,R21],[R10,R12,R17,R22],[R10,R12,R17,R20],[R10,R12,R16,R21],[R9,R15,R20,R26],[R9,R14,R21,R26],[R9,R14,R21,R24],[R9,R14,R20,R27],[R9,R14,R20,R26],[R9,R14,R20,R25],[R9,R14,R20,R24],[R9,R14,R19,R20],[R9,R14,R18,R21],[R9,R14,R18,R20],[R9,R14,R17,R20],[R9,R14,R16,R21],[R9,R14,R16,R20],[R9,R13,R22,R24],[R9,R13,R20,R26],[R9,R12,R22,R25],[R9,R12,R22,R24],[R9,R12,R21,R26],[R9,R12,R20,R26],[R9,R12,R18,R21],[R9,R12,R18,R20],[R9,R12,R17,R22],[R9,R12,R16,R22],[R8,R14,R21,R26],[R8,R14,R21,R24],[R8,R14,R20,R25],[R8,R14,R18,R21],[R8,R14,R17,R20],[R8,R14,R16,R21],[R8,R13,R22,R25],[R8,R13,R22,R24],[R8,R13,R20,R26],[R8,R13,R18,R20],[R8,R13,R17,R22],[R8,R13,R16,R22],[R8,R12,R22,R25],[R8,R12,R21,R26],[R8,R12,R18,R21],[R8,R12,R17,R22],[R7,R14,R21,R24],[R7,R14,R20,R25],[R7,R13,R22,R24],[R7,R13,R20,R26],[R7,R12,R22,R25],[R7,R12,R21,R26],[R7,R12,R18,R25],[R7,R12,R17,R26],[R7,R10,R20,R25],[R7,R10,R17,R28],[R7,R9,R20,R26],[R7,R9,R18,R28],[R6,R15,R21,R24],[R6,R14,R21,R24],[R6,R14,R20,R25],[R6,R13,R23,R24],[R6,R13,R22,R24],[R6,R13,R21,R26],[R6,R13,R21,R24],[R6,R13,R20,R26],[R6,R13,R20,R24],[R6,R13,R19,R24],[R6,R13,R18,R24],[R6,R13,R17,R26],[R6,R13,R17,R24],[R6,R13,R16,R26],[R6,R13,R16,R24],[R6,R12,R22,R25],[R6,R12,R21,R26],[R6,R12,R21,R24],[R6,R12,R20,R25],[R6,R12,R18,R25],[R6,R12,R17,R26],[R6,R12,R17,R24],[R6,R12,R16,R25],[R6,R11,R21,R24],[R6,R11,R17,R28],[R6,R10,R21,R24],[R6,R10,R20,R25],[R6,R10,R18,R29],[R6,R10,R17,R28],[R6,R10,R16,R29],[R6,R10,R13,R16],[R6,R9,R21,R26],[R6,R9,R21,R24],[R6,R9,R20,R26],[R6,R9,R20,R24],[R6,R9,R19,R28],[R6,R9,R18,R28],[R6,R9,R17,R28],[R6,R9,R16,R28],[R6,R9,R12,R16],[R6,R8,R21,R26],[R6,R8,R21,R24],[R6,R8,R20,R25],[R6,R8,R18,R29],[R6,R8,R18,R21],[R6,R8,R17,R28],[R6,R8,R17,R20],[R6,R8,R16,R29],[R6,R8,R16,R21],[R6,R8,R13,R16],[R5,R15,R22,R24],[R5,R14,R23,R24],[R5,R14,R22,R25],[R5,R14,R22,R24],[R5,R14,R21,R24],[R5,R14,R20,R25],[R5,R14,R20,R24],[R5,R14,R19,R24],[R5,R14,R18,R25],[R5,R14,R18,R24],[R5,R14,R17,R24],[R5,R14,R16,R25],[R5,R14,R16,R24],[R5,R13,R22,R24],[R5,R13,R20,R26],[R5,R12,R22,R25],[R5,R12,R22,R24],[R5,R12,R21,R26],[R5,R12,R20,R26],[R5,R12,R18,R25],[R5,R12,R18,R24],[R5,R12,R17,R26],[R5,R12,R16,R26],[R5,R11,R22,R24],[R5,R11,R18,R28],[R5,R10,R22,R25],[R5,R10,R22,R24],[R5,R10,R20,R25],[R5,R10,R20,R24],[R5,R10,R19,R28],[R5,R10,R18,R28],[R5,R10,R17,R28],[R5,R10,R16,R28],[R5,R10,R12,R16],[R5,R9,R22,R24],[R5,R9,R20,R26],[R5,R9,R18,R28],[R5,R9,R17,R30],[R5,R9,R16,R30],[R5,R9,R14,R16],[R5,R8,R22,R25],[R5,R8,R22,R24],[R5,R8,R20,R26],[R5,R8,R18,R28],[R5,R8,R18,R20],[R5,R8,R17,R30],[R5,R8,R17,R22],[R5,R8,R16,R30],[R5,R8,R16,R22],[R5,R8,R14,R16],[R5,R6,R8,R16],[R4,R14,R22,R25],[R4,R14,R21,R24],[R4,R14,R20,R25],[R4,R14,R18,R25],[R4,R14,R17,R24],[R4,R14,R16,R25],[R4,R13,R22,R24],[R4,R13,R21,R26],[R4,R13,R20,R26],[R4,R13,R18,R24],[R4,R13,R17,R26],[R4,R13,R16,R26],[R4,R12,R22,R25],[R4,R12,R21,R26],[R4,R12,R18,R25],[R4,R12,R17,R26],[R4,R10,R22,R25],[R4,R10,R21,R24],[R4,R10,R20,R25],[R4,R10,R18,R29],[R4,R10,R18,R25],[R4,R10,R17,R28],[R4,R10,R17,R24],[R4,R10,R16,R29],[R4,R10,R16,R25],[R4,R10,R13,R16],[R4,R9,R22,R24],[R4,R9,R21,R26],[R4,R9,R20,R26],[R4,R9,R18,R28],[R4,R9,R18,R24],[R4,R9,R17,R30],[R4,R9,R17,R26],[R4,R9,R16,R30],[R4,R9,R16,R26],[R4,R9,R14,R16],[R4,R9,R10,R16],[R4,R8,R22,R25],[R4,R8,R21,R26],[R4,R8,R18,R29],[R4,R8,R18,R25],[R4,R8,R18,R21],[R4,R8,R17,R30],[R4,R8,R17,R26],[R4,R8,R17,R22],[R4,R8,R17,R18],[R3,R14,R21,R24],[R3,R14,R20,R25],[R3,R13,R22,R24],[R3,R13,R20,R26],[R3,R12,R22,R25],[R3,R12,R21,R26],[R2,R14,R21,R24],[R2,R14,R20,R25],[R2,R13,R22,R24],[R2,R13,R20,R26],[R2,R13,R20,R24],[R2,R12,R22,R25],[R2,R12,R21,R26],[R2,R12,R21,R24],[R2,R12,R20,R25],[R1,R14,R21,R24],[R1,R14,R20,R25],[R1,R14,R20,R24],[R1,R13,R22,R24],[R1,R13,R20,R26],[R1,R12,R22,R25],[R1,R12,R22,R24],[R1,R12,R21,R26],[R1,R12,R20,R26],[R0,R14,R21,R24],[R0,R14,R20,R25],[R0,R13,R22,R24],[R0,R13,R20,R26],[R0,R12,R22,R25],[R0,R12,R21,R26]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem choicesR4_eq : rowChoices 4 = choicesR4 := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def choicesC4 : List (List W) := [[C15,C23,C25,C26],[C15,C21,C22,C27],[C15,C19,C22,C25],[C15,C19,C21,C26],[C15,C18,C23,C25],[C15,C18,C21,C27],[C15,C18,C21,C25],[C15,C17,C23,C26],[C15,C17,C22,C27],[C15,C17,C22,C26],[C13,C14,C23,C27],[C11,C15,C18,C21],[C11,C15,C17,C22],[C11,C14,C23,C25],[C11,C14,C19,C21],[C11,C14,C18,C21],[C11,C14,C17,C23],[C11,C14,C17,C22],[C11,C13,C23,C26],[C11,C13,C19,C22],[C11,C13,C18,C23],[C11,C13,C18,C21],[C11,C13,C17,C22],[C11,C12,C18,C21],[C11,C12,C17,C22],[C10,C15,C23,C25],[C10,C15,C19,C21],[C10,C15,C17,C23],[C10,C15,C17,C22],[C10,C13,C23,C27],[C10,C13,C23,C25],[C10,C13,C19,C23],[C10,C13,C19,C22],[C10,C13,C19,C21],[C10,C13,C19,C20],[C10,C13,C17,C23],[C10,C13,C17,C22],[C9,C15,C23,C26],[C9,C15,C19,C22],[C9,C15,C18,C23],[C9,C15,C18,C21],[C9,C14,C23,C27],[C9,C14,C23,C26],[C9,C14,C19,C23],[C9,C14,C19,C22],[C9,C14,C19,C21],[C9,C14,C19,C20],[C9,C14,C18,C23],[C9,C14,C18,C21],[C7,C15,C18,C25],[C7,C15,C17,C26],[C7,C14,C21,C27],[C7,C14,C19,C25],[C7,C14,C18,C25],[C7,C14,C17,C27],[C7,C14,C17,C26],[C7,C13,C22,C27],[C7,C13,C19,C26],[C7,C13,C18,C27],[C7,C13,C18,C25],[C7,C13,C17,C26],[C7,C12,C18,C25],[C7,C12,C17,C26],[C7,C11,C22,C25],[C7,C11,C21,C26],[C7,C11,C18,C29],[C7,C11,C18,C25],[C7,C11,C18,C21],[C7,C11,C17,C30],[C7,C11,C17,C26],[C7,C11,C17,C22],[C7,C11,C17,C18],[C7,C11,C14,C17],[C7,C11,C13,C18],[C7,C10,C23,C25],[C7,C10,C22,C25],[C7,C10,C21,C27],[C7,C10,C21,C25],[C7,C10,C20,C25],[C7,C10,C19,C29],[C7,C10,C19,C25],[C7,C10,C19,C21],[C7,C10,C18,C25],[C7,C10,C17,C30],[C7,C10,C17,C29],[C7,C10,C17,C28],[C7,C10,C17,C27],[C7,C10,C17,C26],[C7,C10,C17,C25],[C7,C10,C17,C24],[C7,C10,C17,C23],[C7,C10,C17,C22],[C7,C10,C17,C21],[C7,C10,C17,C20],[C7,C10,C17,C19],[C7,C10,C17,C18],[C7,C10,C16,C25],[C7,C10,C16,C17],[C7,C10,C15,C17],[C7,C10,C14,C17],[C7,C10,C13,C19],[C7,C10,C13,C17],[C7,C10,C12,C17],[C7,C10,C11,C17],[C7,C9,C23,C26],[C7,C9,C22,C27],[C7,C9,C22,C26],[C7,C9,C21,C26],[C7,C9,C20,C26],[C7,C9,C19,C30],[C7,C9,C19,C26],[C7,C9,C19,C22],[C7,C9,C18,C30],[C7,C9,C18,C29],[C7,C9,C18,C28],[C7,C9,C18,C27],[C7,C9,C18,C26],[C7,C9,C18,C25],[C7,C9,C18,C24],[C7,C9,C18,C23],[C7,C9,C18,C22],[C7,C9,C18,C21],[C7,C9,C18,C20],[C7,C9,C18,C19],[C7,C9,C17,C26],[C7,C9,C17,C18],[C7,C9,C16,C26],[C7,C9,C16,C18],[C7,C9,C15,C18],[C7,C9,C14,C19],[C7,C9,C14,C18],[C7,C9,C13,C18],[C7,C9,C12,C18],[C7,C9,C11,C18],[C7,C9,C10,C19],[C7,C9,C10,C18],[C7,C9,C10,C17],[C7,C9,C10,C16],[C7,C8,C18,C25],[C7,C8,C17,C26],[C7,C8,C17,C18],[C7,C8,C10,C17],[C7,C8,C9,C18],[C6,C15,C21,C27],[C6,C15,C19,C25],[C6,C15,C17,C27],[C6,C15,C17,C26],[C6,C13,C23,C27],[C6,C13,C21,C27],[C6,C13,C19,C27],[C6,C13,C19,C26],[C6,C13,C19,C25],[C6,C13,C19,C24],[C6,C13,C17,C27],[C6,C13,C17,C26],[C6,C11,C23,C25],[C6,C11,C21,C27],[C6,C11,C21,C26],[C6,C11,C21,C25],[C6,C11,C21,C24],[C6,C11,C19,C29],[C6,C11,C19,C25],[C6,C11,C19,C21],[C6,C11,C18,C21],[C6,C11,C17,C30],[C6,C11,C17,C29],[C6,C11,C17,C28],[C6,C11,C17,C27],[C6,C11,C17,C26],[C6,C11,C17,C25],[C6,C11,C17,C24],[C6,C11,C17,C23],[C6,C11,C17,C22],[C6,C11,C17,C21],[C6,C11,C17,C20],[C6,C11,C17,C19],[C6,C11,C17,C18],[C6,C11,C16,C21],[C6,C11,C16,C17],[C6,C11,C15,C17],[C6,C11,C14,C17],[C6,C11,C13,C19],[C6,C11,C13,C17],[C6,C11,C12,C17],[C6,C10,C15,C17],[C6,C10,C13,C19],[C6,C10,C13,C17],[C6,C10,C11,C17],[C6,C9,C23,C27],[C6,C9,C23,C26],[C6,C9,C21,C27],[C6,C9,C21,C26],[C6,C9,C19,C30],[C6,C9,C19,C29],[C6,C9,C19,C28],[C6,C9,C19,C27],[C6,C9,C19,C26],[C6,C9,C19,C25],[C6,C9,C19,C24],[C6,C9,C19,C23],[C6,C9,C19,C22],[C6,C9,C19,C21],[C6,C9,C19,C20],[C6,C9,C18,C23],[C6,C9,C18,C21],[C6,C9,C18,C19],[C6,C9,C17,C27],[C6,C9,C17,C26],[C6,C9,C17,C19],[C6,C9,C17,C18],[C6,C9,C16,C19],[C6,C9,C15,C19],[C6,C9,C14,C19],[C6,C9,C13,C19],[C6,C9,C12,C19],[C6,C9,C11,C19],[C6,C9,C11,C17],[C6,C9,C10,C19],[C6,C9,C10,C17],[C6,C8,C13,C19],[C6,C8,C11,C17],[C6,C8,C9,C19],[C6,C7,C11,C17],[C6,C7,C10,C17],[C6,C7,C9,C19],[C6,C7,C9,C18],[C5,C15,C22,C27],[C5,C15,C19,C26],[C5,C15,C18,C27],[C5,C15,C18,C25],[C5,C14,C23,C27],[C5,C14,C22,C27],[C5,C14,C19,C27],[C5,C14,C19,C26],[C5,C14,C19,C25],[C5,C14,C19,C24],[C5,C14,C18,C27],[C5,C14,C18,C25],[C5,C11,C23,C26],[C5,C11,C22,C27],[C5,C11,C22,C26],[C5,C11,C22,C25],[C5,C11,C22,C24],[C5,C11,C19,C30],[C5,C11,C19,C26],[C5,C11,C19,C22],[C5,C11,C18,C30],[C5,C11,C18,C29],[C5,C11,C18,C28],[C5,C11,C18,C27],[C5,C11,C18,C26],[C5,C11,C18,C25],[C5,C11,C18,C24],[C5,C11,C18,C23],[C5,C11,C18,C22],[C5,C11,C18,C21],[C5,C11,C18,C20],[C5,C11,C18,C19],[C5,C11,C17,C22],[C5,C11,C17,C18],[C5,C11,C16,C22],[C5,C11,C16,C18],[C5,C11,C15,C18],[C5,C11,C14,C19],[C5,C11,C14,C18],[C5,C11,C13,C18],[C5,C11,C12,C18],[C5,C10,C23,C27],[C5,C10,C23,C25],[C5,C10,C22,C27],[C5,C10,C22,C25],[C5,C10,C19,C30],[C5,C10,C19,C29],[C5,C10,C19,C28],[C5,C10,C19,C27],[C5,C10,C19,C26],[C5,C10,C19,C25],[C5,C10,C19,C24],[C5,C10,C19,C23],[C5,C10,C19,C22],[C5,C10,C19,C21],[C5,C10,C19,C20],[C5,C10,C18,C27],[C5,C10,C18,C25],[C5,C10,C18,C19],[C5,C10,C17,C23],[C5,C10,C17,C22],[C5,C10,C17,C19],[C5,C10,C17,C18],[C5,C10,C16,C19],[C5,C10,C15,C19],[C5,C10,C14,C19],[C5,C10,C13,C19],[C5,C10,C12,C19],[C5,C10,C11,C19],[C5,C10,C11,C18],[C5,C9,C15,C18],[C5,C9,C14,C19],[C5,C9,C14,C18],[C5,C9,C11,C18],[C5,C9,C10,C19],[C5,C9,C10,C18],[C5,C8,C14,C19],[C5,C8,C11,C18],[C5,C8,C10,C19],[C5,C7,C11,C18],[C5,C7,C10,C19],[C5,C7,C10,C17],[C5,C7,C9,C18],[C5,C6,C11,C19],[C5,C6,C11,C18],[C5,C6,C11,C17],[C5,C6,C11,C16],[C5,C6,C10,C19],[C5,C6,C10,C17],[C5,C6,C9,C19],[C5,C6,C9,C18],[C5,C6,C8,C19],[C4,C11,C18,C21],[C4,C11,C17,C22],[C4,C11,C17,C18],[C4,C10,C13,C19],[C4,C9,C14,C19],[C4,C9,C10,C19],[C4,C7,C10,C17],[C4,C7,C9,C18],[C4,C6,C11,C17],[C4,C6,C9,C19],[C4,C5,C11,C18],[C4,C5,C10,C19],[C3,C15,C22,C25],[C3,C15,C21,C26],[C3,C14,C23,C25],[C3,C14,C22,C25],[C3,C14,C21,C27],[C3,C14,C21,C26],[C3,C14,C21,C25],[C3,C14,C21,C24],[C3,C14,C20,C25],[C3,C13,C23,C26],[C3,C13,C22,C27],[C3,C13,C22,C26],[C3,C13,C22,C25],[C3,C13,C22,C24],[C3,C13,C21,C26],[C3,C13,C20,C26],[C3,C12,C22,C25],[C3,C12,C21,C26],[C3,C7,C10,C17],[C3,C7,C9,C18],[C3,C6,C11,C17],[C3,C6,C10,C17],[C3,C6,C9,C19],[C3,C6,C9,C18],[C3,C6,C9,C17],[C3,C6,C9,C16],[C3,C6,C8,C17],[C3,C5,C11,C18],[C3,C5,C10,C19],[C3,C5,C10,C18],[C3,C5,C10,C17],[C3,C5,C10,C16],[C3,C5,C9,C18],[C3,C5,C8,C18],[C3,C4,C10,C17],[C3,C4,C9,C18],[C2,C15,C23,C25],[C2,C15,C21,C27],[C2,C15,C21,C25],[C2,C13,C23,C27],[C2,C13,C23,C25],[C2,C13,C21,C27],[C2,C13,C21,C25],[C2,C7,C11,C17],[C2,C7,C10,C17],[C2,C7,C9,C19],[C2,C7,C9,C18],[C2,C7,C9,C17],[C2,C7,C9,C16],[C2,C7,C8,C17],[C2,C6,C11,C17],[C2,C6,C9,C19],[C2,C6,C9,C17],[C2,C5,C11,C19],[C2,C5,C11,C18],[C2,C5,C11,C17],[C2,C5,C11,C16],[C2,C5,C10,C19],[C2,C5,C10,C17],[C2,C5,C9,C19],[C2,C5,C9,C18],[C2,C5,C9,C17],[C2,C5,C9,C16],[C2,C5,C8,C19],[C2,C5,C8,C17],[C2,C4,C11,C17],[C2,C4,C9,C19],[C2,C4,C9,C17],[C1,C15,C23,C26],[C1,C15,C22,C27],[C1,C15,C22,C26],[C1,C14,C23,C27],[C1,C14,C23,C26],[C1,C14,C22,C27],[C1,C14,C22,C26],[C1,C7,C11,C18],[C1,C7,C10,C19],[C1,C7,C10,C18],[C1,C7,C10,C17],[C1,C7,C10,C16],[C1,C7,C9,C18],[C1,C7,C8,C18],[C1,C6,C11,C19],[C1,C6,C11,C18],[C1,C6,C11,C17],[C1,C6,C11,C16],[C1,C6,C10,C19],[C1,C6,C10,C18],[C1,C6,C10,C17],[C1,C6,C10,C16],[C1,C6,C9,C19],[C1,C6,C9,C18],[C1,C6,C8,C19],[C1,C6,C8,C18],[C1,C5,C11,C18],[C1,C5,C10,C19],[C1,C5,C10,C18],[C1,C4,C11,C18],[C1,C4,C10,C19],[C1,C4,C10,C18]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem choicesC4_eq : colChoices 4 = choicesC4 := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def roots : List (List W) := (choicesR3.flatMap (fun rs => (choicesC3 ++ choicesC4).map (rs ++ ·))) ++ (choicesR4.flatMap (fun rs => choicesC3.map (rs ++ ·)))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem roots_dead : roots.all (fun ws => !nopt 6 (ws.map BitVec.toNat)) = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cuts_mono {xs ys : List W} (hsub : ∀ x ∈ xs, x ∈ ys)
    (hc : cuts xs = -1) : cuts ys = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hb : (cuts xs).getLsbD i = true := by
    rw [hc]
    change (BitVec.allOnes 154).getLsbD i = true
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_allOnes]
  obtain ⟨w,hw,hd⟩ := (cuts_spec xs ⟨i,hi⟩).mp hb
  have hb' := (cuts_spec ys ⟨i,hi⟩).mpr ⟨w,hsub w hw,hd⟩
  change (cuts ys)[i] = (BitVec.allOnes 154)[i]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hi] using hb'

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem root_coverage {rs cs : List W} (hr : rs.Sublist bankR) (hc : cs.Sublist bankC)
    (hsz : (rs ++ cs).length ≤ 7) (hcut : cuts (rs ++ cs) = -1) : rs ++ cs ∈ roots := by
  have hro : rowOK rs = true := by
    have hf : cuts (rs ++ bankC) = -1 := cuts_mono (by
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_left _ hw
      · exact List.mem_append_right _ (hc.subset hw)) hcut
    unfold rowOK
    rw [← ncuts_append, ← List.map_append, ncuts_map, hf, negOne60]
    exact Nat.beq_refl _
  have hco : colOK cs = true := by
    have hf : cuts (bankR ++ cs) = -1 := cuts_mono (by
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_left _ (hr.subset hw)
      · exact List.mem_append_right _ hw) hcut
    unfold colOK
    rw [← ncuts_append, ← List.map_append, ncuts_map, hf, negOne60]
    exact Nat.beq_refl _
  have hrm : rs ∈ rowChoices rs.length := List.mem_filter.mpr ⟨List.mem_sublistsLen.mpr ⟨hr,rfl⟩,hro⟩
  have hcm : cs ∈ colChoices cs.length := List.mem_filter.mpr ⟨List.mem_sublistsLen.mpr ⟨hc,rfl⟩,hco⟩
  have hrmin : 3 ≤ rs.length := by
    by_contra h
    have hh : rs.length = 0 ∨ rs.length = 1 ∨ rs.length = 2 := by omega
    rcases hh with h | h | h <;>
      simp only [h, choicesR0_eq, choicesR1_eq, choicesR2_eq, choicesR0, choicesR1, choicesR2,
        List.not_mem_nil] at hrm
  have hcmin : 3 ≤ cs.length := by
    by_contra h
    have hh : cs.length = 0 ∨ cs.length = 1 ∨ cs.length = 2 := by omega
    rcases hh with h | h | h <;>
      simp only [h, choicesC0_eq, choicesC1_eq, choicesC2_eq, choicesC0, choicesC1, choicesC2,
        List.not_mem_nil] at hcm
  have cases : (rs.length = 3 ∧ (cs.length = 3 ∨ cs.length = 4)) ∨
      (rs.length = 4 ∧ cs.length = 3) := by simp only [List.length_append] at hsz; omega
  rcases cases with ⟨hr3,hc34⟩ | ⟨hr4,hc3⟩
  · apply List.mem_append_left
    apply List.mem_flatMap.mpr
    rw [hr3,choicesR3_eq] at hrm
    refine ⟨rs,hrm,List.mem_map.mpr ⟨cs,?_,rfl⟩⟩
    rcases hc34 with hc3 | hc4
    · rw [hc3,choicesC3_eq] at hcm
      exact List.mem_append_left _ hcm
    · rw [hc4,choicesC4_eq] at hcm
      exact List.mem_append_right _ hcm
  · apply List.mem_append_right
    apply List.mem_flatMap.mpr
    rw [hr4,choicesR4_eq] at hrm
    rw [hc3,choicesC3_eq] at hcm
    exact ⟨rs,hrm,List.mem_map.mpr ⟨cs,hcm,rfl⟩⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem no_build : ¬ build basicOps target 6 inputs.toFinset := by
  intro hb
  classical
  obtain ⟨s,hs,hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have heq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : inputs.Nodup := by decide +kernel
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps target 6 ws.toFinset := heq.symm ▸ hl
  have hsz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at hsz
  have hcut := cuts_full rfl hl2
  have hsplit : ws = bankR.filter (· ∈ s) ++ bankC.filter (· ∈ s) := by
    simp only [ws,inputs,List.filter_append,bankR_eq,bankC_eq]
  have hm : ws ∈ roots := by
    rw [hsplit] at hsz hcut ⊢
    exact root_coverage List.filter_sublist List.filter_sublist hsz hcut
  have hd := List.all_eq_true.mp roots_dead ws hm
  have ht := nopt_complete rfl 6 ws hnd2 hl2
  rw [ht] at hd
  contradiction

end PEqualNP.Outside.L_meta_61275

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_61275 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 29080641 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro h
  obtain ⟨gs, hlen, ht⟩ := h
  change PEqualNP.Outside.L_meta_61275.table ∈ gs.foldl PEqualNP.Outside.L_meta_61275.sStep PEqualNP.Outside.L_meta_61275.base at ht
  have hb := PEqualNP.Outside.L_meta_61275.compile_sets gs _ _ (fun s hs => PEqualNP.Outside.L_meta_61275.encode_base hs) _ ht
  rw [PEqualNP.Outside.L_meta_61275.encode_table] at hb
  exact PEqualNP.Outside.L_meta_61275.no_build (PEqualNP.Outside.L_meta_61275.build_le hlen hb)
