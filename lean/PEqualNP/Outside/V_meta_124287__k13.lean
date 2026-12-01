import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124287__k13_aux

namespace KnownLower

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

abbrev W := BitVec 128
def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 64 := x.setWidth 64 &&& ~~~((x >>> 64).setWidth 64)
def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0
def target : W := (0 : BitVec 64) ++ (-1 : BitVec 64)

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 64) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (64 + i.val) = false

theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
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

theorem sep_spec (a : W) (i : Fin 64) : (sep a).getLsbD i.val = true ↔ differs i a := by
  have hi : i.val < 64 := i.isLt
  simp [sep, differs, hi, Nat.add_comm]

theorem cuts_spec (ws : List W) (i : Fin 64) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih, sep_spec]
    simp

theorem cuts_full {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by subst hg; unfold differs; decide +kernel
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

noncomputable section Fast

def M60 : ℕ := 0xffffffffffffffff
def P60 : ℕ := 0x10000000000000000

def nsep (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 64) P60))

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq w M60) (fun _ _ _ => false) t) ws

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x

def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M60)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (one0 next base pre mid post (Nat.land a b))
    (one0 next base pre mid post (Nat.lor a b))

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

def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (oneG next extra a b sa sb base pre mid post (Nat.land a b))
    (oneG next extra a b sa sb base pre mid post (Nat.lor a b))

def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut

def outerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (ws pre : List ℕ)
    (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep a))) true
        (innerAux P a (nsep a) pre preCut rest [] 0))
    ws pre preCut

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (outerAux (pairG next (Nat.sub (Nat.succ (Nat.succ k1)) (len ws))) ws [] 0)
      (outerAux (pair0 next) ws [] 0) (Nat.beq (len ws) (Nat.succ (Nat.succ k1))))
    true (nisGoal ws)

def nopt (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => stepF k1 ih ws) k ws

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep x)) 0

def baseOf (pre mid post : List ℕ) : ℕ := Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post)

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ :=
  [Nat.land a b, Nat.lor a b]

abbrev Split := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List Split
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List Split
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kids0 (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []

def kidsG (extra a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  (if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true then [ins w (ins a r)] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true then [ins w (ins b r)] else []) ++
   (if Nat.ble 2 extra = true then [ins w (ins a (ins b r))] else [])))

def kidsPair0 (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap (kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsPairG (extra : ℕ) (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsG extra t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
      (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  if Nat.beq (len ws) (Nat.succ (Nat.succ k1)) = true then (outerS ws []).flatMap kidsPair0
  else (outerS ws []).flatMap (kidsPairG (Nat.sub (Nat.succ (Nat.succ k1)) (len ws)))

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]
    simp

theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call
  cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem one0_eq (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    one0 next base pre mid post w = (kids0 base (rOf pre mid post) w).any next := by
  unfold one0 kids0 rOf
  rw [brec]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c
  cases c <;> simp [frc_eq, revK_eq, insK_eq, call_eq]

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

theorem pair0_eq (next : List ℕ → Bool) (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pair0 next a b sa sb base pre mid post =
      ((opsN a b).flatMap (kids0 base (rOf pre mid post))).any next := by
  unfold pair0 opsN
  simp only [orB_eq, one0_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN
  simp only [orB_eq, oneG_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : Split) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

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

theorem HP_pair0 (next : List ℕ → Bool) :
    HP (pair0 next) = fun t => (kidsPair0 t).any next := by
  funext t
  simp only [HP, pair0_eq, kidsPair0]

theorem HP_pairG (next : List ℕ → Bool) (extra : ℕ) :
    HP (pairG next extra) = fun t => (kidsPairG extra t).any next := by
  funext t
  simp only [HP, pairG_eq, kidsPairG]

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = (nisGoal ws || (kidsL k1 ws).any next) := by
  have z : (0 : ℕ) = cutR [] := rfl
  unfold stepF kidsL
  rw [brec, brec, z, outerAux_eq, outerAux_eq, HP_pair0, HP_pairG]
  cases nisGoal ws
  · cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;> simp [List.any_flatMap]
  · simp

theorem nopt_zero (ws : List ℕ) : nopt 0 ws = nisGoal ws := rfl

theorem nopt_succ (k : ℕ) (ws : List ℕ) :
    nopt (k + 1) ws = (nisGoal ws || (kidsL k ws).any (nopt k)) := by
  rw [← stepF_eq]
  rfl

end Fast

noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOne60 : (-1 : BitVec 64).toNat = M60 := by decide

theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight]
  rfl

theorem ncuts_cons (w : ℕ) (ws : List ℕ) : ncuts (w :: ws) = Nat.lor (nsep w) (ncuts ws) := rfl

theorem cuts_cons (a : W) (l : List W) : cuts (a :: l) = sep a ||| cuts l := rfl

theorem ncuts_map (l : List W) : ncuts (l.map BitVec.toNat) = (cuts l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cuts_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (l1 l2 : List ℕ) : ncuts (l1 ++ l2) = Nat.lor (ncuts l1) (ncuts l2) := by
  induction l1 with
  | nil =>
    have e : ncuts ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (l : List ℕ) : cutR l = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR (a :: l) = Nat.lor (cutR l) (nsep a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (l : List ℕ) : ncuts l.reverse = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts [a] = nsep a ||| 0 := rfl
    have e2 : ncuts (a :: l) = nsep a ||| ncuts l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts l ||| (nsep a ||| 0)) = (nsep a ||| ncuts l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOf_map (xs ys zs : List W) :
    baseOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cuts (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOf
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem opsN_map (a b : W) : opsN a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [opsN, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or]
  rfl

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]
    rfl

def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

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

theorem nisGoal_goal {g : W} (hg : g = target) : nisGoal [g.toNat] = true := by
  subst hg
  decide +kernel

theorem mem_kids0 {base w : ℕ} {r : List ℕ} (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kids0 base r w := by
  unfold kids0
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG1 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_left _ ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG2 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true) :
    ins w (ins a r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG3 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true) :
    ins w (ins b r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG4 {extra a b sa sb base w : ℕ} {r : List ℕ} (h : Nat.ble 2 extra = true) :
    ins w (ins a (ins b r)) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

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

theorem guard1 {z : W} {r : List W} (h : cuts (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep z.toNat) (cuts r).toNat) M60 = true := by
  rw [cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOne60] at e
  exact beq_of_eq e

theorem guard2 {z a : W} {r : List W} (h : cuts (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep z.toNat) (cuts r).toNat) (nsep a.toNat)) M60 = true := by
  rw [cuts_cons, cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOne60] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep z.toNat ||| (cuts r).toNat ||| nsep a.toNat) =
    (nsep z.toNat ||| (nsep a.toNat ||| (cuts r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cuts r).toNat]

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

def rootsN (n : ℕ) (insN : List ℕ) : List (List ℕ) :=
  insN.sublists.filter (fun ws => Nat.ble ws.length (n + 1) && Nat.beq (ncuts ws) M60)

def allKids (m : ℕ) (insN : List ℕ) : List (List ℕ) := (rootsN (m + 1) insN).flatMap (kidsL m)

def isort (l : List ℕ) : List ℕ := l.foldr ins []

def sortK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih (fun s => frc x (fun x2 => insK x2 s k))) l k

theorem sortK_eq (l : List ℕ) : ∀ k : List ℕ → Bool, sortK l k = k (isort l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : sortK (x :: xs) k = sortK xs (fun s => frc x (fun x2 => insK x2 s k)) := rfl
    rw [e, ih, frc_eq, insK_eq]
    rfl

def isortW (l : List W) : List W := l.foldr insW []

theorem isortW_map (l : List W) :
    (isortW l).map BitVec.toNat = isort (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e1 : isortW (x :: xs) = insW x (isortW xs) := rfl
    have e2 : isort (x.toNat :: xs.map BitVec.toNat) =
        ins x.toNat (isort (xs.map BitVec.toNat)) := rfl
    rw [List.map_cons, e1, e2, insW_map, ih]

theorem isortW_perm (l : List W) : (isortW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insW_perm x (isortW xs)).trans (ih.cons x)

def dead (m : ℕ) (c : List ℕ) : Bool := sortK c (fun c2 => Bool.rec true false (nopt m c2))

theorem dead_eq (m : ℕ) (c : List ℕ) : dead m c = !nopt m (isort c) := by
  unfold dead
  rw [sortK_eq, brec]
  cases nopt m (isort c) <;> rfl

theorem refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKids m (inputs.map BitVec.toNat)).all (dead m) = true) :
    ∀ t, t = target → build basicOps t (m + 1) inputs.toFinset → False := by
  intro g hg hb
  classical
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps g (m + 1) ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at sz
  have hroot : ws.map BitVec.toNat ∈ rootsN (m + 1) (inputs.map BitVec.toNat) := by
    unfold rootsN
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr ((List.filter_sublist).map _), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply Nat.ble_eq_true_of_le
      rw [List.length_map]
      exact sz
    · rw [ncuts_map, cuts_full hg hl2, negOne60]
      exact Nat.beq_refl _
  rcases child_exists hg hnd2 hl2 with e | ⟨cW, hcn, _, hcl, hmem⟩
  · have h1 := List.all_eq_true.mp h0 _ hroot
    rw [e] at h1
    have h2 := nisGoal_goal hg
    simp only [List.map_cons, List.map_nil, h2] at h1
    exact absurd h1 (by decide)
  · have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem⟩)
    have hp := isortW_perm cW
    have e : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hp
    have run := nopt_complete hg m (isortW cW) (hp.nodup_iff.mpr hcn) (e ▸ hcl)
    rw [isortW_map] at run
    rw [dead_eq, run] at hd
    exact absurd hd (by decide)

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]
    exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_first {α : Type} (p : α → Bool) (l : List α) (n : ℕ)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  have e : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_next {α : Type} (p : α → Bool) (l : List α) (i n j : ℕ) (hj : i + n = j)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop j).all p = true) :
    (l.drop i).all p = true := by
  subst hj
  exact all_chunk p l i n h1 h2

end Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = BitVec.allOnes 128 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem or_all (x : W) : x ||| BitVec.allOnes 128 = BitVec.allOnes 128 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.or_true]

theorem all_or (x : W) : BitVec.allOnes 128 ||| x = BitVec.allOnes 128 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.true_or]

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]
    exact .inl (.inl rfl)
  · rw [BitVec.allOnes_and]
    exact .inl hy
  rcases hy with rfl | rfl | hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]
    exact .inl (.inl rfl)
  · rw [BitVec.and_allOnes]
    exact .inl (.inr (.inr ha))
  by_cases h : x = y
  · subst h
    rw [BitVec.and_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x &&& y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]
    exact .inl hy
  · rw [all_or]
    exact .inl (.inr (.inl rfl))
  rcases hy with rfl | rfl | hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]
    exact .inl (.inr (.inr ha))
  · rw [or_all]
    exact .inl (.inr (.inl rfl))
  by_cases h : x = y
  · subst h
    rw [BitVec.or_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x ||| y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

def bit (k : Fin 128) (z : W) : Bool := z[k.val]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 128) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem bit_zero (k : Fin 128) : (0 : W)[k.val] = false := by
  change (0#128)[k.val] = false
  simp

theorem bit_ones (k : Fin 128) : (BitVec.allOnes 128)[k.val] = true := by
  rw [BitVec.getElem_allOnes]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (BitVec.allOnes 128)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 128) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq, Bool.and_true,
      Bool.or_false, bit, BitVec.getElem_and, BitVec.getElem_or, bit_zero k, bit_ones k]

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) : reachable av (action w g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;> simp only [action, List.map_nil, List.map_cons,
    List.foldr_nil, List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& BitVec.allOnes 128 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k target) :
    build basicOps target gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = target := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ones | mem
    · exact False.elim ((by decide : target ≠ 0) zero)
    · exact False.elim ((by decide : target ≠ BitVec.allOnes 128) ones)
    · exact mem
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false =
        bit k target := by
      intro k
      simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    change build basicOps target (gs.length + 1) av
    rcases gate_reach w av hw g (hg g (by simp)) with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a, ha, b, hb, ne, new, op,
        cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩

def inputs : List W := [0x303030303030303000000000000ffff, 0xc0c0c0c0c0c0c0c00000000ffff0000, 0x30303030303030300000ffff00000000, 0xc0c0c0c0c0c0c0c0ffff000000000000, 0x40404040404040400ff00ff000000ff, 0x1919191919191919ff00000000000000, 0x42424242424242420000ff0000ff0000, 0xa0a0a0a0a0a0a0a000000000ff00ff00]

def cellU : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3]

def cellV : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 1, 3, 2, 3, 1, 2, 0, 1, 1, 3, 2, 3, 1, 2, 0, 1, 1, 3, 2, 3, 1, 2, 0, 1, 1, 3, 2, 3, 1, 2, 0, 1, 1, 3, 2, 3, 1, 2, 0, 1, 1, 3, 2, 3, 1, 2, 0, 1, 1, 3, 2, 3, 1, 2, 0, 1, 1, 3, 2, 3]

def uOf (k : Fin 128) : Fin 4 := Fin.ofNat 4 (cellU.getD k.val 0)

def vOf (k : Fin 128) : Fin 4 := Fin.ofNat 4 (cellV.getD k.val 0)

def graph (u : Fin 4) (v : Fin 4) : Bool := (13769 : ℕ).testBit (4 * u.val + v.val)

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 128,
    inputs.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 128, graph (uOf k) (vOf k) = bit k target := by
  decide +kernel

theorem no_rep (s : ℕ) (impossible : build basicOps target s inputs.toFinset → False) :
    ¬ PEqualNP.Represents.RepSizeAtMost graph s := by
  rintro ⟨C, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ C.gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hmono g hgm
    exact ⟨by simpa using hop, hlen⟩
  have he : ∀ k : Fin 128,
      (C.gates.foldl step (inputs.map (bit k))).getD C.output false = bit k target := by
    intro k
    have h := hrep (uOf k) (vOf k)
    rw [← sample_inputs k, sample_target k] at h
    exact h
  have run := compile C.gates C.output hg inputs inputs.toFinset
    (fun u hu => .inr (.inr (List.mem_toFinset.mpr hu))) he
  have lift : ∀ {a b : ℕ}, a ≤ b → build basicOps target a inputs.toFinset →
      build basicOps target b inputs.toFinset := by
    intro a b h hr
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible (lift hsize run)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem roots_ok :
    (rootsN (8 + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0 :
    ((allKids 8 (inputs.map BitVec.toNat)).take 8).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 8).take 5).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 13).take 13).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_3 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 26).take 4).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 30).take 11).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 41).take 5).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 46).take 8).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 54).take 10).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8 :
    ((allKids 8 (inputs.map BitVec.toNat)).drop 64).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem kids_ok : (allKids 8 (inputs.map BitVec.toNat)).all (dead 8) = true :=
  all_first (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 8 part_0 (all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 8 5 13 rfl part_1 (all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 13 13 26 rfl part_2 (all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 26 4 30 rfl part_3 (all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 30 11 41 rfl part_4 (all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 41 5 46 rfl part_5 (all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 46 8 54 rfl part_6 (all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 54 10 64 rfl part_7 (part_8))))))))

theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 9 :=
  no_rep 9 (refute 8 inputs (by decide) roots_ok kids_ok target rfl)

end KnownLower

namespace Minor

namespace Erase
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def readRef (w : List Bool) : Option Nat → Bool
  | none => false
  | some i => w.getD i false

private def reduce : GateOp → List (Option Nat) → Sum (Option Nat) Gate
  | .and, [] => .inr ⟨.and, []⟩
  | .and, [some x] => .inl (some x)
  | .and, [some x, some y] => .inr ⟨.and, [x,y]⟩
  | .or, [some x, some y] => .inr ⟨.or, [x,y]⟩
  | .or, [some x] | .or, [some x, none] | .or, [none, some x] => .inl (some x)
  | _, _ => .inl none

private theorem reduce_spec (op : GateOp) (r : List (Option Nat)) (w : List Bool)
    (kind : op = .and ∨ op = .or) (small : r.length ≤ 2) :
    match reduce op r with
    | .inl a => readRef w a = op.eval (r.map (readRef w)) ∧ ∀ i, a = some i → some i ∈ r
    | .inr g => g.op = op ∧ g.inputs.length ≤ 2 ∧ (∀ i ∈ g.inputs, some i ∈ r) ∧
        none ∉ r ∧ g.op.eval (g.inputs.map (fun i => w.getD i false)) = op.eval (r.map (readRef w)) := by
  rcases kind with rfl|rfl <;>
    rcases r with _|⟨a,_|⟨b,_|⟨c,tail⟩⟩⟩
  all_goals simp only [List.length_cons,List.length_nil] at small
  all_goals try omega
  all_goals try cases a
  all_goals try cases b
  all_goals simp [reduce, readRef, GateOp.eval, or_comm]

private def State := List Gate × List (Option Nat)

private def step (m : Nat) (s : State) (g : Gate) : State :=
  let r := g.inputs.map (fun i => s.2.getD i none)
  match reduce g.op r with
  | .inl a => (s.1, s.2 ++ [a])
  | .inr h => (s.1 ++ [h], s.2 ++ [some (m + s.1.length)])

private def init (n m : Nat) : State :=
  ([], (List.range n).map some ++ [none] ++ (List.range m).map (fun i => some (n+i)))

private def run (s : List Gate) (xs : List Bool) : List Bool := (Circuit.mk s 0).wires xs

private theorem run_snoc (s : List Gate) (g : Gate) (xs : List Bool) :
    run (s ++ [g]) xs = run s xs ++ [g.op.eval (g.inputs.map (fun i => (run s xs).getD i false))] := by
  simp [run, Circuit.wires, List.foldl_append]

private theorem run_length (s : List Gate) (xs : List Bool) : (run s xs).length=xs.length+s.length := by
  induction s using List.reverseRecOn with
  | nil => simp [run, Circuit.wires]
  | append_singleton s g ih => simp [run_snoc, ih, Nat.add_assoc]

private theorem getD_map_ref (r : List (Option Nat)) (w : List Bool) (i : Nat) :
    (r.map (readRef w)).getD i false = readRef w (r.getD i none) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r[i]? <;> rfl

private theorem read_before_append (w : List Bool) (b : Bool) (a : Option Nat)
    (below : ∀ i, a=some i → i<w.length) : readRef (w++[b]) a=readRef w a := by
  cases a with
  | none => rfl
  | some i =>
    simp only [readRef, List.getD_eq_getElem?_getD, List.getElem?_append_left (below i rfl)]

private def WireBound (m : Nat) (s : State) : Prop :=
  ∀ a ∈ s.2, ∀ i, a = some i → i < m+s.1.length

private def GateBound (s : State) : Prop :=
  ∀ g∈s.1, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2

private theorem bound_input (m : Nat) (s : State) (bound : WireBound m s)
    (j i : Nat) (same : s.2.getD j none = some i) : i < m + s.1.length := by
  have below : j < s.2.length := by
    by_contra not
    rw [List.getD_eq_default _ _ (by omega)] at same
    cases same
  exact bound _ (by simpa only [List.getD_eq_getElem _ _ below] using List.getElem_mem (l:=s.2) below) i same

private theorem step_spec (m : Nat) (s : State) (g : Gate) (xs : List Bool) (hx : xs.length=m)
    (bounded : WireBound m s) (normal : GateBound s) (kind : g.op=.and ∨ g.op=.or) (small : g.inputs.length≤2) :
    WireBound m (step m s g) ∧ GateBound (step m s g) ∧
    s.1.length ≤ (step m s g).1.length ∧ (step m s g).1.length ≤ s.1.length + 1 ∧
    (none ∈ g.inputs.map (fun i=>s.2.getD i none) → (step m s g).1.length=s.1.length) ∧
    (step m s g).2.map (readRef (run (step m s g).1 xs)) =
      (s.2.map (readRef (run s.1 xs))) ++
        [g.op.eval (g.inputs.map (fun i => (s.2.map (readRef (run s.1 xs))).getD i false))] := by
  let r := g.inputs.map (fun i=>s.2.getD i none)
  let w := run s.1 xs
  have spec := reduce_spec g.op r w kind (by simpa [r] using small)
  have rhs : g.op.eval (g.inputs.map (fun i => (s.2.map (readRef w)).getD i false)) =
      g.op.eval (r.map (readRef w)) := by
    simp only [r, List.map_map, Function.comp_def, getD_map_ref]
  have rBelow (i : Nat) (mem : some i ∈ r) : i < m + s.1.length := by
    obtain ⟨j,_,same⟩ := List.mem_map.mp mem
    exact bound_input m s bounded j i same
  cases h : reduce g.op r with
  | inl a =>
    change reduce g.op r = .inl a at h
    rw [h] at spec
    change (readRef w a = g.op.eval (r.map (readRef w))) ∧ (∀ i,a=some i → some i∈r) at spec
    have byStep : step m s g=(s.1,s.2++[a]) := by unfold step; change (match reduce g.op r with | .inl a => _ | .inr k => _) = _; rw [h]
    rw [byStep]
    refine ⟨?_,normal,le_rfl,Nat.le_succ _,fun _=>rfl,?_⟩
    · intro b bm i same
      rcases List.mem_append.mp bm with old|new
      · exact bounded b old i same
      · have ba : b=a := by simpa using new
        exact rBelow i (spec.2 i (ba.symm ▸ same))
    · simp only [List.map_append,List.map_cons,List.map_nil]
      rw [rhs, spec.1]
  | inr k =>
    rw [h] at spec
    change k.op=g.op ∧ k.inputs.length≤2 ∧ (∀ i∈k.inputs,some i∈r) ∧ none∉r ∧
      k.op.eval (k.inputs.map (fun i=>w.getD i false))=g.op.eval (r.map (readRef w)) at spec
    have byStep : step m s g=(s.1++[k],s.2++[some (m+s.1.length)]) := by unfold step; change (match reduce g.op r with | .inl a => _ | .inr k => _) = _; rw [h]
    rw [byStep]
    simp only [List.length_append,List.length_singleton]
    refine ⟨?_,?_,by omega,by omega,fun mem=>False.elim (spec.2.2.2.1 mem),?_⟩
    · intro a am i same
      change i < m + (s.1++[k]).length
      simp only [List.length_append,List.length_singleton]
      rcases List.mem_append.mp am with old|new
      · have lt := bounded a old i same
        omega
      · simp at new
        rw [new] at same
        injection same with eq
        omega
    · intro l lm
      rcases List.mem_append.mp lm with old|new
      · exact normal l old
      · have lk : l=k := by simpa using new
        exact lk.symm ▸ ⟨spec.1.symm ▸ kind,spec.2.1⟩
    · let b := k.op.eval (k.inputs.map (fun i=>w.getD i false))
      have len : w.length=m+s.1.length := by simp [w, run_length, hx]
      have newW : run (s.1++[k]) xs = w++[b] := run_snoc s.1 k xs
      rw [newW]
      simp only [List.map_append,List.map_cons,List.map_nil]
      have older : s.2.map (readRef (w++[b])) = s.2.map (readRef w) := by
        apply List.map_congr_left
        intro a am
        exact read_before_append w b a (fun i ai=>by rw [len]; exact bounded a am i ai)
      have last : readRef (w++[b]) (some (m+s.1.length)) = b := by
        rw [readRef, ←len, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        simp
      rw [older,last,rhs]
      exact congrArg (fun t => s.2.map (readRef w) ++ [t]) spec.2.2.2.2

private theorem step_ref_prefix (m : Nat) (s : State) (g : Gate) :
    s.2 <+: (step m s g).2 := by
  cases h : reduce g.op (g.inputs.map (fun i=>s.2.getD i none)) <;>
    simp only [step,h] <;> exact List.prefix_append _ _

private theorem ref_prefix_getD {r t : List (Option Nat)} (hpre : r <+: t) (p : Nat)
    (hp : p < r.length) : t.getD p none = r.getD p none := by
  obtain ⟨suffix,rfl⟩ := hpre
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hp]

private def oldStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i=>w.getD i false))]

private theorem process_spec (m p : Nat) (gs : List Gate) (s : State) (xs : List Bool)
    (hx : xs.length=m) (bounded : WireBound m s) (normal : GateBound s)
    (primary : p < s.2.length) (missing : s.2.getD p none=none)
    (legal : ∀g∈gs, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2) :
    let t := gs.foldl (step m) s
    WireBound m t ∧ GateBound t ∧ t.1.length ≤ s.1.length+gs.length ∧
      ((∃g∈gs,p∈g.inputs) → t.1.length+1 ≤ s.1.length+gs.length) ∧
      t.2.map (readRef (run t.1 xs)) = gs.foldl oldStep (s.2.map (readRef (run s.1 xs))) := by
  induction gs generalizing s with
  | nil => simp [bounded,normal]
  | cons g gs ih =>
    have head := legal g (by simp)
    obtain ⟨bnd,norm,_,size,drop,sem⟩ := step_spec m s g xs hx bounded normal head.1 head.2
    let u := step m s g
    have hpre : s.2 <+: u.2 := step_ref_prefix m s g
    have prime : p < u.2.length := lt_of_lt_of_le primary hpre.length_le
    have miss' : u.2.getD p none=none := (ref_prefix_getD hpre p primary).trans missing
    obtain ⟨finB,finN,cap,saved,finalSem⟩ := ih u bnd norm prime miss'
      (fun g' gm=>legal g' (List.mem_cons_of_mem _ gm))
    let t := gs.foldl (step m) u
    change WireBound m t ∧ GateBound t ∧ t.1.length ≤ s.1.length+(g::gs).length ∧
      ((∃g'∈g::gs,p∈g'.inputs) → t.1.length+1 ≤ s.1.length+(g::gs).length) ∧ _
    change t.1.length ≤ u.1.length+gs.length at cap
    change u.1.length ≤ s.1.length+1 at size
    refine ⟨finB,finN,by simp only [List.length_cons];omega,?_,?_⟩
    · rintro ⟨v,vm,use⟩
      simp only [List.length_cons]
      rcases List.mem_cons.mp vm with rfl|tail
      · have erased : u.1.length=s.1.length := drop (List.mem_map.mpr ⟨p,use,missing⟩)
        omega
      · have cut : t.1.length+1 ≤ u.1.length+gs.length := saved ⟨v,tail,use⟩
        omega
    · change t.2.map (readRef (run t.1 xs)) = gs.foldl oldStep (oldStep _ g)
      rw [finalSem,show u.2.map (readRef (run u.1 xs))=oldStep (s.2.map (readRef (run s.1 xs))) g from sem]

private theorem init_bounds (n m : Nat) : WireBound (n+m) (init n m) := by
  intro a am i eq
  change a ∈ ((List.range n).map some ++ [none]) ++ (List.range m).map (fun i=>some (n+i)) at am
  rcases List.mem_append.mp am with prev|right
  · rcases List.mem_append.mp prev with left|middle
    · obtain ⟨j,jm,js⟩ := List.mem_map.mp left
      have hj := List.mem_range.mp jm
      have e : j=i := Option.some.inj (js.trans eq)
      change i < n+m+0
      omega
    · have emp : a=none := List.mem_singleton.mp middle
      rw [emp] at eq
      cases eq
  · obtain ⟨j,jm,js⟩ := List.mem_map.mp right
    have hj := List.mem_range.mp jm
    have e : n+j=i := Option.some.inj (js.trans eq)
    change i < n+m+0
    omega

private theorem init_getD_none (n m : Nat) : (init n m).2.getD n none=none := by
  unfold init
  change (((List.range n).map some ++ [none]) ++ (List.range m).map (fun i=>some (n+i))).getD n none=none
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp),List.getElem?_append_right (by simp)]
  simp

private theorem init_sem (n m : Nat) (xs : List Bool) (hx : xs.length=n+m) :
    (init n m).2.map (readRef (run (init n m).1 xs)) = xs.take n ++ [false] ++ xs.drop n := by
  have left : (List.range n).map (fun i=>xs.getD i false)=xs.take n := by
    apply List.ext_getElem
    · simp [List.length_take, hx]
    · intro i il ir
      rw [List.getElem_map,List.getElem_range,List.getElem_take]
      exact List.getD_eq_getElem _ _ (by simp at il; omega)
  have right : (List.range m).map (fun i=>xs.getD (n+i) false)=xs.drop n := by
    apply List.ext_getElem
    · simp [hx]
    · intro i il ir
      rw [List.getElem_map,List.getElem_range,List.getElem_drop]
      have hi : i < m := by simpa using il
      rw [List.getD_eq_getElem _ _ (by omega)]
  change (((List.range n).map some ++ [none]) ++ (List.range m).map (fun i=>some (n+i))).map
    (readRef xs) = _
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,readRef,left,right]

private theorem inserted_agree (n m : Nat) (xs : List Bool) (hx : xs.length=n+m) :
    ∀ i, i≠n → (xs.take n++[true]++xs.drop n).getD i false =
      (xs.take n++[false]++xs.drop n).getD i false := by
  intro i different
  have takeLen : (xs.take n).length=n := by simp [List.length_take,hx]
  simp only [List.getD_eq_getElem?_getD]
  by_cases lt : i<n
  · have pre : i<(xs.take n).length := by omega
    rw [List.getElem?_append_left (by simp [takeLen]; omega),List.getElem?_append_left pre,
      List.getElem?_append_left (by simp [takeLen]; omega),List.getElem?_append_left pre]
  · have ge : n + 1 ≤ i := by omega
    rw [List.getElem?_append_right (by simpa [takeLen]),List.getElem?_append_right (by simpa [takeLen])]
    simp [takeLen]

private theorem append_agree (p : Nat) (w v : List Bool) (size : w.length=v.length)
    (agree : ∀ i,i≠p → w.getD i false=v.getD i false) (bit : Bool) :
    ∀ i,i≠p → (w++[bit]).getD i false=(v++[bit]).getD i false := by
  intro i different
  by_cases left : i<w.length
  · have right : i<v.length := by omega
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left left,List.getElem?_append_left right] using
      agree i different
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),size]

private theorem unread_fold (p : Nat) (gs : List Gate) (w v : List Bool)
    (size : w.length=v.length) (agree : ∀ i,i≠p → w.getD i false=v.getD i false)
    (unread : ∀ g∈gs, p∉g.inputs) :
    ∀ i,i≠p → (gs.foldl oldStep w).getD i false=(gs.foldl oldStep v).getD i false := by
  induction gs generalizing w v with
  | nil => exact agree
  | cons g tail ih =>
    have same : g.inputs.map (fun i=>w.getD i false)=g.inputs.map (fun i=>v.getD i false) := by
      apply List.map_congr_left
      intro i im
      exact agree i (fun ip=>unread g (by simp) (ip ▸ im))
    have oldSize : (oldStep w g).length=(oldStep v g).length := by simp [oldStep,size]
    have oldAgree : ∀ i,i≠p → (oldStep w g).getD i false=(oldStep v g).getD i false := by
      unfold oldStep
      rw [same]
      exact append_agree p w v size agree _
    exact ih (oldStep w g) (oldStep v g) oldSize oldAgree
      (fun g' gm=>unread g' (List.mem_cons_of_mem _ gm))

theorem remove_last_row (n m : Nat) (C : Circuit) (mono : Monotone2 C) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ C.size ∧
      (∀ xs : List Bool, xs.length=n+m → D.eval xs=C.eval (xs.take n++[false]++xs.drop n)) ∧
      (D.size+1≤C.size ∨
        (∀ xs : List Bool, xs.length=n+m →
          C.eval (xs.take n++[true]++xs.drop n)=C.eval (xs.take n++[false]++xs.drop n)) ∨ C.output=n) := by
  classical
  let t := C.gates.foldl (step (n+m)) (init n m)
  let r := t.2.getD C.output none
  let D : Circuit := ⟨t.1,r.getD (n+m+t.1.length)⟩
  have pInit : n < (init n m).2.length := by simp [init]
  have gInit : GateBound (init n m) := by simp [GateBound,init]
  have good (xs : List Bool) (hx : xs.length=n+m) :=
    process_spec (n+m) n C.gates (init n m) xs hx (init_bounds n m) gInit pInit (init_getD_none n m) mono
  obtain ⟨_,normal,cap,saving,_⟩ := good (List.replicate (n+m) false) (by simp)
  change t.1.length ≤ (init n m).1.length + C.gates.length at cap
  change (∃g∈C.gates,n∈g.inputs) → t.1.length + 1 ≤ (init n m).1.length + C.gates.length at saving
  refine ⟨D,normal,by simpa only [D,Circuit.size,init,Prod.fst,List.length_nil,Nat.zero_add] using cap,?_,?_⟩
  · intro xs hx
    have mapped : t.2.map (readRef (run t.1 xs))=C.wires (xs.take n++[false]++xs.drop n) := by
      have sem := (good xs hx).2.2.2.2
      rw [init_sem n m xs hx] at sem
      exact sem
    have eq : readRef (run t.1 xs) r = C.eval (xs.take n++[false]++xs.drop n) := by
      unfold Circuit.eval
      rw [←mapped,getD_map_ref]
    rw [←eq]
    change (run t.1 xs).getD (r.getD (n+m+t.1.length)) false=readRef (run t.1 xs) r
    cases h : r with
    | none =>
      exact List.getD_eq_default _ _ (by simp [run_length,hx])
    | some i => rfl
  · by_cases read : ∃g∈C.gates,n∈g.inputs
    · exact .inl (by simpa only [D,Circuit.size,init,Prod.fst,List.length_nil,Nat.zero_add] using saving read)
    right
    by_cases out : C.output=n
    · exact .inr out
    left
    intro xs hx
    exact unread_fold n C.gates (xs.take n++[true]++xs.drop n) (xs.take n++[false]++xs.drop n)
      (by simp) (inserted_agree n m xs hx) (fun g gm readInput=>read ⟨g,gm,readInput⟩) C.output out

end Erase
namespace Pos
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem fold_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, gs.foldl step w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (step w g)
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    rw [List.foldl_cons, ht]; simp [step]

theorem fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := fold_prefix gs w
  rw [ht]; simp [hl]

theorem fold_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := fold_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem wires_input (C : Circuit) (x : List Bool) (i : ℕ) (h : i < x.length) :
    (C.wires x).getD i false = x.getD i false := fold_getD_lt _ _ _ h
def LeL (a b : List Bool) : Prop := ∀ i, a.getD i false = true → b.getD i false = true

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ)
    (f f' : ℕ → Bool) (h : ∀ i, f i = true → f' i = true) :
    op.eval (l.map f) = true → op.eval (l.map f') = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    intro H x hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact h i (H (f i) ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨f' i, ⟨i, hi, rfl⟩, h i hx⟩

theorem fold_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ a b : List Bool, a.length = b.length → LeL a b →
      LeL (gs.foldl step a) (gs.foldl step b) := by
  induction gs with
  | nil => intro a b _ h; exact h
  | cons g gs ih =>
    intro a b hl h
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    · simp [step, hl]
    · intro i hi
      unfold step at hi ⊢
      by_cases hia : i < a.length
      · rw [List.getD_append _ _ _ _ hia] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h i hi
      · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
        rw [List.getD_append_right _ _ _ _ (by omega)]
        rw [← hl]
        by_cases he : i - a.length = 0
        · rw [he] at hi ⊢
          simp only [List.getD_cons_zero] at hi ⊢
          exact eval_mono g.op (hgs g List.mem_cons_self) _ _ _ (fun k => h k) hi
        · obtain ⟨m, hm⟩ : ∃ m, i - a.length = m + 1 := ⟨i - a.length - 1, by omega⟩
          rw [hm] at hi; simp at hi

theorem wires_mono (C : Circuit) (hC : IsMonotoneCircuit C) (a b : List Bool)
    (hl : a.length = b.length) (h : LeL a b) : LeL (C.wires a) (C.wires b) :=
  fold_mono C.gates hC a b hl h
end Pos
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def insertBit (p : Nat) (b : Bool) (x : List Bool) := x.take p ++ [b] ++ x.drop p
def eraseBit (p : Nat) (x : List Bool) := x.take p ++ x.drop (p+1)

def Distinguishes {r c : Nat} (A : Fin r → Fin c → Bool) (p q : Nat) : Prop :=
  (∃ i : Fin r, ∃ j : Fin c, ∃ i' : Fin r, ∃ j' : Fin c,
    let x := eraseBit p (oneEach i j)
    A i j = true ∧ A i' j' = false ∧ x.length = p+q ∧
    insertBit p true x = oneEach i j ∧
    ∀ z : Fin (r+c), (insertBit p false x).getD z.val false = true →
      (oneEach i' j').getD z.val false = true) ∧
  ∃ i : Fin r, ∃ j : Fin c, A i j ≠ (oneEach i j).getD p false

theorem delete {r c r' c' : Nat} (A : Fin r → Fin c → Bool) (B : Fin r' → Fin c' → Bool)
    (p q : Nat) (dims : r+c = p+q+1) (minorDims : r'+c' = p+q)
    (R : Fin r' → Fin r) (K : Fin c' → Fin c)
    (layout : ∀ i j, insertBit p false (oneEach i j) = oneEach (R i) (K j))
    (table : ∀ i j, B i j = A (R i) (K j)) (essential : Distinguishes A p q)
    (C : Circuit) (hm : Monotone2 C) (hr : Represents A C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents B D ∧ D.size + 1 ≤ C.size := by
  obtain ⟨D, hmD, _, sem, alt⟩ := Erase.remove_last_row p q C hm
  refine ⟨D, hmD, ?_, ?_⟩
  · intro i j
    rw [sem _ (by simpa [oneEach] using minorDims)]
    change C.eval (insertBit p false (oneEach i j)) = B i j
    rw [layout, hr, table]
  · rcases alt with saves | independent | out
    · exact saves
    · obtain ⟨i, j, i', j', positive, negative, xlen, pos, order⟩ := essential.1
      let x := eraseBit p (oneEach i j)
      let off := insertBit p false x
      have flip := independent x xlen
      change C.eval (insertBit p true x) = C.eval off at flip
      rw [pos, hr, positive] at flip
      have offLen : off.length = r+c := by
        have hx : x.length = p+q := xlen
        simp [off, insertBit, List.length_take, hx]
        omega
      have horder : Pos.LeL off (oneEach i' j') := by
        intro z hz
        by_cases h : z < r+c
        · exact order ⟨z,h⟩ hz
        · rw [List.getD_eq_default _ _ (by omega : off.length ≤ z)] at hz
          contradiction
      have hcm : IsMonotoneCircuit C := by
        intro g hg
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (hm g hg).1
      have htrue : C.eval (oneEach i' j') = true :=
        Pos.wires_mono C hcm off (oneEach i' j') (by simp [offLen,oneEach]) horder C.output flip.symm
      rw [hr, negative] at htrue
      contradiction
    · obtain ⟨i,j,hbad⟩ := essential.2
      have hlen : p < (oneEach i j).length := by simp [oneEach]; omega
      have e := Pos.wires_input C (oneEach i j) p hlen
      have e' : C.eval (oneEach i j) = (oneEach i j).getD p false := by
        simpa only [Circuit.eval,out] using e
      exact False.elim (hbad ((hr i j).symm.trans e'))

theorem restrict {r c r' c' : Nat} (A : Fin r → Fin c → Bool) (B : Fin r' → Fin c' → Bool)
    (p q : Nat) (dims : r+c = p+q+1) (minorDims : r'+c' = p+q)
    (R : Fin r' → Fin r) (K : Fin c' → Fin c)
    (layout : ∀ i j, insertBit p false (oneEach i j) = oneEach (R i) (K j))
    (table : ∀ i j, B i j = A (R i) (K j))
    (C : Circuit) (hm : Monotone2 C) (hr : Represents A C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents B D ∧ D.size ≤ C.size := by
  obtain ⟨D, hmD, sz, sem, _⟩ := Erase.remove_last_row p q C hm
  refine ⟨D, hmD, ?_, sz⟩
  intro i j
  rw [sem _ (by simpa [oneEach] using minorDims)]
  change C.eval (insertBit p false (oneEach i j)) = B i j
  rw [layout, hr, table]
end Minor

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def M0 (i : Fin 6) (j : Fin 6) := Nat.testBit 7975632931 (6*i.val+j.val)
def M1 (i : Fin 6) (j : Fin 5) := Nat.testBit 246702099 (5*i.val+j.val)
def M2 (i : Fin 6) (j : Fin 4) := Nat.testBit 3492873 (4*i.val+j.val)
def M3 (i : Fin 5) (j : Fin 4) := Nat.testBit 220169 (4*i.val+j.val)
abbrev M4 := KnownLower.graph

private theorem step0 (C : Circuit) (hm : Monotone2 C) (hr : Represents M0 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M1 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M0 M1 10 1 rfl rfl id ((4 : Fin 6).succAbove)
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨3, 4, 3, 0, by decide +kernel⟩, ⟨0, 0, by decide +kernel⟩⟩

private theorem step1 (C : Circuit) (hm : Monotone2 C) (hr : Represents M1 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M2 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M1 M2 7 3 rfl rfl id ((1 : Fin 5).succAbove)
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨0, 1, 0, 2, by decide +kernel⟩, ⟨0, 0, by decide +kernel⟩⟩

private theorem step2 (C : Circuit) (hm : Monotone2 C) (hr : Represents M2 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M3 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M2 M3 3 6 rfl rfl ((3 : Fin 6).succAbove) id
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨3, 2, 0, 2, by decide +kernel⟩, ⟨0, 0, by decide +kernel⟩⟩

private theorem step3 (C : Circuit) (hm : Monotone2 C) (hr : Represents M3 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M4 D ∧ D.size ≤ C.size := by
  apply Minor.restrict M3 M4 1 7 rfl rfl ((1 : Fin 5).succAbove) id
    (by decide +kernel) (by decide +kernel) C hm hr

theorem lower (C : Circuit) (hm : Monotone2 C) (hr : Represents M0 C) : 13 ≤ C.size := by
  obtain ⟨D1,m1,r1,h1⟩ := step0 C hm hr
  obtain ⟨D2,m2,r2,h2⟩ := step1 D1 m1 r1
  obtain ⟨D3,m3,r3,h3⟩ := step2 D2 m2 r2
  obtain ⟨D4,m4,r4,h4⟩ := step3 D3 m3 r3
  by_contra! h
  exact KnownLower.main ⟨D4,m4,by omega,r4⟩

private def matrixCircuit : Circuit :=
  ⟨[⟨.or, [6, 7]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [5, 15]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.and, [18, 19]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [23, 22]⟩], 24⟩
theorem upper : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 13 ∧ Represents M0 C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 13 at hj
    interval_cases j <;> decide

end PEqualNP.Outside.V_meta_124287__k13_aux

theorem PEqualNP.Outside.V_meta_124287__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7975632931 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7975632931 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_124287__k13_aux.upper, fun C hm _ hr => PEqualNP.Outside.V_meta_124287__k13_aux.lower C hm hr⟩
