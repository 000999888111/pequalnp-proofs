import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66057
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x400000) 64) 0x0) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1c0701c070) 64) 0x1c0701c0701c0701) 64) 0xc0701c0701c00000) 64) 0x0) 64) 0xfffff
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x6018060180) 64) 0x6018060180601806) 64) 0x180601806000000) 64) 0x0) 64) 0x3fffffff00000
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x18060180601) 64) 0x8060180601806018) 64) 0x601806018000000) 64) 0xffff) 64) 0xfffc000000000000
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x20080200802) 64) 0x80200802008020) 64) 0x802008020000000) 64) 0xffffffffff0000) 64) 0x0
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc0300c0300c) 64) 0x300c0300c0300c0) 64) 0x300c0300c03fffff) 64) 0xff00000000000000) 64) 0x0
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3) 64) 0xff00000003ff0000) 64) 0xffc00003ff003ff
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa0280a0280) 64) 0xa0280a0280a0280a) 64) 0x280a0280a000ffc) 64) 0xffc000000) 64) 0xffc00
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x40501405014) 64) 0x501405014050140) 64) 0x5014050140400000) 64) 0x3ff00000003f) 64) 0xf00000ffc0000000
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x80a0280a028) 64) 0xa0280a0280a0280) 64) 0xa0280a0280800000) 64) 0xffc0000000ffc0) 64) 0x3ff0000000000
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x350d4350d43) 64) 0x50d4350d4350d435) 64) 0xd4350d4353ff000) 64) 0x0) 64) 0x0

-- size5 row via ¬ RepSizeAtMost (ReadsBack dropped). Template: rival koolkao PR #64566 (L-meta-60461), widths made generic; table layer added.

-- Adapted from the merged L_meta_10123 and L_meta_9181 of this repository (Apache-2.0) with the data of this graph.
-- The live-set notions (section Live) are those of the merged L_meta_9181 (which follows
-- L-meta-1449), Apache-2.0. The rest is new: AND and OR only, on the cells of a bipartite graph.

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


-- AND and OR only. A word holds a wire's values on 150 pairs (a true cell, a false cell): bit i the
-- true cell of pair i, bit 150 + i its false cell. The target is 1 on every true cell and 0 on
-- every false cell.
abbrev W := BitVec 300
def ops (x y : W) : List W := [x &&& y, x ||| y]
-- the pairs a word has in the right order: 1 on the true cell, 0 on the false cell
def sep (x : W) : BitVec 150 := x.setWidth 150 &&& ~~~((x >>> 150).setWidth 150)
def cuts (ws : List W) : BitVec 150 := ws.foldr (fun w v => sep w ||| v) 0
def target : W := (0 : BitVec 150) ++ (-1 : BitVec 150)

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 150) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (150 + i.val) = false

theorem ops_differs (i : Fin 150) (a b : W) (z : W) (hz : z ∈ basicOps a b)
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

theorem sep_spec (a : W) (i : Fin 150) : (sep a).getLsbD i.val = true ↔ differs i a := by
  have hi : i.val < 150 := i.isLt
  simp [sep, differs, hi, Nat.add_comm]

theorem cuts_spec (ws : List W) (i : Fin 150) :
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
  change (cuts ws)[j] = (BitVec.allOnes 150)[j]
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


-- The search, written for the checker's evaluator: words are plain
-- numbers, every loop is a recursor, and each state is rebuilt from closed numerals before the
-- search below it is asked for, so a state met twice is answered from the evaluator's own table.
noncomputable section Fast

def M60 : ℕ := bigNat_0
def P60 : ℕ := bigNat_1

def nsep (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 150) P60))

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq w M60) (fun _ _ _ => false) t) ws

-- force a word: the continuation receives a closed numeral
def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

-- reverse `xs` onto `acc`, then continue
def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc

-- insert into an ascending list, then continue
def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x

-- no slack: both operands leave the live set
def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M60)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (one0 next base pre mid post (Nat.land a b))
    (one0 next base pre mid post (Nat.lor a b))

-- with slack: an operand may stay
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

-- the second operand runs over `rest`; `mid` holds the words between the operands, reversed
def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut

-- the first operand runs over `ws`; `pre` holds the words before it, reversed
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

-- the same in plain style, for the proofs and for the first step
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


-- Table layer (new): a lookup table of states already proven dead, so that repeated states are searched once.
def lbeq (a : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool)
    (fun b => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec (motive := fun _ => Bool) false
      (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) b) a

theorem lbeq_eq (a : List ℕ) : ∀ b : List ℕ, lbeq a b = true → a = b := by
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons y ys =>
      change false = true at h
      exact absurd h (by decide)
  | cons x xs ih =>
    intro b h
    cases b with
    | nil =>
      change false = true at h
      exact absurd h (by decide)
    | cons y ys =>
      change Bool.rec false (lbeq xs ys) (Nat.beq x y) = true at h
      cases hb : Nat.beq x y
      · rw [hb] at h
        exact absurd (show false = true from h) (by decide)
      · rw [hb] at h
        rw [Nat.eq_of_beq_eq_true hb, ih ys h]

def memT (L : List (ℕ × List ℕ)) (k : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun e _ ih => Bool.rec ih true (Bool.rec false (lbeq e.2 ws) (Nat.beq e.1 k))) L

theorem memT_mem (L : List (ℕ × List ℕ)) (k : ℕ) (ws : List ℕ) : memT L k ws = true → (k, ws) ∈ L := by
  induction L with
  | nil =>
    intro h
    change false = true at h
    exact absurd h (by decide)
  | cons e L ih =>
    intro h
    rcases e with ⟨k', ws'⟩
    change Bool.rec (memT L k ws) true (Bool.rec false (lbeq ws' ws) (Nat.beq k' k)) = true at h
    cases h1 : Nat.beq k' k
    · rw [h1] at h
      exact List.mem_cons_of_mem _ (ih h)
    · cases h2 : lbeq ws' ws
      · rw [h1, h2] at h
        exact List.mem_cons_of_mem _ (ih h)
      · have e1 := Nat.eq_of_beq_eq_true h1
        have e2 := lbeq_eq ws' ws h2
        subst e1
        subst e2
        exact List.mem_cons_self

def noptT (L : List (ℕ × List ℕ)) (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => Bool.rec (stepF k1 ih ws) false (memT L (Nat.succ k1) ws)) k ws

def Good (L : List (ℕ × List ℕ)) : Prop := ∀ e ∈ L, nopt e.1 e.2 = false

theorem good_nil : Good [] := fun e h => absurd h (List.not_mem_nil)

theorem good_cons {k : ℕ} {ws : List ℕ} {L : List (ℕ × List ℕ)} (h : nopt k ws = false) (hL : Good L) :
    Good ((k, ws) :: L) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hL e he

theorem noptT_sound (L : List (ℕ × List ℕ)) (hL : Good L) (k : ℕ) :
    ∀ ws, nopt k ws = true → noptT L k ws = true := by
  induction k with
  | zero => intro ws h; exact h
  | succ k ih =>
    intro ws h
    cases hm : memT L (k + 1) ws
    · change Bool.rec (stepF k (noptT L k) ws) false (memT L (k + 1) ws) = true
      rw [hm]
      change stepF k (noptT L k) ws = true
      rw [stepF_eq]
      rw [nopt_succ] at h
      simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
      rcases h with h | ⟨c, hc, hc2⟩
      · exact Or.inl h
      · exact Or.inr ⟨c, hc, ih c hc2⟩
    · have h2 : nopt (k + 1) ws = false := hL _ (memT_mem L (k + 1) ws hm)
      rw [h2] at h
      exact absurd h (by decide)

theorem dead_of (L : List (ℕ × List ℕ)) (hL : Good L) (k : ℕ) (ws : List ℕ)
    (h : noptT L k ws = false) : nopt k ws = false := by
  cases hn : nopt k ws
  · rfl
  · have h2 := noptT_sound L hL k ws hn
    rw [h] at h2
    exact absurd h2 (by decide)

end Fast

-- The numbers are the values of the bit-vector words; the plain-style children cover the live
-- steps of the bit-vector search.
noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOne60 : (-1 : BitVec 150).toNat = M60 := by decide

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

-- the first step is laid out as a list, so that it can be checked in several parts
def rootsN (n : ℕ) (insN : List ℕ) : List (List ℕ) :=
  insN.sublists.filter (fun ws => Nat.ble ws.length (n + 1) && Nat.beq (ncuts ws) M60)

def allKids (m : ℕ) (insN : List ℕ) : List (List ℕ) := (rootsN (m + 1) insN).flatMap (kidsL m)

def isort (l : List ℕ) : List ℕ := l.foldr ins []

-- sort a list by insertion (every word forced), then continue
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

-- a state of the first step, sorted, has no run below it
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

-- A circuit of AND and OR gates of at most two inputs that is right on every sampled cell gives a
-- build of the target from the vertex words, with one step for a gate at most.
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = BitVec.allOnes 300 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem or_all (x : W) : x ||| BitVec.allOnes 300 = BitVec.allOnes 300 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.or_true]

theorem all_or (x : W) : BitVec.allOnes 300 ||| x = BitVec.allOnes 300 := by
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

def bit (k : Fin 300) (z : W) : Bool := z[k.val]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 300) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem bit_zero (k : Fin 300) : (0 : W)[k.val] = false := by
  change (0#300)[k.val] = false
  simp

theorem bit_ones (k : Fin 300) : (BitVec.allOnes 300)[k.val] = true := by
  rw [BitVec.getElem_allOnes]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (BitVec.allOnes 300)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 300) :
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
    show ∀ x : W, x &&& BitVec.allOnes 300 = x from fun x => BitVec.and_allOnes]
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
    · exact False.elim ((by decide : target ≠ BitVec.allOnes 300) ones)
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


-- the vertex words, the cell of each of the 300 positions, and the graph
def inputs : List W := [bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11]

def cellU : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4]

def cellV : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3, 2, 3, 4, 1, 4, 1, 4, 4, 2, 3]

def uOf (k : Fin 300) : Fin 5 := Fin.ofNat 5 (cellU.getD k.val 0)

def vOf (k : Fin 300) : Fin 5 := Fin.ofNat 5 (cellV.getD k.val 0)

def graph : Fin 5 → Fin 5 → Bool := (fun (u : Fin 5) (v : Fin 5) => (20428195 : ℕ).testBit (5 * u.val + v.val))

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 300,
    inputs.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 300, graph (uOf k) (vOf k) = bit k target := by
  decide +kernel

theorem no_rep (s : ℕ) (impossible : build basicOps target s inputs.toFinset → False) :
    ¬ PEqualNP.Represents.RepSizeAtMost graph s := by
  rintro ⟨C, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ C.gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hmono g hgm
    exact ⟨by simpa using hop, hlen⟩
  have he : ∀ k : Fin 300,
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


noncomputable section Chain

def w0 : ℕ := 0xffc00
def w1 : ℕ := 0x3ff00000003ff00000ffc00003ff003ff
def w2 : ℕ := 0x3ff00000000000000000000000000000000000
def w3 : ℕ := 0x1c0701c0701c0701c0701c0701c0701c0701c00000000000000000000000000000000fffff
def w4 : ℕ := 0x1c0701c0701c0701c0701c0701c0701c0701c00003ff00000003ff00000ffc00003fffffff
def w5 : ℕ := 0x60180601806018060180601806018060180600000000000000000000000003fffffff00000
def w6 : ℕ := 0x601806018060180601806018060180601806000003ff00000003ff00000ffffffffff003ff
def w7 : ℕ := 0xa0280a0280a0280a0280a0280a0280a0280a000ffc0000000ffc00000000000000000ffc00
def w8 : ℕ := 0xa0280a0280a0280a0280a0280a0280a0280a000fffff00000fffff00000ffc00003fffffff
def w9 : ℕ := 0xe0380e0380e0380e0380e0380e0380e0380e000ffc0000000ffc0000000003fffffffffc00
def w10 : ℕ := 0xe0380e0380e0380e0380e0380e0380e0380e000fffff00000fffff00000fffffffffffffff
def w11 : ℕ := 0x1806018060180601806018060180601806018000000000000000000fffffffc000000000000
def w12 : ℕ := 0x1806018060180601806018060180601806018000003ff00000003fffffffffc00003ff003ff
def w13 : ℕ := 0x1a0681a0681a0681a0681a0681a0681a0681a000ffc0000000ffc00fffffffc0000000ffc00
def w14 : ℕ := 0x1a0681a0681a0681a0681a0681a0681a0681a000fffff00000ffffffffffffc00003fffffff
def w15 : ℕ := 0x1e0781e0781e0781e0781e0781e0781e0781e000000000000000000fffffffffffffff00000
def w16 : ℕ := 0x1e0781e0781e0781e0781e0781e0781e0781e000003ff00000003fffffffffffffffff003ff
def w17 : ℕ := 0x1e0781e0781e0781e0781e0781e0781e0781e000ffc0000000ffc00fffffffffffffffffc00
def w18 : ℕ := 0x1e0781e0781e0781e0781e0781e0781e0781e000fffff00000fffffffffffffffffffffffff
def w19 : ℕ := 0x200802008020080200802008020080200802000000000ffffffffff00000000000000000000
def w20 : ℕ := 0x2008020080200802008020080200802008020000003ffffffffffff00000ffc00003ff003ff
def w21 : ℕ := 0x21c8721c8721c8721c8721c8721c8721c8721c0000000ffffffffff000000000000000fffff
def w22 : ℕ := 0x260982609826098260982609826098260982600000000ffffffffff00000003fffffff00000
def w23 : ℕ := 0x350d4350d4350d4350d4350d4350d4350d4353ff00000000000000000000000000000000000
def w24 : ℕ := 0x350d4350d4350d4350d4350d4350d4350d4353ff00000ffffffffff00000000000000000000
def w25 : ℕ := 0x350d4350d4350d4350d4350d4350d4350d4353ff003ff00000003ff00000ffc00003ff003ff
def w26 : ℕ := 0x350d4350d4350d4350d4350d4350d4350d4353ff003ffffffffffff00000ffc00003ff003ff
def w27 : ℕ := 0x35cd735cd735cd735cd735cd735cd735cd735fff000000000000000000000000000000fffff
def w28 : ℕ := 0x370dc370dc370dc370dc370dc370dc370dc373ff00000000000000000000003fffffff00000
def w29 : ℕ := 0x370dc370dc370dc370dc370dc370dc370dc373ff003ff00000003ff00000ffffffffff003ff
def w30 : ℕ := 0x380e0380e0380e0380e0380e0380e0380e03800000000fffffffffffffffffc000000000000
def w31 : ℕ := 0x3d0f43d0f43d0f43d0f43d0f43d0f43d0f43d3ff000000000000000fffffffc000000000000
def w32 : ℕ := 0x3d0f43d0f43d0f43d0f43d0f43d0f43d0f43d3ff003ff00000003fffffffffc00003ff003ff
def w33 : ℕ := 0x3e0f83e0f83e0f83e0f83e0f83e0f83e0f83e00000000fffffffffffffffffffffffff00000
def w34 : ℕ := 0x3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f3ff000000000000000fffffffffffffff00000
def w35 : ℕ := 0x3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f3ffffc0000000ffc00000000000000000ffc00
def w36 : ℕ := 0x405014050140501405014050140501405014040000000003ff00000003ff00000ffc0000000
def w37 : ℕ := 0x4050140501405014050140501405014050140400003ff003ff003ff003ffffc00fffff003ff
def w38 : ℕ := 0x41d0741d0741d0741d0741d0741d0741d0741c0000000003ff00000003ff00000ffc00fffff
def w39 : ℕ := 0x41d0741d0741d0741d0741d0741d0741d0741c00003ff003ff003ff003ffffc00ffffffffff
def w40 : ℕ := 0x80a0280a0280a0280a0280a0280a0280a028080000000ffc0000000ffc00003ff0000000000
def w41 : ℕ := 0x80a0280a0280a0280a0280a0280a0280a0280800003ffffc00003ffffc00fffff003ff003ff
def w42 : ℕ := 0x81e0781e0781e0781e0781e0781e0781e0781c0000000ffc0000000ffc00003ff00000fffff
def w43 : ℕ := 0x81e0781e0781e0781e0781e0781e0781e0781c00003ffffc00003ffffc00fffff003fffffff
def w44 : ℕ := 0xc0300c0300c0300c0300c0300c0300c0300c03fffffff000000000000000000000000000000
def w45 : ℕ := 0xc0300c0300c0300c0300c0300c0300c0300c03fffffff00000003ff00000ffc00003ff003ff
def w46 : ℕ := 0xc0701c0701c0701c0701c0701c0701c0701c07fffffff003ff00000003ff00000ffc0000000
def w47 : ℕ := 0xc0701c0701c0701c0701c0701c0701c0701c07fffffff003ff003ff003ffffc00fffff003ff
def w48 : ℕ := 0xc0b02c0b02c0b02c0b02c0b02c0b02c0b02c0bfffffffffc0000000ffc00003ff0000000000
def w49 : ℕ := 0xc0b02c0b02c0b02c0b02c0b02c0b02c0b02c0bfffffffffc00003ffffc00fffff003ff003ff
def w50 : ℕ := 0xc0f03c0f03c0f03c0f03c0f03c0f03c0f03c0c0000000fffff00000fffff003ffffc0000000
def w51 : ℕ := 0xc0f03c0f03c0f03c0f03c0f03c0f03c0f03c0c00003fffffff003fffffffffffffffff003ff
def w52 : ℕ := 0xc0f03c0f03c0f03c0f03c0f03c0f03c0f03c0fffffffffffff00000fffff003ffffc0000000
def w53 : ℕ := 0xc0f03c0f03c0f03c0f03c0f03c0f03c0f03c0fffffffffffff003fffffffffffffffff003ff
def w54 : ℕ := 0xc1f07c1f07c1f07c1f07c1f07c1f07c1f07c1c0000000fffff00000fffff003ffffc00fffff
def w55 : ℕ := 0xc1f07c1f07c1f07c1f07c1f07c1f07c1f07c1ffffffff0000000000000000000000000fffff
def w56 : ℕ := 0xc1f07c1f07c1f07c1f07c1f07c1f07c1f07c1ffffffff003ff00000003ff00000ffc00fffff
def w57 : ℕ := 0xc1f07c1f07c1f07c1f07c1f07c1f07c1f07c1ffffffffffc0000000ffc00003ff00000fffff
def w58 : ℕ := 0xc1f07c1f07c1f07c1f07c1f07c1f07c1f07c1fffffffffffff00000fffff003ffffc00fffff

def q0 : List ℕ := [w1, w2, w5, w7, w11, w19, w58]
def q1 : List ℕ := [w0, w1, w5, w7, w11, w19, w23, w52]
def q2 : List ℕ := [w0, w1, w17, w19, w23, w36, w40, w44]
def q3 : List ℕ := [w1, w2, w3, w5, w7, w11, w19, w52]
def q4 : List ℕ := [w1, w2, w3, w5, w13, w19, w36, w48]
def q5 : List ℕ := [w1, w2, w3, w5, w13, w19, w40, w46]
def q6 : List ℕ := [w1, w2, w3, w5, w13, w19, w44, w50]
def q7 : List ℕ := [w1, w2, w3, w7, w15, w19, w36, w48]
def q8 : List ℕ := [w1, w2, w3, w7, w15, w19, w40, w46]
def q9 : List ℕ := [w1, w2, w3, w7, w15, w19, w44, w50]
def q10 : List ℕ := [w1, w2, w3, w9, w11, w19, w36, w48]
def q11 : List ℕ := [w1, w2, w3, w9, w11, w19, w40, w46]
def q12 : List ℕ := [w1, w2, w3, w9, w11, w19, w44, w50]
def q13 : List ℕ := [w1, w2, w3, w17, w19, w36, w40, w44]
def q14 : List ℕ := [w1, w2, w5, w7, w11, w19, w36, w57]
def q15 : List ℕ := [w1, w2, w5, w7, w11, w19, w38, w48]
def q16 : List ℕ := [w1, w2, w5, w7, w11, w19, w40, w56]
def q17 : List ℕ := [w1, w2, w5, w7, w11, w19, w42, w46]
def q18 : List ℕ := [w1, w2, w5, w7, w11, w19, w44, w54]
def q19 : List ℕ := [w1, w2, w5, w7, w11, w19, w50, w55]
def q20 : List ℕ := [w1, w2, w5, w13, w19, w36, w40, w55]
def q21 : List ℕ := [w1, w2, w5, w13, w19, w36, w42, w44]
def q22 : List ℕ := [w1, w2, w5, w13, w19, w38, w40, w44]
def q23 : List ℕ := [w1, w2, w7, w15, w19, w36, w40, w55]
def q24 : List ℕ := [w1, w2, w7, w15, w19, w36, w42, w44]
def q25 : List ℕ := [w1, w2, w7, w15, w19, w38, w40, w44]
def q26 : List ℕ := [w1, w2, w9, w11, w19, w36, w40, w55]
def q27 : List ℕ := [w1, w2, w9, w11, w19, w36, w42, w44]
def q28 : List ℕ := [w1, w2, w9, w11, w19, w38, w40, w44]
def q29 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w53]
def q30 : List ℕ := [w1, w3, w5, w7, w11, w20, w23, w52]
def q31 : List ℕ := [w1, w3, w5, w7, w11, w24, w52]
def q32 : List ℕ := [w1, w3, w5, w7, w12, w19, w23, w52]
def q33 : List ℕ := [w1, w3, w5, w7, w19, w31, w52]
def q34 : List ℕ := [w1, w3, w5, w8, w11, w19, w23, w52]
def q35 : List ℕ := [w1, w3, w5, w13, w19, w23, w52]
def q36 : List ℕ := [w1, w3, w6, w7, w11, w19, w23, w52]
def q37 : List ℕ := [w1, w3, w7, w11, w19, w28, w52]
def q38 : List ℕ := [w1, w3, w7, w15, w19, w23, w36, w49]
def q39 : List ℕ := [w1, w3, w7, w15, w19, w23, w40, w47]
def q40 : List ℕ := [w1, w3, w7, w15, w19, w23, w44, w51]
def q41 : List ℕ := [w1, w3, w7, w15, w19, w23, w52]
def q42 : List ℕ := [w1, w3, w7, w19, w34, w36, w48]
def q43 : List ℕ := [w1, w3, w7, w19, w34, w40, w46]
def q44 : List ℕ := [w1, w3, w7, w19, w34, w44, w50]
def q45 : List ℕ := [w1, w3, w9, w11, w19, w23, w52]
def q46 : List ℕ := [w1, w3, w17, w19, w23, w36, w40, w45]
def q47 : List ℕ := [w1, w3, w17, w19, w23, w36, w48]
def q48 : List ℕ := [w1, w3, w17, w19, w23, w40, w46]
def q49 : List ℕ := [w1, w3, w17, w19, w23, w44, w50]
def q50 : List ℕ := [w1, w3, w17, w20, w23, w36, w40, w44]
def q51 : List ℕ := [w1, w3, w18, w19, w23, w36, w40, w44]
def q52 : List ℕ := [w1, w4, w5, w7, w11, w19, w23, w52]
def q53 : List ℕ := [w1, w5, w13, w19, w23, w44, w54]
def q54 : List ℕ := [w1, w7, w15, w19, w23, w44, w54]
def q55 : List ℕ := [w1, w9, w11, w19, w23, w44, w54]
def q56 : List ℕ := [w1, w17, w19, w23, w36, w42, w44]
def q57 : List ℕ := [w1, w17, w19, w23, w38, w40, w44]
def q58 : List ℕ := [w0, w1, w5, w7, w11, w19, w23, w36, w48]
def q59 : List ℕ := [w0, w1, w5, w7, w11, w19, w23, w40, w46]
def q60 : List ℕ := [w0, w1, w5, w7, w11, w19, w23, w44, w50]
def q61 : List ℕ := [w0, w1, w5, w7, w19, w31, w36, w40, w44]
def q62 : List ℕ := [w0, w1, w5, w13, w19, w23, w36, w40, w44]
def q63 : List ℕ := [w0, w1, w7, w11, w19, w28, w36, w40, w44]
def q64 : List ℕ := [w0, w1, w7, w15, w19, w23, w36, w40, w44]
def q65 : List ℕ := [w0, w1, w9, w11, w19, w23, w36, w40, w44]
def q66 : List ℕ := [w1, w2, w3, w5, w7, w11, w19, w36, w48]
def q67 : List ℕ := [w1, w2, w3, w5, w7, w11, w19, w40, w46]
def q68 : List ℕ := [w1, w2, w3, w5, w7, w11, w19, w44, w50]
def q69 : List ℕ := [w1, w2, w3, w5, w13, w19, w36, w40, w44]
def q70 : List ℕ := [w1, w2, w3, w7, w15, w19, w36, w40, w44]
def q71 : List ℕ := [w1, w2, w3, w9, w11, w19, w36, w40, w44]
def q72 : List ℕ := [w1, w2, w5, w7, w11, w19, w36, w40, w55]
def q73 : List ℕ := [w1, w2, w5, w7, w11, w19, w36, w42, w44]
def q74 : List ℕ := [w1, w2, w5, w7, w11, w19, w38, w40, w44]
def q75 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w36, w49]
def q76 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w37, w48]
def q77 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w40, w47]
def q78 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w41, w46]
def q79 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w44, w51]
def q80 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w44, w52]
def q81 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w45, w50]
def q82 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w52]
def q83 : List ℕ := [w1, w3, w5, w7, w11, w19, w24, w44, w50]
def q84 : List ℕ := [w1, w3, w5, w7, w11, w19, w25, w36, w48]
def q85 : List ℕ := [w1, w3, w5, w7, w11, w19, w25, w40, w46]
def q86 : List ℕ := [w1, w3, w5, w7, w11, w19, w25, w44, w50]
def q87 : List ℕ := [w1, w3, w5, w7, w11, w20, w23, w36, w48]
def q88 : List ℕ := [w1, w3, w5, w7, w11, w20, w23, w40, w46]
def q89 : List ℕ := [w1, w3, w5, w7, w11, w20, w23, w44, w50]
def q90 : List ℕ := [w1, w3, w5, w7, w11, w24, w36, w48]
def q91 : List ℕ := [w1, w3, w5, w7, w11, w24, w40, w46]
def q92 : List ℕ := [w1, w3, w5, w7, w11, w24, w44, w50]
def q93 : List ℕ := [w1, w3, w5, w7, w11, w26, w36, w40, w44]
def q94 : List ℕ := [w1, w3, w5, w7, w12, w19, w23, w36, w48]
def q95 : List ℕ := [w1, w3, w5, w7, w12, w19, w23, w40, w46]
def q96 : List ℕ := [w1, w3, w5, w7, w12, w19, w23, w44, w50]
def q97 : List ℕ := [w1, w3, w5, w7, w19, w31, w36, w40, w45]
def q98 : List ℕ := [w1, w3, w5, w7, w19, w31, w36, w41, w44]
def q99 : List ℕ := [w1, w3, w5, w7, w19, w31, w36, w48]
def q100 : List ℕ := [w1, w3, w5, w7, w19, w31, w37, w40, w44]
def q101 : List ℕ := [w1, w3, w5, w7, w19, w31, w40, w46]
def q102 : List ℕ := [w1, w3, w5, w7, w19, w31, w44, w50]
def q103 : List ℕ := [w1, w3, w5, w7, w19, w32, w36, w40, w44]
def q104 : List ℕ := [w1, w3, w5, w7, w20, w31, w36, w40, w44]
def q105 : List ℕ := [w1, w3, w5, w8, w11, w19, w23, w36, w48]
def q106 : List ℕ := [w1, w3, w5, w8, w11, w19, w23, w40, w46]
def q107 : List ℕ := [w1, w3, w5, w8, w11, w19, w23, w44, w50]
def q108 : List ℕ := [w1, w3, w5, w8, w19, w31, w36, w40, w44]
def q109 : List ℕ := [w1, w3, w5, w13, w19, w23, w36, w40, w45]
def q110 : List ℕ := [w1, w3, w5, w13, w19, w23, w36, w41, w44]
def q111 : List ℕ := [w1, w3, w5, w13, w19, w23, w36, w44, w48]
def q112 : List ℕ := [w1, w3, w5, w13, w19, w23, w36, w48]
def q113 : List ℕ := [w1, w3, w5, w13, w19, w23, w37, w40, w44]
def q114 : List ℕ := [w1, w3, w5, w13, w19, w23, w40, w44, w46]
def q115 : List ℕ := [w1, w3, w5, w13, w19, w23, w40, w46]
def q116 : List ℕ := [w1, w3, w5, w13, w19, w23, w44, w50]
def q117 : List ℕ := [w1, w3, w5, w13, w19, w25, w36, w40, w44]
def q118 : List ℕ := [w1, w3, w5, w13, w20, w23, w36, w40, w44]
def q119 : List ℕ := [w1, w3, w5, w14, w19, w23, w36, w40, w44]
def q120 : List ℕ := [w1, w3, w6, w7, w11, w19, w23, w36, w48]
def q121 : List ℕ := [w1, w3, w6, w7, w11, w19, w23, w40, w46]
def q122 : List ℕ := [w1, w3, w6, w7, w11, w19, w23, w44, w50]
def q123 : List ℕ := [w1, w3, w6, w7, w19, w31, w36, w40, w44]
def q124 : List ℕ := [w1, w3, w6, w13, w19, w23, w36, w40, w44]
def q125 : List ℕ := [w1, w3, w7, w11, w19, w28, w36, w40, w45]
def q126 : List ℕ := [w1, w3, w7, w11, w19, w28, w36, w41, w44]
def q127 : List ℕ := [w1, w3, w7, w11, w19, w28, w36, w48]
def q128 : List ℕ := [w1, w3, w7, w11, w19, w28, w37, w40, w44]
def q129 : List ℕ := [w1, w3, w7, w11, w19, w28, w40, w46]
def q130 : List ℕ := [w1, w3, w7, w11, w19, w28, w44, w50]
def q131 : List ℕ := [w1, w3, w7, w11, w19, w29, w36, w40, w44]
def q132 : List ℕ := [w1, w3, w7, w11, w20, w28, w36, w40, w44]
def q133 : List ℕ := [w1, w3, w7, w12, w19, w28, w36, w40, w44]
def q134 : List ℕ := [w1, w3, w7, w15, w19, w23, w36, w40, w45]
def q135 : List ℕ := [w1, w3, w7, w15, w19, w23, w36, w41, w44]
def q136 : List ℕ := [w1, w3, w7, w15, w19, w23, w36, w44, w48]
def q137 : List ℕ := [w1, w3, w7, w15, w19, w23, w36, w48]
def q138 : List ℕ := [w1, w3, w7, w15, w19, w23, w37, w40, w44]
def q139 : List ℕ := [w1, w3, w7, w15, w19, w23, w40, w44, w46]
def q140 : List ℕ := [w1, w3, w7, w15, w19, w23, w40, w46]
def q141 : List ℕ := [w1, w3, w7, w15, w19, w23, w44, w50]
def q142 : List ℕ := [w1, w3, w7, w15, w19, w25, w36, w40, w44]
def q143 : List ℕ := [w1, w3, w7, w15, w20, w23, w36, w40, w44]
def q144 : List ℕ := [w1, w3, w7, w15, w24, w36, w40, w44]
def q145 : List ℕ := [w1, w3, w7, w16, w19, w23, w36, w40, w44]
def q146 : List ℕ := [w1, w3, w7, w17, w19, w23, w36, w40, w44]
def q147 : List ℕ := [w1, w3, w7, w19, w23, w33, w36, w40, w44]
def q148 : List ℕ := [w1, w3, w7, w19, w34, w36, w40, w44]
def q149 : List ℕ := [w1, w3, w8, w11, w19, w28, w36, w40, w44]
def q150 : List ℕ := [w1, w3, w8, w15, w19, w23, w36, w40, w44]
def q151 : List ℕ := [w1, w3, w9, w11, w19, w23, w36, w40, w45]
def q152 : List ℕ := [w1, w3, w9, w11, w19, w23, w36, w41, w44]
def q153 : List ℕ := [w1, w3, w9, w11, w19, w23, w36, w44, w48]
def q154 : List ℕ := [w1, w3, w9, w11, w19, w23, w36, w48]
def q155 : List ℕ := [w1, w3, w9, w11, w19, w23, w37, w40, w44]
def q156 : List ℕ := [w1, w3, w9, w11, w19, w23, w40, w44, w46]
def q157 : List ℕ := [w1, w3, w9, w11, w19, w23, w40, w46]
def q158 : List ℕ := [w1, w3, w9, w11, w19, w23, w44, w50]
def q159 : List ℕ := [w1, w3, w9, w11, w19, w25, w36, w40, w44]
def q160 : List ℕ := [w1, w3, w9, w11, w20, w23, w36, w40, w44]
def q161 : List ℕ := [w1, w3, w9, w12, w19, w23, w36, w40, w44]
def q162 : List ℕ := [w1, w3, w9, w19, w31, w36, w40, w44]
def q163 : List ℕ := [w1, w3, w10, w11, w19, w23, w36, w40, w44]
def q164 : List ℕ := [w1, w3, w13, w19, w28, w36, w40, w44]
def q165 : List ℕ := [w1, w3, w17, w19, w23, w36, w40, w44]
def q166 : List ℕ := [w1, w4, w5, w7, w11, w19, w23, w36, w48]
def q167 : List ℕ := [w1, w4, w5, w7, w11, w19, w23, w40, w46]
def q168 : List ℕ := [w1, w4, w5, w7, w11, w19, w23, w44, w50]
def q169 : List ℕ := [w1, w4, w5, w13, w19, w23, w36, w40, w44]
def q170 : List ℕ := [w1, w4, w7, w15, w19, w23, w36, w40, w44]
def q171 : List ℕ := [w1, w4, w9, w11, w19, w23, w36, w40, w44]
def q172 : List ℕ := [w1, w5, w7, w11, w19, w21, w23, w36, w48]
def q173 : List ℕ := [w1, w5, w7, w11, w19, w21, w23, w40, w46]
def q174 : List ℕ := [w1, w5, w7, w11, w19, w21, w23, w44, w50]
def q175 : List ℕ := [w1, w5, w7, w11, w19, w23, w36, w42, w45]
def q176 : List ℕ := [w1, w5, w7, w11, w19, w23, w36, w43, w44]
def q177 : List ℕ := [w1, w5, w7, w11, w19, w23, w36, w44, w57]
def q178 : List ℕ := [w1, w5, w7, w11, w19, w23, w37, w42, w44]
def q179 : List ℕ := [w1, w5, w7, w11, w19, w23, w38, w40, w45]
def q180 : List ℕ := [w1, w5, w7, w11, w19, w23, w38, w41, w44]
def q181 : List ℕ := [w1, w5, w7, w11, w19, w23, w38, w48]
def q182 : List ℕ := [w1, w5, w7, w11, w19, w23, w39, w40, w44]
def q183 : List ℕ := [w1, w5, w7, w11, w19, w23, w40, w44, w56]
def q184 : List ℕ := [w1, w5, w7, w11, w19, w23, w42, w46]
def q185 : List ℕ := [w1, w5, w7, w11, w19, w23, w44, w54]
def q186 : List ℕ := [w1, w5, w7, w11, w20, w23, w36, w42, w44]
def q187 : List ℕ := [w1, w5, w7, w11, w20, w23, w38, w40, w44]
def q188 : List ℕ := [w1, w5, w7, w12, w19, w23, w36, w42, w44]
def q189 : List ℕ := [w1, w5, w7, w12, w19, w23, w38, w40, w44]
def q190 : List ℕ := [w1, w5, w8, w11, w19, w23, w36, w42, w44]
def q191 : List ℕ := [w1, w5, w8, w11, w19, w23, w38, w40, w44]
def q192 : List ℕ := [w1, w5, w13, w19, w23, w36, w40, w44, w55]
def q193 : List ℕ := [w1, w5, w13, w19, w23, w36, w42, w44]
def q194 : List ℕ := [w1, w5, w13, w19, w23, w38, w40, w44]
def q195 : List ℕ := [w1, w6, w7, w11, w19, w23, w36, w42, w44]
def q196 : List ℕ := [w1, w6, w7, w11, w19, w23, w38, w40, w44]
def q197 : List ℕ := [w1, w7, w15, w19, w23, w36, w40, w44, w55]
def q198 : List ℕ := [w1, w7, w15, w19, w23, w36, w42, w44]
def q199 : List ℕ := [w1, w7, w15, w19, w23, w38, w40, w44]
def q200 : List ℕ := [w1, w9, w11, w19, w23, w36, w40, w44, w55]
def q201 : List ℕ := [w1, w9, w11, w19, w23, w36, w42, w44]
def q202 : List ℕ := [w1, w9, w11, w19, w23, w38, w40, w44]
def q203 : List ℕ := [w3, w5, w7, w11, w19, w25, w36, w40, w45]
def q204 : List ℕ := [w3, w5, w7, w11, w19, w25, w36, w41, w44]
def q205 : List ℕ := [w3, w5, w7, w11, w19, w25, w37, w40, w44]
def q206 : List ℕ := [w3, w5, w7, w11, w20, w23, w36, w40, w45]
def q207 : List ℕ := [w3, w5, w7, w11, w20, w23, w36, w41, w44]
def q208 : List ℕ := [w3, w5, w7, w11, w20, w23, w37, w40, w44]
def q209 : List ℕ := [w3, w5, w7, w12, w19, w23, w36, w40, w45]
def q210 : List ℕ := [w3, w5, w7, w12, w19, w23, w36, w41, w44]
def q211 : List ℕ := [w3, w5, w7, w12, w19, w23, w37, w40, w44]
def q212 : List ℕ := [w3, w5, w7, w12, w20, w23, w36, w40, w44]
def q213 : List ℕ := [w3, w5, w8, w11, w19, w23, w36, w40, w45]
def q214 : List ℕ := [w3, w5, w8, w11, w19, w23, w36, w41, w44]
def q215 : List ℕ := [w3, w5, w8, w11, w19, w23, w37, w40, w44]
def q216 : List ℕ := [w3, w5, w8, w11, w20, w23, w36, w40, w44]
def q217 : List ℕ := [w3, w6, w7, w11, w19, w23, w36, w40, w45]
def q218 : List ℕ := [w3, w6, w7, w11, w19, w23, w36, w41, w44]
def q219 : List ℕ := [w3, w6, w7, w11, w19, w23, w37, w40, w44]
def q220 : List ℕ := [w3, w6, w7, w11, w20, w23, w36, w40, w44]
def q221 : List ℕ := [w4, w5, w7, w11, w20, w23, w36, w40, w44]
def q222 : List ℕ := [w4, w5, w7, w12, w19, w23, w36, w40, w44]
def q223 : List ℕ := [w4, w5, w8, w11, w19, w23, w36, w40, w44]
def q224 : List ℕ := [w4, w6, w7, w11, w19, w23, w36, w40, w44]
def q225 : List ℕ := [w0, w1, w5, w7, w11, w19, w23, w36, w40, w44]
def q226 : List ℕ := [w1, w2, w3, w5, w7, w11, w19, w36, w40, w44]
def q227 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w36, w40, w45]
def q228 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w36, w40, w46]
def q229 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w36, w40, w48]
def q230 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w36, w41, w44]
def q231 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w36, w42, w44]
def q232 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w36, w44, w48]
def q233 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w36, w44, w50]
def q234 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w36, w48]
def q235 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w37, w40, w44]
def q236 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w38, w40, w44]
def q237 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w40, w44, w46]
def q238 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w40, w44, w50]
def q239 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w40, w46]
def q240 : List ℕ := [w1, w3, w5, w7, w11, w19, w23, w44, w50]
def q241 : List ℕ := [w1, w3, w5, w7, w11, w19, w24, w36, w40, w44]
def q242 : List ℕ := [w1, w3, w5, w7, w11, w19, w25, w36, w40, w44]
def q243 : List ℕ := [w1, w3, w5, w7, w11, w19, w27, w36, w40, w44]
def q244 : List ℕ := [w1, w3, w5, w7, w11, w19, w28, w36, w40, w44]
def q245 : List ℕ := [w1, w3, w5, w7, w11, w19, w31, w36, w40, w44]
def q246 : List ℕ := [w1, w3, w5, w7, w11, w19, w35, w36, w40, w44]
def q247 : List ℕ := [w1, w3, w5, w7, w11, w20, w23, w36, w40, w44]
def q248 : List ℕ := [w1, w3, w5, w7, w11, w23, w24, w36, w40, w44]
def q249 : List ℕ := [w1, w3, w5, w7, w11, w24, w36, w40, w44]
def q250 : List ℕ := [w1, w3, w5, w7, w12, w19, w23, w36, w40, w44]
def q251 : List ℕ := [w1, w3, w5, w7, w13, w19, w23, w36, w40, w44]
def q252 : List ℕ := [w1, w3, w5, w7, w15, w19, w23, w36, w40, w44]
def q253 : List ℕ := [w1, w3, w5, w7, w19, w23, w30, w36, w40, w44]
def q254 : List ℕ := [w1, w3, w5, w7, w19, w23, w31, w36, w40, w44]
def q255 : List ℕ := [w1, w3, w5, w7, w19, w31, w36, w40, w44]
def q256 : List ℕ := [w1, w3, w5, w8, w11, w19, w23, w36, w40, w44]
def q257 : List ℕ := [w1, w3, w5, w9, w11, w19, w23, w36, w40, w44]
def q258 : List ℕ := [w1, w3, w5, w11, w13, w19, w23, w36, w40, w44]
def q259 : List ℕ := [w1, w3, w5, w13, w19, w23, w36, w40, w44]
def q260 : List ℕ := [w1, w3, w6, w7, w11, w19, w23, w36, w40, w44]
def q261 : List ℕ := [w1, w3, w7, w9, w11, w19, w23, w36, w40, w44]
def q262 : List ℕ := [w1, w3, w7, w11, w15, w19, w23, w36, w40, w44]
def q263 : List ℕ := [w1, w3, w7, w11, w19, w22, w23, w36, w40, w44]
def q264 : List ℕ := [w1, w3, w7, w11, w19, w23, w28, w36, w40, w44]
def q265 : List ℕ := [w1, w3, w7, w11, w19, w28, w36, w40, w44]
def q266 : List ℕ := [w1, w3, w7, w15, w19, w23, w36, w40, w44]
def q267 : List ℕ := [w1, w3, w9, w11, w19, w23, w36, w40, w44]
def q268 : List ℕ := [w1, w4, w5, w7, w11, w19, w23, w36, w40, w44]
def q269 : List ℕ := [w1, w5, w7, w11, w19, w21, w23, w36, w40, w44]
def q270 : List ℕ := [w1, w5, w7, w11, w19, w23, w27, w36, w40, w44]
def q271 : List ℕ := [w1, w5, w7, w11, w19, w23, w36, w38, w40, w44]
def q272 : List ℕ := [w1, w5, w7, w11, w19, w23, w36, w40, w42, w44]
def q273 : List ℕ := [w1, w5, w7, w11, w19, w23, w36, w40, w44, w55]
def q274 : List ℕ := [w1, w5, w7, w11, w19, w23, w36, w42, w44]
def q275 : List ℕ := [w1, w5, w7, w11, w19, w23, w38, w40, w44]
def q276 : List ℕ := [w1, w5, w7, w11, w19, w27, w36, w40, w44]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s0 : nopt 6 q0 = false :=
  dead_of [] good_nil 6 q0 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1 : nopt 7 q1 = false :=
  dead_of [] good_nil 7 q1 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s2 : nopt 7 q2 = false :=
  dead_of [] good_nil 7 q2 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s3 : nopt 7 q3 = false :=
  dead_of [(6, q0)] (good_cons s0 good_nil) 7 q3 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s4 : nopt 7 q4 = false :=
  dead_of [] good_nil 7 q4 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s5 : nopt 7 q5 = false :=
  dead_of [] good_nil 7 q5 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s6 : nopt 7 q6 = false :=
  dead_of [] good_nil 7 q6 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s7 : nopt 7 q7 = false :=
  dead_of [] good_nil 7 q7 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s8 : nopt 7 q8 = false :=
  dead_of [] good_nil 7 q8 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s9 : nopt 7 q9 = false :=
  dead_of [] good_nil 7 q9 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s10 : nopt 7 q10 = false :=
  dead_of [] good_nil 7 q10 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s11 : nopt 7 q11 = false :=
  dead_of [] good_nil 7 q11 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s12 : nopt 7 q12 = false :=
  dead_of [] good_nil 7 q12 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s13 : nopt 7 q13 = false :=
  dead_of [] good_nil 7 q13 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s14 : nopt 7 q14 = false :=
  dead_of [(6, q0)] (good_cons s0 good_nil) 7 q14 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s15 : nopt 7 q15 = false :=
  dead_of [(6, q0)] (good_cons s0 good_nil) 7 q15 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s16 : nopt 7 q16 = false :=
  dead_of [(6, q0)] (good_cons s0 good_nil) 7 q16 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s17 : nopt 7 q17 = false :=
  dead_of [(6, q0)] (good_cons s0 good_nil) 7 q17 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s18 : nopt 7 q18 = false :=
  dead_of [(6, q0)] (good_cons s0 good_nil) 7 q18 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s19 : nopt 7 q19 = false :=
  dead_of [(6, q0)] (good_cons s0 good_nil) 7 q19 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s20 : nopt 7 q20 = false :=
  dead_of [] good_nil 7 q20 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s21 : nopt 7 q21 = false :=
  dead_of [] good_nil 7 q21 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s22 : nopt 7 q22 = false :=
  dead_of [] good_nil 7 q22 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s23 : nopt 7 q23 = false :=
  dead_of [] good_nil 7 q23 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s24 : nopt 7 q24 = false :=
  dead_of [] good_nil 7 q24 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s25 : nopt 7 q25 = false :=
  dead_of [] good_nil 7 q25 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s26 : nopt 7 q26 = false :=
  dead_of [] good_nil 7 q26 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s27 : nopt 7 q27 = false :=
  dead_of [] good_nil 7 q27 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s28 : nopt 7 q28 = false :=
  dead_of [] good_nil 7 q28 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s29 : nopt 7 q29 = false :=
  dead_of [] good_nil 7 q29 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s30 : nopt 7 q30 = false :=
  dead_of [] good_nil 7 q30 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s31 : nopt 7 q31 = false :=
  dead_of [] good_nil 7 q31 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s32 : nopt 7 q32 = false :=
  dead_of [] good_nil 7 q32 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s33 : nopt 7 q33 = false :=
  dead_of [] good_nil 7 q33 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s34 : nopt 7 q34 = false :=
  dead_of [] good_nil 7 q34 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s35 : nopt 7 q35 = false :=
  dead_of [] good_nil 7 q35 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s36 : nopt 7 q36 = false :=
  dead_of [] good_nil 7 q36 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s37 : nopt 7 q37 = false :=
  dead_of [] good_nil 7 q37 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s38 : nopt 7 q38 = false :=
  dead_of [] good_nil 7 q38 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s39 : nopt 7 q39 = false :=
  dead_of [] good_nil 7 q39 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s40 : nopt 7 q40 = false :=
  dead_of [] good_nil 7 q40 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s41 : nopt 7 q41 = false :=
  dead_of [] good_nil 7 q41 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s42 : nopt 7 q42 = false :=
  dead_of [] good_nil 7 q42 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s43 : nopt 7 q43 = false :=
  dead_of [] good_nil 7 q43 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s44 : nopt 7 q44 = false :=
  dead_of [] good_nil 7 q44 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s45 : nopt 7 q45 = false :=
  dead_of [] good_nil 7 q45 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s46 : nopt 7 q46 = false :=
  dead_of [] good_nil 7 q46 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s47 : nopt 7 q47 = false :=
  dead_of [] good_nil 7 q47 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s48 : nopt 7 q48 = false :=
  dead_of [] good_nil 7 q48 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s49 : nopt 7 q49 = false :=
  dead_of [] good_nil 7 q49 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s50 : nopt 7 q50 = false :=
  dead_of [] good_nil 7 q50 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s51 : nopt 7 q51 = false :=
  dead_of [] good_nil 7 q51 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s52 : nopt 7 q52 = false :=
  dead_of [] good_nil 7 q52 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s53 : nopt 7 q53 = false :=
  dead_of [] good_nil 7 q53 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s54 : nopt 7 q54 = false :=
  dead_of [] good_nil 7 q54 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s55 : nopt 7 q55 = false :=
  dead_of [] good_nil 7 q55 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s56 : nopt 7 q56 = false :=
  dead_of [] good_nil 7 q56 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s57 : nopt 7 q57 = false :=
  dead_of [] good_nil 7 q57 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s58 : nopt 8 q58 = false :=
  dead_of [(7, q1)] (good_cons s1 good_nil) 8 q58 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s59 : nopt 8 q59 = false :=
  dead_of [(7, q1)] (good_cons s1 good_nil) 8 q59 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s60 : nopt 8 q60 = false :=
  dead_of [(7, q1)] (good_cons s1 good_nil) 8 q60 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s61 : nopt 8 q61 = false :=
  dead_of [] good_nil 8 q61 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s62 : nopt 8 q62 = false :=
  dead_of [(7, q2)] (good_cons s2 good_nil) 8 q62 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s63 : nopt 8 q63 = false :=
  dead_of [] good_nil 8 q63 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s64 : nopt 8 q64 = false :=
  dead_of [(7, q2)] (good_cons s2 good_nil) 8 q64 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s65 : nopt 8 q65 = false :=
  dead_of [(7, q2)] (good_cons s2 good_nil) 8 q65 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s66 : nopt 8 q66 = false :=
  dead_of [(7, q3), (7, q4), (7, q7), (7, q10), (7, q14), (7, q15)] (good_cons s3 (good_cons s4 (good_cons s7 (good_cons s10 (good_cons s14 (good_cons s15 good_nil)))))) 8 q66 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s67 : nopt 8 q67 = false :=
  dead_of [(7, q3), (7, q5), (7, q8), (7, q11), (7, q16), (7, q17)] (good_cons s3 (good_cons s5 (good_cons s8 (good_cons s11 (good_cons s16 (good_cons s17 good_nil)))))) 8 q67 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s68 : nopt 8 q68 = false :=
  dead_of [(7, q3), (7, q6), (7, q9), (7, q12), (7, q18), (7, q19)] (good_cons s3 (good_cons s6 (good_cons s9 (good_cons s12 (good_cons s18 (good_cons s19 good_nil)))))) 8 q68 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s69 : nopt 8 q69 = false :=
  dead_of [(7, q4), (7, q5), (7, q6), (7, q13), (7, q20), (7, q21), (7, q22)] (good_cons s4 (good_cons s5 (good_cons s6 (good_cons s13 (good_cons s20 (good_cons s21 (good_cons s22 good_nil))))))) 8 q69 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s70 : nopt 8 q70 = false :=
  dead_of [(7, q7), (7, q8), (7, q9), (7, q13), (7, q23), (7, q24), (7, q25)] (good_cons s7 (good_cons s8 (good_cons s9 (good_cons s13 (good_cons s23 (good_cons s24 (good_cons s25 good_nil))))))) 8 q70 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s71 : nopt 8 q71 = false :=
  dead_of [(7, q10), (7, q11), (7, q12), (7, q13), (7, q26), (7, q27), (7, q28)] (good_cons s10 (good_cons s11 (good_cons s12 (good_cons s13 (good_cons s26 (good_cons s27 (good_cons s28 good_nil))))))) 8 q71 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s72 : nopt 8 q72 = false :=
  dead_of [(7, q14), (7, q16), (7, q19), (7, q20), (7, q23), (7, q26)] (good_cons s14 (good_cons s16 (good_cons s19 (good_cons s20 (good_cons s23 (good_cons s26 good_nil)))))) 8 q72 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s73 : nopt 8 q73 = false :=
  dead_of [(7, q14), (7, q17), (7, q18), (7, q21), (7, q24), (7, q27)] (good_cons s14 (good_cons s17 (good_cons s18 (good_cons s21 (good_cons s24 (good_cons s27 good_nil)))))) 8 q73 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s74 : nopt 8 q74 = false :=
  dead_of [(7, q15), (7, q16), (7, q18), (7, q22), (7, q25), (7, q28)] (good_cons s15 (good_cons s16 (good_cons s18 (good_cons s22 (good_cons s25 (good_cons s28 good_nil)))))) 8 q74 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s75 : nopt 8 q75 = false :=
  dead_of [(7, q29), (7, q38)] (good_cons s29 (good_cons s38 good_nil)) 8 q75 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s76 : nopt 8 q76 = false :=
  dead_of [(7, q29)] (good_cons s29 good_nil) 8 q76 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s77 : nopt 8 q77 = false :=
  dead_of [(7, q29), (7, q39)] (good_cons s29 (good_cons s39 good_nil)) 8 q77 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s78 : nopt 8 q78 = false :=
  dead_of [(7, q29)] (good_cons s29 good_nil) 8 q78 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s79 : nopt 8 q79 = false :=
  dead_of [(7, q29), (7, q40)] (good_cons s29 (good_cons s40 good_nil)) 8 q79 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s80 : nopt 8 q80 = false :=
  dead_of [(6, q0), (7, q3)] (good_cons s0 (good_cons s3 good_nil)) 8 q80 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s81 : nopt 8 q81 = false :=
  dead_of [(7, q29)] (good_cons s29 good_nil) 8 q81 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s82 : nopt 8 q82 = false :=
  dead_of [(6, q0), (7, q1), (7, q3), (7, q29), (7, q30), (7, q31), (7, q32), (7, q33), (7, q34), (7, q35), (7, q36), (7, q37), (7, q41), (7, q45), (7, q52)] (good_cons s0 (good_cons s1 (good_cons s3 (good_cons s29 (good_cons s30 (good_cons s31 (good_cons s32 (good_cons s33 (good_cons s34 (good_cons s35 (good_cons s36 (good_cons s37 (good_cons s41 (good_cons s45 (good_cons s52 good_nil))))))))))))))) 8 q82 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s83 : nopt 8 q83 = false :=
  dead_of [] good_nil 8 q83 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s84 : nopt 8 q84 = false :=
  dead_of [] good_nil 8 q84 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s85 : nopt 8 q85 = false :=
  dead_of [] good_nil 8 q85 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s86 : nopt 8 q86 = false :=
  dead_of [] good_nil 8 q86 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s87 : nopt 8 q87 = false :=
  dead_of [(7, q30)] (good_cons s30 good_nil) 8 q87 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s88 : nopt 8 q88 = false :=
  dead_of [(7, q30)] (good_cons s30 good_nil) 8 q88 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s89 : nopt 8 q89 = false :=
  dead_of [(7, q30)] (good_cons s30 good_nil) 8 q89 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s90 : nopt 8 q90 = false :=
  dead_of [(7, q31)] (good_cons s31 good_nil) 8 q90 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s91 : nopt 8 q91 = false :=
  dead_of [(7, q31)] (good_cons s31 good_nil) 8 q91 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s92 : nopt 8 q92 = false :=
  dead_of [(7, q31)] (good_cons s31 good_nil) 8 q92 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s93 : nopt 8 q93 = false :=
  dead_of [] good_nil 8 q93 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s94 : nopt 8 q94 = false :=
  dead_of [(7, q32)] (good_cons s32 good_nil) 8 q94 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s95 : nopt 8 q95 = false :=
  dead_of [(7, q32)] (good_cons s32 good_nil) 8 q95 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s96 : nopt 8 q96 = false :=
  dead_of [(7, q32)] (good_cons s32 good_nil) 8 q96 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s97 : nopt 8 q97 = false :=
  dead_of [] good_nil 8 q97 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s98 : nopt 8 q98 = false :=
  dead_of [] good_nil 8 q98 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s99 : nopt 8 q99 = false :=
  dead_of [(7, q33), (7, q42)] (good_cons s33 (good_cons s42 good_nil)) 8 q99 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s100 : nopt 8 q100 = false :=
  dead_of [] good_nil 8 q100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s101 : nopt 8 q101 = false :=
  dead_of [(7, q33), (7, q43)] (good_cons s33 (good_cons s43 good_nil)) 8 q101 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s102 : nopt 8 q102 = false :=
  dead_of [(7, q33), (7, q44)] (good_cons s33 (good_cons s44 good_nil)) 8 q102 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s103 : nopt 8 q103 = false :=
  dead_of [] good_nil 8 q103 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s104 : nopt 8 q104 = false :=
  dead_of [] good_nil 8 q104 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s105 : nopt 8 q105 = false :=
  dead_of [(7, q34)] (good_cons s34 good_nil) 8 q105 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s106 : nopt 8 q106 = false :=
  dead_of [(7, q34)] (good_cons s34 good_nil) 8 q106 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s107 : nopt 8 q107 = false :=
  dead_of [(7, q34)] (good_cons s34 good_nil) 8 q107 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s108 : nopt 8 q108 = false :=
  dead_of [] good_nil 8 q108 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s109 : nopt 8 q109 = false :=
  dead_of [(7, q46)] (good_cons s46 good_nil) 8 q109 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s110 : nopt 8 q110 = false :=
  dead_of [] good_nil 8 q110 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s111 : nopt 8 q111 = false :=
  dead_of [(7, q4)] (good_cons s4 good_nil) 8 q111 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s112 : nopt 8 q112 = false :=
  dead_of [(7, q4), (7, q35), (7, q47)] (good_cons s4 (good_cons s35 (good_cons s47 good_nil))) 8 q112 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s113 : nopt 8 q113 = false :=
  dead_of [] good_nil 8 q113 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s114 : nopt 8 q114 = false :=
  dead_of [(7, q5)] (good_cons s5 good_nil) 8 q114 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s115 : nopt 8 q115 = false :=
  dead_of [(7, q5), (7, q35), (7, q48)] (good_cons s5 (good_cons s35 (good_cons s48 good_nil))) 8 q115 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s116 : nopt 8 q116 = false :=
  dead_of [(7, q6), (7, q35), (7, q49), (7, q53)] (good_cons s6 (good_cons s35 (good_cons s49 (good_cons s53 good_nil)))) 8 q116 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s117 : nopt 8 q117 = false :=
  dead_of [] good_nil 8 q117 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s118 : nopt 8 q118 = false :=
  dead_of [(7, q50)] (good_cons s50 good_nil) 8 q118 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s119 : nopt 8 q119 = false :=
  dead_of [(7, q51)] (good_cons s51 good_nil) 8 q119 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s120 : nopt 8 q120 = false :=
  dead_of [(7, q36)] (good_cons s36 good_nil) 8 q120 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s121 : nopt 8 q121 = false :=
  dead_of [(7, q36)] (good_cons s36 good_nil) 8 q121 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s122 : nopt 8 q122 = false :=
  dead_of [(7, q36)] (good_cons s36 good_nil) 8 q122 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s123 : nopt 8 q123 = false :=
  dead_of [] good_nil 8 q123 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s124 : nopt 8 q124 = false :=
  dead_of [(7, q51)] (good_cons s51 good_nil) 8 q124 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s125 : nopt 8 q125 = false :=
  dead_of [] good_nil 8 q125 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s126 : nopt 8 q126 = false :=
  dead_of [] good_nil 8 q126 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s127 : nopt 8 q127 = false :=
  dead_of [(7, q37), (7, q42)] (good_cons s37 (good_cons s42 good_nil)) 8 q127 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s128 : nopt 8 q128 = false :=
  dead_of [] good_nil 8 q128 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s129 : nopt 8 q129 = false :=
  dead_of [(7, q37), (7, q43)] (good_cons s37 (good_cons s43 good_nil)) 8 q129 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s130 : nopt 8 q130 = false :=
  dead_of [(7, q37), (7, q44)] (good_cons s37 (good_cons s44 good_nil)) 8 q130 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s131 : nopt 8 q131 = false :=
  dead_of [] good_nil 8 q131 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s132 : nopt 8 q132 = false :=
  dead_of [] good_nil 8 q132 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s133 : nopt 8 q133 = false :=
  dead_of [] good_nil 8 q133 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s134 : nopt 8 q134 = false :=
  dead_of [(7, q38), (7, q39), (7, q46)] (good_cons s38 (good_cons s39 (good_cons s46 good_nil))) 8 q134 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s135 : nopt 8 q135 = false :=
  dead_of [(7, q38), (7, q40)] (good_cons s38 (good_cons s40 good_nil)) 8 q135 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s136 : nopt 8 q136 = false :=
  dead_of [(7, q7)] (good_cons s7 good_nil) 8 q136 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s137 : nopt 8 q137 = false :=
  dead_of [(7, q7), (7, q38), (7, q41), (7, q42), (7, q47)] (good_cons s7 (good_cons s38 (good_cons s41 (good_cons s42 (good_cons s47 good_nil))))) 8 q137 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s138 : nopt 8 q138 = false :=
  dead_of [(7, q39), (7, q40)] (good_cons s39 (good_cons s40 good_nil)) 8 q138 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s139 : nopt 8 q139 = false :=
  dead_of [(7, q8)] (good_cons s8 good_nil) 8 q139 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s140 : nopt 8 q140 = false :=
  dead_of [(7, q8), (7, q39), (7, q41), (7, q43), (7, q48)] (good_cons s8 (good_cons s39 (good_cons s41 (good_cons s43 (good_cons s48 good_nil))))) 8 q140 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s141 : nopt 8 q141 = false :=
  dead_of [(7, q9), (7, q40), (7, q41), (7, q44), (7, q49), (7, q54)] (good_cons s9 (good_cons s40 (good_cons s41 (good_cons s44 (good_cons s49 (good_cons s54 good_nil)))))) 8 q141 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s142 : nopt 8 q142 = false :=
  dead_of [] good_nil 8 q142 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s143 : nopt 8 q143 = false :=
  dead_of [(7, q50)] (good_cons s50 good_nil) 8 q143 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s144 : nopt 8 q144 = false :=
  dead_of [] good_nil 8 q144 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s145 : nopt 8 q145 = false :=
  dead_of [(7, q51)] (good_cons s51 good_nil) 8 q145 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s146 : nopt 8 q146 = false :=
  dead_of [(7, q2)] (good_cons s2 good_nil) 8 q146 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s147 : nopt 8 q147 = false :=
  dead_of [] good_nil 8 q147 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s148 : nopt 8 q148 = false :=
  dead_of [(7, q42), (7, q43), (7, q44)] (good_cons s42 (good_cons s43 (good_cons s44 good_nil))) 8 q148 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s149 : nopt 8 q149 = false :=
  dead_of [] good_nil 8 q149 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s150 : nopt 8 q150 = false :=
  dead_of [(7, q51)] (good_cons s51 good_nil) 8 q150 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s151 : nopt 8 q151 = false :=
  dead_of [(7, q46)] (good_cons s46 good_nil) 8 q151 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s152 : nopt 8 q152 = false :=
  dead_of [] good_nil 8 q152 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s153 : nopt 8 q153 = false :=
  dead_of [(7, q10)] (good_cons s10 good_nil) 8 q153 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s154 : nopt 8 q154 = false :=
  dead_of [(7, q10), (7, q45), (7, q47)] (good_cons s10 (good_cons s45 (good_cons s47 good_nil))) 8 q154 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s155 : nopt 8 q155 = false :=
  dead_of [] good_nil 8 q155 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s156 : nopt 8 q156 = false :=
  dead_of [(7, q11)] (good_cons s11 good_nil) 8 q156 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s157 : nopt 8 q157 = false :=
  dead_of [(7, q11), (7, q45), (7, q48)] (good_cons s11 (good_cons s45 (good_cons s48 good_nil))) 8 q157 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s158 : nopt 8 q158 = false :=
  dead_of [(7, q12), (7, q45), (7, q49), (7, q55)] (good_cons s12 (good_cons s45 (good_cons s49 (good_cons s55 good_nil)))) 8 q158 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s159 : nopt 8 q159 = false :=
  dead_of [] good_nil 8 q159 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s160 : nopt 8 q160 = false :=
  dead_of [(7, q50)] (good_cons s50 good_nil) 8 q160 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s161 : nopt 8 q161 = false :=
  dead_of [(7, q51)] (good_cons s51 good_nil) 8 q161 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s162 : nopt 8 q162 = false :=
  dead_of [] good_nil 8 q162 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s163 : nopt 8 q163 = false :=
  dead_of [(7, q51)] (good_cons s51 good_nil) 8 q163 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s164 : nopt 8 q164 = false :=
  dead_of [] good_nil 8 q164 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s165 : nopt 8 q165 = false :=
  dead_of [(7, q2), (7, q13), (7, q46), (7, q47), (7, q48), (7, q49), (7, q50), (7, q51), (7, q56), (7, q57)] (good_cons s2 (good_cons s13 (good_cons s46 (good_cons s47 (good_cons s48 (good_cons s49 (good_cons s50 (good_cons s51 (good_cons s56 (good_cons s57 good_nil)))))))))) 8 q165 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s166 : nopt 8 q166 = false :=
  dead_of [(7, q52)] (good_cons s52 good_nil) 8 q166 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s167 : nopt 8 q167 = false :=
  dead_of [(7, q52)] (good_cons s52 good_nil) 8 q167 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s168 : nopt 8 q168 = false :=
  dead_of [(7, q52)] (good_cons s52 good_nil) 8 q168 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s169 : nopt 8 q169 = false :=
  dead_of [] good_nil 8 q169 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s170 : nopt 8 q170 = false :=
  dead_of [] good_nil 8 q170 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s171 : nopt 8 q171 = false :=
  dead_of [] good_nil 8 q171 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s172 : nopt 8 q172 = false :=
  dead_of [] good_nil 8 q172 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s173 : nopt 8 q173 = false :=
  dead_of [] good_nil 8 q173 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s174 : nopt 8 q174 = false :=
  dead_of [] good_nil 8 q174 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s175 : nopt 8 q175 = false :=
  dead_of [] good_nil 8 q175 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s176 : nopt 8 q176 = false :=
  dead_of [] good_nil 8 q176 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s177 : nopt 8 q177 = false :=
  dead_of [(6, q0), (7, q14)] (good_cons s0 (good_cons s14 good_nil)) 8 q177 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s178 : nopt 8 q178 = false :=
  dead_of [] good_nil 8 q178 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s179 : nopt 8 q179 = false :=
  dead_of [] good_nil 8 q179 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s180 : nopt 8 q180 = false :=
  dead_of [] good_nil 8 q180 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s181 : nopt 8 q181 = false :=
  dead_of [(6, q0), (7, q15)] (good_cons s0 (good_cons s15 good_nil)) 8 q181 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s182 : nopt 8 q182 = false :=
  dead_of [] good_nil 8 q182 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s183 : nopt 8 q183 = false :=
  dead_of [(6, q0), (7, q16)] (good_cons s0 (good_cons s16 good_nil)) 8 q183 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s184 : nopt 8 q184 = false :=
  dead_of [(6, q0), (7, q17)] (good_cons s0 (good_cons s17 good_nil)) 8 q184 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s185 : nopt 8 q185 = false :=
  dead_of [(6, q0), (7, q18), (7, q53), (7, q54), (7, q55)] (good_cons s0 (good_cons s18 (good_cons s53 (good_cons s54 (good_cons s55 good_nil))))) 8 q185 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s186 : nopt 8 q186 = false :=
  dead_of [] good_nil 8 q186 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s187 : nopt 8 q187 = false :=
  dead_of [] good_nil 8 q187 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s188 : nopt 8 q188 = false :=
  dead_of [] good_nil 8 q188 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s189 : nopt 8 q189 = false :=
  dead_of [] good_nil 8 q189 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s190 : nopt 8 q190 = false :=
  dead_of [] good_nil 8 q190 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s191 : nopt 8 q191 = false :=
  dead_of [] good_nil 8 q191 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s192 : nopt 8 q192 = false :=
  dead_of [(7, q20)] (good_cons s20 good_nil) 8 q192 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s193 : nopt 8 q193 = false :=
  dead_of [(7, q21), (7, q53), (7, q56)] (good_cons s21 (good_cons s53 (good_cons s56 good_nil))) 8 q193 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s194 : nopt 8 q194 = false :=
  dead_of [(7, q22), (7, q53), (7, q57)] (good_cons s22 (good_cons s53 (good_cons s57 good_nil))) 8 q194 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s195 : nopt 8 q195 = false :=
  dead_of [] good_nil 8 q195 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s196 : nopt 8 q196 = false :=
  dead_of [] good_nil 8 q196 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s197 : nopt 8 q197 = false :=
  dead_of [(7, q23)] (good_cons s23 good_nil) 8 q197 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s198 : nopt 8 q198 = false :=
  dead_of [(7, q24), (7, q54), (7, q56)] (good_cons s24 (good_cons s54 (good_cons s56 good_nil))) 8 q198 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s199 : nopt 8 q199 = false :=
  dead_of [(7, q25), (7, q54), (7, q57)] (good_cons s25 (good_cons s54 (good_cons s57 good_nil))) 8 q199 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s200 : nopt 8 q200 = false :=
  dead_of [(7, q26)] (good_cons s26 good_nil) 8 q200 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s201 : nopt 8 q201 = false :=
  dead_of [(7, q27), (7, q55), (7, q56)] (good_cons s27 (good_cons s55 (good_cons s56 good_nil))) 8 q201 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s202 : nopt 8 q202 = false :=
  dead_of [(7, q28), (7, q55), (7, q57)] (good_cons s28 (good_cons s55 (good_cons s57 good_nil))) 8 q202 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s203 : nopt 8 q203 = false :=
  dead_of [] good_nil 8 q203 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s204 : nopt 8 q204 = false :=
  dead_of [] good_nil 8 q204 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s205 : nopt 8 q205 = false :=
  dead_of [] good_nil 8 q205 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s206 : nopt 8 q206 = false :=
  dead_of [] good_nil 8 q206 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s207 : nopt 8 q207 = false :=
  dead_of [] good_nil 8 q207 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s208 : nopt 8 q208 = false :=
  dead_of [] good_nil 8 q208 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s209 : nopt 8 q209 = false :=
  dead_of [] good_nil 8 q209 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s210 : nopt 8 q210 = false :=
  dead_of [] good_nil 8 q210 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s211 : nopt 8 q211 = false :=
  dead_of [] good_nil 8 q211 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s212 : nopt 8 q212 = false :=
  dead_of [] good_nil 8 q212 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s213 : nopt 8 q213 = false :=
  dead_of [] good_nil 8 q213 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s214 : nopt 8 q214 = false :=
  dead_of [] good_nil 8 q214 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s215 : nopt 8 q215 = false :=
  dead_of [] good_nil 8 q215 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s216 : nopt 8 q216 = false :=
  dead_of [] good_nil 8 q216 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s217 : nopt 8 q217 = false :=
  dead_of [] good_nil 8 q217 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s218 : nopt 8 q218 = false :=
  dead_of [] good_nil 8 q218 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s219 : nopt 8 q219 = false :=
  dead_of [] good_nil 8 q219 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s220 : nopt 8 q220 = false :=
  dead_of [] good_nil 8 q220 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s221 : nopt 8 q221 = false :=
  dead_of [] good_nil 8 q221 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s222 : nopt 8 q222 = false :=
  dead_of [] good_nil 8 q222 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s223 : nopt 8 q223 = false :=
  dead_of [] good_nil 8 q223 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s224 : nopt 8 q224 = false :=
  dead_of [] good_nil 8 q224 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s225 : nopt 9 q225 = false :=
  dead_of [(8, q58), (8, q59), (8, q60), (8, q61), (8, q62), (8, q63), (8, q64), (8, q65)] (good_cons s58 (good_cons s59 (good_cons s60 (good_cons s61 (good_cons s62 (good_cons s63 (good_cons s64 (good_cons s65 good_nil)))))))) 9 q225 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s226 : nopt 9 q226 = false :=
  dead_of [(8, q66), (8, q67), (8, q68), (8, q69), (8, q70), (8, q71), (8, q72), (8, q73), (8, q74)] (good_cons s66 (good_cons s67 (good_cons s68 (good_cons s69 (good_cons s70 (good_cons s71 (good_cons s72 (good_cons s73 (good_cons s74 good_nil))))))))) 9 q226 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s227 : nopt 9 q227 = false :=
  dead_of [(8, q75), (8, q77), (8, q81), (8, q97), (8, q109), (8, q125), (8, q134), (8, q151), (8, q175), (8, q179), (8, q203), (8, q206), (8, q209), (8, q213), (8, q217)] (good_cons s75 (good_cons s77 (good_cons s81 (good_cons s97 (good_cons s109 (good_cons s125 (good_cons s134 (good_cons s151 (good_cons s175 (good_cons s179 (good_cons s203 (good_cons s206 (good_cons s209 (good_cons s213 (good_cons s217 good_nil))))))))))))))) 9 q227 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s228 : nopt 9 q228 = false :=
  dead_of [] good_nil 9 q228 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s229 : nopt 9 q229 = false :=
  dead_of [] good_nil 9 q229 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s230 : nopt 9 q230 = false :=
  dead_of [(8, q75), (8, q78), (8, q79), (8, q98), (8, q110), (8, q126), (8, q135), (8, q152), (8, q176), (8, q180), (8, q204), (8, q207), (8, q210), (8, q214), (8, q218)] (good_cons s75 (good_cons s78 (good_cons s79 (good_cons s98 (good_cons s110 (good_cons s126 (good_cons s135 (good_cons s152 (good_cons s176 (good_cons s180 (good_cons s204 (good_cons s207 (good_cons s210 (good_cons s214 (good_cons s218 good_nil))))))))))))))) 9 q230 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s231 : nopt 9 q231 = false :=
  dead_of [] good_nil 9 q231 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s232 : nopt 9 q232 = false :=
  dead_of [(6, q0), (7, q15), (8, q66), (8, q80), (8, q111), (8, q136), (8, q153), (8, q177)] (good_cons s0 (good_cons s15 (good_cons s66 (good_cons s80 (good_cons s111 (good_cons s136 (good_cons s153 (good_cons s177 good_nil)))))))) 9 q232 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s233 : nopt 9 q233 = false :=
  dead_of [] good_nil 9 q233 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s234 : nopt 9 q234 = false :=
  dead_of [(6, q0), (7, q3), (7, q14), (8, q58), (8, q66), (8, q75), (8, q76), (8, q82), (8, q84), (8, q87), (8, q90), (8, q94), (8, q99), (8, q105), (8, q112), (8, q120), (8, q127), (8, q137), (8, q154), (8, q166), (8, q172), (8, q181)] (good_cons s0 (good_cons s3 (good_cons s14 (good_cons s58 (good_cons s66 (good_cons s75 (good_cons s76 (good_cons s82 (good_cons s84 (good_cons s87 (good_cons s90 (good_cons s94 (good_cons s99 (good_cons s105 (good_cons s112 (good_cons s120 (good_cons s127 (good_cons s137 (good_cons s154 (good_cons s166 (good_cons s172 (good_cons s181 good_nil)))))))))))))))))))))) 9 q234 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s235 : nopt 9 q235 = false :=
  dead_of [(8, q76), (8, q77), (8, q79), (8, q100), (8, q113), (8, q128), (8, q138), (8, q155), (8, q178), (8, q182), (8, q205), (8, q208), (8, q211), (8, q215), (8, q219)] (good_cons s76 (good_cons s77 (good_cons s79 (good_cons s100 (good_cons s113 (good_cons s128 (good_cons s138 (good_cons s155 (good_cons s178 (good_cons s182 (good_cons s205 (good_cons s208 (good_cons s211 (good_cons s215 (good_cons s219 good_nil))))))))))))))) 9 q235 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s236 : nopt 9 q236 = false :=
  dead_of [] good_nil 9 q236 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s237 : nopt 9 q237 = false :=
  dead_of [(6, q0), (7, q17), (8, q67), (8, q80), (8, q114), (8, q139), (8, q156), (8, q183)] (good_cons s0 (good_cons s17 (good_cons s67 (good_cons s80 (good_cons s114 (good_cons s139 (good_cons s156 (good_cons s183 good_nil)))))))) 9 q237 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s238 : nopt 9 q238 = false :=
  dead_of [] good_nil 9 q238 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s239 : nopt 9 q239 = false :=
  dead_of [(6, q0), (7, q3), (7, q16), (8, q59), (8, q67), (8, q77), (8, q78), (8, q82), (8, q85), (8, q88), (8, q91), (8, q95), (8, q101), (8, q106), (8, q115), (8, q121), (8, q129), (8, q140), (8, q157), (8, q167), (8, q173), (8, q184)] (good_cons s0 (good_cons s3 (good_cons s16 (good_cons s59 (good_cons s67 (good_cons s77 (good_cons s78 (good_cons s82 (good_cons s85 (good_cons s88 (good_cons s91 (good_cons s95 (good_cons s101 (good_cons s106 (good_cons s115 (good_cons s121 (good_cons s129 (good_cons s140 (good_cons s157 (good_cons s167 (good_cons s173 (good_cons s184 good_nil)))))))))))))))))))))) 9 q239 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s240 : nopt 9 q240 = false :=
  dead_of [(6, q0), (7, q19), (8, q60), (8, q68), (8, q79), (8, q80), (8, q81), (8, q82), (8, q83), (8, q86), (8, q89), (8, q92), (8, q96), (8, q102), (8, q107), (8, q116), (8, q122), (8, q130), (8, q141), (8, q158), (8, q168), (8, q174), (8, q185)] (good_cons s0 (good_cons s19 (good_cons s60 (good_cons s68 (good_cons s79 (good_cons s80 (good_cons s81 (good_cons s82 (good_cons s83 (good_cons s86 (good_cons s89 (good_cons s92 (good_cons s96 (good_cons s102 (good_cons s107 (good_cons s116 (good_cons s122 (good_cons s130 (good_cons s141 (good_cons s158 (good_cons s168 (good_cons s174 (good_cons s185 good_nil))))))))))))))))))))))) 9 q240 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s241 : nopt 9 q241 = false :=
  dead_of [(8, q83)] (good_cons s83 good_nil) 9 q241 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s242 : nopt 9 q242 = false :=
  dead_of [(8, q84), (8, q85), (8, q86), (8, q93), (8, q103), (8, q117), (8, q131), (8, q142), (8, q159), (8, q203), (8, q204), (8, q205)] (good_cons s84 (good_cons s85 (good_cons s86 (good_cons s93 (good_cons s103 (good_cons s117 (good_cons s131 (good_cons s142 (good_cons s159 (good_cons s203 (good_cons s204 (good_cons s205 good_nil)))))))))))) 9 q242 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s243 : nopt 9 q243 = false :=
  dead_of [] good_nil 9 q243 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s244 : nopt 9 q244 = false :=
  dead_of [] good_nil 9 q244 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s245 : nopt 9 q245 = false :=
  dead_of [] good_nil 9 q245 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s246 : nopt 9 q246 = false :=
  dead_of [] good_nil 9 q246 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s247 : nopt 9 q247 = false :=
  dead_of [(8, q87), (8, q88), (8, q89), (8, q93), (8, q104), (8, q118), (8, q132), (8, q143), (8, q160), (8, q186), (8, q187), (8, q206), (8, q207), (8, q208), (8, q212), (8, q216), (8, q220), (8, q221)] (good_cons s87 (good_cons s88 (good_cons s89 (good_cons s93 (good_cons s104 (good_cons s118 (good_cons s132 (good_cons s143 (good_cons s160 (good_cons s186 (good_cons s187 (good_cons s206 (good_cons s207 (good_cons s208 (good_cons s212 (good_cons s216 (good_cons s220 (good_cons s221 good_nil)))))))))))))))))) 9 q247 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s248 : nopt 9 q248 = false :=
  dead_of [] good_nil 9 q248 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s249 : nopt 9 q249 = false :=
  dead_of [(8, q90), (8, q91), (8, q92), (8, q93), (8, q144)] (good_cons s90 (good_cons s91 (good_cons s92 (good_cons s93 (good_cons s144 good_nil))))) 9 q249 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s250 : nopt 9 q250 = false :=
  dead_of [(8, q94), (8, q95), (8, q96), (8, q103), (8, q119), (8, q133), (8, q145), (8, q161), (8, q188), (8, q189), (8, q209), (8, q210), (8, q211), (8, q212), (8, q222)] (good_cons s94 (good_cons s95 (good_cons s96 (good_cons s103 (good_cons s119 (good_cons s133 (good_cons s145 (good_cons s161 (good_cons s188 (good_cons s189 (good_cons s209 (good_cons s210 (good_cons s211 (good_cons s212 (good_cons s222 good_nil))))))))))))))) 9 q250 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s251 : nopt 9 q251 = false :=
  dead_of [(8, q62), (8, q146)] (good_cons s62 (good_cons s146 good_nil)) 9 q251 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s252 : nopt 9 q252 = false :=
  dead_of [] good_nil 9 q252 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s253 : nopt 9 q253 = false :=
  dead_of [(8, q147)] (good_cons s147 good_nil) 9 q253 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s254 : nopt 9 q254 = false :=
  dead_of [] good_nil 9 q254 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s255 : nopt 9 q255 = false :=
  dead_of [(8, q61), (8, q97), (8, q98), (8, q99), (8, q100), (8, q101), (8, q102), (8, q103), (8, q104), (8, q108), (8, q123), (8, q148), (8, q162)] (good_cons s61 (good_cons s97 (good_cons s98 (good_cons s99 (good_cons s100 (good_cons s101 (good_cons s102 (good_cons s103 (good_cons s104 (good_cons s108 (good_cons s123 (good_cons s148 (good_cons s162 good_nil))))))))))))) 9 q255 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s256 : nopt 9 q256 = false :=
  dead_of [(8, q105), (8, q106), (8, q107), (8, q108), (8, q119), (8, q149), (8, q150), (8, q163), (8, q190), (8, q191), (8, q213), (8, q214), (8, q215), (8, q216), (8, q223)] (good_cons s105 (good_cons s106 (good_cons s107 (good_cons s108 (good_cons s119 (good_cons s149 (good_cons s150 (good_cons s163 (good_cons s190 (good_cons s191 (good_cons s213 (good_cons s214 (good_cons s215 (good_cons s216 (good_cons s223 good_nil))))))))))))))) 9 q256 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s257 : nopt 9 q257 = false :=
  dead_of [] good_nil 9 q257 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s258 : nopt 9 q258 = false :=
  dead_of [] good_nil 9 q258 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s259 : nopt 9 q259 = false :=
  dead_of [(7, q2), (8, q62), (8, q69), (8, q109), (8, q110), (8, q111), (8, q112), (8, q113), (8, q114), (8, q115), (8, q116), (8, q117), (8, q118), (8, q119), (8, q124), (8, q164), (8, q165), (8, q169), (8, q192), (8, q193), (8, q194)] (good_cons s2 (good_cons s62 (good_cons s69 (good_cons s109 (good_cons s110 (good_cons s111 (good_cons s112 (good_cons s113 (good_cons s114 (good_cons s115 (good_cons s116 (good_cons s117 (good_cons s118 (good_cons s119 (good_cons s124 (good_cons s164 (good_cons s165 (good_cons s169 (good_cons s192 (good_cons s193 (good_cons s194 good_nil))))))))))))))))))))) 9 q259 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s260 : nopt 9 q260 = false :=
  dead_of [(8, q120), (8, q121), (8, q122), (8, q123), (8, q124), (8, q131), (8, q145), (8, q163), (8, q195), (8, q196), (8, q217), (8, q218), (8, q219), (8, q220), (8, q224)] (good_cons s120 (good_cons s121 (good_cons s122 (good_cons s123 (good_cons s124 (good_cons s131 (good_cons s145 (good_cons s163 (good_cons s195 (good_cons s196 (good_cons s217 (good_cons s218 (good_cons s219 (good_cons s220 (good_cons s224 good_nil))))))))))))))) 9 q260 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s261 : nopt 9 q261 = false :=
  dead_of [(8, q65), (8, q146)] (good_cons s65 (good_cons s146 good_nil)) 9 q261 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s262 : nopt 9 q262 = false :=
  dead_of [] good_nil 9 q262 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s263 : nopt 9 q263 = false :=
  dead_of [(8, q147)] (good_cons s147 good_nil) 9 q263 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s264 : nopt 9 q264 = false :=
  dead_of [] good_nil 9 q264 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s265 : nopt 9 q265 = false :=
  dead_of [(8, q63), (8, q125), (8, q126), (8, q127), (8, q128), (8, q129), (8, q130), (8, q131), (8, q132), (8, q133), (8, q148), (8, q149), (8, q164)] (good_cons s63 (good_cons s125 (good_cons s126 (good_cons s127 (good_cons s128 (good_cons s129 (good_cons s130 (good_cons s131 (good_cons s132 (good_cons s133 (good_cons s148 (good_cons s149 (good_cons s164 good_nil))))))))))))) 9 q265 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s266 : nopt 9 q266 = false :=
  dead_of [(8, q64), (8, q70), (8, q134), (8, q135), (8, q136), (8, q137), (8, q138), (8, q139), (8, q140), (8, q141), (8, q142), (8, q143), (8, q144), (8, q145), (8, q146), (8, q147), (8, q148), (8, q150), (8, q165), (8, q170), (8, q197), (8, q198), (8, q199)] (good_cons s64 (good_cons s70 (good_cons s134 (good_cons s135 (good_cons s136 (good_cons s137 (good_cons s138 (good_cons s139 (good_cons s140 (good_cons s141 (good_cons s142 (good_cons s143 (good_cons s144 (good_cons s145 (good_cons s146 (good_cons s147 (good_cons s148 (good_cons s150 (good_cons s165 (good_cons s170 (good_cons s197 (good_cons s198 (good_cons s199 good_nil))))))))))))))))))))))) 9 q266 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s267 : nopt 9 q267 = false :=
  dead_of [(7, q2), (8, q65), (8, q71), (8, q151), (8, q152), (8, q153), (8, q154), (8, q155), (8, q156), (8, q157), (8, q158), (8, q159), (8, q160), (8, q161), (8, q162), (8, q163), (8, q165), (8, q171), (8, q200), (8, q201), (8, q202)] (good_cons s2 (good_cons s65 (good_cons s71 (good_cons s151 (good_cons s152 (good_cons s153 (good_cons s154 (good_cons s155 (good_cons s156 (good_cons s157 (good_cons s158 (good_cons s159 (good_cons s160 (good_cons s161 (good_cons s162 (good_cons s163 (good_cons s165 (good_cons s171 (good_cons s200 (good_cons s201 (good_cons s202 good_nil))))))))))))))))))))) 9 q267 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s268 : nopt 9 q268 = false :=
  dead_of [(8, q166), (8, q167), (8, q168), (8, q169), (8, q170), (8, q171), (8, q176), (8, q182), (8, q221), (8, q222), (8, q223), (8, q224)] (good_cons s166 (good_cons s167 (good_cons s168 (good_cons s169 (good_cons s170 (good_cons s171 (good_cons s176 (good_cons s182 (good_cons s221 (good_cons s222 (good_cons s223 (good_cons s224 good_nil)))))))))))) 9 q268 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s269 : nopt 9 q269 = false :=
  dead_of [(8, q172), (8, q173), (8, q174)] (good_cons s172 (good_cons s173 (good_cons s174 good_nil))) 9 q269 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s270 : nopt 9 q270 = false :=
  dead_of [] good_nil 9 q270 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s271 : nopt 9 q271 = false :=
  dead_of [] good_nil 9 q271 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s272 : nopt 9 q272 = false :=
  dead_of [] good_nil 9 q272 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s273 : nopt 9 q273 = false :=
  dead_of [(6, q0), (7, q19), (8, q72), (8, q177), (8, q183), (8, q192), (8, q197), (8, q200)] (good_cons s0 (good_cons s19 (good_cons s72 (good_cons s177 (good_cons s183 (good_cons s192 (good_cons s197 (good_cons s200 good_nil)))))))) 9 q273 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s274 : nopt 9 q274 = false :=
  dead_of [(6, q0), (7, q17), (8, q73), (8, q175), (8, q176), (8, q177), (8, q178), (8, q184), (8, q185), (8, q186), (8, q188), (8, q190), (8, q193), (8, q195), (8, q198), (8, q201)] (good_cons s0 (good_cons s17 (good_cons s73 (good_cons s175 (good_cons s176 (good_cons s177 (good_cons s178 (good_cons s184 (good_cons s185 (good_cons s186 (good_cons s188 (good_cons s190 (good_cons s193 (good_cons s195 (good_cons s198 (good_cons s201 good_nil)))))))))))))))) 9 q274 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s275 : nopt 9 q275 = false :=
  dead_of [(6, q0), (7, q15), (8, q74), (8, q179), (8, q180), (8, q181), (8, q182), (8, q183), (8, q185), (8, q187), (8, q189), (8, q191), (8, q194), (8, q196), (8, q199), (8, q202)] (good_cons s0 (good_cons s15 (good_cons s74 (good_cons s179 (good_cons s180 (good_cons s181 (good_cons s182 (good_cons s183 (good_cons s185 (good_cons s187 (good_cons s189 (good_cons s191 (good_cons s194 (good_cons s196 (good_cons s199 (good_cons s202 good_nil)))))))))))))))) 9 q275 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s276 : nopt 9 q276 = false :=
  dead_of [] good_nil 9 q276 (by decide +kernel)

def Ltop : List (ℕ × List ℕ) := [(9, q225), (9, q226), (9, q227), (9, q228), (9, q229), (9, q230), (9, q231), (9, q232), (9, q233), (9, q234), (9, q235), (9, q236), (9, q237), (9, q238), (9, q239), (9, q240), (9, q241), (9, q242), (9, q243), (9, q244), (9, q245), (9, q246), (9, q247), (9, q248), (9, q249), (9, q250), (9, q251), (9, q252), (9, q253), (9, q254), (9, q255), (9, q256), (9, q257), (9, q258), (9, q259), (9, q260), (9, q261), (9, q262), (9, q263), (9, q264), (9, q265), (9, q266), (9, q267), (9, q268), (9, q269), (9, q270), (9, q271), (9, q272), (9, q273), (9, q274), (9, q275), (9, q276)]

theorem gtop : Good Ltop := (good_cons s225 (good_cons s226 (good_cons s227 (good_cons s228 (good_cons s229 (good_cons s230 (good_cons s231 (good_cons s232 (good_cons s233 (good_cons s234 (good_cons s235 (good_cons s236 (good_cons s237 (good_cons s238 (good_cons s239 (good_cons s240 (good_cons s241 (good_cons s242 (good_cons s243 (good_cons s244 (good_cons s245 (good_cons s246 (good_cons s247 (good_cons s248 (good_cons s249 (good_cons s250 (good_cons s251 (good_cons s252 (good_cons s253 (good_cons s254 (good_cons s255 (good_cons s256 (good_cons s257 (good_cons s258 (good_cons s259 (good_cons s260 (good_cons s261 (good_cons s262 (good_cons s263 (good_cons s264 (good_cons s265 (good_cons s266 (good_cons s267 (good_cons s268 (good_cons s269 (good_cons s270 (good_cons s271 (good_cons s272 (good_cons s273 (good_cons s274 (good_cons s275 (good_cons s276 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))

end Chain

def deadT (L : List (ℕ × List ℕ)) (m : ℕ) (c : List ℕ) : Bool :=
  sortK c (fun c2 => Bool.rec true false (noptT L m c2))

theorem deadT_dead (L : List (ℕ × List ℕ)) (hL : Good L) (m : ℕ) (c : List ℕ)
    (h : deadT L m c = true) : dead m c = true := by
  unfold deadT at h
  rw [sortK_eq, brec] at h
  rw [dead_eq]
  cases hn : nopt m (isort c)
  · rfl
  · have h2 := noptT_sound L hL m (isort c) hn
    rw [h2] at h
    exact absurd h (by decide)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem roots_ok :
    (rootsN (9 + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kids_okT : (allKids 9 (inputs.map BitVec.toNat)).all (deadT Ltop 9) = true := by
  decide +kernel

theorem kids_ok : (allKids 9 (inputs.map BitVec.toNat)).all (dead 9) = true := by
  have h := kids_okT
  rw [List.all_eq_true] at h ⊢
  exact fun c hc => deadT_dead Ltop gtop 9 c (h c hc)

theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 10 :=
  no_rep 10 (refute 9 inputs (by decide) roots_ok kids_ok target rfl)

end PEqualNP.Outside.L_meta_66057

theorem PEqualNP.Outside.L_meta_66057 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20428195 (5 * i.val + j.val)) C) :=
  fun ⟨C, h1, _, h3, h4⟩ => PEqualNP.Outside.L_meta_66057.main ⟨C, h1, h3, h4⟩
