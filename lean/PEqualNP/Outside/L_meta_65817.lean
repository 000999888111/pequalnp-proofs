import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65817
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x10000000) 64) 0x0) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7803c01e00f0) 64) 0x7803c01e00f0078) 64) 0x3c01e00f0000000) 64) 0x0) 64) 0x1fff
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3801c00e00700) 64) 0x3801c00e00700380) 64) 0x1c00e00700000000) 64) 0x0) 64) 0x7fffffe000
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1c00e007003801) 64) 0xc00e007003801c00) 64) 0xe007003800000000) 64) 0x1) 64) 0xffffff8000000000
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x20010008004002) 64) 0x10008004002001) 64) 0x8004000000000) 64) 0x1ffffffffffffe) 64) 0x0
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc006003001800c) 64) 0x6003001800c006) 64) 0x3001800fffffff) 64) 0xffe0000000000000) 64) 0x0
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3) 64) 0xffe0000000003ffe) 64) 0xfff8003ffffff
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x80040020010) 64) 0x80040020010008) 64) 0x40020010007ffc) 64) 0x7ffc001) 64) 0xfff0007ffc000000
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x44922491248924) 64) 0x4922491248924492) 64) 0x2491248920000000) 64) 0xfff8000000) 64) 0x0
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x89244922491248) 64) 0x9244922491248924) 64) 0x4922491240000000) 64) 0x1fff0000000000) 64) 0x0
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3241920c906483) 64) 0x241920c906483241) 64) 0x920c90648fff8000) 64) 0x0) 64) 0x0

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


-- AND and OR only. A word holds a wire's values on 156 pairs (a true cell, a false cell): bit i the
-- true cell of pair i, bit 156 + i its false cell. The target is 1 on every true cell and 0 on
-- every false cell.
abbrev W := BitVec 312
def ops (x y : W) : List W := [x &&& y, x ||| y]
-- the pairs a word has in the right order: 1 on the true cell, 0 on the false cell
def sep (x : W) : BitVec 156 := x.setWidth 156 &&& ~~~((x >>> 156).setWidth 156)
def cuts (ws : List W) : BitVec 156 := ws.foldr (fun w v => sep w ||| v) 0
def target : W := (0 : BitVec 156) ++ (-1 : BitVec 156)

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 156) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (156 + i.val) = false

theorem ops_differs (i : Fin 156) (a b : W) (z : W) (hz : z ∈ basicOps a b)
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

theorem sep_spec (a : W) (i : Fin 156) : (sep a).getLsbD i.val = true ↔ differs i a := by
  have hi : i.val < 156 := i.isLt
  simp [sep, differs, hi, Nat.add_comm]

theorem cuts_spec (ws : List W) (i : Fin 156) :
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
  change (cuts ws)[j] = (BitVec.allOnes 156)[j]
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
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 156) P60))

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

theorem negOne60 : (-1 : BitVec 156).toNat = M60 := by decide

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
  z = 0 ∨ z = BitVec.allOnes 312 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem or_all (x : W) : x ||| BitVec.allOnes 312 = BitVec.allOnes 312 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.or_true]

theorem all_or (x : W) : BitVec.allOnes 312 ||| x = BitVec.allOnes 312 := by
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

def bit (k : Fin 312) (z : W) : Bool := z[k.val]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 312) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem bit_zero (k : Fin 312) : (0 : W)[k.val] = false := by
  change (0#312)[k.val] = false
  simp

theorem bit_ones (k : Fin 312) : (BitVec.allOnes 312)[k.val] = true := by
  rw [BitVec.getElem_allOnes]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (BitVec.allOnes 312)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 312) :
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
    show ∀ x : W, x &&& BitVec.allOnes 312 = x from fun x => BitVec.and_allOnes]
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
    · exact False.elim ((by decide : target ≠ BitVec.allOnes 312) ones)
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


-- the vertex words, the cell of each of the 312 positions, and the graph
def inputs : List W := [bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11]

def cellU : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4]

def cellV : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 2, 3, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 2, 3, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 2, 3, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 2, 3, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 2, 3, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 2, 3, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 2, 3, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 2, 3, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 2, 3, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 2, 3, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 2, 3, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 2, 3]

def uOf (k : Fin 312) : Fin 5 := Fin.ofNat 5 (cellU.getD k.val 0)

def vOf (k : Fin 312) : Fin 5 := Fin.ofNat 5 (cellV.getD k.val 0)

def graph : Fin 5 → Fin 5 → Bool := (fun (u : Fin 5) (v : Fin 5) => (20417633 : ℕ).testBit (5 * u.val + v.val))

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 312,
    inputs.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 312, graph (uOf k) (vOf k) = bit k target := by
  decide +kernel

theorem no_rep (s : ℕ) (impossible : build basicOps target s inputs.toFinset → False) :
    ¬ PEqualNP.Represents.RepSizeAtMost graph s := by
  rintro ⟨C, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ C.gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hmono g hgm
    exact ⟨by simpa using hop, hlen⟩
  have he : ∀ k : Fin 312,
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

def w0 : ℕ := 0x7ffc000000
def w1 : ℕ := 0x1fff0000000000000
def w2 : ℕ := 0xfff80000000000000000000000
def w3 : ℕ := 0x1fff00000000000000000000000000
def w4 : ℕ := 0x3ffe0000000003ffe000fff8003ffffff
def w5 : ℕ := 0xfff800000000000000000000000000000000000
def w6 : ℕ := 0x8004002001000800400200100080040020010007ffc0000000007ffc001fff0007ffc000000
def w7 : ℕ := 0x8004002001000800400200100080040020010007fffffe0000007ffffffffffffffffffffff
def w8 : ℕ := 0x7803c01e00f007803c01e00f007803c01e00f000000000000000000000000000000000001fff
def w9 : ℕ := 0x7803c01e00f007803c01e00f007803c01e00f0007ffc0000000007ffc001fff0007ffc001fff
def w10 : ℕ := 0x3801c00e007003801c00e007003801c00e0070000000000000000000000000000007fffffe000
def w11 : ℕ := 0x3801c00e007003801c00e007003801c00e00700000003ffe0000000003ffe000fffffffffffff
def w12 : ℕ := 0x1c00e007003801c00e007003801c00e0070038000000000000000000000001ffffff8000000000
def w13 : ℕ := 0x1c00e007003801c00e007003801c00e007003800000003ffe0000000003fffffffff8003ffffff
def w14 : ℕ := 0x1f80fc07e03f01f80fc07e03f01f80fc07e03f000000000000000000000001ffffffffffffe000
def w15 : ℕ := 0x1f80fc07e03f01f80fc07e03f01f80fc07e03f00000003ffe0000000003fffffffffffffffffff
def w16 : ℕ := 0x2001000800400200100080040020010008004000000000001ffffffffffffe0000000000000000
def w17 : ℕ := 0x2001000800400200100080040020010008004000000003fffffffffffffffe000fff8003ffffff
def w18 : ℕ := 0x23811c08e047023811c08e047023811c08e04700000000001ffffffffffffe0000007fffffe000
def w19 : ℕ := 0x3241920c906483241920c906483241920c90648fff800000000000000000000000000000000000
def w20 : ℕ := 0x3241920c906483241920c906483241920c90648fff8000001ffffffffffffe0000000000000000
def w21 : ℕ := 0x3241920c906483241920c906483241920c90648fff8003ffe0000000003ffe000fff8003ffffff
def w22 : ℕ := 0x3241920c906483241920c906483241920c90648fff8003fffffffffffffffe000fff8003ffffff
def w23 : ℕ := 0x3249924c926493249924c926493249924c92649ffffffc0000000007ffc001fff0007ffc000000
def w24 : ℕ := 0x327993cc9e64f327993cc9e64f327993cc9e64ffff800000000000000000000000000000001fff
def w25 : ℕ := 0x33c19e0cf067833c19e0cf067833c19e0cf0678fff800000000000000000000000007fffffe000
def w26 : ℕ := 0x3c01e00f007803c01e00f007803c01e00f007800000000001fffffffffffffffffff8000000000
def w27 : ℕ := 0x3e41f20f907c83e41f20f907c83e41f20f907c8fff80000000000000000001ffffff8000000000
def w28 : ℕ := 0x4492249124892449224912489244922491248920000000000000fff80000000000000000000000
def w29 : ℕ := 0x4492249124892449224912489244922491248920000003ffe000fff8003ffe000fff8003ffffff
def w30 : ℕ := 0x449a24d126893449a24d126893449a24d1268930007ffc000000ffffffc001fff0007ffc000000
def w31 : ℕ := 0x44fa27d13e89f44fa27d13e89f44fa27d13e89f0000000000000fff80000000000000000001fff
def w32 : ℕ := 0x47923c91e48f247923c91e48f247923c91e48f20000000000000fff80000000000007fffffe000
def w33 : ℕ := 0x5c92e49724b925c92e49724b925c92e49724b920000000000000fff8000001ffffff8000000000
def w34 : ℕ := 0x5f92fc97e4bf25f92fc97e4bf25f92fc97e4bf20000000000000fff8000001ffffffffffffe000
def w35 : ℕ := 0x8924492249124892449224912489244922491240000000001fff00000000000000000000000000
def w36 : ℕ := 0x8924492249124892449224912489244922491240000003ffffff0000003ffe000fff8003ffffff
def w37 : ℕ := 0x892c49624b125892c49624b125892c49624b1250007ffc001fff0007ffc001fff0007ffc000000
def w38 : ℕ := 0x897c4be25f12f897c4be25f12f897c4be25f12f0000000001fff00000000000000000000001fff
def w39 : ℕ := 0x8ba45d22e91748ba45d22e91748ba45d22e91740000000001fff00000000000000007fffffe000
def w40 : ℕ := 0x9d24e927493a49d24e927493a49d24e927493a40000000001fff0000000001ffffff8000000000
def w41 : ℕ := 0x9fa4fd27e93f49fa4fd27e93f49fa4fd27e93f40000000001fff0000000001ffffffffffffe000
def w42 : ℕ := 0xc006003001800c006003001800c006003001800fffffffffe00000000000000000000000000000
def w43 : ℕ := 0xc006003001800c006003001800c006003001800fffffffffe0000000003ffe000fff8003ffffff
def w44 : ℕ := 0xc3861c30e1870c3861c30e1870c3861c30e1870fffffffffe00000000000000000007fffffe000
def w45 : ℕ := 0xc49624b125892c49624b125892c49624b125892fffffffffe000fff80000000000000000000000
def w46 : ℕ := 0xc49624b125892c49624b125892c49624b125892fffffffffe000fff8003ffe000fff8003ffffff
def w47 : ℕ := 0xc926493249924c926493249924c926493249924fffffffffffff00000000000000000000000000
def w48 : ℕ := 0xc926493249924c926493249924c926493249924fffffffffffff0000003ffe000fff8003ffffff
def w49 : ℕ := 0xcdb66db36d9b6cdb66db36d9b6cdb66db36d9b60000000001ffffff80000000000000000000000
def w50 : ℕ := 0xcdb66db36d9b6cdb66db36d9b6cdb66db36d9b60000003fffffffff8003ffe000fff8003ffffff
def w51 : ℕ := 0xcdb66db36d9b6cdb66db36d9b6cdb66db36d9b6ffffffffffffffff80000000000000000000000
def w52 : ℕ := 0xcfb67db3ed9f6cfb67db3ed9f6cfb67db3ed9f60000000001ffffff80000000000007fffffe000
def w53 : ℕ := 0xdc06e03701b80dc06e03701b80dc06e03701b80fffffffffe0000000000001ffffff8000000000
def w54 : ℕ := 0xddb6edb76dbb6ddb6edb76dbb6ddb6edb76dbb60000000001ffffff8000001ffffff8000000000

def q0 : List ℕ := [w4, w5, w6, w10, w12, w16, w28, w47]
def q1 : List ℕ := [w4, w5, w6, w10, w12, w16, w35, w45]
def q2 : List ℕ := [w4, w5, w6, w10, w12, w16, w42, w49]
def q3 : List ℕ := [w4, w5, w6, w10, w16, w28, w35, w53]
def q4 : List ℕ := [w4, w5, w6, w10, w16, w28, w40, w42]
def q5 : List ℕ := [w4, w5, w6, w10, w16, w33, w35, w42]
def q6 : List ℕ := [w4, w5, w6, w12, w16, w28, w35, w44]
def q7 : List ℕ := [w4, w5, w6, w12, w16, w28, w39, w42]
def q8 : List ℕ := [w4, w5, w6, w12, w16, w32, w35, w42]
def q9 : List ℕ := [w4, w5, w6, w14, w16, w28, w35, w42]
def q10 : List ℕ := [w4, w6, w10, w12, w16, w19, w28, w48]
def q11 : List ℕ := [w4, w6, w10, w12, w16, w19, w35, w46]
def q12 : List ℕ := [w4, w6, w10, w12, w16, w19, w42, w50]
def q13 : List ℕ := [w4, w6, w10, w12, w16, w19, w51]
def q14 : List ℕ := [w4, w6, w10, w12, w20, w28, w47]
def q15 : List ℕ := [w4, w6, w10, w12, w20, w35, w45]
def q16 : List ℕ := [w4, w6, w10, w12, w20, w42, w49]
def q17 : List ℕ := [w4, w6, w10, w12, w22, w28, w35, w42]
def q18 : List ℕ := [w4, w6, w10, w16, w19, w42, w54]
def q19 : List ℕ := [w4, w6, w12, w16, w19, w42, w52]
def q20 : List ℕ := [w4, w6, w14, w16, w19, w28, w47]
def q21 : List ℕ := [w4, w6, w14, w16, w19, w35, w45]
def q22 : List ℕ := [w4, w6, w14, w16, w19, w42, w49]
def q23 : List ℕ := [w4, w6, w14, w17, w19, w28, w35, w42]
def q24 : List ℕ := [w4, w6, w14, w20, w28, w35, w42]
def q25 : List ℕ := [w4, w6, w15, w16, w19, w28, w35, w42]
def q26 : List ℕ := [w4, w6, w16, w19, w28, w41, w42]
def q27 : List ℕ := [w4, w6, w16, w19, w34, w35, w42]
def q28 : List ℕ := [w4, w7, w10, w12, w16, w19, w42, w49]
def q29 : List ℕ := [w4, w7, w14, w16, w19, w28, w35, w42]
def q30 : List ℕ := [w0, w4, w6, w12, w16, w19, w28, w35, w42]
def q31 : List ℕ := [w1, w4, w6, w10, w16, w19, w28, w35, w42]
def q32 : List ℕ := [w2, w4, w6, w10, w12, w16, w19, w35, w42]
def q33 : List ℕ := [w3, w4, w6, w10, w12, w16, w19, w28, w42]
def q34 : List ℕ := [w4, w5, w6, w10, w12, w16, w28, w35, w42]
def q35 : List ℕ := [w4, w6, w8, w10, w12, w16, w19, w28, w47]
def q36 : List ℕ := [w4, w6, w8, w10, w12, w16, w19, w35, w45]
def q37 : List ℕ := [w4, w6, w8, w10, w12, w16, w19, w42, w49]
def q38 : List ℕ := [w4, w6, w8, w10, w12, w20, w28, w35, w42]
def q39 : List ℕ := [w4, w6, w8, w10, w16, w19, w28, w40, w42]
def q40 : List ℕ := [w4, w6, w8, w10, w16, w19, w33, w35, w42]
def q41 : List ℕ := [w4, w6, w8, w10, w16, w27, w28, w35, w42]
def q42 : List ℕ := [w4, w6, w8, w12, w16, w19, w28, w39, w42]
def q43 : List ℕ := [w4, w6, w8, w12, w16, w19, w32, w35, w42]
def q44 : List ℕ := [w4, w6, w8, w12, w16, w25, w28, w35, w42]
def q45 : List ℕ := [w4, w6, w8, w14, w16, w19, w28, w35, w42]
def q46 : List ℕ := [w4, w6, w10, w12, w16, w19, w28, w35, w43]
def q47 : List ℕ := [w4, w6, w10, w12, w16, w19, w28, w35, w45]
def q48 : List ℕ := [w4, w6, w10, w12, w16, w19, w28, w35, w47]
def q49 : List ℕ := [w4, w6, w10, w12, w16, w19, w28, w36, w42]
def q50 : List ℕ := [w4, w6, w10, w12, w16, w19, w28, w37, w42]
def q51 : List ℕ := [w4, w6, w10, w12, w16, w19, w28, w38, w42]
def q52 : List ℕ := [w4, w6, w10, w12, w16, w19, w28, w39, w42]
def q53 : List ℕ := [w4, w6, w10, w12, w16, w19, w28, w40, w42]
def q54 : List ℕ := [w4, w6, w10, w12, w16, w19, w28, w42, w47]
def q55 : List ℕ := [w4, w6, w10, w12, w16, w19, w28, w42, w49]
def q56 : List ℕ := [w4, w6, w10, w12, w16, w19, w28, w47]
def q57 : List ℕ := [w4, w6, w10, w12, w16, w19, w29, w35, w42]
def q58 : List ℕ := [w4, w6, w10, w12, w16, w19, w30, w35, w42]
def q59 : List ℕ := [w4, w6, w10, w12, w16, w19, w31, w35, w42]
def q60 : List ℕ := [w4, w6, w10, w12, w16, w19, w32, w35, w42]
def q61 : List ℕ := [w4, w6, w10, w12, w16, w19, w33, w35, w42]
def q62 : List ℕ := [w4, w6, w10, w12, w16, w19, w35, w42, w45]
def q63 : List ℕ := [w4, w6, w10, w12, w16, w19, w35, w42, w49]
def q64 : List ℕ := [w4, w6, w10, w12, w16, w19, w35, w45]
def q65 : List ℕ := [w4, w6, w10, w12, w16, w19, w42, w49]
def q66 : List ℕ := [w4, w6, w10, w12, w16, w20, w28, w35, w42]
def q67 : List ℕ := [w4, w6, w10, w12, w16, w21, w28, w35, w42]
def q68 : List ℕ := [w4, w6, w10, w12, w16, w23, w28, w35, w42]
def q69 : List ℕ := [w4, w6, w10, w12, w16, w24, w28, w35, w42]
def q70 : List ℕ := [w4, w6, w10, w12, w16, w25, w28, w35, w42]
def q71 : List ℕ := [w4, w6, w10, w12, w16, w27, w28, w35, w42]
def q72 : List ℕ := [w4, w6, w10, w12, w17, w19, w28, w35, w42]
def q73 : List ℕ := [w4, w6, w10, w12, w19, w20, w28, w35, w42]
def q74 : List ℕ := [w4, w6, w10, w12, w20, w28, w35, w42]
def q75 : List ℕ := [w4, w6, w10, w13, w16, w19, w28, w35, w42]
def q76 : List ℕ := [w4, w6, w10, w14, w16, w19, w28, w35, w42]
def q77 : List ℕ := [w4, w6, w10, w16, w19, w26, w28, w35, w42]
def q78 : List ℕ := [w4, w6, w10, w16, w19, w27, w28, w35, w42]
def q79 : List ℕ := [w4, w6, w10, w16, w19, w28, w33, w35, w42]
def q80 : List ℕ := [w4, w6, w10, w16, w19, w28, w35, w40, w42]
def q81 : List ℕ := [w4, w6, w10, w16, w19, w28, w35, w42, w53]
def q82 : List ℕ := [w4, w6, w10, w16, w19, w28, w40, w42]
def q83 : List ℕ := [w4, w6, w10, w16, w19, w33, w35, w42]
def q84 : List ℕ := [w4, w6, w10, w16, w27, w28, w35, w42]
def q85 : List ℕ := [w4, w6, w11, w12, w16, w19, w28, w35, w42]
def q86 : List ℕ := [w4, w6, w12, w14, w16, w19, w28, w35, w42]
def q87 : List ℕ := [w4, w6, w12, w16, w18, w19, w28, w35, w42]
def q88 : List ℕ := [w4, w6, w12, w16, w19, w25, w28, w35, w42]
def q89 : List ℕ := [w4, w6, w12, w16, w19, w28, w32, w35, w42]
def q90 : List ℕ := [w4, w6, w12, w16, w19, w28, w35, w39, w42]
def q91 : List ℕ := [w4, w6, w12, w16, w19, w28, w35, w42, w44]
def q92 : List ℕ := [w4, w6, w12, w16, w19, w28, w39, w42]
def q93 : List ℕ := [w4, w6, w12, w16, w19, w32, w35, w42]
def q94 : List ℕ := [w4, w6, w12, w16, w25, w28, w35, w42]
def q95 : List ℕ := [w4, w6, w14, w16, w19, w28, w35, w42]
def q96 : List ℕ := [w4, w7, w10, w12, w16, w19, w28, w35, w42]
def q97 : List ℕ := [w4, w9, w10, w12, w16, w19, w28, w35, w42]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s0 : nopt 7 q0 = false :=
  dead_of [] good_nil 7 q0 (by decide +kernel)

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
  dead_of [] good_nil 7 q3 (by decide +kernel)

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
  dead_of [] good_nil 7 q14 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s15 : nopt 7 q15 = false :=
  dead_of [] good_nil 7 q15 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s16 : nopt 7 q16 = false :=
  dead_of [] good_nil 7 q16 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s17 : nopt 7 q17 = false :=
  dead_of [] good_nil 7 q17 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s18 : nopt 7 q18 = false :=
  dead_of [] good_nil 7 q18 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s19 : nopt 7 q19 = false :=
  dead_of [] good_nil 7 q19 (by decide +kernel)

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
theorem s30 : nopt 8 q30 = false :=
  dead_of [] good_nil 8 q30 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s31 : nopt 8 q31 = false :=
  dead_of [] good_nil 8 q31 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s32 : nopt 8 q32 = false :=
  dead_of [] good_nil 8 q32 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s33 : nopt 8 q33 = false :=
  dead_of [] good_nil 8 q33 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s34 : nopt 8 q34 = false :=
  dead_of [(7, q0), (7, q1), (7, q2), (7, q3), (7, q4), (7, q5), (7, q6), (7, q7), (7, q8), (7, q9)] (good_cons s0 (good_cons s1 (good_cons s2 (good_cons s3 (good_cons s4 (good_cons s5 (good_cons s6 (good_cons s7 (good_cons s8 (good_cons s9 good_nil)))))))))) 8 q34 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s35 : nopt 8 q35 = false :=
  dead_of [] good_nil 8 q35 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s36 : nopt 8 q36 = false :=
  dead_of [] good_nil 8 q36 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s37 : nopt 8 q37 = false :=
  dead_of [] good_nil 8 q37 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s38 : nopt 8 q38 = false :=
  dead_of [] good_nil 8 q38 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s39 : nopt 8 q39 = false :=
  dead_of [] good_nil 8 q39 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s40 : nopt 8 q40 = false :=
  dead_of [] good_nil 8 q40 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s41 : nopt 8 q41 = false :=
  dead_of [] good_nil 8 q41 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s42 : nopt 8 q42 = false :=
  dead_of [] good_nil 8 q42 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s43 : nopt 8 q43 = false :=
  dead_of [] good_nil 8 q43 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s44 : nopt 8 q44 = false :=
  dead_of [] good_nil 8 q44 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s45 : nopt 8 q45 = false :=
  dead_of [] good_nil 8 q45 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s46 : nopt 8 q46 = false :=
  dead_of [(7, q10), (7, q11)] (good_cons s10 (good_cons s11 good_nil)) 8 q46 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s47 : nopt 8 q47 = false :=
  dead_of [] good_nil 8 q47 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s48 : nopt 8 q48 = false :=
  dead_of [] good_nil 8 q48 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s49 : nopt 8 q49 = false :=
  dead_of [(7, q10), (7, q12)] (good_cons s10 (good_cons s12 good_nil)) 8 q49 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s50 : nopt 8 q50 = false :=
  dead_of [] good_nil 8 q50 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s51 : nopt 8 q51 = false :=
  dead_of [] good_nil 8 q51 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s52 : nopt 8 q52 = false :=
  dead_of [] good_nil 8 q52 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s53 : nopt 8 q53 = false :=
  dead_of [] good_nil 8 q53 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s54 : nopt 8 q54 = false :=
  dead_of [(7, q0)] (good_cons s0 good_nil) 8 q54 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s55 : nopt 8 q55 = false :=
  dead_of [] good_nil 8 q55 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s56 : nopt 8 q56 = false :=
  dead_of [(7, q0), (7, q10), (7, q13), (7, q14), (7, q20)] (good_cons s0 (good_cons s10 (good_cons s13 (good_cons s14 (good_cons s20 good_nil))))) 8 q56 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s57 : nopt 8 q57 = false :=
  dead_of [(7, q11), (7, q12)] (good_cons s11 (good_cons s12 good_nil)) 8 q57 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s58 : nopt 8 q58 = false :=
  dead_of [] good_nil 8 q58 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s59 : nopt 8 q59 = false :=
  dead_of [] good_nil 8 q59 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s60 : nopt 8 q60 = false :=
  dead_of [] good_nil 8 q60 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s61 : nopt 8 q61 = false :=
  dead_of [] good_nil 8 q61 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s62 : nopt 8 q62 = false :=
  dead_of [(7, q1)] (good_cons s1 good_nil) 8 q62 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s63 : nopt 8 q63 = false :=
  dead_of [] good_nil 8 q63 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s64 : nopt 8 q64 = false :=
  dead_of [(7, q1), (7, q11), (7, q13), (7, q15), (7, q21)] (good_cons s1 (good_cons s11 (good_cons s13 (good_cons s15 (good_cons s21 good_nil))))) 8 q64 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s65 : nopt 8 q65 = false :=
  dead_of [(7, q2), (7, q12), (7, q13), (7, q16), (7, q18), (7, q19), (7, q22), (7, q28)] (good_cons s2 (good_cons s12 (good_cons s13 (good_cons s16 (good_cons s18 (good_cons s19 (good_cons s22 (good_cons s28 good_nil)))))))) 8 q65 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s66 : nopt 8 q66 = false :=
  dead_of [] good_nil 8 q66 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s67 : nopt 8 q67 = false :=
  dead_of [(7, q17)] (good_cons s17 good_nil) 8 q67 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s68 : nopt 8 q68 = false :=
  dead_of [] good_nil 8 q68 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s69 : nopt 8 q69 = false :=
  dead_of [] good_nil 8 q69 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s70 : nopt 8 q70 = false :=
  dead_of [] good_nil 8 q70 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s71 : nopt 8 q71 = false :=
  dead_of [] good_nil 8 q71 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s72 : nopt 8 q72 = false :=
  dead_of [(7, q17), (7, q23)] (good_cons s17 (good_cons s23 good_nil)) 8 q72 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s73 : nopt 8 q73 = false :=
  dead_of [] good_nil 8 q73 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s74 : nopt 8 q74 = false :=
  dead_of [(7, q14), (7, q15), (7, q16), (7, q17), (7, q24)] (good_cons s14 (good_cons s15 (good_cons s16 (good_cons s17 (good_cons s24 good_nil))))) 8 q74 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s75 : nopt 8 q75 = false :=
  dead_of [(7, q25)] (good_cons s25 good_nil) 8 q75 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s76 : nopt 8 q76 = false :=
  dead_of [] good_nil 8 q76 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s77 : nopt 8 q77 = false :=
  dead_of [] good_nil 8 q77 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s78 : nopt 8 q78 = false :=
  dead_of [] good_nil 8 q78 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s79 : nopt 8 q79 = false :=
  dead_of [] good_nil 8 q79 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s80 : nopt 8 q80 = false :=
  dead_of [] good_nil 8 q80 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s81 : nopt 8 q81 = false :=
  dead_of [(7, q3)] (good_cons s3 good_nil) 8 q81 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s82 : nopt 8 q82 = false :=
  dead_of [(7, q4), (7, q18), (7, q26)] (good_cons s4 (good_cons s18 (good_cons s26 good_nil))) 8 q82 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s83 : nopt 8 q83 = false :=
  dead_of [(7, q5), (7, q18), (7, q27)] (good_cons s5 (good_cons s18 (good_cons s27 good_nil))) 8 q83 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s84 : nopt 8 q84 = false :=
  dead_of [] good_nil 8 q84 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s85 : nopt 8 q85 = false :=
  dead_of [(7, q25)] (good_cons s25 good_nil) 8 q85 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s86 : nopt 8 q86 = false :=
  dead_of [] good_nil 8 q86 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s87 : nopt 8 q87 = false :=
  dead_of [] good_nil 8 q87 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s88 : nopt 8 q88 = false :=
  dead_of [] good_nil 8 q88 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s89 : nopt 8 q89 = false :=
  dead_of [] good_nil 8 q89 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s90 : nopt 8 q90 = false :=
  dead_of [] good_nil 8 q90 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s91 : nopt 8 q91 = false :=
  dead_of [(7, q6)] (good_cons s6 good_nil) 8 q91 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s92 : nopt 8 q92 = false :=
  dead_of [(7, q7), (7, q19), (7, q26)] (good_cons s7 (good_cons s19 (good_cons s26 good_nil))) 8 q92 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s93 : nopt 8 q93 = false :=
  dead_of [(7, q8), (7, q19), (7, q27)] (good_cons s8 (good_cons s19 (good_cons s27 good_nil))) 8 q93 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s94 : nopt 8 q94 = false :=
  dead_of [] good_nil 8 q94 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s95 : nopt 8 q95 = false :=
  dead_of [(7, q9), (7, q20), (7, q21), (7, q22), (7, q23), (7, q24), (7, q25), (7, q26), (7, q27), (7, q29)] (good_cons s9 (good_cons s20 (good_cons s21 (good_cons s22 (good_cons s23 (good_cons s24 (good_cons s25 (good_cons s26 (good_cons s27 (good_cons s29 good_nil)))))))))) 8 q95 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s96 : nopt 8 q96 = false :=
  dead_of [(7, q28), (7, q29)] (good_cons s28 (good_cons s29 good_nil)) 8 q96 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s97 : nopt 8 q97 = false :=
  dead_of [] good_nil 8 q97 (by decide +kernel)

def Ltop : List (ℕ × List ℕ) := [(8, q30), (8, q31), (8, q32), (8, q33), (8, q34), (8, q35), (8, q36), (8, q37), (8, q38), (8, q39), (8, q40), (8, q41), (8, q42), (8, q43), (8, q44), (8, q45), (8, q46), (8, q47), (8, q48), (8, q49), (8, q50), (8, q51), (8, q52), (8, q53), (8, q54), (8, q55), (8, q56), (8, q57), (8, q58), (8, q59), (8, q60), (8, q61), (8, q62), (8, q63), (8, q64), (8, q65), (8, q66), (8, q67), (8, q68), (8, q69), (8, q70), (8, q71), (8, q72), (8, q73), (8, q74), (8, q75), (8, q76), (8, q77), (8, q78), (8, q79), (8, q80), (8, q81), (8, q82), (8, q83), (8, q84), (8, q85), (8, q86), (8, q87), (8, q88), (8, q89), (8, q90), (8, q91), (8, q92), (8, q93), (8, q94), (8, q95), (8, q96), (8, q97)]

theorem gtop : Good Ltop := (good_cons s30 (good_cons s31 (good_cons s32 (good_cons s33 (good_cons s34 (good_cons s35 (good_cons s36 (good_cons s37 (good_cons s38 (good_cons s39 (good_cons s40 (good_cons s41 (good_cons s42 (good_cons s43 (good_cons s44 (good_cons s45 (good_cons s46 (good_cons s47 (good_cons s48 (good_cons s49 (good_cons s50 (good_cons s51 (good_cons s52 (good_cons s53 (good_cons s54 (good_cons s55 (good_cons s56 (good_cons s57 (good_cons s58 (good_cons s59 (good_cons s60 (good_cons s61 (good_cons s62 (good_cons s63 (good_cons s64 (good_cons s65 (good_cons s66 (good_cons s67 (good_cons s68 (good_cons s69 (good_cons s70 (good_cons s71 (good_cons s72 (good_cons s73 (good_cons s74 (good_cons s75 (good_cons s76 (good_cons s77 (good_cons s78 (good_cons s79 (good_cons s80 (good_cons s81 (good_cons s82 (good_cons s83 (good_cons s84 (good_cons s85 (good_cons s86 (good_cons s87 (good_cons s88 (good_cons s89 (good_cons s90 (good_cons s91 (good_cons s92 (good_cons s93 (good_cons s94 (good_cons s95 (good_cons s96 (good_cons s97 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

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
    (rootsN (8 + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kids_okT : (allKids 8 (inputs.map BitVec.toNat)).all (deadT Ltop 8) = true := by
  decide +kernel

theorem kids_ok : (allKids 8 (inputs.map BitVec.toNat)).all (dead 8) = true := by
  have h := kids_okT
  rw [List.all_eq_true] at h ⊢
  exact fun c hc => deadT_dead Ltop gtop 8 c (h c hc)

theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 9 :=
  no_rep 9 (refute 8 inputs (by decide) roots_ok kids_ok target rfl)

end PEqualNP.Outside.L_meta_65817

theorem PEqualNP.Outside.L_meta_65817 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20417633 (5 * i.val + j.val)) C) :=
  fun ⟨C, h1, _, h3, h4⟩ => PEqualNP.Outside.L_meta_65817.main ⟨C, h1, h3, h4⟩
