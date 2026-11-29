import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66069
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x10000) 64) 0x0) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x180c060) 64) 0x30180c06030180c0) 64) 0x6030180c06030000) 64) 0x0) 64) 0x7ffffff
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x6030180) 64) 0xc06030180c060301) 64) 0x80c06030180c0000) 64) 0x0) 64) 0x3ffffff8000000
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x180c0603) 64) 0x180c06030180c06) 64) 0x30180c060300000) 64) 0x1ffff) 64) 0xffc0000000000000
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x20100804) 64) 0x201008040201008) 64) 0x402010080400000) 64) 0x1ffffffffe0000) 64) 0x0
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc0603018) 64) 0xc06030180c06030) 64) 0x180c06030180ffff) 64) 0xffe0000000000000) 64) 0x0
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (0x3fe0000003fe0000) 64) 0x7fc0000ff80001ff
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa8542a1) 64) 0x50a8542a150a8542) 64) 0xa150a8542a15007f) 64) 0xc0000007fc000000) 64) 0x0
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x40201008) 64) 0x402010080402010) 64) 0x804020100800000) 64) 0xff8000000ff) 64) 0x80001ff00003fe00
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x80402010) 64) 0x804020100804020) 64) 0x1008040201000000) 64) 0x1ff0000001ff00) 64) 0x3fe00007fc0000
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x351a8d46) 64) 0xa351a8d46a351a8d) 64) 0x46a351a8d46aff80) 64) 0x0) 64) 0x0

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


-- AND and OR only. A word holds a wire's values on 144 pairs (a true cell, a false cell): bit i the
-- true cell of pair i, bit 144 + i its false cell. The target is 1 on every true cell and 0 on
-- every false cell.
abbrev W := BitVec 288
def ops (x y : W) : List W := [x &&& y, x ||| y]
-- the pairs a word has in the right order: 1 on the true cell, 0 on the false cell
def sep (x : W) : BitVec 144 := x.setWidth 144 &&& ~~~((x >>> 144).setWidth 144)
def cuts (ws : List W) : BitVec 144 := ws.foldr (fun w v => sep w ||| v) 0
def target : W := (0 : BitVec 144) ++ (-1 : BitVec 144)

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 144) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (144 + i.val) = false

theorem ops_differs (i : Fin 144) (a b : W) (z : W) (hz : z ∈ basicOps a b)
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

theorem sep_spec (a : W) (i : Fin 144) : (sep a).getLsbD i.val = true ↔ differs i a := by
  have hi : i.val < 144 := i.isLt
  simp [sep, differs, hi, Nat.add_comm]

theorem cuts_spec (ws : List W) (i : Fin 144) :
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
  change (cuts ws)[j] = (BitVec.allOnes 144)[j]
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
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 144) P60))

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

theorem negOne60 : (-1 : BitVec 144).toNat = M60 := by decide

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
  z = 0 ∨ z = BitVec.allOnes 288 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem or_all (x : W) : x ||| BitVec.allOnes 288 = BitVec.allOnes 288 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.or_true]

theorem all_or (x : W) : BitVec.allOnes 288 ||| x = BitVec.allOnes 288 := by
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

def bit (k : Fin 288) (z : W) : Bool := z[k.val]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 288) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem bit_zero (k : Fin 288) : (0 : W)[k.val] = false := by
  change (0#288)[k.val] = false
  simp

theorem bit_ones (k : Fin 288) : (BitVec.allOnes 288)[k.val] = true := by
  rw [BitVec.getElem_allOnes]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (BitVec.allOnes 288)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 288) :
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
    show ∀ x : W, x &&& BitVec.allOnes 288 = x from fun x => BitVec.and_allOnes]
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
    · exact False.elim ((by decide : target ≠ BitVec.allOnes 288) ones)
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


-- the vertex words, the cell of each of the 288 positions, and the graph
def inputs : List W := [bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11]

def cellU : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4, 0, 0, 1, 1, 2, 2, 3, 4, 4]

def cellV : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3, 1, 4, 1, 4, 1, 4, 4, 2, 3]

def uOf (k : Fin 288) : Fin 5 := Fin.ofNat 5 (cellU.getD k.val 0)

def vOf (k : Fin 288) : Fin 5 := Fin.ofNat 5 (cellV.getD k.val 0)

def graph : Fin 5 → Fin 5 → Bool := (fun (u : Fin 5) (v : Fin 5) => (20428205 : ℕ).testBit (5 * u.val + v.val))

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 288,
    inputs.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 288, graph (uOf k) (vOf k) = bit k target := by
  decide +kernel

theorem no_rep (s : ℕ) (impossible : build basicOps target s inputs.toFinset → False) :
    ¬ PEqualNP.Represents.RepSizeAtMost graph s := by
  rintro ⟨C, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ C.gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hmono g hgm
    exact ⟨by simpa using hop, hlen⟩
  have he : ∀ k : Fin 288,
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

def w0 : ℕ := 0x7fffe00
def w1 : ℕ := 0x3ffff000000000
def w2 : ℕ := 0x1ffff8000000000000000
def w3 : ℕ := 0x3fe0000003fe00007fc0000ff80001ff
def w4 : ℕ := 0xff8000000000000000000000000000000000
def w5 : ℕ := 0x180c06030180c06030180c06030180c0603000000000000000000000000000007ffffff
def w6 : ℕ := 0x180c06030180c06030180c06030180c060300003fe0000003fe00007fc0000fffffffff
def w7 : ℕ := 0x6030180c06030180c06030180c06030180c00000000000000000000003ffffff8000000
def w8 : ℕ := 0x6030180c06030180c06030180c06030180c00003fe0000003fe00007ffffffff80001ff
def w9 : ℕ := 0x783c1e0f0783c1e0f0783c1e0f0783c1e0f00000000000000000000003fffffffffffff
def w10 : ℕ := 0x783c1e0f0783c1e0f0783c1e0f0783c1e0f00003fe0000003fe00007fffffffffffffff
def w11 : ℕ := 0xa8542a150a8542a150a8542a150a8542a15007fc0000007fc0000000000000000000000
def w12 : ℕ := 0xa8542a150a8542a150a8542a150a8542a15007fffe00007fffe00007fc0000ff80001ff
def w13 : ℕ := 0xb85c2e170b85c2e170b85c2e170b85c2e17007fc0000007fc0000000000000007ffffff
def w14 : ℕ := 0xb85c2e170b85c2e170b85c2e170b85c2e17007fffe00007fffe00007fc0000fffffffff
def w15 : ℕ := 0xe8743a1d0e8743a1d0e8743a1d0e8743a1d007fc0000007fc000000003ffffff8000000
def w16 : ℕ := 0xe8743a1d0e8743a1d0e8743a1d0e8743a1d007fffe00007fffe00007ffffffff80001ff
def w17 : ℕ := 0xf87c3e1f0f87c3e1f0f87c3e1f0f87c3e1f007fc0000007fc000000003fffffffffffff
def w18 : ℕ := 0xf87c3e1f0f87c3e1f0f87c3e1f0f87c3e1f007fffe00007fffe00007fffffffffffffff
def w19 : ℕ := 0x180c06030180c06030180c06030180c060300000000000000001ffffffc0000000000000
def w20 : ℕ := 0x180c06030180c06030180c06030180c0603000003fe0000003ffffffffc0000ff80001ff
def w21 : ℕ := 0x198cc6633198cc6633198cc6633198cc66330000000000000001ffffffc0000007ffffff
def w22 : ℕ := 0x198cc6633198cc6633198cc6633198cc663300003fe0000003ffffffffc0000fffffffff
def w23 : ℕ := 0x1a8d46a351a8d46a351a8d46a351a8d46a35007fc0000007fc01ffffffc0000000000000
def w24 : ℕ := 0x1a8d46a351a8d46a351a8d46a351a8d46a35007fffe00007ffffffffffc0000ff80001ff
def w25 : ℕ := 0x1b8dc6e371b8dc6e371b8dc6e371b8dc6e37007fc0000007fc01ffffffc0000007ffffff
def w26 : ℕ := 0x1b8dc6e371b8dc6e371b8dc6e371b8dc6e37007fffe00007ffffffffffc0000fffffffff
def w27 : ℕ := 0x1e0f0783c1e0f0783c1e0f0783c1e0f0783c0000000000000001fffffffffffff8000000
def w28 : ℕ := 0x1e0f0783c1e0f0783c1e0f0783c1e0f0783c00003fe0000003fffffffffffffff80001ff
def w29 : ℕ := 0x1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d007fc0000007fc01fffffffffffff8000000
def w30 : ℕ := 0x1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d007fffe00007fffffffffffffffff80001ff
def w31 : ℕ := 0x1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f0000000000000001ffffffffffffffffffff
def w32 : ℕ := 0x1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f00003fe0000003ffffffffffffffffffffff
def w33 : ℕ := 0x1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f007fc0000007fc01ffffffffffffffffffff
def w34 : ℕ := 0x1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f007fffe00007ffffffffffffffffffffffff
def w35 : ℕ := 0x2010080402010080402010080402010080400000001ffffffffe00000000000000000000
def w36 : ℕ := 0x20100804020100804020100804020100804000003ffffffffffe00007fc0000ff80001ff
def w37 : ℕ := 0x2190c86432190c86432190c86432190c86430000001ffffffffe00000000000007ffffff
def w38 : ℕ := 0x26130984c26130984c26130984c26130984c0000001ffffffffe0000003ffffff8000000
def w39 : ℕ := 0x2793c9e4f2793c9e4f2793c9e4f2793c9e4f0000001ffffffffe0000003fffffffffffff
def w40 : ℕ := 0x351a8d46a351a8d46a351a8d46a351a8d46aff8000000000000000000000000000000000
def w41 : ℕ := 0x351a8d46a351a8d46a351a8d46a351a8d46aff80001ffffffffe00000000000000000000
def w42 : ℕ := 0x351a8d46a351a8d46a351a8d46a351a8d46aff803fe0000003fe00007fc0000ff80001ff
def w43 : ℕ := 0x351a8d46a351a8d46a351a8d46a351a8d46aff803ffffffffffe00007fc0000ff80001ff
def w44 : ℕ := 0x359acd66b359acd66b359acd66b359acd66bff8000000000000000000000000007ffffff
def w45 : ℕ := 0x359acd66b359acd66b359acd66b359acd66bff80001ffffffffe00000000000007ffffff
def w46 : ℕ := 0x359acd66b359acd66b359acd66b359acd66bff803fe0000003fe00007fc0000fffffffff
def w47 : ℕ := 0x371b8dc6e371b8dc6e371b8dc6e371b8dc6eff800000000000000000003ffffff8000000
def w48 : ℕ := 0x371b8dc6e371b8dc6e371b8dc6e371b8dc6eff80001ffffffffe0000003ffffff8000000
def w49 : ℕ := 0x371b8dc6e371b8dc6e371b8dc6e371b8dc6eff803fe0000003fe00007ffffffff80001ff
def w50 : ℕ := 0x379bcde6f379bcde6f379bcde6f379bcde6fff800000000000000000003fffffffffffff
def w51 : ℕ := 0x379bcde6f379bcde6f379bcde6f379bcde6fff803fe0000003fe00007fffffffffffffff
def w52 : ℕ := 0x381c0e070381c0e070381c0e070381c0e0700000001fffffffffffffffc0000000000000
def w53 : ℕ := 0x399cce673399cce673399cce673399cce6730000001fffffffffffffffc0000007ffffff
def w54 : ℕ := 0x3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47aff80000000000001ffffffc0000000000000
def w55 : ℕ := 0x3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47aff80001fffffffffffffffc0000000000000
def w56 : ℕ := 0x3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47aff803fe0000003ffffffffc0000ff80001ff
def w57 : ℕ := 0x3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67bff80000000000001ffffffc0000007ffffff
def w58 : ℕ := 0x3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67bff803fe0000003ffffffffc0000fffffffff
def w59 : ℕ := 0x3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f87c0000001ffffffffffffffffffffff8000000
def w60 : ℕ := 0x3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7eff80000000000001fffffffffffff8000000
def w61 : ℕ := 0x3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7eff803fe0000003fffffffffffffff80001ff
def w62 : ℕ := 0x3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7fff80000000000001ffffffffffffffffffff
def w63 : ℕ := 0x3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7fff803fe0000003ffffffffffffffffffffff
def w64 : ℕ := 0x3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7fffffc0000007fc0000000000000000000000
def w65 : ℕ := 0x3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7fffffc0000007fc0000000000000007ffffff
def w66 : ℕ := 0x3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7fffffc0000007fc000000003ffffff8000000
def w67 : ℕ := 0x3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7fffffc0000007fc01ffffffc0000000000000
def w68 : ℕ := 0x402010080402010080402010080402010080000000000ff8000000ff80001ff00003fe00
def w69 : ℕ := 0x40201008040201008040201008040201008000003fe00ff803fe00ffffc01ffff803ffff
def w70 : ℕ := 0x8040201008040201008040201008040201000000001ff0000001ff00003fe00007fc0000
def w71 : ℕ := 0x80402010080402010080402010080402010000003ffff00003ffff007fffe00ffffc01ff
def w72 : ℕ := 0xc06030180c06030180c06030180c060301800000001ffff80001ffff803ffff007fffe00
def w73 : ℕ := 0xc06030180c06030180c06030180c0603018000003ffffff803ffffffffffffffffffffff
def w74 : ℕ := 0xc06030180c06030180c06030180c06030180ffffffe00000000000000000000000000000
def w75 : ℕ := 0xc06030180c06030180c06030180c06030180ffffffe0000003fe00007fc0000ff80001ff
def w76 : ℕ := 0xc06030180c06030180c06030180c06030180ffffffe00ff8000000ff80001ff00003fe00
def w77 : ℕ := 0xc06030180c06030180c06030180c06030180ffffffe00ff803fe00ffffc01ffff803ffff
def w78 : ℕ := 0xc06030180c06030180c06030180c06030180fffffffff0000001ff00003fe00007fc0000
def w79 : ℕ := 0xc06030180c06030180c06030180c06030180fffffffff00003ffff007fffe00ffffc01ff
def w80 : ℕ := 0xc06030180c06030180c06030180c06030180fffffffffff80001ffff803ffff007fffe00
def w81 : ℕ := 0xc06030180c06030180c06030180c06030180fffffffffff803ffffffffffffffffffffff

def q0 : List ℕ := [w3, w4, w5, w7, w23, w35, w80]
def q1 : List ℕ := [w3, w4, w5, w11, w27, w35, w80]
def q2 : List ℕ := [w3, w4, w5, w15, w19, w35, w80]
def q3 : List ℕ := [w3, w4, w7, w11, w21, w35, w80]
def q4 : List ℕ := [w3, w4, w7, w13, w19, w35, w80]
def q5 : List ℕ := [w3, w4, w9, w11, w19, w35, w80]
def q6 : List ℕ := [w3, w4, w33, w35, w68, w70, w74]
def q7 : List ℕ := [w3, w5, w7, w11, w19, w41, w81]
def q8 : List ℕ := [w3, w5, w7, w11, w35, w54, w81]
def q9 : List ℕ := [w3, w5, w7, w11, w36, w54, w80]
def q10 : List ℕ := [w3, w5, w7, w12, w35, w54, w80]
def q11 : List ℕ := [w3, w5, w7, w23, w35, w40, w81]
def q12 : List ℕ := [w3, w5, w7, w23, w36, w40, w80]
def q13 : List ℕ := [w3, w5, w7, w24, w35, w40, w80]
def q14 : List ℕ := [w3, w5, w11, w19, w35, w47, w81]
def q15 : List ℕ := [w3, w5, w11, w19, w36, w47, w80]
def q16 : List ℕ := [w3, w5, w11, w27, w35, w40, w81]
def q17 : List ℕ := [w3, w5, w11, w27, w36, w40, w80]
def q18 : List ℕ := [w3, w5, w11, w28, w35, w40, w80]
def q19 : List ℕ := [w3, w5, w11, w35, w60, w68, w79]
def q20 : List ℕ := [w3, w5, w11, w35, w60, w70, w77]
def q21 : List ℕ := [w3, w5, w11, w35, w60, w73, w74]
def q22 : List ℕ := [w3, w5, w11, w35, w60, w80]
def q23 : List ℕ := [w3, w5, w12, w19, w35, w47, w80]
def q24 : List ℕ := [w3, w5, w12, w27, w35, w40, w80]
def q25 : List ℕ := [w3, w5, w15, w19, w35, w40, w81]
def q26 : List ℕ := [w3, w5, w15, w19, w36, w40, w80]
def q27 : List ℕ := [w3, w5, w15, w35, w54, w80]
def q28 : List ℕ := [w3, w5, w16, w19, w35, w40, w80]
def q29 : List ℕ := [w3, w5, w23, w35, w47, w80]
def q30 : List ℕ := [w3, w5, w29, w35, w40, w68, w79]
def q31 : List ℕ := [w3, w5, w29, w35, w40, w70, w77]
def q32 : List ℕ := [w3, w5, w29, w35, w40, w73, w74]
def q33 : List ℕ := [w3, w5, w29, w35, w40, w80]
def q34 : List ℕ := [w3, w5, w30, w35, w40, w68, w78]
def q35 : List ℕ := [w3, w5, w30, w35, w40, w70, w76]
def q36 : List ℕ := [w3, w5, w30, w35, w40, w72, w74]
def q37 : List ℕ := [w3, w6, w11, w27, w35, w40, w80]
def q38 : List ℕ := [w3, w7, w11, w19, w35, w44, w81]
def q39 : List ℕ := [w3, w7, w11, w19, w36, w44, w80]
def q40 : List ℕ := [w3, w7, w11, w21, w35, w40, w81]
def q41 : List ℕ := [w3, w7, w11, w21, w36, w40, w80]
def q42 : List ℕ := [w3, w7, w11, w22, w35, w40, w80]
def q43 : List ℕ := [w3, w7, w11, w35, w57, w68, w79]
def q44 : List ℕ := [w3, w7, w11, w35, w57, w70, w77]
def q45 : List ℕ := [w3, w7, w11, w35, w57, w73, w74]
def q46 : List ℕ := [w3, w7, w11, w35, w57, w80]
def q47 : List ℕ := [w3, w7, w12, w19, w35, w44, w80]
def q48 : List ℕ := [w3, w7, w12, w21, w35, w40, w80]
def q49 : List ℕ := [w3, w7, w13, w19, w35, w40, w81]
def q50 : List ℕ := [w3, w7, w13, w19, w36, w40, w80]
def q51 : List ℕ := [w3, w7, w13, w35, w54, w80]
def q52 : List ℕ := [w3, w7, w14, w19, w35, w40, w80]
def q53 : List ℕ := [w3, w7, w23, w35, w44, w80]
def q54 : List ℕ := [w3, w7, w25, w35, w40, w68, w79]
def q55 : List ℕ := [w3, w7, w25, w35, w40, w70, w77]
def q56 : List ℕ := [w3, w7, w25, w35, w40, w73, w74]
def q57 : List ℕ := [w3, w7, w25, w35, w40, w80]
def q58 : List ℕ := [w3, w7, w26, w35, w40, w68, w78]
def q59 : List ℕ := [w3, w7, w26, w35, w40, w70, w76]
def q60 : List ℕ := [w3, w7, w26, w35, w40, w72, w74]
def q61 : List ℕ := [w3, w8, w11, w21, w35, w40, w80]
def q62 : List ℕ := [w3, w9, w11, w19, w35, w40, w81]
def q63 : List ℕ := [w3, w9, w11, w19, w36, w40, w80]
def q64 : List ℕ := [w3, w9, w11, w20, w35, w40, w80]
def q65 : List ℕ := [w3, w9, w11, w35, w54, w80]
def q66 : List ℕ := [w3, w9, w12, w19, w35, w40, w80]
def q67 : List ℕ := [w3, w9, w23, w35, w40, w80]
def q68 : List ℕ := [w3, w10, w11, w19, w35, w40, w80]
def q69 : List ℕ := [w3, w11, w19, w35, w50, w68, w79]
def q70 : List ℕ := [w3, w11, w19, w35, w50, w70, w77]
def q71 : List ℕ := [w3, w11, w19, w35, w50, w73, w74]
def q72 : List ℕ := [w3, w11, w19, w35, w50, w80]
def q73 : List ℕ := [w3, w11, w21, w35, w47, w80]
def q74 : List ℕ := [w3, w11, w27, w35, w44, w80]
def q75 : List ℕ := [w3, w11, w31, w35, w40, w68, w79]
def q76 : List ℕ := [w3, w11, w31, w35, w40, w69, w78]
def q77 : List ℕ := [w3, w11, w31, w35, w40, w70, w77]
def q78 : List ℕ := [w3, w11, w31, w35, w40, w71, w76]
def q79 : List ℕ := [w3, w11, w31, w35, w40, w72, w75]
def q80 : List ℕ := [w3, w11, w31, w35, w40, w73, w74]
def q81 : List ℕ := [w3, w11, w31, w35, w40, w80]
def q82 : List ℕ := [w3, w11, w31, w41, w72, w74]
def q83 : List ℕ := [w3, w11, w32, w35, w40, w68, w78]
def q84 : List ℕ := [w3, w11, w32, w35, w40, w70, w76]
def q85 : List ℕ := [w3, w11, w32, w35, w40, w72, w74]
def q86 : List ℕ := [w3, w11, w35, w62, w68, w70, w75]
def q87 : List ℕ := [w3, w11, w35, w62, w68, w71, w74]
def q88 : List ℕ := [w3, w11, w35, w62, w68, w78]
def q89 : List ℕ := [w3, w11, w35, w62, w69, w70, w74]
def q90 : List ℕ := [w3, w11, w35, w62, w70, w76]
def q91 : List ℕ := [w3, w11, w35, w62, w72, w74]
def q92 : List ℕ := [w3, w11, w35, w63, w68, w70, w74]
def q93 : List ℕ := [w3, w11, w36, w62, w68, w70, w74]
def q94 : List ℕ := [w3, w12, w35, w62, w68, w70, w74]
def q95 : List ℕ := [w3, w13, w19, w35, w47, w80]
def q96 : List ℕ := [w3, w13, w27, w35, w40, w80]
def q97 : List ℕ := [w3, w15, w19, w35, w44, w80]
def q98 : List ℕ := [w3, w15, w21, w35, w40, w80]
def q99 : List ℕ := [w3, w17, w19, w35, w40, w68, w79]
def q100 : List ℕ := [w3, w17, w19, w35, w40, w70, w77]
def q101 : List ℕ := [w3, w17, w19, w35, w40, w73, w74]
def q102 : List ℕ := [w3, w17, w19, w35, w40, w80]
def q103 : List ℕ := [w3, w18, w19, w35, w40, w68, w78]
def q104 : List ℕ := [w3, w18, w19, w35, w40, w70, w76]
def q105 : List ℕ := [w3, w18, w19, w35, w40, w72, w74]
def q106 : List ℕ := [w3, w18, w35, w54, w68, w70, w74]
def q107 : List ℕ := [w3, w26, w35, w47, w68, w70, w74]
def q108 : List ℕ := [w3, w30, w35, w44, w68, w70, w74]
def q109 : List ℕ := [w3, w33, w35, w40, w68, w70, w75]
def q110 : List ℕ := [w3, w33, w35, w40, w68, w71, w74]
def q111 : List ℕ := [w3, w33, w35, w40, w68, w78]
def q112 : List ℕ := [w3, w33, w35, w40, w69, w70, w74]
def q113 : List ℕ := [w3, w33, w35, w40, w70, w76]
def q114 : List ℕ := [w3, w33, w35, w40, w72, w74]
def q115 : List ℕ := [w3, w33, w36, w40, w68, w70, w74]
def q116 : List ℕ := [w3, w34, w35, w40, w68, w70, w74]
def q117 : List ℕ := [w5, w7, w11, w19, w35, w42, w81]
def q118 : List ℕ := [w5, w7, w11, w19, w36, w40, w81]
def q119 : List ℕ := [w5, w7, w11, w20, w35, w40, w81]
def q120 : List ℕ := [w5, w7, w12, w19, w35, w40, w81]
def q121 : List ℕ := [w5, w7, w12, w19, w36, w40, w80]
def q122 : List ℕ := [w5, w8, w11, w19, w35, w40, w81]
def q123 : List ℕ := [w6, w7, w11, w19, w35, w40, w81]
def q124 : List ℕ := [w11, w32, w35, w40, w68, w70, w75]
def q125 : List ℕ := [w11, w32, w35, w40, w68, w71, w74]
def q126 : List ℕ := [w11, w32, w35, w40, w69, w70, w74]
def q127 : List ℕ := [w0, w3, w7, w11, w19, w35, w40, w80]
def q128 : List ℕ := [w1, w3, w5, w11, w19, w35, w40, w80]
def q129 : List ℕ := [w2, w3, w5, w7, w11, w35, w40, w80]
def q130 : List ℕ := [w3, w4, w5, w7, w11, w19, w35, w80]
def q131 : List ℕ := [w3, w4, w5, w7, w23, w35, w68, w78]
def q132 : List ℕ := [w3, w4, w5, w7, w23, w35, w70, w76]
def q133 : List ℕ := [w3, w4, w5, w7, w23, w35, w72, w74]
def q134 : List ℕ := [w3, w4, w5, w11, w27, w35, w68, w78]
def q135 : List ℕ := [w3, w4, w5, w11, w27, w35, w70, w76]
def q136 : List ℕ := [w3, w4, w5, w11, w27, w35, w72, w74]
def q137 : List ℕ := [w3, w4, w5, w15, w19, w35, w68, w78]
def q138 : List ℕ := [w3, w4, w5, w15, w19, w35, w70, w76]
def q139 : List ℕ := [w3, w4, w5, w15, w19, w35, w72, w74]
def q140 : List ℕ := [w3, w4, w5, w29, w35, w68, w70, w74]
def q141 : List ℕ := [w3, w4, w7, w11, w21, w35, w68, w78]
def q142 : List ℕ := [w3, w4, w7, w11, w21, w35, w70, w76]
def q143 : List ℕ := [w3, w4, w7, w11, w21, w35, w72, w74]
def q144 : List ℕ := [w3, w4, w7, w13, w19, w35, w68, w78]
def q145 : List ℕ := [w3, w4, w7, w13, w19, w35, w70, w76]
def q146 : List ℕ := [w3, w4, w7, w13, w19, w35, w72, w74]
def q147 : List ℕ := [w3, w4, w7, w25, w35, w68, w70, w74]
def q148 : List ℕ := [w3, w4, w9, w11, w19, w35, w68, w78]
def q149 : List ℕ := [w3, w4, w9, w11, w19, w35, w70, w76]
def q150 : List ℕ := [w3, w4, w9, w11, w19, w35, w72, w74]
def q151 : List ℕ := [w3, w4, w9, w23, w35, w68, w70, w74]
def q152 : List ℕ := [w3, w4, w11, w31, w35, w68, w70, w74]
def q153 : List ℕ := [w3, w4, w13, w27, w35, w68, w70, w74]
def q154 : List ℕ := [w3, w4, w15, w21, w35, w68, w70, w74]
def q155 : List ℕ := [w3, w4, w17, w19, w35, w68, w70, w74]
def q156 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w80]
def q157 : List ℕ := [w3, w5, w7, w11, w19, w35, w41, w80]
def q158 : List ℕ := [w3, w5, w7, w11, w19, w35, w42, w80]
def q159 : List ℕ := [w3, w5, w7, w11, w19, w35, w44, w80]
def q160 : List ℕ := [w3, w5, w7, w11, w19, w35, w47, w80]
def q161 : List ℕ := [w3, w5, w7, w11, w19, w35, w54, w80]
def q162 : List ℕ := [w3, w5, w7, w11, w19, w35, w64, w80]
def q163 : List ℕ := [w3, w5, w7, w11, w19, w36, w40, w80]
def q164 : List ℕ := [w3, w5, w7, w11, w19, w41, w68, w79]
def q165 : List ℕ := [w3, w5, w7, w11, w19, w41, w69, w78]
def q166 : List ℕ := [w3, w5, w7, w11, w19, w41, w70, w77]
def q167 : List ℕ := [w3, w5, w7, w11, w19, w41, w71, w76]
def q168 : List ℕ := [w3, w5, w7, w11, w19, w41, w72, w75]
def q169 : List ℕ := [w3, w5, w7, w11, w19, w41, w73, w74]
def q170 : List ℕ := [w3, w5, w7, w11, w19, w41, w80]
def q171 : List ℕ := [w3, w5, w7, w11, w19, w43, w68, w78]
def q172 : List ℕ := [w3, w5, w7, w11, w19, w43, w70, w76]
def q173 : List ℕ := [w3, w5, w7, w11, w19, w43, w72, w74]
def q174 : List ℕ := [w3, w5, w7, w11, w20, w35, w40, w80]
def q175 : List ℕ := [w3, w5, w7, w11, w21, w35, w40, w80]
def q176 : List ℕ := [w3, w5, w7, w11, w23, w35, w40, w80]
def q177 : List ℕ := [w3, w5, w7, w11, w27, w35, w40, w80]
def q178 : List ℕ := [w3, w5, w7, w11, w35, w40, w52, w80]
def q179 : List ℕ := [w3, w5, w7, w11, w35, w54, w68, w79]
def q180 : List ℕ := [w3, w5, w7, w11, w35, w54, w69, w78]
def q181 : List ℕ := [w3, w5, w7, w11, w35, w54, w70, w77]
def q182 : List ℕ := [w3, w5, w7, w11, w35, w54, w71, w76]
def q183 : List ℕ := [w3, w5, w7, w11, w35, w54, w72, w75]
def q184 : List ℕ := [w3, w5, w7, w11, w35, w54, w73, w74]
def q185 : List ℕ := [w3, w5, w7, w11, w35, w54, w80]
def q186 : List ℕ := [w3, w5, w7, w11, w35, w56, w68, w78]
def q187 : List ℕ := [w3, w5, w7, w11, w35, w56, w70, w76]
def q188 : List ℕ := [w3, w5, w7, w11, w35, w56, w72, w74]
def q189 : List ℕ := [w3, w5, w7, w11, w36, w54, w68, w78]
def q190 : List ℕ := [w3, w5, w7, w11, w36, w54, w70, w76]
def q191 : List ℕ := [w3, w5, w7, w11, w36, w54, w72, w74]
def q192 : List ℕ := [w3, w5, w7, w12, w19, w41, w68, w78]
def q193 : List ℕ := [w3, w5, w7, w12, w19, w41, w70, w76]
def q194 : List ℕ := [w3, w5, w7, w12, w19, w41, w72, w74]
def q195 : List ℕ := [w3, w5, w7, w12, w35, w54, w68, w78]
def q196 : List ℕ := [w3, w5, w7, w12, w35, w54, w70, w76]
def q197 : List ℕ := [w3, w5, w7, w12, w35, w54, w72, w74]
def q198 : List ℕ := [w3, w5, w7, w13, w19, w35, w40, w80]
def q199 : List ℕ := [w3, w5, w7, w15, w19, w35, w40, w80]
def q200 : List ℕ := [w3, w5, w7, w19, w23, w35, w40, w80]
def q201 : List ℕ := [w3, w5, w7, w23, w35, w40, w68, w79]
def q202 : List ℕ := [w3, w5, w7, w23, w35, w40, w69, w78]
def q203 : List ℕ := [w3, w5, w7, w23, w35, w40, w70, w77]
def q204 : List ℕ := [w3, w5, w7, w23, w35, w40, w71, w76]
def q205 : List ℕ := [w3, w5, w7, w23, w35, w40, w72, w75]
def q206 : List ℕ := [w3, w5, w7, w23, w35, w40, w73, w74]
def q207 : List ℕ := [w3, w5, w7, w23, w35, w40, w80]
def q208 : List ℕ := [w3, w5, w7, w23, w35, w42, w68, w78]
def q209 : List ℕ := [w3, w5, w7, w23, w35, w42, w70, w76]
def q210 : List ℕ := [w3, w5, w7, w23, w35, w42, w72, w74]
def q211 : List ℕ := [w3, w5, w7, w23, w36, w40, w68, w78]
def q212 : List ℕ := [w3, w5, w7, w23, w36, w40, w70, w76]
def q213 : List ℕ := [w3, w5, w7, w23, w36, w40, w72, w74]
def q214 : List ℕ := [w3, w5, w7, w24, w35, w40, w68, w78]
def q215 : List ℕ := [w3, w5, w7, w24, w35, w40, w70, w76]
def q216 : List ℕ := [w3, w5, w7, w24, w35, w40, w72, w74]
def q217 : List ℕ := [w3, w5, w8, w11, w19, w35, w40, w80]
def q218 : List ℕ := [w3, w5, w8, w11, w35, w54, w68, w78]
def q219 : List ℕ := [w3, w5, w8, w11, w35, w54, w70, w76]
def q220 : List ℕ := [w3, w5, w8, w11, w35, w54, w72, w74]
def q221 : List ℕ := [w3, w5, w8, w23, w35, w40, w68, w78]
def q222 : List ℕ := [w3, w5, w8, w23, w35, w40, w70, w76]
def q223 : List ℕ := [w3, w5, w8, w23, w35, w40, w72, w74]
def q224 : List ℕ := [w3, w5, w9, w11, w19, w35, w40, w80]
def q225 : List ℕ := [w3, w5, w11, w15, w19, w35, w40, w80]
def q226 : List ℕ := [w3, w5, w11, w19, w27, w35, w40, w80]
def q227 : List ℕ := [w3, w5, w11, w19, w35, w38, w40, w80]
def q228 : List ℕ := [w3, w5, w11, w19, w35, w47, w68, w79]
def q229 : List ℕ := [w3, w5, w11, w19, w35, w47, w69, w78]
def q230 : List ℕ := [w3, w5, w11, w19, w35, w47, w70, w77]
def q231 : List ℕ := [w3, w5, w11, w19, w35, w47, w71, w76]
def q232 : List ℕ := [w3, w5, w11, w19, w35, w47, w72, w75]
def q233 : List ℕ := [w3, w5, w11, w19, w35, w47, w73, w74]
def q234 : List ℕ := [w3, w5, w11, w19, w35, w47, w80]
def q235 : List ℕ := [w3, w5, w11, w19, w35, w49, w68, w78]
def q236 : List ℕ := [w3, w5, w11, w19, w35, w49, w70, w76]
def q237 : List ℕ := [w3, w5, w11, w19, w35, w49, w72, w74]
def q238 : List ℕ := [w3, w5, w11, w19, w36, w47, w68, w78]
def q239 : List ℕ := [w3, w5, w11, w19, w36, w47, w70, w76]
def q240 : List ℕ := [w3, w5, w11, w19, w36, w47, w72, w74]
def q241 : List ℕ := [w3, w5, w11, w20, w35, w47, w68, w78]
def q242 : List ℕ := [w3, w5, w11, w20, w35, w47, w70, w76]
def q243 : List ℕ := [w3, w5, w11, w20, w35, w47, w72, w74]
def q244 : List ℕ := [w3, w5, w11, w27, w35, w40, w68, w79]
def q245 : List ℕ := [w3, w5, w11, w27, w35, w40, w69, w78]
def q246 : List ℕ := [w3, w5, w11, w27, w35, w40, w70, w77]
def q247 : List ℕ := [w3, w5, w11, w27, w35, w40, w71, w76]
def q248 : List ℕ := [w3, w5, w11, w27, w35, w40, w72, w75]
def q249 : List ℕ := [w3, w5, w11, w27, w35, w40, w73, w74]
def q250 : List ℕ := [w3, w5, w11, w27, w35, w40, w80]
def q251 : List ℕ := [w3, w5, w11, w27, w35, w42, w68, w78]
def q252 : List ℕ := [w3, w5, w11, w27, w35, w42, w70, w76]
def q253 : List ℕ := [w3, w5, w11, w27, w35, w42, w72, w74]
def q254 : List ℕ := [w3, w5, w11, w27, w36, w40, w68, w78]
def q255 : List ℕ := [w3, w5, w11, w27, w36, w40, w70, w76]
def q256 : List ℕ := [w3, w5, w11, w27, w36, w40, w72, w74]
def q257 : List ℕ := [w3, w5, w11, w27, w41, w68, w70, w75]
def q258 : List ℕ := [w3, w5, w11, w27, w41, w68, w71, w74]
def q259 : List ℕ := [w3, w5, w11, w27, w41, w68, w78]
def q260 : List ℕ := [w3, w5, w11, w27, w41, w69, w70, w74]
def q261 : List ℕ := [w3, w5, w11, w27, w41, w70, w76]
def q262 : List ℕ := [w3, w5, w11, w27, w41, w72, w74]
def q263 : List ℕ := [w3, w5, w11, w27, w43, w68, w70, w74]
def q264 : List ℕ := [w3, w5, w11, w28, w35, w40, w68, w78]
def q265 : List ℕ := [w3, w5, w11, w28, w35, w40, w70, w76]
def q266 : List ℕ := [w3, w5, w11, w28, w35, w40, w72, w74]
def q267 : List ℕ := [w3, w5, w11, w28, w41, w68, w70, w74]
def q268 : List ℕ := [w3, w5, w11, w35, w60, w68, w70, w74]
def q269 : List ℕ := [w3, w5, w11, w35, w60, w68, w70, w75]
def q270 : List ℕ := [w3, w5, w11, w35, w60, w68, w71, w74]
def q271 : List ℕ := [w3, w5, w11, w35, w60, w68, w78]
def q272 : List ℕ := [w3, w5, w11, w35, w60, w69, w70, w74]
def q273 : List ℕ := [w3, w5, w11, w35, w60, w70, w76]
def q274 : List ℕ := [w3, w5, w11, w35, w60, w72, w74]
def q275 : List ℕ := [w3, w5, w11, w35, w61, w68, w70, w74]
def q276 : List ℕ := [w3, w5, w11, w36, w60, w68, w70, w74]
def q277 : List ℕ := [w3, w5, w12, w19, w35, w47, w68, w78]
def q278 : List ℕ := [w3, w5, w12, w19, w35, w47, w70, w76]
def q279 : List ℕ := [w3, w5, w12, w19, w35, w47, w72, w74]
def q280 : List ℕ := [w3, w5, w12, w27, w35, w40, w68, w78]
def q281 : List ℕ := [w3, w5, w12, w27, w35, w40, w70, w76]
def q282 : List ℕ := [w3, w5, w12, w27, w35, w40, w72, w74]
def q283 : List ℕ := [w3, w5, w12, w27, w41, w68, w70, w74]
def q284 : List ℕ := [w3, w5, w12, w35, w60, w68, w70, w74]
def q285 : List ℕ := [w3, w5, w15, w19, w35, w40, w68, w79]
def q286 : List ℕ := [w3, w5, w15, w19, w35, w40, w69, w78]
def q287 : List ℕ := [w3, w5, w15, w19, w35, w40, w70, w77]
def q288 : List ℕ := [w3, w5, w15, w19, w35, w40, w71, w76]
def q289 : List ℕ := [w3, w5, w15, w19, w35, w40, w72, w75]
def q290 : List ℕ := [w3, w5, w15, w19, w35, w40, w73, w74]
def q291 : List ℕ := [w3, w5, w15, w19, w35, w40, w80]
def q292 : List ℕ := [w3, w5, w15, w19, w35, w42, w68, w78]
def q293 : List ℕ := [w3, w5, w15, w19, w35, w42, w70, w76]
def q294 : List ℕ := [w3, w5, w15, w19, w35, w42, w72, w74]
def q295 : List ℕ := [w3, w5, w15, w19, w36, w40, w68, w78]
def q296 : List ℕ := [w3, w5, w15, w19, w36, w40, w70, w76]
def q297 : List ℕ := [w3, w5, w15, w19, w36, w40, w72, w74]
def q298 : List ℕ := [w3, w5, w15, w20, w35, w40, w68, w78]
def q299 : List ℕ := [w3, w5, w15, w20, w35, w40, w70, w76]
def q300 : List ℕ := [w3, w5, w15, w20, w35, w40, w72, w74]
def q301 : List ℕ := [w3, w5, w15, w35, w54, w68, w70, w75]
def q302 : List ℕ := [w3, w5, w15, w35, w54, w68, w71, w74]
def q303 : List ℕ := [w3, w5, w15, w35, w54, w68, w78]
def q304 : List ℕ := [w3, w5, w15, w35, w54, w69, w70, w74]
def q305 : List ℕ := [w3, w5, w15, w35, w54, w70, w76]
def q306 : List ℕ := [w3, w5, w15, w35, w54, w72, w74]
def q307 : List ℕ := [w3, w5, w15, w35, w56, w68, w70, w74]
def q308 : List ℕ := [w3, w5, w15, w36, w54, w68, w70, w74]
def q309 : List ℕ := [w3, w5, w16, w19, w35, w40, w68, w78]
def q310 : List ℕ := [w3, w5, w16, w19, w35, w40, w70, w76]
def q311 : List ℕ := [w3, w5, w16, w19, w35, w40, w72, w74]
def q312 : List ℕ := [w3, w5, w16, w35, w54, w68, w70, w74]
def q313 : List ℕ := [w3, w5, w23, w35, w47, w68, w70, w75]
def q314 : List ℕ := [w3, w5, w23, w35, w47, w68, w71, w74]
def q315 : List ℕ := [w3, w5, w23, w35, w47, w68, w78]
def q316 : List ℕ := [w3, w5, w23, w35, w47, w69, w70, w74]
def q317 : List ℕ := [w3, w5, w23, w35, w47, w70, w76]
def q318 : List ℕ := [w3, w5, w23, w35, w47, w72, w74]
def q319 : List ℕ := [w3, w5, w23, w35, w49, w68, w70, w74]
def q320 : List ℕ := [w3, w5, w23, w36, w47, w68, w70, w74]
def q321 : List ℕ := [w3, w5, w24, w35, w47, w68, w70, w74]
def q322 : List ℕ := [w3, w5, w29, w35, w40, w68, w70, w74]
def q323 : List ℕ := [w3, w5, w29, w35, w40, w68, w70, w75]
def q324 : List ℕ := [w3, w5, w29, w35, w40, w68, w71, w74]
def q325 : List ℕ := [w3, w5, w29, w35, w40, w68, w78]
def q326 : List ℕ := [w3, w5, w29, w35, w40, w69, w70, w74]
def q327 : List ℕ := [w3, w5, w29, w35, w40, w70, w76]
def q328 : List ℕ := [w3, w5, w29, w35, w40, w72, w74]
def q329 : List ℕ := [w3, w5, w29, w35, w42, w68, w70, w74]
def q330 : List ℕ := [w3, w5, w29, w36, w40, w68, w70, w74]
def q331 : List ℕ := [w3, w5, w30, w35, w40, w68, w70, w74]
def q332 : List ℕ := [w3, w6, w7, w11, w19, w35, w40, w80]
def q333 : List ℕ := [w3, w6, w7, w11, w35, w54, w68, w78]
def q334 : List ℕ := [w3, w6, w7, w11, w35, w54, w70, w76]
def q335 : List ℕ := [w3, w6, w7, w11, w35, w54, w72, w74]
def q336 : List ℕ := [w3, w6, w7, w23, w35, w40, w68, w78]
def q337 : List ℕ := [w3, w6, w7, w23, w35, w40, w70, w76]
def q338 : List ℕ := [w3, w6, w7, w23, w35, w40, w72, w74]
def q339 : List ℕ := [w3, w6, w11, w19, w35, w47, w68, w78]
def q340 : List ℕ := [w3, w6, w11, w19, w35, w47, w70, w76]
def q341 : List ℕ := [w3, w6, w11, w19, w35, w47, w72, w74]
def q342 : List ℕ := [w3, w6, w11, w27, w35, w40, w68, w78]
def q343 : List ℕ := [w3, w6, w11, w27, w35, w40, w70, w76]
def q344 : List ℕ := [w3, w6, w11, w27, w35, w40, w72, w74]
def q345 : List ℕ := [w3, w6, w11, w27, w41, w68, w70, w74]
def q346 : List ℕ := [w3, w6, w11, w35, w60, w68, w70, w74]
def q347 : List ℕ := [w3, w6, w15, w19, w35, w40, w68, w78]
def q348 : List ℕ := [w3, w6, w15, w19, w35, w40, w70, w76]
def q349 : List ℕ := [w3, w6, w15, w19, w35, w40, w72, w74]
def q350 : List ℕ := [w3, w6, w15, w35, w54, w68, w70, w74]
def q351 : List ℕ := [w3, w6, w23, w35, w47, w68, w70, w74]
def q352 : List ℕ := [w3, w6, w29, w35, w40, w68, w70, w74]
def q353 : List ℕ := [w3, w7, w9, w11, w19, w35, w40, w80]
def q354 : List ℕ := [w3, w7, w11, w13, w19, w35, w40, w80]
def q355 : List ℕ := [w3, w7, w11, w19, w21, w35, w40, w80]
def q356 : List ℕ := [w3, w7, w11, w19, w35, w37, w40, w80]
def q357 : List ℕ := [w3, w7, w11, w19, w35, w44, w68, w79]
def q358 : List ℕ := [w3, w7, w11, w19, w35, w44, w69, w78]
def q359 : List ℕ := [w3, w7, w11, w19, w35, w44, w70, w77]
def q360 : List ℕ := [w3, w7, w11, w19, w35, w44, w71, w76]
def q361 : List ℕ := [w3, w7, w11, w19, w35, w44, w72, w75]
def q362 : List ℕ := [w3, w7, w11, w19, w35, w44, w73, w74]
def q363 : List ℕ := [w3, w7, w11, w19, w35, w44, w80]
def q364 : List ℕ := [w3, w7, w11, w19, w35, w46, w68, w78]
def q365 : List ℕ := [w3, w7, w11, w19, w35, w46, w70, w76]
def q366 : List ℕ := [w3, w7, w11, w19, w35, w46, w72, w74]
def q367 : List ℕ := [w3, w7, w11, w19, w36, w44, w68, w78]
def q368 : List ℕ := [w3, w7, w11, w19, w36, w44, w70, w76]
def q369 : List ℕ := [w3, w7, w11, w19, w36, w44, w72, w74]
def q370 : List ℕ := [w3, w7, w11, w20, w35, w44, w68, w78]
def q371 : List ℕ := [w3, w7, w11, w20, w35, w44, w70, w76]
def q372 : List ℕ := [w3, w7, w11, w20, w35, w44, w72, w74]
def q373 : List ℕ := [w3, w7, w11, w21, w35, w40, w68, w79]
def q374 : List ℕ := [w3, w7, w11, w21, w35, w40, w69, w78]
def q375 : List ℕ := [w3, w7, w11, w21, w35, w40, w70, w77]
def q376 : List ℕ := [w3, w7, w11, w21, w35, w40, w71, w76]
def q377 : List ℕ := [w3, w7, w11, w21, w35, w40, w72, w75]
def q378 : List ℕ := [w3, w7, w11, w21, w35, w40, w73, w74]
def q379 : List ℕ := [w3, w7, w11, w21, w35, w40, w80]
def q380 : List ℕ := [w3, w7, w11, w21, w35, w42, w68, w78]
def q381 : List ℕ := [w3, w7, w11, w21, w35, w42, w70, w76]
def q382 : List ℕ := [w3, w7, w11, w21, w35, w42, w72, w74]
def q383 : List ℕ := [w3, w7, w11, w21, w36, w40, w68, w78]
def q384 : List ℕ := [w3, w7, w11, w21, w36, w40, w70, w76]
def q385 : List ℕ := [w3, w7, w11, w21, w36, w40, w72, w74]
def q386 : List ℕ := [w3, w7, w11, w21, w41, w68, w70, w75]
def q387 : List ℕ := [w3, w7, w11, w21, w41, w68, w71, w74]
def q388 : List ℕ := [w3, w7, w11, w21, w41, w68, w78]
def q389 : List ℕ := [w3, w7, w11, w21, w41, w69, w70, w74]
def q390 : List ℕ := [w3, w7, w11, w21, w41, w70, w76]
def q391 : List ℕ := [w3, w7, w11, w21, w41, w72, w74]
def q392 : List ℕ := [w3, w7, w11, w21, w43, w68, w70, w74]
def q393 : List ℕ := [w3, w7, w11, w22, w35, w40, w68, w78]
def q394 : List ℕ := [w3, w7, w11, w22, w35, w40, w70, w76]
def q395 : List ℕ := [w3, w7, w11, w22, w35, w40, w72, w74]
def q396 : List ℕ := [w3, w7, w11, w22, w41, w68, w70, w74]
def q397 : List ℕ := [w3, w7, w11, w35, w57, w68, w70, w74]
def q398 : List ℕ := [w3, w7, w11, w35, w57, w68, w70, w75]
def q399 : List ℕ := [w3, w7, w11, w35, w57, w68, w71, w74]
def q400 : List ℕ := [w3, w7, w11, w35, w57, w68, w78]
def q401 : List ℕ := [w3, w7, w11, w35, w57, w69, w70, w74]
def q402 : List ℕ := [w3, w7, w11, w35, w57, w70, w76]
def q403 : List ℕ := [w3, w7, w11, w35, w57, w72, w74]
def q404 : List ℕ := [w3, w7, w11, w35, w58, w68, w70, w74]
def q405 : List ℕ := [w3, w7, w11, w36, w57, w68, w70, w74]
def q406 : List ℕ := [w3, w7, w12, w19, w35, w44, w68, w78]
def q407 : List ℕ := [w3, w7, w12, w19, w35, w44, w70, w76]
def q408 : List ℕ := [w3, w7, w12, w19, w35, w44, w72, w74]
def q409 : List ℕ := [w3, w7, w12, w21, w35, w40, w68, w78]
def q410 : List ℕ := [w3, w7, w12, w21, w35, w40, w70, w76]
def q411 : List ℕ := [w3, w7, w12, w21, w35, w40, w72, w74]
def q412 : List ℕ := [w3, w7, w12, w21, w41, w68, w70, w74]
def q413 : List ℕ := [w3, w7, w12, w35, w57, w68, w70, w74]
def q414 : List ℕ := [w3, w7, w13, w19, w35, w40, w68, w79]
def q415 : List ℕ := [w3, w7, w13, w19, w35, w40, w69, w78]
def q416 : List ℕ := [w3, w7, w13, w19, w35, w40, w70, w77]
def q417 : List ℕ := [w3, w7, w13, w19, w35, w40, w71, w76]
def q418 : List ℕ := [w3, w7, w13, w19, w35, w40, w72, w75]
def q419 : List ℕ := [w3, w7, w13, w19, w35, w40, w73, w74]
def q420 : List ℕ := [w3, w7, w13, w19, w35, w40, w80]
def q421 : List ℕ := [w3, w7, w13, w19, w35, w42, w68, w78]
def q422 : List ℕ := [w3, w7, w13, w19, w35, w42, w70, w76]
def q423 : List ℕ := [w3, w7, w13, w19, w35, w42, w72, w74]
def q424 : List ℕ := [w3, w7, w13, w19, w36, w40, w68, w78]
def q425 : List ℕ := [w3, w7, w13, w19, w36, w40, w70, w76]
def q426 : List ℕ := [w3, w7, w13, w19, w36, w40, w72, w74]
def q427 : List ℕ := [w3, w7, w13, w20, w35, w40, w68, w78]
def q428 : List ℕ := [w3, w7, w13, w20, w35, w40, w70, w76]
def q429 : List ℕ := [w3, w7, w13, w20, w35, w40, w72, w74]
def q430 : List ℕ := [w3, w7, w13, w35, w54, w68, w70, w75]
def q431 : List ℕ := [w3, w7, w13, w35, w54, w68, w71, w74]
def q432 : List ℕ := [w3, w7, w13, w35, w54, w68, w78]
def q433 : List ℕ := [w3, w7, w13, w35, w54, w69, w70, w74]
def q434 : List ℕ := [w3, w7, w13, w35, w54, w70, w76]
def q435 : List ℕ := [w3, w7, w13, w35, w54, w72, w74]
def q436 : List ℕ := [w3, w7, w13, w35, w56, w68, w70, w74]
def q437 : List ℕ := [w3, w7, w13, w36, w54, w68, w70, w74]
def q438 : List ℕ := [w3, w7, w14, w19, w35, w40, w68, w78]
def q439 : List ℕ := [w3, w7, w14, w19, w35, w40, w70, w76]
def q440 : List ℕ := [w3, w7, w14, w19, w35, w40, w72, w74]
def q441 : List ℕ := [w3, w7, w14, w35, w54, w68, w70, w74]
def q442 : List ℕ := [w3, w7, w23, w35, w44, w68, w70, w75]
def q443 : List ℕ := [w3, w7, w23, w35, w44, w68, w71, w74]
def q444 : List ℕ := [w3, w7, w23, w35, w44, w68, w78]
def q445 : List ℕ := [w3, w7, w23, w35, w44, w69, w70, w74]
def q446 : List ℕ := [w3, w7, w23, w35, w44, w70, w76]
def q447 : List ℕ := [w3, w7, w23, w35, w44, w72, w74]
def q448 : List ℕ := [w3, w7, w23, w35, w46, w68, w70, w74]
def q449 : List ℕ := [w3, w7, w23, w36, w44, w68, w70, w74]
def q450 : List ℕ := [w3, w7, w24, w35, w44, w68, w70, w74]
def q451 : List ℕ := [w3, w7, w25, w35, w40, w68, w70, w74]
def q452 : List ℕ := [w3, w7, w25, w35, w40, w68, w70, w75]
def q453 : List ℕ := [w3, w7, w25, w35, w40, w68, w71, w74]
def q454 : List ℕ := [w3, w7, w25, w35, w40, w68, w78]
def q455 : List ℕ := [w3, w7, w25, w35, w40, w69, w70, w74]
def q456 : List ℕ := [w3, w7, w25, w35, w40, w70, w76]
def q457 : List ℕ := [w3, w7, w25, w35, w40, w72, w74]
def q458 : List ℕ := [w3, w7, w25, w35, w42, w68, w70, w74]
def q459 : List ℕ := [w3, w7, w25, w36, w40, w68, w70, w74]
def q460 : List ℕ := [w3, w7, w26, w35, w40, w68, w70, w74]
def q461 : List ℕ := [w3, w8, w11, w19, w35, w44, w68, w78]
def q462 : List ℕ := [w3, w8, w11, w19, w35, w44, w70, w76]
def q463 : List ℕ := [w3, w8, w11, w19, w35, w44, w72, w74]
def q464 : List ℕ := [w3, w8, w11, w21, w35, w40, w68, w78]
def q465 : List ℕ := [w3, w8, w11, w21, w35, w40, w70, w76]
def q466 : List ℕ := [w3, w8, w11, w21, w35, w40, w72, w74]
def q467 : List ℕ := [w3, w8, w11, w21, w41, w68, w70, w74]
def q468 : List ℕ := [w3, w8, w11, w35, w57, w68, w70, w74]
def q469 : List ℕ := [w3, w8, w13, w19, w35, w40, w68, w78]
def q470 : List ℕ := [w3, w8, w13, w19, w35, w40, w70, w76]
def q471 : List ℕ := [w3, w8, w13, w19, w35, w40, w72, w74]
def q472 : List ℕ := [w3, w8, w13, w35, w54, w68, w70, w74]
def q473 : List ℕ := [w3, w8, w23, w35, w44, w68, w70, w74]
def q474 : List ℕ := [w3, w8, w25, w35, w40, w68, w70, w74]
def q475 : List ℕ := [w3, w9, w11, w19, w35, w40, w68, w79]
def q476 : List ℕ := [w3, w9, w11, w19, w35, w40, w69, w78]
def q477 : List ℕ := [w3, w9, w11, w19, w35, w40, w70, w77]
def q478 : List ℕ := [w3, w9, w11, w19, w35, w40, w71, w76]
def q479 : List ℕ := [w3, w9, w11, w19, w35, w40, w72, w75]
def q480 : List ℕ := [w3, w9, w11, w19, w35, w40, w73, w74]
def q481 : List ℕ := [w3, w9, w11, w19, w35, w40, w80]
def q482 : List ℕ := [w3, w9, w11, w19, w35, w42, w68, w78]
def q483 : List ℕ := [w3, w9, w11, w19, w35, w42, w70, w76]
def q484 : List ℕ := [w3, w9, w11, w19, w35, w42, w72, w74]
def q485 : List ℕ := [w3, w9, w11, w19, w36, w40, w68, w78]
def q486 : List ℕ := [w3, w9, w11, w19, w36, w40, w70, w76]
def q487 : List ℕ := [w3, w9, w11, w19, w36, w40, w72, w74]
def q488 : List ℕ := [w3, w9, w11, w19, w41, w68, w70, w75]
def q489 : List ℕ := [w3, w9, w11, w19, w41, w68, w71, w74]
def q490 : List ℕ := [w3, w9, w11, w19, w41, w68, w78]
def q491 : List ℕ := [w3, w9, w11, w19, w41, w69, w70, w74]
def q492 : List ℕ := [w3, w9, w11, w19, w41, w70, w76]
def q493 : List ℕ := [w3, w9, w11, w19, w41, w72, w74]
def q494 : List ℕ := [w3, w9, w11, w19, w43, w68, w70, w74]
def q495 : List ℕ := [w3, w9, w11, w20, w35, w40, w68, w78]
def q496 : List ℕ := [w3, w9, w11, w20, w35, w40, w70, w76]
def q497 : List ℕ := [w3, w9, w11, w20, w35, w40, w72, w74]
def q498 : List ℕ := [w3, w9, w11, w20, w41, w68, w70, w74]
def q499 : List ℕ := [w3, w9, w11, w35, w54, w68, w70, w75]
def q500 : List ℕ := [w3, w9, w11, w35, w54, w68, w71, w74]
def q501 : List ℕ := [w3, w9, w11, w35, w54, w68, w78]
def q502 : List ℕ := [w3, w9, w11, w35, w54, w69, w70, w74]
def q503 : List ℕ := [w3, w9, w11, w35, w54, w70, w76]
def q504 : List ℕ := [w3, w9, w11, w35, w54, w72, w74]
def q505 : List ℕ := [w3, w9, w11, w35, w56, w68, w70, w74]
def q506 : List ℕ := [w3, w9, w11, w36, w54, w68, w70, w74]
def q507 : List ℕ := [w3, w9, w12, w19, w35, w40, w68, w78]
def q508 : List ℕ := [w3, w9, w12, w19, w35, w40, w70, w76]
def q509 : List ℕ := [w3, w9, w12, w19, w35, w40, w72, w74]
def q510 : List ℕ := [w3, w9, w12, w19, w41, w68, w70, w74]
def q511 : List ℕ := [w3, w9, w12, w35, w54, w68, w70, w74]
def q512 : List ℕ := [w3, w9, w23, w35, w40, w68, w70, w75]
def q513 : List ℕ := [w3, w9, w23, w35, w40, w68, w71, w74]
def q514 : List ℕ := [w3, w9, w23, w35, w40, w68, w78]
def q515 : List ℕ := [w3, w9, w23, w35, w40, w69, w70, w74]
def q516 : List ℕ := [w3, w9, w23, w35, w40, w70, w76]
def q517 : List ℕ := [w3, w9, w23, w35, w40, w72, w74]
def q518 : List ℕ := [w3, w9, w23, w35, w42, w68, w70, w74]
def q519 : List ℕ := [w3, w9, w23, w36, w40, w68, w70, w74]
def q520 : List ℕ := [w3, w9, w24, w35, w40, w68, w70, w74]
def q521 : List ℕ := [w3, w10, w11, w19, w35, w40, w68, w78]
def q522 : List ℕ := [w3, w10, w11, w19, w35, w40, w70, w76]
def q523 : List ℕ := [w3, w10, w11, w19, w35, w40, w72, w74]
def q524 : List ℕ := [w3, w10, w11, w19, w41, w68, w70, w74]
def q525 : List ℕ := [w3, w10, w11, w35, w54, w68, w70, w74]
def q526 : List ℕ := [w3, w10, w23, w35, w40, w68, w70, w74]
def q527 : List ℕ := [w3, w11, w19, w35, w50, w68, w70, w74]
def q528 : List ℕ := [w3, w11, w19, w35, w50, w68, w70, w75]
def q529 : List ℕ := [w3, w11, w19, w35, w50, w68, w71, w74]
def q530 : List ℕ := [w3, w11, w19, w35, w50, w68, w78]
def q531 : List ℕ := [w3, w11, w19, w35, w50, w69, w70, w74]
def q532 : List ℕ := [w3, w11, w19, w35, w50, w70, w76]
def q533 : List ℕ := [w3, w11, w19, w35, w50, w72, w74]
def q534 : List ℕ := [w3, w11, w19, w35, w51, w68, w70, w74]
def q535 : List ℕ := [w3, w11, w19, w36, w50, w68, w70, w74]
def q536 : List ℕ := [w3, w11, w20, w35, w50, w68, w70, w74]
def q537 : List ℕ := [w3, w11, w21, w35, w47, w68, w70, w75]
def q538 : List ℕ := [w3, w11, w21, w35, w47, w68, w71, w74]
def q539 : List ℕ := [w3, w11, w21, w35, w47, w68, w78]
def q540 : List ℕ := [w3, w11, w21, w35, w47, w69, w70, w74]
def q541 : List ℕ := [w3, w11, w21, w35, w47, w70, w76]
def q542 : List ℕ := [w3, w11, w21, w35, w47, w72, w74]
def q543 : List ℕ := [w3, w11, w21, w35, w49, w68, w70, w74]
def q544 : List ℕ := [w3, w11, w21, w36, w47, w68, w70, w74]
def q545 : List ℕ := [w3, w11, w22, w35, w47, w68, w70, w74]
def q546 : List ℕ := [w3, w11, w27, w35, w44, w68, w70, w75]
def q547 : List ℕ := [w3, w11, w27, w35, w44, w68, w71, w74]
def q548 : List ℕ := [w3, w11, w27, w35, w44, w68, w78]
def q549 : List ℕ := [w3, w11, w27, w35, w44, w69, w70, w74]
def q550 : List ℕ := [w3, w11, w27, w35, w44, w70, w76]
def q551 : List ℕ := [w3, w11, w27, w35, w44, w72, w74]
def q552 : List ℕ := [w3, w11, w27, w35, w46, w68, w70, w74]
def q553 : List ℕ := [w3, w11, w27, w36, w44, w68, w70, w74]
def q554 : List ℕ := [w3, w11, w28, w35, w44, w68, w70, w74]
def q555 : List ℕ := [w3, w11, w31, w35, w40, w68, w70, w74]
def q556 : List ℕ := [w3, w11, w31, w35, w40, w68, w70, w75]
def q557 : List ℕ := [w3, w11, w31, w35, w40, w68, w71, w74]
def q558 : List ℕ := [w3, w11, w31, w35, w40, w68, w74, w78]
def q559 : List ℕ := [w3, w11, w31, w35, w40, w68, w78]
def q560 : List ℕ := [w3, w11, w31, w35, w40, w69, w70, w74]
def q561 : List ℕ := [w3, w11, w31, w35, w40, w70, w74, w76]
def q562 : List ℕ := [w3, w11, w31, w35, w40, w70, w76]
def q563 : List ℕ := [w3, w11, w31, w35, w40, w72, w74]
def q564 : List ℕ := [w3, w11, w31, w35, w42, w68, w70, w74]
def q565 : List ℕ := [w3, w11, w31, w36, w40, w68, w70, w74]
def q566 : List ℕ := [w3, w11, w31, w41, w68, w70, w74]
def q567 : List ℕ := [w3, w11, w32, w35, w40, w68, w70, w74]
def q568 : List ℕ := [w3, w11, w33, w35, w40, w68, w70, w74]
def q569 : List ℕ := [w3, w11, w35, w62, w68, w70, w74]
def q570 : List ℕ := [w3, w12, w19, w35, w50, w68, w70, w74]
def q571 : List ℕ := [w3, w12, w21, w35, w47, w68, w70, w74]
def q572 : List ℕ := [w3, w12, w27, w35, w44, w68, w70, w74]
def q573 : List ℕ := [w3, w12, w31, w35, w40, w68, w70, w74]
def q574 : List ℕ := [w3, w13, w19, w35, w47, w68, w70, w75]
def q575 : List ℕ := [w3, w13, w19, w35, w47, w68, w71, w74]
def q576 : List ℕ := [w3, w13, w19, w35, w47, w68, w78]
def q577 : List ℕ := [w3, w13, w19, w35, w47, w69, w70, w74]
def q578 : List ℕ := [w3, w13, w19, w35, w47, w70, w76]
def q579 : List ℕ := [w3, w13, w19, w35, w47, w72, w74]
def q580 : List ℕ := [w3, w13, w19, w35, w49, w68, w70, w74]
def q581 : List ℕ := [w3, w13, w19, w36, w47, w68, w70, w74]
def q582 : List ℕ := [w3, w13, w20, w35, w47, w68, w70, w74]
def q583 : List ℕ := [w3, w13, w27, w35, w40, w68, w70, w75]
def q584 : List ℕ := [w3, w13, w27, w35, w40, w68, w71, w74]
def q585 : List ℕ := [w3, w13, w27, w35, w40, w68, w78]
def q586 : List ℕ := [w3, w13, w27, w35, w40, w69, w70, w74]
def q587 : List ℕ := [w3, w13, w27, w35, w40, w70, w76]
def q588 : List ℕ := [w3, w13, w27, w35, w40, w72, w74]
def q589 : List ℕ := [w3, w13, w27, w35, w42, w68, w70, w74]
def q590 : List ℕ := [w3, w13, w27, w36, w40, w68, w70, w74]
def q591 : List ℕ := [w3, w13, w28, w35, w40, w68, w70, w74]
def q592 : List ℕ := [w3, w13, w35, w60, w68, w70, w74]
def q593 : List ℕ := [w3, w14, w19, w35, w47, w68, w70, w74]
def q594 : List ℕ := [w3, w14, w27, w35, w40, w68, w70, w74]
def q595 : List ℕ := [w3, w15, w19, w35, w44, w68, w70, w75]
def q596 : List ℕ := [w3, w15, w19, w35, w44, w68, w71, w74]
def q597 : List ℕ := [w3, w15, w19, w35, w44, w68, w78]
def q598 : List ℕ := [w3, w15, w19, w35, w44, w69, w70, w74]
def q599 : List ℕ := [w3, w15, w19, w35, w44, w70, w76]
def q600 : List ℕ := [w3, w15, w19, w35, w44, w72, w74]
def q601 : List ℕ := [w3, w15, w19, w35, w46, w68, w70, w74]
def q602 : List ℕ := [w3, w15, w19, w36, w44, w68, w70, w74]
def q603 : List ℕ := [w3, w15, w20, w35, w44, w68, w70, w74]
def q604 : List ℕ := [w3, w15, w21, w35, w40, w68, w70, w75]
def q605 : List ℕ := [w3, w15, w21, w35, w40, w68, w71, w74]
def q606 : List ℕ := [w3, w15, w21, w35, w40, w68, w78]
def q607 : List ℕ := [w3, w15, w21, w35, w40, w69, w70, w74]
def q608 : List ℕ := [w3, w15, w21, w35, w40, w70, w76]
def q609 : List ℕ := [w3, w15, w21, w35, w40, w72, w74]
def q610 : List ℕ := [w3, w15, w21, w35, w42, w68, w70, w74]
def q611 : List ℕ := [w3, w15, w21, w36, w40, w68, w70, w74]
def q612 : List ℕ := [w3, w15, w22, w35, w40, w68, w70, w74]
def q613 : List ℕ := [w3, w15, w35, w57, w68, w70, w74]
def q614 : List ℕ := [w3, w16, w19, w35, w44, w68, w70, w74]
def q615 : List ℕ := [w3, w16, w21, w35, w40, w68, w70, w74]
def q616 : List ℕ := [w3, w17, w19, w35, w40, w68, w70, w74]
def q617 : List ℕ := [w3, w17, w19, w35, w40, w68, w70, w75]
def q618 : List ℕ := [w3, w17, w19, w35, w40, w68, w71, w74]
def q619 : List ℕ := [w3, w17, w19, w35, w40, w68, w78]
def q620 : List ℕ := [w3, w17, w19, w35, w40, w69, w70, w74]
def q621 : List ℕ := [w3, w17, w19, w35, w40, w70, w76]
def q622 : List ℕ := [w3, w17, w19, w35, w40, w72, w74]
def q623 : List ℕ := [w3, w17, w19, w35, w42, w68, w70, w74]
def q624 : List ℕ := [w3, w17, w19, w36, w40, w68, w70, w74]
def q625 : List ℕ := [w3, w17, w20, w35, w40, w68, w70, w74]
def q626 : List ℕ := [w3, w17, w35, w54, w68, w70, w74]
def q627 : List ℕ := [w3, w18, w19, w35, w40, w68, w70, w74]
def q628 : List ℕ := [w3, w23, w35, w50, w68, w70, w74]
def q629 : List ℕ := [w3, w25, w35, w47, w68, w70, w74]
def q630 : List ℕ := [w3, w29, w35, w44, w68, w70, w74]
def q631 : List ℕ := [w3, w33, w35, w40, w68, w70, w74]
def q632 : List ℕ := [w5, w7, w11, w19, w35, w42, w68, w79]
def q633 : List ℕ := [w5, w7, w11, w19, w35, w42, w69, w78]
def q634 : List ℕ := [w5, w7, w11, w19, w35, w42, w70, w77]
def q635 : List ℕ := [w5, w7, w11, w19, w35, w42, w71, w76]
def q636 : List ℕ := [w5, w7, w11, w19, w35, w42, w72, w75]
def q637 : List ℕ := [w5, w7, w11, w19, w35, w42, w73, w74]
def q638 : List ℕ := [w5, w7, w11, w19, w36, w40, w68, w79]
def q639 : List ℕ := [w5, w7, w11, w19, w36, w40, w69, w78]
def q640 : List ℕ := [w5, w7, w11, w19, w36, w40, w70, w77]
def q641 : List ℕ := [w5, w7, w11, w19, w36, w40, w71, w76]
def q642 : List ℕ := [w5, w7, w11, w19, w36, w40, w72, w75]
def q643 : List ℕ := [w5, w7, w11, w19, w36, w40, w73, w74]
def q644 : List ℕ := [w5, w7, w11, w19, w43, w68, w70, w75]
def q645 : List ℕ := [w5, w7, w11, w19, w43, w68, w71, w74]
def q646 : List ℕ := [w5, w7, w11, w19, w43, w69, w70, w74]
def q647 : List ℕ := [w5, w7, w11, w20, w35, w40, w68, w79]
def q648 : List ℕ := [w5, w7, w11, w20, w35, w40, w69, w78]
def q649 : List ℕ := [w5, w7, w11, w20, w35, w40, w70, w77]
def q650 : List ℕ := [w5, w7, w11, w20, w35, w40, w71, w76]
def q651 : List ℕ := [w5, w7, w11, w20, w35, w40, w72, w75]
def q652 : List ℕ := [w5, w7, w11, w20, w35, w40, w73, w74]
def q653 : List ℕ := [w5, w7, w11, w20, w36, w40, w68, w78]
def q654 : List ℕ := [w5, w7, w11, w20, w36, w40, w70, w76]
def q655 : List ℕ := [w5, w7, w11, w20, w36, w40, w72, w74]
def q656 : List ℕ := [w5, w7, w11, w35, w56, w68, w70, w75]
def q657 : List ℕ := [w5, w7, w11, w35, w56, w68, w71, w74]
def q658 : List ℕ := [w5, w7, w11, w35, w56, w69, w70, w74]
def q659 : List ℕ := [w5, w7, w11, w36, w54, w68, w70, w75]
def q660 : List ℕ := [w5, w7, w11, w36, w54, w68, w71, w74]
def q661 : List ℕ := [w5, w7, w11, w36, w54, w69, w70, w74]
def q662 : List ℕ := [w5, w7, w12, w19, w35, w40, w68, w79]
def q663 : List ℕ := [w5, w7, w12, w19, w35, w40, w69, w78]
def q664 : List ℕ := [w5, w7, w12, w19, w35, w40, w70, w77]
def q665 : List ℕ := [w5, w7, w12, w19, w35, w40, w71, w76]
def q666 : List ℕ := [w5, w7, w12, w19, w35, w40, w72, w75]
def q667 : List ℕ := [w5, w7, w12, w19, w35, w40, w73, w74]
def q668 : List ℕ := [w5, w7, w12, w19, w36, w40, w68, w78]
def q669 : List ℕ := [w5, w7, w12, w19, w36, w40, w70, w76]
def q670 : List ℕ := [w5, w7, w12, w19, w36, w40, w72, w74]
def q671 : List ℕ := [w5, w7, w12, w19, w43, w68, w70, w74]
def q672 : List ℕ := [w5, w7, w12, w35, w54, w68, w70, w75]
def q673 : List ℕ := [w5, w7, w12, w35, w54, w68, w71, w74]
def q674 : List ℕ := [w5, w7, w12, w35, w54, w69, w70, w74]
def q675 : List ℕ := [w5, w7, w12, w36, w54, w68, w70, w74]
def q676 : List ℕ := [w5, w7, w23, w35, w42, w68, w70, w75]
def q677 : List ℕ := [w5, w7, w23, w35, w42, w68, w71, w74]
def q678 : List ℕ := [w5, w7, w23, w35, w42, w69, w70, w74]
def q679 : List ℕ := [w5, w7, w23, w36, w40, w68, w70, w75]
def q680 : List ℕ := [w5, w7, w23, w36, w40, w68, w71, w74]
def q681 : List ℕ := [w5, w7, w23, w36, w40, w69, w70, w74]
def q682 : List ℕ := [w5, w7, w24, w35, w40, w68, w70, w75]
def q683 : List ℕ := [w5, w7, w24, w35, w40, w68, w71, w74]
def q684 : List ℕ := [w5, w7, w24, w35, w40, w69, w70, w74]
def q685 : List ℕ := [w5, w7, w24, w36, w40, w68, w70, w74]
def q686 : List ℕ := [w5, w8, w11, w19, w35, w40, w68, w79]
def q687 : List ℕ := [w5, w8, w11, w19, w35, w40, w69, w78]
def q688 : List ℕ := [w5, w8, w11, w19, w35, w40, w70, w77]
def q689 : List ℕ := [w5, w8, w11, w19, w35, w40, w71, w76]
def q690 : List ℕ := [w5, w8, w11, w19, w35, w40, w72, w75]
def q691 : List ℕ := [w5, w8, w11, w19, w35, w40, w73, w74]
def q692 : List ℕ := [w5, w8, w11, w19, w36, w40, w68, w78]
def q693 : List ℕ := [w5, w8, w11, w19, w36, w40, w70, w76]
def q694 : List ℕ := [w5, w8, w11, w19, w36, w40, w72, w74]
def q695 : List ℕ := [w5, w8, w11, w35, w54, w68, w70, w75]
def q696 : List ℕ := [w5, w8, w11, w35, w54, w68, w71, w74]
def q697 : List ℕ := [w5, w8, w11, w35, w54, w69, w70, w74]
def q698 : List ℕ := [w5, w8, w11, w36, w54, w68, w70, w74]
def q699 : List ℕ := [w5, w8, w23, w35, w40, w68, w70, w75]
def q700 : List ℕ := [w5, w8, w23, w35, w40, w68, w71, w74]
def q701 : List ℕ := [w5, w8, w23, w35, w40, w69, w70, w74]
def q702 : List ℕ := [w5, w8, w23, w36, w40, w68, w70, w74]
def q703 : List ℕ := [w5, w11, w19, w35, w49, w68, w70, w75]
def q704 : List ℕ := [w5, w11, w19, w35, w49, w68, w71, w74]
def q705 : List ℕ := [w5, w11, w19, w35, w49, w69, w70, w74]
def q706 : List ℕ := [w5, w11, w19, w36, w47, w68, w70, w75]
def q707 : List ℕ := [w5, w11, w19, w36, w47, w68, w71, w74]
def q708 : List ℕ := [w5, w11, w19, w36, w47, w69, w70, w74]
def q709 : List ℕ := [w5, w11, w20, w35, w47, w68, w70, w75]
def q710 : List ℕ := [w5, w11, w20, w35, w47, w68, w71, w74]
def q711 : List ℕ := [w5, w11, w20, w35, w47, w69, w70, w74]
def q712 : List ℕ := [w5, w11, w20, w36, w47, w68, w70, w74]
def q713 : List ℕ := [w5, w11, w27, w35, w42, w68, w70, w75]
def q714 : List ℕ := [w5, w11, w27, w35, w42, w68, w71, w74]
def q715 : List ℕ := [w5, w11, w27, w35, w42, w69, w70, w74]
def q716 : List ℕ := [w5, w11, w27, w36, w40, w68, w70, w75]
def q717 : List ℕ := [w5, w11, w27, w36, w40, w68, w71, w74]
def q718 : List ℕ := [w5, w11, w27, w36, w40, w69, w70, w74]
def q719 : List ℕ := [w5, w11, w28, w35, w40, w68, w70, w75]
def q720 : List ℕ := [w5, w11, w28, w35, w40, w68, w71, w74]
def q721 : List ℕ := [w5, w11, w28, w35, w40, w69, w70, w74]
def q722 : List ℕ := [w5, w11, w28, w36, w40, w68, w70, w74]
def q723 : List ℕ := [w5, w12, w19, w35, w47, w68, w70, w75]
def q724 : List ℕ := [w5, w12, w19, w35, w47, w68, w71, w74]
def q725 : List ℕ := [w5, w12, w19, w35, w47, w69, w70, w74]
def q726 : List ℕ := [w5, w12, w19, w36, w47, w68, w70, w74]
def q727 : List ℕ := [w5, w12, w27, w35, w40, w68, w70, w75]
def q728 : List ℕ := [w5, w12, w27, w35, w40, w68, w71, w74]
def q729 : List ℕ := [w5, w12, w27, w35, w40, w69, w70, w74]
def q730 : List ℕ := [w5, w12, w27, w36, w40, w68, w70, w74]
def q731 : List ℕ := [w5, w15, w19, w35, w42, w68, w70, w75]
def q732 : List ℕ := [w5, w15, w19, w35, w42, w68, w71, w74]
def q733 : List ℕ := [w5, w15, w19, w35, w42, w69, w70, w74]
def q734 : List ℕ := [w5, w15, w19, w36, w40, w68, w70, w75]
def q735 : List ℕ := [w5, w15, w19, w36, w40, w68, w71, w74]
def q736 : List ℕ := [w5, w15, w19, w36, w40, w69, w70, w74]
def q737 : List ℕ := [w5, w15, w20, w35, w40, w68, w70, w75]
def q738 : List ℕ := [w5, w15, w20, w35, w40, w68, w71, w74]
def q739 : List ℕ := [w5, w15, w20, w35, w40, w69, w70, w74]
def q740 : List ℕ := [w5, w15, w20, w36, w40, w68, w70, w74]
def q741 : List ℕ := [w5, w16, w19, w35, w40, w68, w70, w75]
def q742 : List ℕ := [w5, w16, w19, w35, w40, w68, w71, w74]
def q743 : List ℕ := [w5, w16, w19, w35, w40, w69, w70, w74]
def q744 : List ℕ := [w5, w16, w19, w36, w40, w68, w70, w74]
def q745 : List ℕ := [w6, w7, w11, w19, w35, w40, w68, w79]
def q746 : List ℕ := [w6, w7, w11, w19, w35, w40, w69, w78]
def q747 : List ℕ := [w6, w7, w11, w19, w35, w40, w70, w77]
def q748 : List ℕ := [w6, w7, w11, w19, w35, w40, w71, w76]
def q749 : List ℕ := [w6, w7, w11, w19, w35, w40, w72, w75]
def q750 : List ℕ := [w6, w7, w11, w19, w35, w40, w73, w74]
def q751 : List ℕ := [w6, w7, w11, w19, w36, w40, w68, w78]
def q752 : List ℕ := [w6, w7, w11, w19, w36, w40, w70, w76]
def q753 : List ℕ := [w6, w7, w11, w19, w36, w40, w72, w74]
def q754 : List ℕ := [w6, w7, w11, w35, w54, w68, w70, w75]
def q755 : List ℕ := [w6, w7, w11, w35, w54, w68, w71, w74]
def q756 : List ℕ := [w6, w7, w11, w35, w54, w69, w70, w74]
def q757 : List ℕ := [w6, w7, w11, w36, w54, w68, w70, w74]
def q758 : List ℕ := [w6, w7, w23, w35, w40, w68, w70, w75]
def q759 : List ℕ := [w6, w7, w23, w35, w40, w68, w71, w74]
def q760 : List ℕ := [w6, w7, w23, w35, w40, w69, w70, w74]
def q761 : List ℕ := [w6, w7, w23, w36, w40, w68, w70, w74]
def q762 : List ℕ := [w6, w11, w19, w35, w47, w68, w70, w75]
def q763 : List ℕ := [w6, w11, w19, w35, w47, w68, w71, w74]
def q764 : List ℕ := [w6, w11, w19, w35, w47, w69, w70, w74]
def q765 : List ℕ := [w6, w11, w19, w36, w47, w68, w70, w74]
def q766 : List ℕ := [w6, w11, w27, w35, w40, w68, w70, w75]
def q767 : List ℕ := [w6, w11, w27, w35, w40, w68, w71, w74]
def q768 : List ℕ := [w6, w11, w27, w35, w40, w69, w70, w74]
def q769 : List ℕ := [w6, w11, w27, w36, w40, w68, w70, w74]
def q770 : List ℕ := [w6, w15, w19, w35, w40, w68, w70, w75]
def q771 : List ℕ := [w6, w15, w19, w35, w40, w68, w71, w74]
def q772 : List ℕ := [w6, w15, w19, w35, w40, w69, w70, w74]
def q773 : List ℕ := [w6, w15, w19, w36, w40, w68, w70, w74]
def q774 : List ℕ := [w7, w11, w19, w35, w46, w68, w70, w75]
def q775 : List ℕ := [w7, w11, w19, w35, w46, w68, w71, w74]
def q776 : List ℕ := [w7, w11, w19, w35, w46, w69, w70, w74]
def q777 : List ℕ := [w7, w11, w19, w36, w44, w68, w70, w75]
def q778 : List ℕ := [w7, w11, w19, w36, w44, w68, w71, w74]
def q779 : List ℕ := [w7, w11, w19, w36, w44, w69, w70, w74]
def q780 : List ℕ := [w7, w11, w20, w35, w44, w68, w70, w75]
def q781 : List ℕ := [w7, w11, w20, w35, w44, w68, w71, w74]
def q782 : List ℕ := [w7, w11, w20, w35, w44, w69, w70, w74]
def q783 : List ℕ := [w7, w11, w20, w36, w44, w68, w70, w74]
def q784 : List ℕ := [w7, w11, w21, w35, w42, w68, w70, w75]
def q785 : List ℕ := [w7, w11, w21, w35, w42, w68, w71, w74]
def q786 : List ℕ := [w7, w11, w21, w35, w42, w69, w70, w74]
def q787 : List ℕ := [w7, w11, w21, w36, w40, w68, w70, w75]
def q788 : List ℕ := [w7, w11, w21, w36, w40, w68, w71, w74]
def q789 : List ℕ := [w7, w11, w21, w36, w40, w69, w70, w74]
def q790 : List ℕ := [w7, w11, w22, w35, w40, w68, w70, w75]
def q791 : List ℕ := [w7, w11, w22, w35, w40, w68, w71, w74]
def q792 : List ℕ := [w7, w11, w22, w35, w40, w69, w70, w74]
def q793 : List ℕ := [w7, w11, w22, w36, w40, w68, w70, w74]
def q794 : List ℕ := [w7, w12, w19, w35, w44, w68, w70, w75]
def q795 : List ℕ := [w7, w12, w19, w35, w44, w68, w71, w74]
def q796 : List ℕ := [w7, w12, w19, w35, w44, w69, w70, w74]
def q797 : List ℕ := [w7, w12, w19, w36, w44, w68, w70, w74]
def q798 : List ℕ := [w7, w12, w21, w35, w40, w68, w70, w75]
def q799 : List ℕ := [w7, w12, w21, w35, w40, w68, w71, w74]
def q800 : List ℕ := [w7, w12, w21, w35, w40, w69, w70, w74]
def q801 : List ℕ := [w7, w12, w21, w36, w40, w68, w70, w74]
def q802 : List ℕ := [w7, w13, w19, w35, w42, w68, w70, w75]
def q803 : List ℕ := [w7, w13, w19, w35, w42, w68, w71, w74]
def q804 : List ℕ := [w7, w13, w19, w35, w42, w69, w70, w74]
def q805 : List ℕ := [w7, w13, w19, w36, w40, w68, w70, w75]
def q806 : List ℕ := [w7, w13, w19, w36, w40, w68, w71, w74]
def q807 : List ℕ := [w7, w13, w19, w36, w40, w69, w70, w74]
def q808 : List ℕ := [w7, w13, w20, w35, w40, w68, w70, w75]
def q809 : List ℕ := [w7, w13, w20, w35, w40, w68, w71, w74]
def q810 : List ℕ := [w7, w13, w20, w35, w40, w69, w70, w74]
def q811 : List ℕ := [w7, w13, w20, w36, w40, w68, w70, w74]
def q812 : List ℕ := [w7, w14, w19, w35, w40, w68, w70, w75]
def q813 : List ℕ := [w7, w14, w19, w35, w40, w68, w71, w74]
def q814 : List ℕ := [w7, w14, w19, w35, w40, w69, w70, w74]
def q815 : List ℕ := [w7, w14, w19, w36, w40, w68, w70, w74]
def q816 : List ℕ := [w8, w11, w19, w35, w44, w68, w70, w75]
def q817 : List ℕ := [w8, w11, w19, w35, w44, w68, w71, w74]
def q818 : List ℕ := [w8, w11, w19, w35, w44, w69, w70, w74]
def q819 : List ℕ := [w8, w11, w19, w36, w44, w68, w70, w74]
def q820 : List ℕ := [w8, w11, w21, w35, w40, w68, w70, w75]
def q821 : List ℕ := [w8, w11, w21, w35, w40, w68, w71, w74]
def q822 : List ℕ := [w8, w11, w21, w35, w40, w69, w70, w74]
def q823 : List ℕ := [w8, w11, w21, w36, w40, w68, w70, w74]
def q824 : List ℕ := [w8, w13, w19, w35, w40, w68, w70, w75]
def q825 : List ℕ := [w8, w13, w19, w35, w40, w68, w71, w74]
def q826 : List ℕ := [w8, w13, w19, w35, w40, w69, w70, w74]
def q827 : List ℕ := [w8, w13, w19, w36, w40, w68, w70, w74]
def q828 : List ℕ := [w9, w11, w19, w35, w42, w68, w70, w75]
def q829 : List ℕ := [w9, w11, w19, w35, w42, w68, w71, w74]
def q830 : List ℕ := [w9, w11, w19, w35, w42, w69, w70, w74]
def q831 : List ℕ := [w9, w11, w19, w36, w40, w68, w70, w75]
def q832 : List ℕ := [w9, w11, w19, w36, w40, w68, w71, w74]
def q833 : List ℕ := [w9, w11, w19, w36, w40, w69, w70, w74]
def q834 : List ℕ := [w9, w11, w20, w35, w40, w68, w70, w75]
def q835 : List ℕ := [w9, w11, w20, w35, w40, w68, w71, w74]
def q836 : List ℕ := [w9, w11, w20, w35, w40, w69, w70, w74]
def q837 : List ℕ := [w9, w11, w20, w36, w40, w68, w70, w74]
def q838 : List ℕ := [w9, w12, w19, w35, w40, w68, w70, w75]
def q839 : List ℕ := [w9, w12, w19, w35, w40, w68, w71, w74]
def q840 : List ℕ := [w9, w12, w19, w35, w40, w69, w70, w74]
def q841 : List ℕ := [w9, w12, w19, w36, w40, w68, w70, w74]
def q842 : List ℕ := [w10, w11, w19, w35, w40, w68, w70, w75]
def q843 : List ℕ := [w10, w11, w19, w35, w40, w68, w71, w74]
def q844 : List ℕ := [w10, w11, w19, w35, w40, w69, w70, w74]
def q845 : List ℕ := [w10, w11, w19, w36, w40, w68, w70, w74]
def q846 : List ℕ := [w3, w4, w5, w7, w11, w19, w35, w68, w78]
def q847 : List ℕ := [w3, w4, w5, w7, w11, w19, w35, w70, w76]
def q848 : List ℕ := [w3, w4, w5, w7, w11, w19, w35, w72, w74]
def q849 : List ℕ := [w3, w4, w5, w7, w23, w35, w68, w70, w74]
def q850 : List ℕ := [w3, w4, w5, w11, w27, w35, w68, w70, w74]
def q851 : List ℕ := [w3, w4, w5, w15, w19, w35, w68, w70, w74]
def q852 : List ℕ := [w3, w4, w7, w11, w21, w35, w68, w70, w74]
def q853 : List ℕ := [w3, w4, w7, w13, w19, w35, w68, w70, w74]
def q854 : List ℕ := [w3, w4, w9, w11, w19, w35, w68, w70, w74]
def q855 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w68, w78]
def q856 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w68, w80]
def q857 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w70, w76]
def q858 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w70, w80]
def q859 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w72, w74]
def q860 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w72, w76]
def q861 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w72, w78]
def q862 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w74, w80]
def q863 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w76, w78]
def q864 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w80]
def q865 : List ℕ := [w3, w5, w7, w11, w19, w35, w41, w68, w78]
def q866 : List ℕ := [w3, w5, w7, w11, w19, w35, w41, w70, w76]
def q867 : List ℕ := [w3, w5, w7, w11, w19, w35, w41, w72, w74]
def q868 : List ℕ := [w3, w5, w7, w11, w19, w35, w44, w68, w78]
def q869 : List ℕ := [w3, w5, w7, w11, w19, w35, w44, w70, w76]
def q870 : List ℕ := [w3, w5, w7, w11, w19, w35, w44, w72, w74]
def q871 : List ℕ := [w3, w5, w7, w11, w19, w35, w47, w68, w78]
def q872 : List ℕ := [w3, w5, w7, w11, w19, w35, w47, w70, w76]
def q873 : List ℕ := [w3, w5, w7, w11, w19, w35, w47, w72, w74]
def q874 : List ℕ := [w3, w5, w7, w11, w19, w35, w54, w68, w78]
def q875 : List ℕ := [w3, w5, w7, w11, w19, w35, w54, w70, w76]
def q876 : List ℕ := [w3, w5, w7, w11, w19, w35, w54, w72, w74]
def q877 : List ℕ := [w3, w5, w7, w11, w19, w35, w64, w68, w78]
def q878 : List ℕ := [w3, w5, w7, w11, w19, w35, w64, w70, w76]
def q879 : List ℕ := [w3, w5, w7, w11, w19, w35, w64, w72, w74]
def q880 : List ℕ := [w3, w5, w7, w11, w19, w41, w68, w70, w75]
def q881 : List ℕ := [w3, w5, w7, w11, w19, w41, w68, w71, w74]
def q882 : List ℕ := [w3, w5, w7, w11, w19, w41, w68, w78]
def q883 : List ℕ := [w3, w5, w7, w11, w19, w41, w69, w70, w74]
def q884 : List ℕ := [w3, w5, w7, w11, w19, w41, w70, w76]
def q885 : List ℕ := [w3, w5, w7, w11, w19, w41, w72, w74]
def q886 : List ℕ := [w3, w5, w7, w11, w20, w41, w68, w70, w74]
def q887 : List ℕ := [w3, w5, w7, w11, w21, w35, w40, w68, w78]
def q888 : List ℕ := [w3, w5, w7, w11, w21, w35, w40, w70, w76]
def q889 : List ℕ := [w3, w5, w7, w11, w21, w35, w40, w72, w74]
def q890 : List ℕ := [w3, w5, w7, w11, w23, w35, w40, w68, w78]
def q891 : List ℕ := [w3, w5, w7, w11, w23, w35, w40, w70, w76]
def q892 : List ℕ := [w3, w5, w7, w11, w23, w35, w40, w72, w74]
def q893 : List ℕ := [w3, w5, w7, w11, w27, w35, w40, w68, w78]
def q894 : List ℕ := [w3, w5, w7, w11, w27, w35, w40, w70, w76]
def q895 : List ℕ := [w3, w5, w7, w11, w27, w35, w40, w72, w74]
def q896 : List ℕ := [w3, w5, w7, w11, w35, w40, w52, w68, w78]
def q897 : List ℕ := [w3, w5, w7, w11, w35, w40, w52, w70, w76]
def q898 : List ℕ := [w3, w5, w7, w11, w35, w40, w52, w72, w74]
def q899 : List ℕ := [w3, w5, w7, w11, w35, w40, w54, w68, w78]
def q900 : List ℕ := [w3, w5, w7, w11, w35, w40, w54, w70, w76]
def q901 : List ℕ := [w3, w5, w7, w11, w35, w40, w54, w72, w74]
def q902 : List ℕ := [w3, w5, w7, w11, w35, w54, w68, w78]
def q903 : List ℕ := [w3, w5, w7, w11, w35, w54, w70, w76]
def q904 : List ℕ := [w3, w5, w7, w11, w35, w54, w72, w74]
def q905 : List ℕ := [w3, w5, w7, w11, w35, w55, w68, w70, w74]
def q906 : List ℕ := [w3, w5, w7, w11, w35, w57, w68, w70, w74]
def q907 : List ℕ := [w3, w5, w7, w11, w35, w60, w68, w70, w74]
def q908 : List ℕ := [w3, w5, w7, w11, w35, w67, w68, w70, w74]
def q909 : List ℕ := [w3, w5, w7, w11, w41, w52, w68, w70, w74]
def q910 : List ℕ := [w3, w5, w7, w12, w19, w41, w68, w70, w74]
def q911 : List ℕ := [w3, w5, w7, w13, w19, w35, w40, w68, w78]
def q912 : List ℕ := [w3, w5, w7, w13, w19, w35, w40, w70, w76]
def q913 : List ℕ := [w3, w5, w7, w13, w19, w35, w40, w72, w74]
def q914 : List ℕ := [w3, w5, w7, w15, w19, w35, w40, w68, w78]
def q915 : List ℕ := [w3, w5, w7, w15, w19, w35, w40, w70, w76]
def q916 : List ℕ := [w3, w5, w7, w15, w19, w35, w40, w72, w74]
def q917 : List ℕ := [w3, w5, w7, w19, w23, w35, w40, w68, w78]
def q918 : List ℕ := [w3, w5, w7, w19, w23, w35, w40, w70, w76]
def q919 : List ℕ := [w3, w5, w7, w19, w23, w35, w40, w72, w74]
def q920 : List ℕ := [w3, w5, w7, w23, w35, w40, w68, w74, w78]
def q921 : List ℕ := [w3, w5, w7, w23, w35, w40, w68, w78]
def q922 : List ℕ := [w3, w5, w7, w23, w35, w40, w70, w74, w76]
def q923 : List ℕ := [w3, w5, w7, w23, w35, w40, w70, w76]
def q924 : List ℕ := [w3, w5, w7, w23, w35, w40, w72, w74]
def q925 : List ℕ := [w3, w5, w7, w23, w35, w41, w68, w70, w74]
def q926 : List ℕ := [w3, w5, w7, w23, w35, w64, w68, w70, w74]
def q927 : List ℕ := [w3, w5, w7, w25, w35, w40, w68, w70, w74]
def q928 : List ℕ := [w3, w5, w7, w29, w35, w40, w68, w70, w74]
def q929 : List ℕ := [w3, w5, w8, w11, w19, w41, w68, w70, w74]
def q930 : List ℕ := [w3, w5, w9, w11, w19, w35, w40, w68, w78]
def q931 : List ℕ := [w3, w5, w9, w11, w19, w35, w40, w70, w76]
def q932 : List ℕ := [w3, w5, w9, w11, w19, w35, w40, w72, w74]
def q933 : List ℕ := [w3, w5, w11, w15, w19, w35, w40, w68, w78]
def q934 : List ℕ := [w3, w5, w11, w15, w19, w35, w40, w70, w76]
def q935 : List ℕ := [w3, w5, w11, w15, w19, w35, w40, w72, w74]
def q936 : List ℕ := [w3, w5, w11, w15, w35, w54, w68, w70, w74]
def q937 : List ℕ := [w3, w5, w11, w19, w27, w35, w40, w68, w78]
def q938 : List ℕ := [w3, w5, w11, w19, w27, w35, w40, w70, w76]
def q939 : List ℕ := [w3, w5, w11, w19, w27, w35, w40, w72, w74]
def q940 : List ℕ := [w3, w5, w11, w19, w35, w38, w40, w68, w78]
def q941 : List ℕ := [w3, w5, w11, w19, w35, w38, w40, w70, w76]
def q942 : List ℕ := [w3, w5, w11, w19, w35, w38, w40, w72, w74]
def q943 : List ℕ := [w3, w5, w11, w19, w35, w40, w47, w68, w78]
def q944 : List ℕ := [w3, w5, w11, w19, w35, w40, w47, w70, w76]
def q945 : List ℕ := [w3, w5, w11, w19, w35, w40, w47, w72, w74]
def q946 : List ℕ := [w3, w5, w11, w19, w35, w47, w68, w78]
def q947 : List ℕ := [w3, w5, w11, w19, w35, w47, w70, w76]
def q948 : List ℕ := [w3, w5, w11, w19, w35, w47, w72, w74]
def q949 : List ℕ := [w3, w5, w11, w19, w35, w48, w68, w70, w74]
def q950 : List ℕ := [w3, w5, w11, w19, w35, w50, w68, w70, w74]
def q951 : List ℕ := [w3, w5, w11, w19, w35, w60, w68, w70, w74]
def q952 : List ℕ := [w3, w5, w11, w19, w35, w66, w68, w70, w74]
def q953 : List ℕ := [w3, w5, w11, w19, w38, w41, w68, w70, w74]
def q954 : List ℕ := [w3, w5, w11, w23, w35, w47, w68, w70, w74]
def q955 : List ℕ := [w3, w5, w11, w27, w35, w40, w68, w70, w76]
def q956 : List ℕ := [w3, w5, w11, w27, w35, w40, w68, w70, w78]
def q957 : List ℕ := [w3, w5, w11, w27, w35, w40, w68, w72, w74]
def q958 : List ℕ := [w3, w5, w11, w27, w35, w40, w68, w74, w78]
def q959 : List ℕ := [w3, w5, w11, w27, w35, w40, w68, w78]
def q960 : List ℕ := [w3, w5, w11, w27, w35, w40, w70, w72, w74]
def q961 : List ℕ := [w3, w5, w11, w27, w35, w40, w70, w74, w76]
def q962 : List ℕ := [w3, w5, w11, w27, w35, w40, w70, w76]
def q963 : List ℕ := [w3, w5, w11, w27, w35, w40, w72, w74]
def q964 : List ℕ := [w3, w5, w11, w27, w35, w41, w68, w70, w74]
def q965 : List ℕ := [w3, w5, w11, w27, w35, w64, w68, w70, w74]
def q966 : List ℕ := [w3, w5, w11, w29, w35, w40, w68, w70, w74]
def q967 : List ℕ := [w3, w5, w11, w31, w35, w40, w68, w70, w74]
def q968 : List ℕ := [w3, w5, w11, w35, w38, w54, w68, w70, w74]
def q969 : List ℕ := [w3, w5, w11, w35, w40, w59, w68, w70, w74]
def q970 : List ℕ := [w3, w5, w11, w35, w40, w60, w68, w70, w74]
def q971 : List ℕ := [w3, w5, w11, w35, w47, w52, w68, w70, w74]
def q972 : List ℕ := [w3, w5, w11, w35, w60, w68, w70, w74]
def q973 : List ℕ := [w3, w5, w11, w38, w40, w52, w68, w70, w74]
def q974 : List ℕ := [w3, w5, w15, w19, w35, w40, w68, w74, w78]
def q975 : List ℕ := [w3, w5, w15, w19, w35, w40, w68, w78]
def q976 : List ℕ := [w3, w5, w15, w19, w35, w40, w70, w74, w76]
def q977 : List ℕ := [w3, w5, w15, w19, w35, w40, w70, w76]
def q978 : List ℕ := [w3, w5, w15, w19, w35, w40, w72, w74]
def q979 : List ℕ := [w3, w5, w15, w19, w35, w41, w68, w70, w74]
def q980 : List ℕ := [w3, w5, w15, w19, w35, w64, w68, w70, w74]
def q981 : List ℕ := [w3, w5, w15, w23, w35, w40, w68, w70, w74]
def q982 : List ℕ := [w3, w5, w15, w35, w40, w52, w68, w70, w74]
def q983 : List ℕ := [w3, w5, w15, w35, w54, w68, w70, w74]
def q984 : List ℕ := [w3, w5, w17, w19, w35, w40, w68, w70, w74]
def q985 : List ℕ := [w3, w5, w19, w29, w35, w40, w68, w70, w74]
def q986 : List ℕ := [w3, w5, w23, w35, w38, w40, w68, w70, w74]
def q987 : List ℕ := [w3, w5, w23, w35, w47, w68, w70, w74]
def q988 : List ℕ := [w3, w5, w29, w35, w40, w68, w70, w74]
def q989 : List ℕ := [w3, w6, w7, w11, w19, w41, w68, w70, w74]
def q990 : List ℕ := [w3, w7, w9, w11, w19, w35, w40, w68, w78]
def q991 : List ℕ := [w3, w7, w9, w11, w19, w35, w40, w70, w76]
def q992 : List ℕ := [w3, w7, w9, w11, w19, w35, w40, w72, w74]
def q993 : List ℕ := [w3, w7, w11, w13, w19, w35, w40, w68, w78]
def q994 : List ℕ := [w3, w7, w11, w13, w19, w35, w40, w70, w76]
def q995 : List ℕ := [w3, w7, w11, w13, w19, w35, w40, w72, w74]
def q996 : List ℕ := [w3, w7, w11, w13, w35, w54, w68, w70, w74]
def q997 : List ℕ := [w3, w7, w11, w19, w21, w35, w40, w68, w78]
def q998 : List ℕ := [w3, w7, w11, w19, w21, w35, w40, w70, w76]
def q999 : List ℕ := [w3, w7, w11, w19, w21, w35, w40, w72, w74]
def q1000 : List ℕ := [w3, w7, w11, w19, w35, w37, w40, w68, w78]
def q1001 : List ℕ := [w3, w7, w11, w19, w35, w37, w40, w70, w76]
def q1002 : List ℕ := [w3, w7, w11, w19, w35, w37, w40, w72, w74]
def q1003 : List ℕ := [w3, w7, w11, w19, w35, w40, w44, w68, w78]
def q1004 : List ℕ := [w3, w7, w11, w19, w35, w40, w44, w70, w76]
def q1005 : List ℕ := [w3, w7, w11, w19, w35, w40, w44, w72, w74]
def q1006 : List ℕ := [w3, w7, w11, w19, w35, w44, w68, w78]
def q1007 : List ℕ := [w3, w7, w11, w19, w35, w44, w70, w76]
def q1008 : List ℕ := [w3, w7, w11, w19, w35, w44, w72, w74]
def q1009 : List ℕ := [w3, w7, w11, w19, w35, w45, w68, w70, w74]
def q1010 : List ℕ := [w3, w7, w11, w19, w35, w50, w68, w70, w74]
def q1011 : List ℕ := [w3, w7, w11, w19, w35, w57, w68, w70, w74]
def q1012 : List ℕ := [w3, w7, w11, w19, w35, w65, w68, w70, w74]
def q1013 : List ℕ := [w3, w7, w11, w19, w37, w41, w68, w70, w74]
def q1014 : List ℕ := [w3, w7, w11, w21, w35, w40, w68, w70, w76]
def q1015 : List ℕ := [w3, w7, w11, w21, w35, w40, w68, w70, w78]
def q1016 : List ℕ := [w3, w7, w11, w21, w35, w40, w68, w72, w74]
def q1017 : List ℕ := [w3, w7, w11, w21, w35, w40, w68, w74, w78]
def q1018 : List ℕ := [w3, w7, w11, w21, w35, w40, w68, w78]
def q1019 : List ℕ := [w3, w7, w11, w21, w35, w40, w70, w72, w74]
def q1020 : List ℕ := [w3, w7, w11, w21, w35, w40, w70, w74, w76]
def q1021 : List ℕ := [w3, w7, w11, w21, w35, w40, w70, w76]
def q1022 : List ℕ := [w3, w7, w11, w21, w35, w40, w72, w74]
def q1023 : List ℕ := [w3, w7, w11, w21, w35, w41, w68, w70, w74]
def q1024 : List ℕ := [w3, w7, w11, w21, w35, w64, w68, w70, w74]
def q1025 : List ℕ := [w3, w7, w11, w23, w35, w44, w68, w70, w74]
def q1026 : List ℕ := [w3, w7, w11, w25, w35, w40, w68, w70, w74]
def q1027 : List ℕ := [w3, w7, w11, w31, w35, w40, w68, w70, w74]
def q1028 : List ℕ := [w3, w7, w11, w35, w37, w54, w68, w70, w74]
def q1029 : List ℕ := [w3, w7, w11, w35, w40, w53, w68, w70, w74]
def q1030 : List ℕ := [w3, w7, w11, w35, w40, w57, w68, w70, w74]
def q1031 : List ℕ := [w3, w7, w11, w35, w44, w52, w68, w70, w74]
def q1032 : List ℕ := [w3, w7, w11, w35, w57, w68, w70, w74]
def q1033 : List ℕ := [w3, w7, w11, w37, w40, w52, w68, w70, w74]
def q1034 : List ℕ := [w3, w7, w13, w19, w35, w40, w68, w74, w78]
def q1035 : List ℕ := [w3, w7, w13, w19, w35, w40, w68, w78]
def q1036 : List ℕ := [w3, w7, w13, w19, w35, w40, w70, w74, w76]
def q1037 : List ℕ := [w3, w7, w13, w19, w35, w40, w70, w76]
def q1038 : List ℕ := [w3, w7, w13, w19, w35, w40, w72, w74]
def q1039 : List ℕ := [w3, w7, w13, w19, w35, w41, w68, w70, w74]
def q1040 : List ℕ := [w3, w7, w13, w19, w35, w64, w68, w70, w74]
def q1041 : List ℕ := [w3, w7, w13, w23, w35, w40, w68, w70, w74]
def q1042 : List ℕ := [w3, w7, w13, w35, w40, w52, w68, w70, w74]
def q1043 : List ℕ := [w3, w7, w13, w35, w54, w68, w70, w74]
def q1044 : List ℕ := [w3, w7, w17, w19, w35, w40, w68, w70, w74]
def q1045 : List ℕ := [w3, w7, w19, w25, w35, w40, w68, w70, w74]
def q1046 : List ℕ := [w3, w7, w23, w35, w37, w40, w68, w70, w74]
def q1047 : List ℕ := [w3, w7, w23, w35, w44, w68, w70, w74]
def q1048 : List ℕ := [w3, w7, w25, w35, w40, w68, w70, w74]
def q1049 : List ℕ := [w3, w9, w11, w19, w35, w40, w68, w70, w76]
def q1050 : List ℕ := [w3, w9, w11, w19, w35, w40, w68, w70, w78]
def q1051 : List ℕ := [w3, w9, w11, w19, w35, w40, w68, w72, w74]
def q1052 : List ℕ := [w3, w9, w11, w19, w35, w40, w68, w74, w78]
def q1053 : List ℕ := [w3, w9, w11, w19, w35, w40, w68, w78]
def q1054 : List ℕ := [w3, w9, w11, w19, w35, w40, w70, w72, w74]
def q1055 : List ℕ := [w3, w9, w11, w19, w35, w40, w70, w74, w76]
def q1056 : List ℕ := [w3, w9, w11, w19, w35, w40, w70, w76]
def q1057 : List ℕ := [w3, w9, w11, w19, w35, w40, w72, w74]
def q1058 : List ℕ := [w3, w9, w11, w19, w35, w41, w68, w70, w74]
def q1059 : List ℕ := [w3, w9, w11, w19, w35, w64, w68, w70, w74]
def q1060 : List ℕ := [w3, w9, w11, w21, w35, w40, w68, w70, w74]
def q1061 : List ℕ := [w3, w9, w11, w23, w35, w40, w68, w70, w74]
def q1062 : List ℕ := [w3, w9, w11, w27, w35, w40, w68, w70, w74]
def q1063 : List ℕ := [w3, w9, w11, w35, w40, w52, w68, w70, w74]
def q1064 : List ℕ := [w3, w9, w11, w35, w54, w68, w70, w74]
def q1065 : List ℕ := [w3, w9, w23, w35, w40, w68, w70, w74]
def q1066 : List ℕ := [w3, w11, w13, w19, w35, w47, w68, w70, w74]
def q1067 : List ℕ := [w3, w11, w13, w27, w35, w40, w68, w70, w74]
def q1068 : List ℕ := [w3, w11, w15, w19, w35, w44, w68, w70, w74]
def q1069 : List ℕ := [w3, w11, w15, w21, w35, w40, w68, w70, w74]
def q1070 : List ℕ := [w3, w11, w17, w19, w35, w40, w68, w70, w74]
def q1071 : List ℕ := [w3, w11, w19, w31, w35, w40, w68, w70, w74]
def q1072 : List ℕ := [w3, w11, w19, w35, w37, w47, w68, w70, w74]
def q1073 : List ℕ := [w3, w11, w19, w35, w38, w44, w68, w70, w74]
def q1074 : List ℕ := [w3, w11, w19, w35, w39, w40, w68, w70, w74]
def q1075 : List ℕ := [w3, w11, w19, w35, w40, w50, w68, w70, w74]
def q1076 : List ℕ := [w3, w11, w19, w35, w50, w68, w70, w74]
def q1077 : List ℕ := [w3, w11, w19, w37, w38, w40, w68, w70, w74]
def q1078 : List ℕ := [w3, w11, w21, w27, w35, w40, w68, w70, w74]
def q1079 : List ℕ := [w3, w11, w21, w35, w38, w40, w68, w70, w74]
def q1080 : List ℕ := [w3, w11, w21, w35, w47, w68, w70, w74]
def q1081 : List ℕ := [w3, w11, w27, w35, w37, w40, w68, w70, w74]
def q1082 : List ℕ := [w3, w11, w27, w35, w44, w68, w70, w74]
def q1083 : List ℕ := [w3, w11, w31, w35, w40, w68, w70, w74]
def q1084 : List ℕ := [w3, w13, w15, w19, w35, w40, w68, w70, w74]
def q1085 : List ℕ := [w3, w13, w19, w35, w38, w40, w68, w70, w74]
def q1086 : List ℕ := [w3, w13, w19, w35, w47, w68, w70, w74]
def q1087 : List ℕ := [w3, w13, w27, w35, w40, w68, w70, w74]
def q1088 : List ℕ := [w3, w15, w19, w35, w37, w40, w68, w70, w74]
def q1089 : List ℕ := [w3, w15, w19, w35, w44, w68, w70, w74]
def q1090 : List ℕ := [w3, w15, w21, w35, w40, w68, w70, w74]
def q1091 : List ℕ := [w3, w17, w19, w35, w40, w68, w70, w74]
def q1092 : List ℕ := [w5, w7, w12, w19, w35, w42, w68, w70, w74]
def q1093 : List ℕ := [w3, w4, w5, w7, w11, w19, w35, w68, w70, w74]
def q1094 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w68, w70, w75]
def q1095 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w68, w70, w76]
def q1096 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w68, w70, w78]
def q1097 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w68, w71, w74]
def q1098 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w68, w72, w74]
def q1099 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w68, w74, w78]
def q1100 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w68, w78]
def q1101 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w69, w70, w74]
def q1102 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w70, w72, w74]
def q1103 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w70, w74, w76]
def q1104 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w70, w76]
def q1105 : List ℕ := [w3, w5, w7, w11, w19, w35, w40, w72, w74]
def q1106 : List ℕ := [w3, w5, w7, w11, w19, w35, w41, w68, w70, w74]
def q1107 : List ℕ := [w3, w5, w7, w11, w19, w35, w42, w68, w70, w74]
def q1108 : List ℕ := [w3, w5, w7, w11, w19, w35, w44, w68, w70, w74]
def q1109 : List ℕ := [w3, w5, w7, w11, w19, w35, w47, w68, w70, w74]
def q1110 : List ℕ := [w3, w5, w7, w11, w19, w35, w54, w68, w70, w74]
def q1111 : List ℕ := [w3, w5, w7, w11, w19, w35, w64, w68, w70, w74]
def q1112 : List ℕ := [w3, w5, w7, w11, w19, w36, w40, w68, w70, w74]
def q1113 : List ℕ := [w3, w5, w7, w11, w19, w40, w41, w68, w70, w74]
def q1114 : List ℕ := [w3, w5, w7, w11, w19, w41, w68, w70, w74]
def q1115 : List ℕ := [w3, w5, w7, w11, w20, w35, w40, w68, w70, w74]
def q1116 : List ℕ := [w3, w5, w7, w11, w21, w35, w40, w68, w70, w74]
def q1117 : List ℕ := [w3, w5, w7, w11, w23, w35, w40, w68, w70, w74]
def q1118 : List ℕ := [w3, w5, w7, w11, w27, w35, w40, w68, w70, w74]
def q1119 : List ℕ := [w3, w5, w7, w11, w35, w40, w52, w68, w70, w74]
def q1120 : List ℕ := [w3, w5, w7, w11, w35, w40, w54, w68, w70, w74]
def q1121 : List ℕ := [w3, w5, w7, w11, w35, w54, w68, w70, w74]
def q1122 : List ℕ := [w3, w5, w7, w12, w19, w35, w40, w68, w70, w74]
def q1123 : List ℕ := [w3, w5, w7, w13, w19, w35, w40, w68, w70, w74]
def q1124 : List ℕ := [w3, w5, w7, w15, w19, w35, w40, w68, w70, w74]
def q1125 : List ℕ := [w3, w5, w7, w19, w23, w35, w40, w68, w70, w74]
def q1126 : List ℕ := [w3, w5, w7, w23, w35, w40, w68, w70, w74]
def q1127 : List ℕ := [w3, w5, w8, w11, w19, w35, w40, w68, w70, w74]
def q1128 : List ℕ := [w3, w5, w9, w11, w19, w35, w40, w68, w70, w74]
def q1129 : List ℕ := [w3, w5, w11, w15, w19, w35, w40, w68, w70, w74]
def q1130 : List ℕ := [w3, w5, w11, w19, w27, w35, w40, w68, w70, w74]
def q1131 : List ℕ := [w3, w5, w11, w19, w35, w38, w40, w68, w70, w74]
def q1132 : List ℕ := [w3, w5, w11, w19, w35, w40, w47, w68, w70, w74]
def q1133 : List ℕ := [w3, w5, w11, w19, w35, w47, w68, w70, w74]
def q1134 : List ℕ := [w3, w5, w11, w27, w35, w40, w68, w70, w74]
def q1135 : List ℕ := [w3, w5, w15, w19, w35, w40, w68, w70, w74]
def q1136 : List ℕ := [w3, w6, w7, w11, w19, w35, w40, w68, w70, w74]
def q1137 : List ℕ := [w3, w7, w9, w11, w19, w35, w40, w68, w70, w74]
def q1138 : List ℕ := [w3, w7, w11, w13, w19, w35, w40, w68, w70, w74]
def q1139 : List ℕ := [w3, w7, w11, w19, w21, w35, w40, w68, w70, w74]
def q1140 : List ℕ := [w3, w7, w11, w19, w35, w37, w40, w68, w70, w74]
def q1141 : List ℕ := [w3, w7, w11, w19, w35, w40, w44, w68, w70, w74]
def q1142 : List ℕ := [w3, w7, w11, w19, w35, w44, w68, w70, w74]
def q1143 : List ℕ := [w3, w7, w11, w21, w35, w40, w68, w70, w74]
def q1144 : List ℕ := [w3, w7, w13, w19, w35, w40, w68, w70, w74]
def q1145 : List ℕ := [w3, w9, w11, w19, w35, w40, w68, w70, w74]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s0 : nopt 6 q0 = false :=
  dead_of [] good_nil 6 q0 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1 : nopt 6 q1 = false :=
  dead_of [] good_nil 6 q1 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s2 : nopt 6 q2 = false :=
  dead_of [] good_nil 6 q2 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s3 : nopt 6 q3 = false :=
  dead_of [] good_nil 6 q3 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s4 : nopt 6 q4 = false :=
  dead_of [] good_nil 6 q4 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s5 : nopt 6 q5 = false :=
  dead_of [] good_nil 6 q5 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s6 : nopt 6 q6 = false :=
  dead_of [] good_nil 6 q6 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s7 : nopt 6 q7 = false :=
  dead_of [] good_nil 6 q7 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s8 : nopt 6 q8 = false :=
  dead_of [] good_nil 6 q8 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s9 : nopt 6 q9 = false :=
  dead_of [] good_nil 6 q9 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s10 : nopt 6 q10 = false :=
  dead_of [] good_nil 6 q10 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s11 : nopt 6 q11 = false :=
  dead_of [] good_nil 6 q11 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s12 : nopt 6 q12 = false :=
  dead_of [] good_nil 6 q12 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s13 : nopt 6 q13 = false :=
  dead_of [] good_nil 6 q13 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s14 : nopt 6 q14 = false :=
  dead_of [] good_nil 6 q14 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s15 : nopt 6 q15 = false :=
  dead_of [] good_nil 6 q15 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s16 : nopt 6 q16 = false :=
  dead_of [] good_nil 6 q16 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s17 : nopt 6 q17 = false :=
  dead_of [] good_nil 6 q17 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s18 : nopt 6 q18 = false :=
  dead_of [] good_nil 6 q18 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s19 : nopt 6 q19 = false :=
  dead_of [] good_nil 6 q19 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s20 : nopt 6 q20 = false :=
  dead_of [] good_nil 6 q20 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s21 : nopt 6 q21 = false :=
  dead_of [] good_nil 6 q21 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s22 : nopt 6 q22 = false :=
  dead_of [] good_nil 6 q22 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s23 : nopt 6 q23 = false :=
  dead_of [] good_nil 6 q23 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s24 : nopt 6 q24 = false :=
  dead_of [] good_nil 6 q24 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s25 : nopt 6 q25 = false :=
  dead_of [] good_nil 6 q25 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s26 : nopt 6 q26 = false :=
  dead_of [] good_nil 6 q26 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s27 : nopt 6 q27 = false :=
  dead_of [] good_nil 6 q27 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s28 : nopt 6 q28 = false :=
  dead_of [] good_nil 6 q28 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s29 : nopt 6 q29 = false :=
  dead_of [] good_nil 6 q29 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s30 : nopt 6 q30 = false :=
  dead_of [] good_nil 6 q30 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s31 : nopt 6 q31 = false :=
  dead_of [] good_nil 6 q31 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s32 : nopt 6 q32 = false :=
  dead_of [] good_nil 6 q32 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s33 : nopt 6 q33 = false :=
  dead_of [] good_nil 6 q33 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s34 : nopt 6 q34 = false :=
  dead_of [] good_nil 6 q34 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s35 : nopt 6 q35 = false :=
  dead_of [] good_nil 6 q35 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s36 : nopt 6 q36 = false :=
  dead_of [] good_nil 6 q36 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s37 : nopt 6 q37 = false :=
  dead_of [] good_nil 6 q37 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s38 : nopt 6 q38 = false :=
  dead_of [] good_nil 6 q38 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s39 : nopt 6 q39 = false :=
  dead_of [] good_nil 6 q39 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s40 : nopt 6 q40 = false :=
  dead_of [] good_nil 6 q40 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s41 : nopt 6 q41 = false :=
  dead_of [] good_nil 6 q41 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s42 : nopt 6 q42 = false :=
  dead_of [] good_nil 6 q42 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s43 : nopt 6 q43 = false :=
  dead_of [] good_nil 6 q43 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s44 : nopt 6 q44 = false :=
  dead_of [] good_nil 6 q44 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s45 : nopt 6 q45 = false :=
  dead_of [] good_nil 6 q45 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s46 : nopt 6 q46 = false :=
  dead_of [] good_nil 6 q46 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s47 : nopt 6 q47 = false :=
  dead_of [] good_nil 6 q47 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s48 : nopt 6 q48 = false :=
  dead_of [] good_nil 6 q48 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s49 : nopt 6 q49 = false :=
  dead_of [] good_nil 6 q49 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s50 : nopt 6 q50 = false :=
  dead_of [] good_nil 6 q50 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s51 : nopt 6 q51 = false :=
  dead_of [] good_nil 6 q51 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s52 : nopt 6 q52 = false :=
  dead_of [] good_nil 6 q52 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s53 : nopt 6 q53 = false :=
  dead_of [] good_nil 6 q53 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s54 : nopt 6 q54 = false :=
  dead_of [] good_nil 6 q54 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s55 : nopt 6 q55 = false :=
  dead_of [] good_nil 6 q55 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s56 : nopt 6 q56 = false :=
  dead_of [] good_nil 6 q56 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s57 : nopt 6 q57 = false :=
  dead_of [] good_nil 6 q57 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s58 : nopt 6 q58 = false :=
  dead_of [] good_nil 6 q58 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s59 : nopt 6 q59 = false :=
  dead_of [] good_nil 6 q59 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s60 : nopt 6 q60 = false :=
  dead_of [] good_nil 6 q60 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s61 : nopt 6 q61 = false :=
  dead_of [] good_nil 6 q61 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s62 : nopt 6 q62 = false :=
  dead_of [] good_nil 6 q62 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s63 : nopt 6 q63 = false :=
  dead_of [] good_nil 6 q63 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s64 : nopt 6 q64 = false :=
  dead_of [] good_nil 6 q64 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s65 : nopt 6 q65 = false :=
  dead_of [] good_nil 6 q65 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s66 : nopt 6 q66 = false :=
  dead_of [] good_nil 6 q66 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s67 : nopt 6 q67 = false :=
  dead_of [] good_nil 6 q67 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s68 : nopt 6 q68 = false :=
  dead_of [] good_nil 6 q68 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s69 : nopt 6 q69 = false :=
  dead_of [] good_nil 6 q69 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s70 : nopt 6 q70 = false :=
  dead_of [] good_nil 6 q70 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s71 : nopt 6 q71 = false :=
  dead_of [] good_nil 6 q71 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s72 : nopt 6 q72 = false :=
  dead_of [] good_nil 6 q72 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s73 : nopt 6 q73 = false :=
  dead_of [] good_nil 6 q73 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s74 : nopt 6 q74 = false :=
  dead_of [] good_nil 6 q74 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s75 : nopt 6 q75 = false :=
  dead_of [] good_nil 6 q75 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s76 : nopt 6 q76 = false :=
  dead_of [] good_nil 6 q76 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s77 : nopt 6 q77 = false :=
  dead_of [] good_nil 6 q77 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s78 : nopt 6 q78 = false :=
  dead_of [] good_nil 6 q78 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s79 : nopt 6 q79 = false :=
  dead_of [] good_nil 6 q79 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s80 : nopt 6 q80 = false :=
  dead_of [] good_nil 6 q80 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s81 : nopt 6 q81 = false :=
  dead_of [] good_nil 6 q81 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s82 : nopt 6 q82 = false :=
  dead_of [] good_nil 6 q82 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s83 : nopt 6 q83 = false :=
  dead_of [] good_nil 6 q83 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s84 : nopt 6 q84 = false :=
  dead_of [] good_nil 6 q84 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s85 : nopt 6 q85 = false :=
  dead_of [] good_nil 6 q85 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s86 : nopt 6 q86 = false :=
  dead_of [] good_nil 6 q86 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s87 : nopt 6 q87 = false :=
  dead_of [] good_nil 6 q87 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s88 : nopt 6 q88 = false :=
  dead_of [] good_nil 6 q88 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s89 : nopt 6 q89 = false :=
  dead_of [] good_nil 6 q89 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s90 : nopt 6 q90 = false :=
  dead_of [] good_nil 6 q90 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s91 : nopt 6 q91 = false :=
  dead_of [] good_nil 6 q91 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s92 : nopt 6 q92 = false :=
  dead_of [] good_nil 6 q92 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s93 : nopt 6 q93 = false :=
  dead_of [] good_nil 6 q93 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s94 : nopt 6 q94 = false :=
  dead_of [] good_nil 6 q94 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s95 : nopt 6 q95 = false :=
  dead_of [] good_nil 6 q95 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s96 : nopt 6 q96 = false :=
  dead_of [] good_nil 6 q96 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s97 : nopt 6 q97 = false :=
  dead_of [] good_nil 6 q97 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s98 : nopt 6 q98 = false :=
  dead_of [] good_nil 6 q98 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s99 : nopt 6 q99 = false :=
  dead_of [] good_nil 6 q99 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s100 : nopt 6 q100 = false :=
  dead_of [] good_nil 6 q100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s101 : nopt 6 q101 = false :=
  dead_of [] good_nil 6 q101 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s102 : nopt 6 q102 = false :=
  dead_of [] good_nil 6 q102 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s103 : nopt 6 q103 = false :=
  dead_of [] good_nil 6 q103 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s104 : nopt 6 q104 = false :=
  dead_of [] good_nil 6 q104 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s105 : nopt 6 q105 = false :=
  dead_of [] good_nil 6 q105 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s106 : nopt 6 q106 = false :=
  dead_of [] good_nil 6 q106 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s107 : nopt 6 q107 = false :=
  dead_of [] good_nil 6 q107 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s108 : nopt 6 q108 = false :=
  dead_of [] good_nil 6 q108 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s109 : nopt 6 q109 = false :=
  dead_of [] good_nil 6 q109 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s110 : nopt 6 q110 = false :=
  dead_of [] good_nil 6 q110 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s111 : nopt 6 q111 = false :=
  dead_of [] good_nil 6 q111 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s112 : nopt 6 q112 = false :=
  dead_of [] good_nil 6 q112 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s113 : nopt 6 q113 = false :=
  dead_of [] good_nil 6 q113 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s114 : nopt 6 q114 = false :=
  dead_of [] good_nil 6 q114 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s115 : nopt 6 q115 = false :=
  dead_of [] good_nil 6 q115 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s116 : nopt 6 q116 = false :=
  dead_of [] good_nil 6 q116 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s117 : nopt 6 q117 = false :=
  dead_of [] good_nil 6 q117 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s118 : nopt 6 q118 = false :=
  dead_of [] good_nil 6 q118 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s119 : nopt 6 q119 = false :=
  dead_of [] good_nil 6 q119 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s120 : nopt 6 q120 = false :=
  dead_of [] good_nil 6 q120 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s121 : nopt 6 q121 = false :=
  dead_of [] good_nil 6 q121 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s122 : nopt 6 q122 = false :=
  dead_of [] good_nil 6 q122 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s123 : nopt 6 q123 = false :=
  dead_of [] good_nil 6 q123 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s124 : nopt 6 q124 = false :=
  dead_of [] good_nil 6 q124 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s125 : nopt 6 q125 = false :=
  dead_of [] good_nil 6 q125 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s126 : nopt 6 q126 = false :=
  dead_of [] good_nil 6 q126 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s127 : nopt 7 q127 = false :=
  dead_of [] good_nil 7 q127 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s128 : nopt 7 q128 = false :=
  dead_of [] good_nil 7 q128 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s129 : nopt 7 q129 = false :=
  dead_of [] good_nil 7 q129 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s130 : nopt 7 q130 = false :=
  dead_of [(6, q0), (6, q1), (6, q2), (6, q3), (6, q4), (6, q5)] (good_cons s0 (good_cons s1 (good_cons s2 (good_cons s3 (good_cons s4 (good_cons s5 good_nil)))))) 7 q130 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s131 : nopt 7 q131 = false :=
  dead_of [(6, q0)] (good_cons s0 good_nil) 7 q131 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s132 : nopt 7 q132 = false :=
  dead_of [(6, q0)] (good_cons s0 good_nil) 7 q132 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s133 : nopt 7 q133 = false :=
  dead_of [(6, q0)] (good_cons s0 good_nil) 7 q133 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s134 : nopt 7 q134 = false :=
  dead_of [(6, q1)] (good_cons s1 good_nil) 7 q134 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s135 : nopt 7 q135 = false :=
  dead_of [(6, q1)] (good_cons s1 good_nil) 7 q135 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s136 : nopt 7 q136 = false :=
  dead_of [(6, q1)] (good_cons s1 good_nil) 7 q136 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s137 : nopt 7 q137 = false :=
  dead_of [(6, q2)] (good_cons s2 good_nil) 7 q137 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s138 : nopt 7 q138 = false :=
  dead_of [(6, q2)] (good_cons s2 good_nil) 7 q138 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s139 : nopt 7 q139 = false :=
  dead_of [(6, q2)] (good_cons s2 good_nil) 7 q139 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s140 : nopt 7 q140 = false :=
  dead_of [(6, q6)] (good_cons s6 good_nil) 7 q140 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s141 : nopt 7 q141 = false :=
  dead_of [(6, q3)] (good_cons s3 good_nil) 7 q141 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s142 : nopt 7 q142 = false :=
  dead_of [(6, q3)] (good_cons s3 good_nil) 7 q142 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s143 : nopt 7 q143 = false :=
  dead_of [(6, q3)] (good_cons s3 good_nil) 7 q143 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s144 : nopt 7 q144 = false :=
  dead_of [(6, q4)] (good_cons s4 good_nil) 7 q144 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s145 : nopt 7 q145 = false :=
  dead_of [(6, q4)] (good_cons s4 good_nil) 7 q145 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s146 : nopt 7 q146 = false :=
  dead_of [(6, q4)] (good_cons s4 good_nil) 7 q146 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s147 : nopt 7 q147 = false :=
  dead_of [(6, q6)] (good_cons s6 good_nil) 7 q147 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s148 : nopt 7 q148 = false :=
  dead_of [(6, q5)] (good_cons s5 good_nil) 7 q148 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s149 : nopt 7 q149 = false :=
  dead_of [(6, q5)] (good_cons s5 good_nil) 7 q149 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s150 : nopt 7 q150 = false :=
  dead_of [(6, q5)] (good_cons s5 good_nil) 7 q150 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s151 : nopt 7 q151 = false :=
  dead_of [(6, q6)] (good_cons s6 good_nil) 7 q151 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s152 : nopt 7 q152 = false :=
  dead_of [(6, q6)] (good_cons s6 good_nil) 7 q152 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s153 : nopt 7 q153 = false :=
  dead_of [(6, q6)] (good_cons s6 good_nil) 7 q153 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s154 : nopt 7 q154 = false :=
  dead_of [(6, q6)] (good_cons s6 good_nil) 7 q154 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s155 : nopt 7 q155 = false :=
  dead_of [(6, q6)] (good_cons s6 good_nil) 7 q155 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s156 : nopt 7 q156 = false :=
  dead_of [] good_nil 7 q156 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s157 : nopt 7 q157 = false :=
  dead_of [] good_nil 7 q157 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s158 : nopt 7 q158 = false :=
  dead_of [(6, q117)] (good_cons s117 good_nil) 7 q158 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s159 : nopt 7 q159 = false :=
  dead_of [] good_nil 7 q159 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s160 : nopt 7 q160 = false :=
  dead_of [] good_nil 7 q160 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s161 : nopt 7 q161 = false :=
  dead_of [] good_nil 7 q161 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s162 : nopt 7 q162 = false :=
  dead_of [] good_nil 7 q162 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s163 : nopt 7 q163 = false :=
  dead_of [(6, q9), (6, q12), (6, q15), (6, q17), (6, q26), (6, q39), (6, q41), (6, q50), (6, q63), (6, q118), (6, q121)] (good_cons s9 (good_cons s12 (good_cons s15 (good_cons s17 (good_cons s26 (good_cons s39 (good_cons s41 (good_cons s50 (good_cons s63 (good_cons s118 (good_cons s121 good_nil))))))))))) 7 q163 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s164 : nopt 7 q164 = false :=
  dead_of [(6, q7)] (good_cons s7 good_nil) 7 q164 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s165 : nopt 7 q165 = false :=
  dead_of [(6, q7)] (good_cons s7 good_nil) 7 q165 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s166 : nopt 7 q166 = false :=
  dead_of [(6, q7)] (good_cons s7 good_nil) 7 q166 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s167 : nopt 7 q167 = false :=
  dead_of [(6, q7)] (good_cons s7 good_nil) 7 q167 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s168 : nopt 7 q168 = false :=
  dead_of [(6, q7)] (good_cons s7 good_nil) 7 q168 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s169 : nopt 7 q169 = false :=
  dead_of [(6, q7)] (good_cons s7 good_nil) 7 q169 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s170 : nopt 7 q170 = false :=
  dead_of [(6, q7)] (good_cons s7 good_nil) 7 q170 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s171 : nopt 7 q171 = false :=
  dead_of [] good_nil 7 q171 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s172 : nopt 7 q172 = false :=
  dead_of [] good_nil 7 q172 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s173 : nopt 7 q173 = false :=
  dead_of [] good_nil 7 q173 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s174 : nopt 7 q174 = false :=
  dead_of [(6, q13), (6, q18), (6, q42), (6, q64), (6, q119)] (good_cons s13 (good_cons s18 (good_cons s42 (good_cons s64 (good_cons s119 good_nil))))) 7 q174 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s175 : nopt 7 q175 = false :=
  dead_of [] good_nil 7 q175 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s176 : nopt 7 q176 = false :=
  dead_of [] good_nil 7 q176 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s177 : nopt 7 q177 = false :=
  dead_of [] good_nil 7 q177 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s178 : nopt 7 q178 = false :=
  dead_of [] good_nil 7 q178 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s179 : nopt 7 q179 = false :=
  dead_of [(6, q8), (6, q19), (6, q43)] (good_cons s8 (good_cons s19 (good_cons s43 good_nil))) 7 q179 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s180 : nopt 7 q180 = false :=
  dead_of [(6, q8)] (good_cons s8 good_nil) 7 q180 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s181 : nopt 7 q181 = false :=
  dead_of [(6, q8), (6, q20), (6, q44)] (good_cons s8 (good_cons s20 (good_cons s44 good_nil))) 7 q181 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s182 : nopt 7 q182 = false :=
  dead_of [(6, q8)] (good_cons s8 good_nil) 7 q182 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s183 : nopt 7 q183 = false :=
  dead_of [(6, q8)] (good_cons s8 good_nil) 7 q183 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s184 : nopt 7 q184 = false :=
  dead_of [(6, q8), (6, q21), (6, q45)] (good_cons s8 (good_cons s21 (good_cons s45 good_nil))) 7 q184 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s185 : nopt 7 q185 = false :=
  dead_of [(6, q8), (6, q9), (6, q10), (6, q22), (6, q27), (6, q46), (6, q51), (6, q65)] (good_cons s8 (good_cons s9 (good_cons s10 (good_cons s22 (good_cons s27 (good_cons s46 (good_cons s51 (good_cons s65 good_nil)))))))) 7 q185 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s186 : nopt 7 q186 = false :=
  dead_of [] good_nil 7 q186 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s187 : nopt 7 q187 = false :=
  dead_of [] good_nil 7 q187 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s188 : nopt 7 q188 = false :=
  dead_of [] good_nil 7 q188 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s189 : nopt 7 q189 = false :=
  dead_of [(6, q9)] (good_cons s9 good_nil) 7 q189 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s190 : nopt 7 q190 = false :=
  dead_of [(6, q9)] (good_cons s9 good_nil) 7 q190 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s191 : nopt 7 q191 = false :=
  dead_of [(6, q9)] (good_cons s9 good_nil) 7 q191 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s192 : nopt 7 q192 = false :=
  dead_of [] good_nil 7 q192 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s193 : nopt 7 q193 = false :=
  dead_of [] good_nil 7 q193 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s194 : nopt 7 q194 = false :=
  dead_of [] good_nil 7 q194 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s195 : nopt 7 q195 = false :=
  dead_of [(6, q10)] (good_cons s10 good_nil) 7 q195 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s196 : nopt 7 q196 = false :=
  dead_of [(6, q10)] (good_cons s10 good_nil) 7 q196 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s197 : nopt 7 q197 = false :=
  dead_of [(6, q10)] (good_cons s10 good_nil) 7 q197 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s198 : nopt 7 q198 = false :=
  dead_of [] good_nil 7 q198 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s199 : nopt 7 q199 = false :=
  dead_of [] good_nil 7 q199 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s200 : nopt 7 q200 = false :=
  dead_of [] good_nil 7 q200 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s201 : nopt 7 q201 = false :=
  dead_of [(6, q11), (6, q30), (6, q54)] (good_cons s11 (good_cons s30 (good_cons s54 good_nil))) 7 q201 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s202 : nopt 7 q202 = false :=
  dead_of [(6, q11)] (good_cons s11 good_nil) 7 q202 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s203 : nopt 7 q203 = false :=
  dead_of [(6, q11), (6, q31), (6, q55)] (good_cons s11 (good_cons s31 (good_cons s55 good_nil))) 7 q203 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s204 : nopt 7 q204 = false :=
  dead_of [(6, q11)] (good_cons s11 good_nil) 7 q204 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s205 : nopt 7 q205 = false :=
  dead_of [(6, q11)] (good_cons s11 good_nil) 7 q205 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s206 : nopt 7 q206 = false :=
  dead_of [(6, q11), (6, q32), (6, q56)] (good_cons s11 (good_cons s32 (good_cons s56 good_nil))) 7 q206 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s207 : nopt 7 q207 = false :=
  dead_of [(6, q0), (6, q11), (6, q12), (6, q13), (6, q29), (6, q33), (6, q53), (6, q57), (6, q67)] (good_cons s0 (good_cons s11 (good_cons s12 (good_cons s13 (good_cons s29 (good_cons s33 (good_cons s53 (good_cons s57 (good_cons s67 good_nil))))))))) 7 q207 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s208 : nopt 7 q208 = false :=
  dead_of [] good_nil 7 q208 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s209 : nopt 7 q209 = false :=
  dead_of [] good_nil 7 q209 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s210 : nopt 7 q210 = false :=
  dead_of [] good_nil 7 q210 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s211 : nopt 7 q211 = false :=
  dead_of [(6, q12)] (good_cons s12 good_nil) 7 q211 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s212 : nopt 7 q212 = false :=
  dead_of [(6, q12)] (good_cons s12 good_nil) 7 q212 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s213 : nopt 7 q213 = false :=
  dead_of [(6, q12)] (good_cons s12 good_nil) 7 q213 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s214 : nopt 7 q214 = false :=
  dead_of [(6, q13), (6, q34), (6, q58)] (good_cons s13 (good_cons s34 (good_cons s58 good_nil))) 7 q214 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s215 : nopt 7 q215 = false :=
  dead_of [(6, q13), (6, q35), (6, q59)] (good_cons s13 (good_cons s35 (good_cons s59 good_nil))) 7 q215 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s216 : nopt 7 q216 = false :=
  dead_of [(6, q13), (6, q36), (6, q60)] (good_cons s13 (good_cons s36 (good_cons s60 good_nil))) 7 q216 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s217 : nopt 7 q217 = false :=
  dead_of [(6, q18), (6, q28), (6, q61), (6, q68), (6, q122)] (good_cons s18 (good_cons s28 (good_cons s61 (good_cons s68 (good_cons s122 good_nil))))) 7 q217 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s218 : nopt 7 q218 = false :=
  dead_of [] good_nil 7 q218 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s219 : nopt 7 q219 = false :=
  dead_of [] good_nil 7 q219 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s220 : nopt 7 q220 = false :=
  dead_of [] good_nil 7 q220 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s221 : nopt 7 q221 = false :=
  dead_of [(6, q34)] (good_cons s34 good_nil) 7 q221 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s222 : nopt 7 q222 = false :=
  dead_of [(6, q35)] (good_cons s35 good_nil) 7 q222 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s223 : nopt 7 q223 = false :=
  dead_of [(6, q36)] (good_cons s36 good_nil) 7 q223 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s224 : nopt 7 q224 = false :=
  dead_of [] good_nil 7 q224 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s225 : nopt 7 q225 = false :=
  dead_of [] good_nil 7 q225 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s226 : nopt 7 q226 = false :=
  dead_of [] good_nil 7 q226 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s227 : nopt 7 q227 = false :=
  dead_of [] good_nil 7 q227 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s228 : nopt 7 q228 = false :=
  dead_of [(6, q14), (6, q19), (6, q69)] (good_cons s14 (good_cons s19 (good_cons s69 good_nil))) 7 q228 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s229 : nopt 7 q229 = false :=
  dead_of [(6, q14)] (good_cons s14 good_nil) 7 q229 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s230 : nopt 7 q230 = false :=
  dead_of [(6, q14), (6, q20), (6, q70)] (good_cons s14 (good_cons s20 (good_cons s70 good_nil))) 7 q230 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s231 : nopt 7 q231 = false :=
  dead_of [(6, q14)] (good_cons s14 good_nil) 7 q231 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s232 : nopt 7 q232 = false :=
  dead_of [(6, q14)] (good_cons s14 good_nil) 7 q232 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s233 : nopt 7 q233 = false :=
  dead_of [(6, q14), (6, q21), (6, q71)] (good_cons s14 (good_cons s21 (good_cons s71 good_nil))) 7 q233 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s234 : nopt 7 q234 = false :=
  dead_of [(6, q14), (6, q15), (6, q22), (6, q23), (6, q29), (6, q72), (6, q73), (6, q95)] (good_cons s14 (good_cons s15 (good_cons s22 (good_cons s23 (good_cons s29 (good_cons s72 (good_cons s73 (good_cons s95 good_nil)))))))) 7 q234 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s235 : nopt 7 q235 = false :=
  dead_of [] good_nil 7 q235 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s236 : nopt 7 q236 = false :=
  dead_of [] good_nil 7 q236 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s237 : nopt 7 q237 = false :=
  dead_of [] good_nil 7 q237 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s238 : nopt 7 q238 = false :=
  dead_of [(6, q15)] (good_cons s15 good_nil) 7 q238 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s239 : nopt 7 q239 = false :=
  dead_of [(6, q15)] (good_cons s15 good_nil) 7 q239 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s240 : nopt 7 q240 = false :=
  dead_of [(6, q15)] (good_cons s15 good_nil) 7 q240 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s241 : nopt 7 q241 = false :=
  dead_of [] good_nil 7 q241 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s242 : nopt 7 q242 = false :=
  dead_of [] good_nil 7 q242 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s243 : nopt 7 q243 = false :=
  dead_of [] good_nil 7 q243 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s244 : nopt 7 q244 = false :=
  dead_of [(6, q16), (6, q19), (6, q30), (6, q75)] (good_cons s16 (good_cons s19 (good_cons s30 (good_cons s75 good_nil)))) 7 q244 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s245 : nopt 7 q245 = false :=
  dead_of [(6, q16), (6, q76)] (good_cons s16 (good_cons s76 good_nil)) 7 q245 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s246 : nopt 7 q246 = false :=
  dead_of [(6, q16), (6, q20), (6, q31), (6, q77)] (good_cons s16 (good_cons s20 (good_cons s31 (good_cons s77 good_nil)))) 7 q246 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s247 : nopt 7 q247 = false :=
  dead_of [(6, q16), (6, q78)] (good_cons s16 (good_cons s78 good_nil)) 7 q247 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s248 : nopt 7 q248 = false :=
  dead_of [(6, q16), (6, q79)] (good_cons s16 (good_cons s79 good_nil)) 7 q248 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s249 : nopt 7 q249 = false :=
  dead_of [(6, q16), (6, q21), (6, q32), (6, q80)] (good_cons s16 (good_cons s21 (good_cons s32 (good_cons s80 good_nil)))) 7 q249 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s250 : nopt 7 q250 = false :=
  dead_of [(6, q1), (6, q16), (6, q17), (6, q18), (6, q22), (6, q24), (6, q33), (6, q37), (6, q74), (6, q81), (6, q96)] (good_cons s1 (good_cons s16 (good_cons s17 (good_cons s18 (good_cons s22 (good_cons s24 (good_cons s33 (good_cons s37 (good_cons s74 (good_cons s81 (good_cons s96 good_nil))))))))))) 7 q250 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s251 : nopt 7 q251 = false :=
  dead_of [] good_nil 7 q251 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s252 : nopt 7 q252 = false :=
  dead_of [] good_nil 7 q252 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s253 : nopt 7 q253 = false :=
  dead_of [] good_nil 7 q253 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s254 : nopt 7 q254 = false :=
  dead_of [(6, q17)] (good_cons s17 good_nil) 7 q254 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s255 : nopt 7 q255 = false :=
  dead_of [(6, q17)] (good_cons s17 good_nil) 7 q255 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s256 : nopt 7 q256 = false :=
  dead_of [(6, q17)] (good_cons s17 good_nil) 7 q256 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s257 : nopt 7 q257 = false :=
  dead_of [] good_nil 7 q257 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s258 : nopt 7 q258 = false :=
  dead_of [] good_nil 7 q258 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s259 : nopt 7 q259 = false :=
  dead_of [] good_nil 7 q259 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s260 : nopt 7 q260 = false :=
  dead_of [] good_nil 7 q260 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s261 : nopt 7 q261 = false :=
  dead_of [] good_nil 7 q261 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s262 : nopt 7 q262 = false :=
  dead_of [(6, q82)] (good_cons s82 good_nil) 7 q262 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s263 : nopt 7 q263 = false :=
  dead_of [] good_nil 7 q263 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s264 : nopt 7 q264 = false :=
  dead_of [(6, q18), (6, q34), (6, q83)] (good_cons s18 (good_cons s34 (good_cons s83 good_nil))) 7 q264 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s265 : nopt 7 q265 = false :=
  dead_of [(6, q18), (6, q35), (6, q84)] (good_cons s18 (good_cons s35 (good_cons s84 good_nil))) 7 q265 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s266 : nopt 7 q266 = false :=
  dead_of [(6, q18), (6, q36), (6, q85)] (good_cons s18 (good_cons s36 (good_cons s85 good_nil))) 7 q266 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s267 : nopt 7 q267 = false :=
  dead_of [] good_nil 7 q267 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s268 : nopt 7 q268 = false :=
  dead_of [] good_nil 7 q268 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s269 : nopt 7 q269 = false :=
  dead_of [(6, q19), (6, q20), (6, q86)] (good_cons s19 (good_cons s20 (good_cons s86 good_nil))) 7 q269 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s270 : nopt 7 q270 = false :=
  dead_of [(6, q19), (6, q21), (6, q87)] (good_cons s19 (good_cons s21 (good_cons s87 good_nil))) 7 q270 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s271 : nopt 7 q271 = false :=
  dead_of [(6, q19), (6, q22), (6, q88)] (good_cons s19 (good_cons s22 (good_cons s88 good_nil))) 7 q271 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s272 : nopt 7 q272 = false :=
  dead_of [(6, q20), (6, q21), (6, q89)] (good_cons s20 (good_cons s21 (good_cons s89 good_nil))) 7 q272 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s273 : nopt 7 q273 = false :=
  dead_of [(6, q20), (6, q22), (6, q90)] (good_cons s20 (good_cons s22 (good_cons s90 good_nil))) 7 q273 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s274 : nopt 7 q274 = false :=
  dead_of [(6, q21), (6, q22), (6, q91)] (good_cons s21 (good_cons s22 (good_cons s91 good_nil))) 7 q274 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s275 : nopt 7 q275 = false :=
  dead_of [(6, q92)] (good_cons s92 good_nil) 7 q275 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s276 : nopt 7 q276 = false :=
  dead_of [(6, q93)] (good_cons s93 good_nil) 7 q276 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s277 : nopt 7 q277 = false :=
  dead_of [(6, q23)] (good_cons s23 good_nil) 7 q277 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s278 : nopt 7 q278 = false :=
  dead_of [(6, q23)] (good_cons s23 good_nil) 7 q278 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s279 : nopt 7 q279 = false :=
  dead_of [(6, q23)] (good_cons s23 good_nil) 7 q279 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s280 : nopt 7 q280 = false :=
  dead_of [(6, q24), (6, q34)] (good_cons s24 (good_cons s34 good_nil)) 7 q280 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s281 : nopt 7 q281 = false :=
  dead_of [(6, q24), (6, q35)] (good_cons s24 (good_cons s35 good_nil)) 7 q281 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s282 : nopt 7 q282 = false :=
  dead_of [(6, q24), (6, q36)] (good_cons s24 (good_cons s36 good_nil)) 7 q282 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s283 : nopt 7 q283 = false :=
  dead_of [] good_nil 7 q283 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s284 : nopt 7 q284 = false :=
  dead_of [(6, q94)] (good_cons s94 good_nil) 7 q284 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s285 : nopt 7 q285 = false :=
  dead_of [(6, q25), (6, q30), (6, q99)] (good_cons s25 (good_cons s30 (good_cons s99 good_nil))) 7 q285 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s286 : nopt 7 q286 = false :=
  dead_of [(6, q25)] (good_cons s25 good_nil) 7 q286 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s287 : nopt 7 q287 = false :=
  dead_of [(6, q25), (6, q31), (6, q100)] (good_cons s25 (good_cons s31 (good_cons s100 good_nil))) 7 q287 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s288 : nopt 7 q288 = false :=
  dead_of [(6, q25)] (good_cons s25 good_nil) 7 q288 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s289 : nopt 7 q289 = false :=
  dead_of [(6, q25)] (good_cons s25 good_nil) 7 q289 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s290 : nopt 7 q290 = false :=
  dead_of [(6, q25), (6, q32), (6, q101)] (good_cons s25 (good_cons s32 (good_cons s101 good_nil))) 7 q290 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s291 : nopt 7 q291 = false :=
  dead_of [(6, q2), (6, q25), (6, q26), (6, q27), (6, q28), (6, q33), (6, q97), (6, q98), (6, q102)] (good_cons s2 (good_cons s25 (good_cons s26 (good_cons s27 (good_cons s28 (good_cons s33 (good_cons s97 (good_cons s98 (good_cons s102 good_nil))))))))) 7 q291 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s292 : nopt 7 q292 = false :=
  dead_of [] good_nil 7 q292 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s293 : nopt 7 q293 = false :=
  dead_of [] good_nil 7 q293 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s294 : nopt 7 q294 = false :=
  dead_of [] good_nil 7 q294 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s295 : nopt 7 q295 = false :=
  dead_of [(6, q26)] (good_cons s26 good_nil) 7 q295 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s296 : nopt 7 q296 = false :=
  dead_of [(6, q26)] (good_cons s26 good_nil) 7 q296 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s297 : nopt 7 q297 = false :=
  dead_of [(6, q26)] (good_cons s26 good_nil) 7 q297 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s298 : nopt 7 q298 = false :=
  dead_of [(6, q34)] (good_cons s34 good_nil) 7 q298 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s299 : nopt 7 q299 = false :=
  dead_of [(6, q35)] (good_cons s35 good_nil) 7 q299 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s300 : nopt 7 q300 = false :=
  dead_of [(6, q36)] (good_cons s36 good_nil) 7 q300 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s301 : nopt 7 q301 = false :=
  dead_of [] good_nil 7 q301 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s302 : nopt 7 q302 = false :=
  dead_of [] good_nil 7 q302 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s303 : nopt 7 q303 = false :=
  dead_of [(6, q27)] (good_cons s27 good_nil) 7 q303 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s304 : nopt 7 q304 = false :=
  dead_of [] good_nil 7 q304 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s305 : nopt 7 q305 = false :=
  dead_of [(6, q27)] (good_cons s27 good_nil) 7 q305 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s306 : nopt 7 q306 = false :=
  dead_of [(6, q27)] (good_cons s27 good_nil) 7 q306 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s307 : nopt 7 q307 = false :=
  dead_of [] good_nil 7 q307 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s308 : nopt 7 q308 = false :=
  dead_of [] good_nil 7 q308 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s309 : nopt 7 q309 = false :=
  dead_of [(6, q28), (6, q34), (6, q103)] (good_cons s28 (good_cons s34 (good_cons s103 good_nil))) 7 q309 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s310 : nopt 7 q310 = false :=
  dead_of [(6, q28), (6, q35), (6, q104)] (good_cons s28 (good_cons s35 (good_cons s104 good_nil))) 7 q310 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s311 : nopt 7 q311 = false :=
  dead_of [(6, q28), (6, q36), (6, q105)] (good_cons s28 (good_cons s36 (good_cons s105 good_nil))) 7 q311 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s312 : nopt 7 q312 = false :=
  dead_of [(6, q106)] (good_cons s106 good_nil) 7 q312 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s313 : nopt 7 q313 = false :=
  dead_of [] good_nil 7 q313 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s314 : nopt 7 q314 = false :=
  dead_of [] good_nil 7 q314 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s315 : nopt 7 q315 = false :=
  dead_of [(6, q29)] (good_cons s29 good_nil) 7 q315 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s316 : nopt 7 q316 = false :=
  dead_of [] good_nil 7 q316 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s317 : nopt 7 q317 = false :=
  dead_of [(6, q29)] (good_cons s29 good_nil) 7 q317 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s318 : nopt 7 q318 = false :=
  dead_of [(6, q29)] (good_cons s29 good_nil) 7 q318 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s319 : nopt 7 q319 = false :=
  dead_of [] good_nil 7 q319 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s320 : nopt 7 q320 = false :=
  dead_of [] good_nil 7 q320 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s321 : nopt 7 q321 = false :=
  dead_of [(6, q107)] (good_cons s107 good_nil) 7 q321 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s322 : nopt 7 q322 = false :=
  dead_of [] good_nil 7 q322 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s323 : nopt 7 q323 = false :=
  dead_of [(6, q30), (6, q31), (6, q109)] (good_cons s30 (good_cons s31 (good_cons s109 good_nil))) 7 q323 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s324 : nopt 7 q324 = false :=
  dead_of [(6, q30), (6, q32), (6, q110)] (good_cons s30 (good_cons s32 (good_cons s110 good_nil))) 7 q324 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s325 : nopt 7 q325 = false :=
  dead_of [(6, q30), (6, q33), (6, q34), (6, q111)] (good_cons s30 (good_cons s33 (good_cons s34 (good_cons s111 good_nil)))) 7 q325 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s326 : nopt 7 q326 = false :=
  dead_of [(6, q31), (6, q32), (6, q112)] (good_cons s31 (good_cons s32 (good_cons s112 good_nil))) 7 q326 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s327 : nopt 7 q327 = false :=
  dead_of [(6, q31), (6, q33), (6, q35), (6, q113)] (good_cons s31 (good_cons s33 (good_cons s35 (good_cons s113 good_nil)))) 7 q327 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s328 : nopt 7 q328 = false :=
  dead_of [(6, q32), (6, q33), (6, q36), (6, q114)] (good_cons s32 (good_cons s33 (good_cons s36 (good_cons s114 good_nil)))) 7 q328 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s329 : nopt 7 q329 = false :=
  dead_of [] good_nil 7 q329 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s330 : nopt 7 q330 = false :=
  dead_of [(6, q115)] (good_cons s115 good_nil) 7 q330 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s331 : nopt 7 q331 = false :=
  dead_of [(6, q34), (6, q35), (6, q36), (6, q108), (6, q116)] (good_cons s34 (good_cons s35 (good_cons s36 (good_cons s108 (good_cons s116 good_nil))))) 7 q331 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s332 : nopt 7 q332 = false :=
  dead_of [(6, q37), (6, q42), (6, q52), (6, q68), (6, q123)] (good_cons s37 (good_cons s42 (good_cons s52 (good_cons s68 (good_cons s123 good_nil))))) 7 q332 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s333 : nopt 7 q333 = false :=
  dead_of [] good_nil 7 q333 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s334 : nopt 7 q334 = false :=
  dead_of [] good_nil 7 q334 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s335 : nopt 7 q335 = false :=
  dead_of [] good_nil 7 q335 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s336 : nopt 7 q336 = false :=
  dead_of [(6, q58)] (good_cons s58 good_nil) 7 q336 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s337 : nopt 7 q337 = false :=
  dead_of [(6, q59)] (good_cons s59 good_nil) 7 q337 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s338 : nopt 7 q338 = false :=
  dead_of [(6, q60)] (good_cons s60 good_nil) 7 q338 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s339 : nopt 7 q339 = false :=
  dead_of [] good_nil 7 q339 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s340 : nopt 7 q340 = false :=
  dead_of [] good_nil 7 q340 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s341 : nopt 7 q341 = false :=
  dead_of [] good_nil 7 q341 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s342 : nopt 7 q342 = false :=
  dead_of [(6, q37), (6, q83)] (good_cons s37 (good_cons s83 good_nil)) 7 q342 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s343 : nopt 7 q343 = false :=
  dead_of [(6, q37), (6, q84)] (good_cons s37 (good_cons s84 good_nil)) 7 q343 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s344 : nopt 7 q344 = false :=
  dead_of [(6, q37), (6, q85)] (good_cons s37 (good_cons s85 good_nil)) 7 q344 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s345 : nopt 7 q345 = false :=
  dead_of [] good_nil 7 q345 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s346 : nopt 7 q346 = false :=
  dead_of [(6, q92)] (good_cons s92 good_nil) 7 q346 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s347 : nopt 7 q347 = false :=
  dead_of [(6, q103)] (good_cons s103 good_nil) 7 q347 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s348 : nopt 7 q348 = false :=
  dead_of [(6, q104)] (good_cons s104 good_nil) 7 q348 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s349 : nopt 7 q349 = false :=
  dead_of [(6, q105)] (good_cons s105 good_nil) 7 q349 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s350 : nopt 7 q350 = false :=
  dead_of [(6, q106)] (good_cons s106 good_nil) 7 q350 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s351 : nopt 7 q351 = false :=
  dead_of [(6, q107)] (good_cons s107 good_nil) 7 q351 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s352 : nopt 7 q352 = false :=
  dead_of [(6, q116)] (good_cons s116 good_nil) 7 q352 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s353 : nopt 7 q353 = false :=
  dead_of [] good_nil 7 q353 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s354 : nopt 7 q354 = false :=
  dead_of [] good_nil 7 q354 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s355 : nopt 7 q355 = false :=
  dead_of [] good_nil 7 q355 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s356 : nopt 7 q356 = false :=
  dead_of [] good_nil 7 q356 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s357 : nopt 7 q357 = false :=
  dead_of [(6, q38), (6, q43), (6, q69)] (good_cons s38 (good_cons s43 (good_cons s69 good_nil))) 7 q357 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s358 : nopt 7 q358 = false :=
  dead_of [(6, q38)] (good_cons s38 good_nil) 7 q358 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s359 : nopt 7 q359 = false :=
  dead_of [(6, q38), (6, q44), (6, q70)] (good_cons s38 (good_cons s44 (good_cons s70 good_nil))) 7 q359 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s360 : nopt 7 q360 = false :=
  dead_of [(6, q38)] (good_cons s38 good_nil) 7 q360 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s361 : nopt 7 q361 = false :=
  dead_of [(6, q38)] (good_cons s38 good_nil) 7 q361 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s362 : nopt 7 q362 = false :=
  dead_of [(6, q38), (6, q45), (6, q71)] (good_cons s38 (good_cons s45 (good_cons s71 good_nil))) 7 q362 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s363 : nopt 7 q363 = false :=
  dead_of [(6, q38), (6, q39), (6, q46), (6, q47), (6, q53), (6, q72), (6, q74), (6, q97)] (good_cons s38 (good_cons s39 (good_cons s46 (good_cons s47 (good_cons s53 (good_cons s72 (good_cons s74 (good_cons s97 good_nil)))))))) 7 q363 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s364 : nopt 7 q364 = false :=
  dead_of [] good_nil 7 q364 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s365 : nopt 7 q365 = false :=
  dead_of [] good_nil 7 q365 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s366 : nopt 7 q366 = false :=
  dead_of [] good_nil 7 q366 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s367 : nopt 7 q367 = false :=
  dead_of [(6, q39)] (good_cons s39 good_nil) 7 q367 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s368 : nopt 7 q368 = false :=
  dead_of [(6, q39)] (good_cons s39 good_nil) 7 q368 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s369 : nopt 7 q369 = false :=
  dead_of [(6, q39)] (good_cons s39 good_nil) 7 q369 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s370 : nopt 7 q370 = false :=
  dead_of [] good_nil 7 q370 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s371 : nopt 7 q371 = false :=
  dead_of [] good_nil 7 q371 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s372 : nopt 7 q372 = false :=
  dead_of [] good_nil 7 q372 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s373 : nopt 7 q373 = false :=
  dead_of [(6, q40), (6, q43), (6, q54), (6, q75)] (good_cons s40 (good_cons s43 (good_cons s54 (good_cons s75 good_nil)))) 7 q373 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s374 : nopt 7 q374 = false :=
  dead_of [(6, q40), (6, q76)] (good_cons s40 (good_cons s76 good_nil)) 7 q374 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s375 : nopt 7 q375 = false :=
  dead_of [(6, q40), (6, q44), (6, q55), (6, q77)] (good_cons s40 (good_cons s44 (good_cons s55 (good_cons s77 good_nil)))) 7 q375 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s376 : nopt 7 q376 = false :=
  dead_of [(6, q40), (6, q78)] (good_cons s40 (good_cons s78 good_nil)) 7 q376 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s377 : nopt 7 q377 = false :=
  dead_of [(6, q40), (6, q79)] (good_cons s40 (good_cons s79 good_nil)) 7 q377 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s378 : nopt 7 q378 = false :=
  dead_of [(6, q40), (6, q45), (6, q56), (6, q80)] (good_cons s40 (good_cons s45 (good_cons s56 (good_cons s80 good_nil)))) 7 q378 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s379 : nopt 7 q379 = false :=
  dead_of [(6, q3), (6, q40), (6, q41), (6, q42), (6, q46), (6, q48), (6, q57), (6, q61), (6, q73), (6, q81), (6, q98)] (good_cons s3 (good_cons s40 (good_cons s41 (good_cons s42 (good_cons s46 (good_cons s48 (good_cons s57 (good_cons s61 (good_cons s73 (good_cons s81 (good_cons s98 good_nil))))))))))) 7 q379 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s380 : nopt 7 q380 = false :=
  dead_of [] good_nil 7 q380 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s381 : nopt 7 q381 = false :=
  dead_of [] good_nil 7 q381 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s382 : nopt 7 q382 = false :=
  dead_of [] good_nil 7 q382 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s383 : nopt 7 q383 = false :=
  dead_of [(6, q41)] (good_cons s41 good_nil) 7 q383 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s384 : nopt 7 q384 = false :=
  dead_of [(6, q41)] (good_cons s41 good_nil) 7 q384 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s385 : nopt 7 q385 = false :=
  dead_of [(6, q41)] (good_cons s41 good_nil) 7 q385 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s386 : nopt 7 q386 = false :=
  dead_of [] good_nil 7 q386 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s387 : nopt 7 q387 = false :=
  dead_of [] good_nil 7 q387 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s388 : nopt 7 q388 = false :=
  dead_of [] good_nil 7 q388 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s389 : nopt 7 q389 = false :=
  dead_of [] good_nil 7 q389 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s390 : nopt 7 q390 = false :=
  dead_of [] good_nil 7 q390 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s391 : nopt 7 q391 = false :=
  dead_of [(6, q82)] (good_cons s82 good_nil) 7 q391 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s392 : nopt 7 q392 = false :=
  dead_of [] good_nil 7 q392 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s393 : nopt 7 q393 = false :=
  dead_of [(6, q42), (6, q58), (6, q83)] (good_cons s42 (good_cons s58 (good_cons s83 good_nil))) 7 q393 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s394 : nopt 7 q394 = false :=
  dead_of [(6, q42), (6, q59), (6, q84)] (good_cons s42 (good_cons s59 (good_cons s84 good_nil))) 7 q394 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s395 : nopt 7 q395 = false :=
  dead_of [(6, q42), (6, q60), (6, q85)] (good_cons s42 (good_cons s60 (good_cons s85 good_nil))) 7 q395 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s396 : nopt 7 q396 = false :=
  dead_of [] good_nil 7 q396 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s397 : nopt 7 q397 = false :=
  dead_of [] good_nil 7 q397 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s398 : nopt 7 q398 = false :=
  dead_of [(6, q43), (6, q44), (6, q86)] (good_cons s43 (good_cons s44 (good_cons s86 good_nil))) 7 q398 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s399 : nopt 7 q399 = false :=
  dead_of [(6, q43), (6, q45), (6, q87)] (good_cons s43 (good_cons s45 (good_cons s87 good_nil))) 7 q399 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s400 : nopt 7 q400 = false :=
  dead_of [(6, q43), (6, q46), (6, q88)] (good_cons s43 (good_cons s46 (good_cons s88 good_nil))) 7 q400 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s401 : nopt 7 q401 = false :=
  dead_of [(6, q44), (6, q45), (6, q89)] (good_cons s44 (good_cons s45 (good_cons s89 good_nil))) 7 q401 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s402 : nopt 7 q402 = false :=
  dead_of [(6, q44), (6, q46), (6, q90)] (good_cons s44 (good_cons s46 (good_cons s90 good_nil))) 7 q402 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s403 : nopt 7 q403 = false :=
  dead_of [(6, q45), (6, q46), (6, q91)] (good_cons s45 (good_cons s46 (good_cons s91 good_nil))) 7 q403 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s404 : nopt 7 q404 = false :=
  dead_of [(6, q92)] (good_cons s92 good_nil) 7 q404 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s405 : nopt 7 q405 = false :=
  dead_of [(6, q93)] (good_cons s93 good_nil) 7 q405 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s406 : nopt 7 q406 = false :=
  dead_of [(6, q47)] (good_cons s47 good_nil) 7 q406 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s407 : nopt 7 q407 = false :=
  dead_of [(6, q47)] (good_cons s47 good_nil) 7 q407 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s408 : nopt 7 q408 = false :=
  dead_of [(6, q47)] (good_cons s47 good_nil) 7 q408 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s409 : nopt 7 q409 = false :=
  dead_of [(6, q48), (6, q58)] (good_cons s48 (good_cons s58 good_nil)) 7 q409 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s410 : nopt 7 q410 = false :=
  dead_of [(6, q48), (6, q59)] (good_cons s48 (good_cons s59 good_nil)) 7 q410 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s411 : nopt 7 q411 = false :=
  dead_of [(6, q48), (6, q60)] (good_cons s48 (good_cons s60 good_nil)) 7 q411 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s412 : nopt 7 q412 = false :=
  dead_of [] good_nil 7 q412 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s413 : nopt 7 q413 = false :=
  dead_of [(6, q94)] (good_cons s94 good_nil) 7 q413 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s414 : nopt 7 q414 = false :=
  dead_of [(6, q49), (6, q54), (6, q99)] (good_cons s49 (good_cons s54 (good_cons s99 good_nil))) 7 q414 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s415 : nopt 7 q415 = false :=
  dead_of [(6, q49)] (good_cons s49 good_nil) 7 q415 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s416 : nopt 7 q416 = false :=
  dead_of [(6, q49), (6, q55), (6, q100)] (good_cons s49 (good_cons s55 (good_cons s100 good_nil))) 7 q416 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s417 : nopt 7 q417 = false :=
  dead_of [(6, q49)] (good_cons s49 good_nil) 7 q417 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s418 : nopt 7 q418 = false :=
  dead_of [(6, q49)] (good_cons s49 good_nil) 7 q418 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s419 : nopt 7 q419 = false :=
  dead_of [(6, q49), (6, q56), (6, q101)] (good_cons s49 (good_cons s56 (good_cons s101 good_nil))) 7 q419 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s420 : nopt 7 q420 = false :=
  dead_of [(6, q4), (6, q49), (6, q50), (6, q51), (6, q52), (6, q57), (6, q95), (6, q96), (6, q102)] (good_cons s4 (good_cons s49 (good_cons s50 (good_cons s51 (good_cons s52 (good_cons s57 (good_cons s95 (good_cons s96 (good_cons s102 good_nil))))))))) 7 q420 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s421 : nopt 7 q421 = false :=
  dead_of [] good_nil 7 q421 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s422 : nopt 7 q422 = false :=
  dead_of [] good_nil 7 q422 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s423 : nopt 7 q423 = false :=
  dead_of [] good_nil 7 q423 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s424 : nopt 7 q424 = false :=
  dead_of [(6, q50)] (good_cons s50 good_nil) 7 q424 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s425 : nopt 7 q425 = false :=
  dead_of [(6, q50)] (good_cons s50 good_nil) 7 q425 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s426 : nopt 7 q426 = false :=
  dead_of [(6, q50)] (good_cons s50 good_nil) 7 q426 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s427 : nopt 7 q427 = false :=
  dead_of [(6, q58)] (good_cons s58 good_nil) 7 q427 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s428 : nopt 7 q428 = false :=
  dead_of [(6, q59)] (good_cons s59 good_nil) 7 q428 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s429 : nopt 7 q429 = false :=
  dead_of [(6, q60)] (good_cons s60 good_nil) 7 q429 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s430 : nopt 7 q430 = false :=
  dead_of [] good_nil 7 q430 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s431 : nopt 7 q431 = false :=
  dead_of [] good_nil 7 q431 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s432 : nopt 7 q432 = false :=
  dead_of [(6, q51)] (good_cons s51 good_nil) 7 q432 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s433 : nopt 7 q433 = false :=
  dead_of [] good_nil 7 q433 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s434 : nopt 7 q434 = false :=
  dead_of [(6, q51)] (good_cons s51 good_nil) 7 q434 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s435 : nopt 7 q435 = false :=
  dead_of [(6, q51)] (good_cons s51 good_nil) 7 q435 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s436 : nopt 7 q436 = false :=
  dead_of [] good_nil 7 q436 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s437 : nopt 7 q437 = false :=
  dead_of [] good_nil 7 q437 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s438 : nopt 7 q438 = false :=
  dead_of [(6, q52), (6, q58), (6, q103)] (good_cons s52 (good_cons s58 (good_cons s103 good_nil))) 7 q438 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s439 : nopt 7 q439 = false :=
  dead_of [(6, q52), (6, q59), (6, q104)] (good_cons s52 (good_cons s59 (good_cons s104 good_nil))) 7 q439 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s440 : nopt 7 q440 = false :=
  dead_of [(6, q52), (6, q60), (6, q105)] (good_cons s52 (good_cons s60 (good_cons s105 good_nil))) 7 q440 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s441 : nopt 7 q441 = false :=
  dead_of [(6, q106)] (good_cons s106 good_nil) 7 q441 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s442 : nopt 7 q442 = false :=
  dead_of [] good_nil 7 q442 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s443 : nopt 7 q443 = false :=
  dead_of [] good_nil 7 q443 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s444 : nopt 7 q444 = false :=
  dead_of [(6, q53)] (good_cons s53 good_nil) 7 q444 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s445 : nopt 7 q445 = false :=
  dead_of [] good_nil 7 q445 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s446 : nopt 7 q446 = false :=
  dead_of [(6, q53)] (good_cons s53 good_nil) 7 q446 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s447 : nopt 7 q447 = false :=
  dead_of [(6, q53)] (good_cons s53 good_nil) 7 q447 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s448 : nopt 7 q448 = false :=
  dead_of [] good_nil 7 q448 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s449 : nopt 7 q449 = false :=
  dead_of [] good_nil 7 q449 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s450 : nopt 7 q450 = false :=
  dead_of [(6, q108)] (good_cons s108 good_nil) 7 q450 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s451 : nopt 7 q451 = false :=
  dead_of [] good_nil 7 q451 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s452 : nopt 7 q452 = false :=
  dead_of [(6, q54), (6, q55), (6, q109)] (good_cons s54 (good_cons s55 (good_cons s109 good_nil))) 7 q452 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s453 : nopt 7 q453 = false :=
  dead_of [(6, q54), (6, q56), (6, q110)] (good_cons s54 (good_cons s56 (good_cons s110 good_nil))) 7 q453 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s454 : nopt 7 q454 = false :=
  dead_of [(6, q54), (6, q57), (6, q58), (6, q111)] (good_cons s54 (good_cons s57 (good_cons s58 (good_cons s111 good_nil)))) 7 q454 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s455 : nopt 7 q455 = false :=
  dead_of [(6, q55), (6, q56), (6, q112)] (good_cons s55 (good_cons s56 (good_cons s112 good_nil))) 7 q455 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s456 : nopt 7 q456 = false :=
  dead_of [(6, q55), (6, q57), (6, q59), (6, q113)] (good_cons s55 (good_cons s57 (good_cons s59 (good_cons s113 good_nil)))) 7 q456 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s457 : nopt 7 q457 = false :=
  dead_of [(6, q56), (6, q57), (6, q60), (6, q114)] (good_cons s56 (good_cons s57 (good_cons s60 (good_cons s114 good_nil)))) 7 q457 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s458 : nopt 7 q458 = false :=
  dead_of [] good_nil 7 q458 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s459 : nopt 7 q459 = false :=
  dead_of [(6, q115)] (good_cons s115 good_nil) 7 q459 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s460 : nopt 7 q460 = false :=
  dead_of [(6, q58), (6, q59), (6, q60), (6, q107), (6, q116)] (good_cons s58 (good_cons s59 (good_cons s60 (good_cons s107 (good_cons s116 good_nil))))) 7 q460 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s461 : nopt 7 q461 = false :=
  dead_of [] good_nil 7 q461 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s462 : nopt 7 q462 = false :=
  dead_of [] good_nil 7 q462 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s463 : nopt 7 q463 = false :=
  dead_of [] good_nil 7 q463 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s464 : nopt 7 q464 = false :=
  dead_of [(6, q61), (6, q83)] (good_cons s61 (good_cons s83 good_nil)) 7 q464 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s465 : nopt 7 q465 = false :=
  dead_of [(6, q61), (6, q84)] (good_cons s61 (good_cons s84 good_nil)) 7 q465 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s466 : nopt 7 q466 = false :=
  dead_of [(6, q61), (6, q85)] (good_cons s61 (good_cons s85 good_nil)) 7 q466 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s467 : nopt 7 q467 = false :=
  dead_of [] good_nil 7 q467 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s468 : nopt 7 q468 = false :=
  dead_of [(6, q92)] (good_cons s92 good_nil) 7 q468 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s469 : nopt 7 q469 = false :=
  dead_of [(6, q103)] (good_cons s103 good_nil) 7 q469 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s470 : nopt 7 q470 = false :=
  dead_of [(6, q104)] (good_cons s104 good_nil) 7 q470 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s471 : nopt 7 q471 = false :=
  dead_of [(6, q105)] (good_cons s105 good_nil) 7 q471 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s472 : nopt 7 q472 = false :=
  dead_of [(6, q106)] (good_cons s106 good_nil) 7 q472 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s473 : nopt 7 q473 = false :=
  dead_of [(6, q108)] (good_cons s108 good_nil) 7 q473 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s474 : nopt 7 q474 = false :=
  dead_of [(6, q116)] (good_cons s116 good_nil) 7 q474 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s475 : nopt 7 q475 = false :=
  dead_of [(6, q62), (6, q69), (6, q75), (6, q99)] (good_cons s62 (good_cons s69 (good_cons s75 (good_cons s99 good_nil)))) 7 q475 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s476 : nopt 7 q476 = false :=
  dead_of [(6, q62), (6, q76)] (good_cons s62 (good_cons s76 good_nil)) 7 q476 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s477 : nopt 7 q477 = false :=
  dead_of [(6, q62), (6, q70), (6, q77), (6, q100)] (good_cons s62 (good_cons s70 (good_cons s77 (good_cons s100 good_nil)))) 7 q477 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s478 : nopt 7 q478 = false :=
  dead_of [(6, q62), (6, q78)] (good_cons s62 (good_cons s78 good_nil)) 7 q478 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s479 : nopt 7 q479 = false :=
  dead_of [(6, q62), (6, q79)] (good_cons s62 (good_cons s79 good_nil)) 7 q479 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s480 : nopt 7 q480 = false :=
  dead_of [(6, q62), (6, q71), (6, q80), (6, q101)] (good_cons s62 (good_cons s71 (good_cons s80 (good_cons s101 good_nil)))) 7 q480 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s481 : nopt 7 q481 = false :=
  dead_of [(6, q5), (6, q62), (6, q63), (6, q64), (6, q65), (6, q66), (6, q67), (6, q68), (6, q72), (6, q81), (6, q102)] (good_cons s5 (good_cons s62 (good_cons s63 (good_cons s64 (good_cons s65 (good_cons s66 (good_cons s67 (good_cons s68 (good_cons s72 (good_cons s81 (good_cons s102 good_nil))))))))))) 7 q481 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s482 : nopt 7 q482 = false :=
  dead_of [] good_nil 7 q482 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s483 : nopt 7 q483 = false :=
  dead_of [] good_nil 7 q483 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s484 : nopt 7 q484 = false :=
  dead_of [] good_nil 7 q484 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s485 : nopt 7 q485 = false :=
  dead_of [(6, q63)] (good_cons s63 good_nil) 7 q485 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s486 : nopt 7 q486 = false :=
  dead_of [(6, q63)] (good_cons s63 good_nil) 7 q486 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s487 : nopt 7 q487 = false :=
  dead_of [(6, q63)] (good_cons s63 good_nil) 7 q487 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s488 : nopt 7 q488 = false :=
  dead_of [] good_nil 7 q488 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s489 : nopt 7 q489 = false :=
  dead_of [] good_nil 7 q489 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s490 : nopt 7 q490 = false :=
  dead_of [] good_nil 7 q490 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s491 : nopt 7 q491 = false :=
  dead_of [] good_nil 7 q491 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s492 : nopt 7 q492 = false :=
  dead_of [] good_nil 7 q492 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s493 : nopt 7 q493 = false :=
  dead_of [(6, q82)] (good_cons s82 good_nil) 7 q493 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s494 : nopt 7 q494 = false :=
  dead_of [] good_nil 7 q494 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s495 : nopt 7 q495 = false :=
  dead_of [(6, q64), (6, q83)] (good_cons s64 (good_cons s83 good_nil)) 7 q495 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s496 : nopt 7 q496 = false :=
  dead_of [(6, q64), (6, q84)] (good_cons s64 (good_cons s84 good_nil)) 7 q496 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s497 : nopt 7 q497 = false :=
  dead_of [(6, q64), (6, q85)] (good_cons s64 (good_cons s85 good_nil)) 7 q497 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s498 : nopt 7 q498 = false :=
  dead_of [] good_nil 7 q498 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s499 : nopt 7 q499 = false :=
  dead_of [(6, q86)] (good_cons s86 good_nil) 7 q499 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s500 : nopt 7 q500 = false :=
  dead_of [(6, q87)] (good_cons s87 good_nil) 7 q500 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s501 : nopt 7 q501 = false :=
  dead_of [(6, q65), (6, q88)] (good_cons s65 (good_cons s88 good_nil)) 7 q501 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s502 : nopt 7 q502 = false :=
  dead_of [(6, q89)] (good_cons s89 good_nil) 7 q502 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s503 : nopt 7 q503 = false :=
  dead_of [(6, q65), (6, q90)] (good_cons s65 (good_cons s90 good_nil)) 7 q503 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s504 : nopt 7 q504 = false :=
  dead_of [(6, q65), (6, q91)] (good_cons s65 (good_cons s91 good_nil)) 7 q504 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s505 : nopt 7 q505 = false :=
  dead_of [(6, q92)] (good_cons s92 good_nil) 7 q505 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s506 : nopt 7 q506 = false :=
  dead_of [(6, q93)] (good_cons s93 good_nil) 7 q506 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s507 : nopt 7 q507 = false :=
  dead_of [(6, q66), (6, q103)] (good_cons s66 (good_cons s103 good_nil)) 7 q507 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s508 : nopt 7 q508 = false :=
  dead_of [(6, q66), (6, q104)] (good_cons s66 (good_cons s104 good_nil)) 7 q508 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s509 : nopt 7 q509 = false :=
  dead_of [(6, q66), (6, q105)] (good_cons s66 (good_cons s105 good_nil)) 7 q509 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s510 : nopt 7 q510 = false :=
  dead_of [] good_nil 7 q510 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s511 : nopt 7 q511 = false :=
  dead_of [(6, q94), (6, q106)] (good_cons s94 (good_cons s106 good_nil)) 7 q511 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s512 : nopt 7 q512 = false :=
  dead_of [(6, q109)] (good_cons s109 good_nil) 7 q512 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s513 : nopt 7 q513 = false :=
  dead_of [(6, q110)] (good_cons s110 good_nil) 7 q513 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s514 : nopt 7 q514 = false :=
  dead_of [(6, q67), (6, q111)] (good_cons s67 (good_cons s111 good_nil)) 7 q514 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s515 : nopt 7 q515 = false :=
  dead_of [(6, q112)] (good_cons s112 good_nil) 7 q515 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s516 : nopt 7 q516 = false :=
  dead_of [(6, q67), (6, q113)] (good_cons s67 (good_cons s113 good_nil)) 7 q516 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s517 : nopt 7 q517 = false :=
  dead_of [(6, q67), (6, q114)] (good_cons s67 (good_cons s114 good_nil)) 7 q517 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s518 : nopt 7 q518 = false :=
  dead_of [] good_nil 7 q518 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s519 : nopt 7 q519 = false :=
  dead_of [(6, q115)] (good_cons s115 good_nil) 7 q519 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s520 : nopt 7 q520 = false :=
  dead_of [(6, q116)] (good_cons s116 good_nil) 7 q520 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s521 : nopt 7 q521 = false :=
  dead_of [(6, q68), (6, q83), (6, q103)] (good_cons s68 (good_cons s83 (good_cons s103 good_nil))) 7 q521 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s522 : nopt 7 q522 = false :=
  dead_of [(6, q68), (6, q84), (6, q104)] (good_cons s68 (good_cons s84 (good_cons s104 good_nil))) 7 q522 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s523 : nopt 7 q523 = false :=
  dead_of [(6, q68), (6, q85), (6, q105)] (good_cons s68 (good_cons s85 (good_cons s105 good_nil))) 7 q523 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s524 : nopt 7 q524 = false :=
  dead_of [] good_nil 7 q524 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s525 : nopt 7 q525 = false :=
  dead_of [(6, q92), (6, q106)] (good_cons s92 (good_cons s106 good_nil)) 7 q525 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s526 : nopt 7 q526 = false :=
  dead_of [(6, q116)] (good_cons s116 good_nil) 7 q526 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s527 : nopt 7 q527 = false :=
  dead_of [] good_nil 7 q527 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s528 : nopt 7 q528 = false :=
  dead_of [(6, q69), (6, q70), (6, q86)] (good_cons s69 (good_cons s70 (good_cons s86 good_nil))) 7 q528 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s529 : nopt 7 q529 = false :=
  dead_of [(6, q69), (6, q71), (6, q87)] (good_cons s69 (good_cons s71 (good_cons s87 good_nil))) 7 q529 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s530 : nopt 7 q530 = false :=
  dead_of [(6, q69), (6, q72), (6, q88)] (good_cons s69 (good_cons s72 (good_cons s88 good_nil))) 7 q530 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s531 : nopt 7 q531 = false :=
  dead_of [(6, q70), (6, q71), (6, q89)] (good_cons s70 (good_cons s71 (good_cons s89 good_nil))) 7 q531 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s532 : nopt 7 q532 = false :=
  dead_of [(6, q70), (6, q72), (6, q90)] (good_cons s70 (good_cons s72 (good_cons s90 good_nil))) 7 q532 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s533 : nopt 7 q533 = false :=
  dead_of [(6, q71), (6, q72), (6, q91)] (good_cons s71 (good_cons s72 (good_cons s91 good_nil))) 7 q533 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s534 : nopt 7 q534 = false :=
  dead_of [(6, q92)] (good_cons s92 good_nil) 7 q534 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s535 : nopt 7 q535 = false :=
  dead_of [(6, q93)] (good_cons s93 good_nil) 7 q535 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s536 : nopt 7 q536 = false :=
  dead_of [(6, q92)] (good_cons s92 good_nil) 7 q536 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s537 : nopt 7 q537 = false :=
  dead_of [(6, q86)] (good_cons s86 good_nil) 7 q537 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s538 : nopt 7 q538 = false :=
  dead_of [(6, q87)] (good_cons s87 good_nil) 7 q538 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s539 : nopt 7 q539 = false :=
  dead_of [(6, q73), (6, q88)] (good_cons s73 (good_cons s88 good_nil)) 7 q539 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s540 : nopt 7 q540 = false :=
  dead_of [(6, q89)] (good_cons s89 good_nil) 7 q540 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s541 : nopt 7 q541 = false :=
  dead_of [(6, q73), (6, q90)] (good_cons s73 (good_cons s90 good_nil)) 7 q541 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s542 : nopt 7 q542 = false :=
  dead_of [(6, q73), (6, q91)] (good_cons s73 (good_cons s91 good_nil)) 7 q542 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s543 : nopt 7 q543 = false :=
  dead_of [(6, q92)] (good_cons s92 good_nil) 7 q543 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s544 : nopt 7 q544 = false :=
  dead_of [(6, q93)] (good_cons s93 good_nil) 7 q544 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s545 : nopt 7 q545 = false :=
  dead_of [(6, q92), (6, q107)] (good_cons s92 (good_cons s107 good_nil)) 7 q545 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s546 : nopt 7 q546 = false :=
  dead_of [(6, q86)] (good_cons s86 good_nil) 7 q546 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s547 : nopt 7 q547 = false :=
  dead_of [(6, q87)] (good_cons s87 good_nil) 7 q547 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s548 : nopt 7 q548 = false :=
  dead_of [(6, q74), (6, q88)] (good_cons s74 (good_cons s88 good_nil)) 7 q548 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s549 : nopt 7 q549 = false :=
  dead_of [(6, q89)] (good_cons s89 good_nil) 7 q549 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s550 : nopt 7 q550 = false :=
  dead_of [(6, q74), (6, q90)] (good_cons s74 (good_cons s90 good_nil)) 7 q550 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s551 : nopt 7 q551 = false :=
  dead_of [(6, q74), (6, q91)] (good_cons s74 (good_cons s91 good_nil)) 7 q551 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s552 : nopt 7 q552 = false :=
  dead_of [(6, q92)] (good_cons s92 good_nil) 7 q552 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s553 : nopt 7 q553 = false :=
  dead_of [(6, q93)] (good_cons s93 good_nil) 7 q553 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s554 : nopt 7 q554 = false :=
  dead_of [(6, q92), (6, q108)] (good_cons s92 (good_cons s108 good_nil)) 7 q554 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s555 : nopt 7 q555 = false :=
  dead_of [] good_nil 7 q555 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s556 : nopt 7 q556 = false :=
  dead_of [(6, q75), (6, q77), (6, q79), (6, q86), (6, q109), (6, q124)] (good_cons s75 (good_cons s77 (good_cons s79 (good_cons s86 (good_cons s109 (good_cons s124 good_nil)))))) 7 q556 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s557 : nopt 7 q557 = false :=
  dead_of [(6, q75), (6, q78), (6, q80), (6, q87), (6, q110), (6, q125)] (good_cons s75 (good_cons s78 (good_cons s80 (good_cons s87 (good_cons s110 (good_cons s125 good_nil)))))) 7 q557 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s558 : nopt 7 q558 = false :=
  dead_of [] good_nil 7 q558 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s559 : nopt 7 q559 = false :=
  dead_of [(6, q75), (6, q76), (6, q81), (6, q83), (6, q88), (6, q111)] (good_cons s75 (good_cons s76 (good_cons s81 (good_cons s83 (good_cons s88 (good_cons s111 good_nil)))))) 7 q559 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s560 : nopt 7 q560 = false :=
  dead_of [(6, q76), (6, q77), (6, q80), (6, q89), (6, q112), (6, q126)] (good_cons s76 (good_cons s77 (good_cons s80 (good_cons s89 (good_cons s112 (good_cons s126 good_nil)))))) 7 q560 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s561 : nopt 7 q561 = false :=
  dead_of [] good_nil 7 q561 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s562 : nopt 7 q562 = false :=
  dead_of [(6, q77), (6, q78), (6, q81), (6, q84), (6, q90), (6, q113)] (good_cons s77 (good_cons s78 (good_cons s81 (good_cons s84 (good_cons s90 (good_cons s113 good_nil)))))) 7 q562 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s563 : nopt 7 q563 = false :=
  dead_of [(6, q79), (6, q80), (6, q81), (6, q82), (6, q85), (6, q91), (6, q114)] (good_cons s79 (good_cons s80 (good_cons s81 (good_cons s82 (good_cons s85 (good_cons s91 (good_cons s114 good_nil))))))) 7 q563 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s564 : nopt 7 q564 = false :=
  dead_of [(6, q92)] (good_cons s92 good_nil) 7 q564 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s565 : nopt 7 q565 = false :=
  dead_of [(6, q93), (6, q115)] (good_cons s93 (good_cons s115 good_nil)) 7 q565 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s566 : nopt 7 q566 = false :=
  dead_of [(6, q82)] (good_cons s82 good_nil) 7 q566 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s567 : nopt 7 q567 = false :=
  dead_of [(6, q83), (6, q84), (6, q85), (6, q92), (6, q116), (6, q124), (6, q125), (6, q126)] (good_cons s83 (good_cons s84 (good_cons s85 (good_cons s92 (good_cons s116 (good_cons s124 (good_cons s125 (good_cons s126 good_nil)))))))) 7 q567 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s568 : nopt 7 q568 = false :=
  dead_of [] good_nil 7 q568 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s569 : nopt 7 q569 = false :=
  dead_of [(6, q86), (6, q87), (6, q88), (6, q89), (6, q90), (6, q91), (6, q92), (6, q93), (6, q94)] (good_cons s86 (good_cons s87 (good_cons s88 (good_cons s89 (good_cons s90 (good_cons s91 (good_cons s92 (good_cons s93 (good_cons s94 good_nil))))))))) 7 q569 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s570 : nopt 7 q570 = false :=
  dead_of [(6, q94)] (good_cons s94 good_nil) 7 q570 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s571 : nopt 7 q571 = false :=
  dead_of [(6, q94), (6, q107)] (good_cons s94 (good_cons s107 good_nil)) 7 q571 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s572 : nopt 7 q572 = false :=
  dead_of [(6, q94), (6, q108)] (good_cons s94 (good_cons s108 good_nil)) 7 q572 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s573 : nopt 7 q573 = false :=
  dead_of [(6, q94), (6, q116)] (good_cons s94 (good_cons s116 good_nil)) 7 q573 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s574 : nopt 7 q574 = false :=
  dead_of [] good_nil 7 q574 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s575 : nopt 7 q575 = false :=
  dead_of [] good_nil 7 q575 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s576 : nopt 7 q576 = false :=
  dead_of [(6, q95)] (good_cons s95 good_nil) 7 q576 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s577 : nopt 7 q577 = false :=
  dead_of [] good_nil 7 q577 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s578 : nopt 7 q578 = false :=
  dead_of [(6, q95)] (good_cons s95 good_nil) 7 q578 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s579 : nopt 7 q579 = false :=
  dead_of [(6, q95)] (good_cons s95 good_nil) 7 q579 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s580 : nopt 7 q580 = false :=
  dead_of [] good_nil 7 q580 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s581 : nopt 7 q581 = false :=
  dead_of [] good_nil 7 q581 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s582 : nopt 7 q582 = false :=
  dead_of [(6, q107)] (good_cons s107 good_nil) 7 q582 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s583 : nopt 7 q583 = false :=
  dead_of [(6, q109)] (good_cons s109 good_nil) 7 q583 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s584 : nopt 7 q584 = false :=
  dead_of [(6, q110)] (good_cons s110 good_nil) 7 q584 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s585 : nopt 7 q585 = false :=
  dead_of [(6, q96), (6, q111)] (good_cons s96 (good_cons s111 good_nil)) 7 q585 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s586 : nopt 7 q586 = false :=
  dead_of [(6, q112)] (good_cons s112 good_nil) 7 q586 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s587 : nopt 7 q587 = false :=
  dead_of [(6, q96), (6, q113)] (good_cons s96 (good_cons s113 good_nil)) 7 q587 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s588 : nopt 7 q588 = false :=
  dead_of [(6, q96), (6, q114)] (good_cons s96 (good_cons s114 good_nil)) 7 q588 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s589 : nopt 7 q589 = false :=
  dead_of [] good_nil 7 q589 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s590 : nopt 7 q590 = false :=
  dead_of [(6, q115)] (good_cons s115 good_nil) 7 q590 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s591 : nopt 7 q591 = false :=
  dead_of [(6, q116)] (good_cons s116 good_nil) 7 q591 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s592 : nopt 7 q592 = false :=
  dead_of [] good_nil 7 q592 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s593 : nopt 7 q593 = false :=
  dead_of [(6, q107)] (good_cons s107 good_nil) 7 q593 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s594 : nopt 7 q594 = false :=
  dead_of [(6, q116)] (good_cons s116 good_nil) 7 q594 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s595 : nopt 7 q595 = false :=
  dead_of [] good_nil 7 q595 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s596 : nopt 7 q596 = false :=
  dead_of [] good_nil 7 q596 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s597 : nopt 7 q597 = false :=
  dead_of [(6, q97)] (good_cons s97 good_nil) 7 q597 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s598 : nopt 7 q598 = false :=
  dead_of [] good_nil 7 q598 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s599 : nopt 7 q599 = false :=
  dead_of [(6, q97)] (good_cons s97 good_nil) 7 q599 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s600 : nopt 7 q600 = false :=
  dead_of [(6, q97)] (good_cons s97 good_nil) 7 q600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s601 : nopt 7 q601 = false :=
  dead_of [] good_nil 7 q601 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s602 : nopt 7 q602 = false :=
  dead_of [] good_nil 7 q602 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s603 : nopt 7 q603 = false :=
  dead_of [(6, q108)] (good_cons s108 good_nil) 7 q603 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s604 : nopt 7 q604 = false :=
  dead_of [(6, q109)] (good_cons s109 good_nil) 7 q604 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s605 : nopt 7 q605 = false :=
  dead_of [(6, q110)] (good_cons s110 good_nil) 7 q605 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s606 : nopt 7 q606 = false :=
  dead_of [(6, q98), (6, q111)] (good_cons s98 (good_cons s111 good_nil)) 7 q606 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s607 : nopt 7 q607 = false :=
  dead_of [(6, q112)] (good_cons s112 good_nil) 7 q607 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s608 : nopt 7 q608 = false :=
  dead_of [(6, q98), (6, q113)] (good_cons s98 (good_cons s113 good_nil)) 7 q608 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s609 : nopt 7 q609 = false :=
  dead_of [(6, q98), (6, q114)] (good_cons s98 (good_cons s114 good_nil)) 7 q609 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s610 : nopt 7 q610 = false :=
  dead_of [] good_nil 7 q610 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s611 : nopt 7 q611 = false :=
  dead_of [(6, q115)] (good_cons s115 good_nil) 7 q611 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s612 : nopt 7 q612 = false :=
  dead_of [(6, q116)] (good_cons s116 good_nil) 7 q612 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s613 : nopt 7 q613 = false :=
  dead_of [] good_nil 7 q613 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s614 : nopt 7 q614 = false :=
  dead_of [(6, q108)] (good_cons s108 good_nil) 7 q614 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s615 : nopt 7 q615 = false :=
  dead_of [(6, q116)] (good_cons s116 good_nil) 7 q615 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s616 : nopt 7 q616 = false :=
  dead_of [] good_nil 7 q616 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s617 : nopt 7 q617 = false :=
  dead_of [(6, q99), (6, q100), (6, q109)] (good_cons s99 (good_cons s100 (good_cons s109 good_nil))) 7 q617 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s618 : nopt 7 q618 = false :=
  dead_of [(6, q99), (6, q101), (6, q110)] (good_cons s99 (good_cons s101 (good_cons s110 good_nil))) 7 q618 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s619 : nopt 7 q619 = false :=
  dead_of [(6, q99), (6, q102), (6, q103), (6, q111)] (good_cons s99 (good_cons s102 (good_cons s103 (good_cons s111 good_nil)))) 7 q619 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s620 : nopt 7 q620 = false :=
  dead_of [(6, q100), (6, q101), (6, q112)] (good_cons s100 (good_cons s101 (good_cons s112 good_nil))) 7 q620 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s621 : nopt 7 q621 = false :=
  dead_of [(6, q100), (6, q102), (6, q104), (6, q113)] (good_cons s100 (good_cons s102 (good_cons s104 (good_cons s113 good_nil)))) 7 q621 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s622 : nopt 7 q622 = false :=
  dead_of [(6, q101), (6, q102), (6, q105), (6, q114)] (good_cons s101 (good_cons s102 (good_cons s105 (good_cons s114 good_nil)))) 7 q622 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s623 : nopt 7 q623 = false :=
  dead_of [] good_nil 7 q623 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s624 : nopt 7 q624 = false :=
  dead_of [(6, q115)] (good_cons s115 good_nil) 7 q624 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s625 : nopt 7 q625 = false :=
  dead_of [(6, q116)] (good_cons s116 good_nil) 7 q625 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s626 : nopt 7 q626 = false :=
  dead_of [(6, q106)] (good_cons s106 good_nil) 7 q626 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s627 : nopt 7 q627 = false :=
  dead_of [(6, q103), (6, q104), (6, q105), (6, q106), (6, q116)] (good_cons s103 (good_cons s104 (good_cons s105 (good_cons s106 (good_cons s116 good_nil))))) 7 q627 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s628 : nopt 7 q628 = false :=
  dead_of [] good_nil 7 q628 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s629 : nopt 7 q629 = false :=
  dead_of [(6, q107)] (good_cons s107 good_nil) 7 q629 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s630 : nopt 7 q630 = false :=
  dead_of [(6, q108)] (good_cons s108 good_nil) 7 q630 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s631 : nopt 7 q631 = false :=
  dead_of [(6, q6), (6, q109), (6, q110), (6, q111), (6, q112), (6, q113), (6, q114), (6, q115), (6, q116)] (good_cons s6 (good_cons s109 (good_cons s110 (good_cons s111 (good_cons s112 (good_cons s113 (good_cons s114 (good_cons s115 (good_cons s116 good_nil))))))))) 7 q631 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s632 : nopt 7 q632 = false :=
  dead_of [(6, q117)] (good_cons s117 good_nil) 7 q632 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s633 : nopt 7 q633 = false :=
  dead_of [(6, q117)] (good_cons s117 good_nil) 7 q633 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s634 : nopt 7 q634 = false :=
  dead_of [(6, q117)] (good_cons s117 good_nil) 7 q634 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s635 : nopt 7 q635 = false :=
  dead_of [(6, q117)] (good_cons s117 good_nil) 7 q635 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s636 : nopt 7 q636 = false :=
  dead_of [(6, q117)] (good_cons s117 good_nil) 7 q636 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s637 : nopt 7 q637 = false :=
  dead_of [(6, q117)] (good_cons s117 good_nil) 7 q637 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s638 : nopt 7 q638 = false :=
  dead_of [(6, q118)] (good_cons s118 good_nil) 7 q638 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s639 : nopt 7 q639 = false :=
  dead_of [(6, q118)] (good_cons s118 good_nil) 7 q639 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s640 : nopt 7 q640 = false :=
  dead_of [(6, q118)] (good_cons s118 good_nil) 7 q640 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s641 : nopt 7 q641 = false :=
  dead_of [(6, q118)] (good_cons s118 good_nil) 7 q641 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s642 : nopt 7 q642 = false :=
  dead_of [(6, q118)] (good_cons s118 good_nil) 7 q642 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s643 : nopt 7 q643 = false :=
  dead_of [(6, q118)] (good_cons s118 good_nil) 7 q643 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s644 : nopt 7 q644 = false :=
  dead_of [] good_nil 7 q644 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s645 : nopt 7 q645 = false :=
  dead_of [] good_nil 7 q645 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s646 : nopt 7 q646 = false :=
  dead_of [] good_nil 7 q646 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s647 : nopt 7 q647 = false :=
  dead_of [(6, q119)] (good_cons s119 good_nil) 7 q647 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s648 : nopt 7 q648 = false :=
  dead_of [(6, q119)] (good_cons s119 good_nil) 7 q648 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s649 : nopt 7 q649 = false :=
  dead_of [(6, q119)] (good_cons s119 good_nil) 7 q649 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s650 : nopt 7 q650 = false :=
  dead_of [(6, q119)] (good_cons s119 good_nil) 7 q650 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s651 : nopt 7 q651 = false :=
  dead_of [(6, q119)] (good_cons s119 good_nil) 7 q651 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s652 : nopt 7 q652 = false :=
  dead_of [(6, q119)] (good_cons s119 good_nil) 7 q652 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s653 : nopt 7 q653 = false :=
  dead_of [] good_nil 7 q653 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s654 : nopt 7 q654 = false :=
  dead_of [] good_nil 7 q654 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s655 : nopt 7 q655 = false :=
  dead_of [] good_nil 7 q655 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s656 : nopt 7 q656 = false :=
  dead_of [] good_nil 7 q656 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s657 : nopt 7 q657 = false :=
  dead_of [] good_nil 7 q657 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s658 : nopt 7 q658 = false :=
  dead_of [] good_nil 7 q658 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s659 : nopt 7 q659 = false :=
  dead_of [] good_nil 7 q659 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s660 : nopt 7 q660 = false :=
  dead_of [] good_nil 7 q660 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s661 : nopt 7 q661 = false :=
  dead_of [] good_nil 7 q661 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s662 : nopt 7 q662 = false :=
  dead_of [(6, q120)] (good_cons s120 good_nil) 7 q662 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s663 : nopt 7 q663 = false :=
  dead_of [(6, q120)] (good_cons s120 good_nil) 7 q663 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s664 : nopt 7 q664 = false :=
  dead_of [(6, q120)] (good_cons s120 good_nil) 7 q664 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s665 : nopt 7 q665 = false :=
  dead_of [(6, q120)] (good_cons s120 good_nil) 7 q665 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s666 : nopt 7 q666 = false :=
  dead_of [(6, q120)] (good_cons s120 good_nil) 7 q666 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s667 : nopt 7 q667 = false :=
  dead_of [(6, q120)] (good_cons s120 good_nil) 7 q667 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s668 : nopt 7 q668 = false :=
  dead_of [(6, q121)] (good_cons s121 good_nil) 7 q668 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s669 : nopt 7 q669 = false :=
  dead_of [(6, q121)] (good_cons s121 good_nil) 7 q669 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s670 : nopt 7 q670 = false :=
  dead_of [(6, q121)] (good_cons s121 good_nil) 7 q670 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s671 : nopt 7 q671 = false :=
  dead_of [] good_nil 7 q671 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s672 : nopt 7 q672 = false :=
  dead_of [] good_nil 7 q672 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s673 : nopt 7 q673 = false :=
  dead_of [] good_nil 7 q673 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s674 : nopt 7 q674 = false :=
  dead_of [] good_nil 7 q674 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s675 : nopt 7 q675 = false :=
  dead_of [] good_nil 7 q675 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s676 : nopt 7 q676 = false :=
  dead_of [] good_nil 7 q676 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s677 : nopt 7 q677 = false :=
  dead_of [] good_nil 7 q677 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s678 : nopt 7 q678 = false :=
  dead_of [] good_nil 7 q678 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s679 : nopt 7 q679 = false :=
  dead_of [] good_nil 7 q679 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s680 : nopt 7 q680 = false :=
  dead_of [] good_nil 7 q680 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s681 : nopt 7 q681 = false :=
  dead_of [] good_nil 7 q681 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s682 : nopt 7 q682 = false :=
  dead_of [] good_nil 7 q682 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s683 : nopt 7 q683 = false :=
  dead_of [] good_nil 7 q683 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s684 : nopt 7 q684 = false :=
  dead_of [] good_nil 7 q684 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s685 : nopt 7 q685 = false :=
  dead_of [] good_nil 7 q685 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s686 : nopt 7 q686 = false :=
  dead_of [(6, q122)] (good_cons s122 good_nil) 7 q686 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s687 : nopt 7 q687 = false :=
  dead_of [(6, q122)] (good_cons s122 good_nil) 7 q687 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s688 : nopt 7 q688 = false :=
  dead_of [(6, q122)] (good_cons s122 good_nil) 7 q688 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s689 : nopt 7 q689 = false :=
  dead_of [(6, q122)] (good_cons s122 good_nil) 7 q689 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s690 : nopt 7 q690 = false :=
  dead_of [(6, q122)] (good_cons s122 good_nil) 7 q690 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s691 : nopt 7 q691 = false :=
  dead_of [(6, q122)] (good_cons s122 good_nil) 7 q691 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s692 : nopt 7 q692 = false :=
  dead_of [] good_nil 7 q692 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s693 : nopt 7 q693 = false :=
  dead_of [] good_nil 7 q693 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s694 : nopt 7 q694 = false :=
  dead_of [] good_nil 7 q694 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s695 : nopt 7 q695 = false :=
  dead_of [] good_nil 7 q695 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s696 : nopt 7 q696 = false :=
  dead_of [] good_nil 7 q696 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s697 : nopt 7 q697 = false :=
  dead_of [] good_nil 7 q697 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s698 : nopt 7 q698 = false :=
  dead_of [] good_nil 7 q698 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s699 : nopt 7 q699 = false :=
  dead_of [] good_nil 7 q699 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s700 : nopt 7 q700 = false :=
  dead_of [] good_nil 7 q700 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s701 : nopt 7 q701 = false :=
  dead_of [] good_nil 7 q701 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s702 : nopt 7 q702 = false :=
  dead_of [] good_nil 7 q702 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s703 : nopt 7 q703 = false :=
  dead_of [] good_nil 7 q703 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s704 : nopt 7 q704 = false :=
  dead_of [] good_nil 7 q704 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s705 : nopt 7 q705 = false :=
  dead_of [] good_nil 7 q705 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s706 : nopt 7 q706 = false :=
  dead_of [] good_nil 7 q706 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s707 : nopt 7 q707 = false :=
  dead_of [] good_nil 7 q707 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s708 : nopt 7 q708 = false :=
  dead_of [] good_nil 7 q708 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s709 : nopt 7 q709 = false :=
  dead_of [] good_nil 7 q709 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s710 : nopt 7 q710 = false :=
  dead_of [] good_nil 7 q710 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s711 : nopt 7 q711 = false :=
  dead_of [] good_nil 7 q711 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s712 : nopt 7 q712 = false :=
  dead_of [] good_nil 7 q712 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s713 : nopt 7 q713 = false :=
  dead_of [] good_nil 7 q713 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s714 : nopt 7 q714 = false :=
  dead_of [] good_nil 7 q714 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s715 : nopt 7 q715 = false :=
  dead_of [] good_nil 7 q715 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s716 : nopt 7 q716 = false :=
  dead_of [] good_nil 7 q716 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s717 : nopt 7 q717 = false :=
  dead_of [] good_nil 7 q717 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s718 : nopt 7 q718 = false :=
  dead_of [] good_nil 7 q718 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s719 : nopt 7 q719 = false :=
  dead_of [(6, q124)] (good_cons s124 good_nil) 7 q719 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s720 : nopt 7 q720 = false :=
  dead_of [(6, q125)] (good_cons s125 good_nil) 7 q720 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s721 : nopt 7 q721 = false :=
  dead_of [(6, q126)] (good_cons s126 good_nil) 7 q721 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s722 : nopt 7 q722 = false :=
  dead_of [] good_nil 7 q722 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s723 : nopt 7 q723 = false :=
  dead_of [] good_nil 7 q723 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s724 : nopt 7 q724 = false :=
  dead_of [] good_nil 7 q724 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s725 : nopt 7 q725 = false :=
  dead_of [] good_nil 7 q725 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s726 : nopt 7 q726 = false :=
  dead_of [] good_nil 7 q726 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s727 : nopt 7 q727 = false :=
  dead_of [] good_nil 7 q727 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s728 : nopt 7 q728 = false :=
  dead_of [] good_nil 7 q728 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s729 : nopt 7 q729 = false :=
  dead_of [] good_nil 7 q729 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s730 : nopt 7 q730 = false :=
  dead_of [] good_nil 7 q730 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s731 : nopt 7 q731 = false :=
  dead_of [] good_nil 7 q731 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s732 : nopt 7 q732 = false :=
  dead_of [] good_nil 7 q732 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s733 : nopt 7 q733 = false :=
  dead_of [] good_nil 7 q733 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s734 : nopt 7 q734 = false :=
  dead_of [] good_nil 7 q734 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s735 : nopt 7 q735 = false :=
  dead_of [] good_nil 7 q735 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s736 : nopt 7 q736 = false :=
  dead_of [] good_nil 7 q736 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s737 : nopt 7 q737 = false :=
  dead_of [] good_nil 7 q737 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s738 : nopt 7 q738 = false :=
  dead_of [] good_nil 7 q738 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s739 : nopt 7 q739 = false :=
  dead_of [] good_nil 7 q739 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s740 : nopt 7 q740 = false :=
  dead_of [] good_nil 7 q740 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s741 : nopt 7 q741 = false :=
  dead_of [] good_nil 7 q741 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s742 : nopt 7 q742 = false :=
  dead_of [] good_nil 7 q742 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s743 : nopt 7 q743 = false :=
  dead_of [] good_nil 7 q743 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s744 : nopt 7 q744 = false :=
  dead_of [] good_nil 7 q744 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s745 : nopt 7 q745 = false :=
  dead_of [(6, q123)] (good_cons s123 good_nil) 7 q745 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s746 : nopt 7 q746 = false :=
  dead_of [(6, q123)] (good_cons s123 good_nil) 7 q746 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s747 : nopt 7 q747 = false :=
  dead_of [(6, q123)] (good_cons s123 good_nil) 7 q747 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s748 : nopt 7 q748 = false :=
  dead_of [(6, q123)] (good_cons s123 good_nil) 7 q748 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s749 : nopt 7 q749 = false :=
  dead_of [(6, q123)] (good_cons s123 good_nil) 7 q749 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s750 : nopt 7 q750 = false :=
  dead_of [(6, q123)] (good_cons s123 good_nil) 7 q750 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s751 : nopt 7 q751 = false :=
  dead_of [] good_nil 7 q751 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s752 : nopt 7 q752 = false :=
  dead_of [] good_nil 7 q752 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s753 : nopt 7 q753 = false :=
  dead_of [] good_nil 7 q753 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s754 : nopt 7 q754 = false :=
  dead_of [] good_nil 7 q754 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s755 : nopt 7 q755 = false :=
  dead_of [] good_nil 7 q755 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s756 : nopt 7 q756 = false :=
  dead_of [] good_nil 7 q756 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s757 : nopt 7 q757 = false :=
  dead_of [] good_nil 7 q757 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s758 : nopt 7 q758 = false :=
  dead_of [] good_nil 7 q758 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s759 : nopt 7 q759 = false :=
  dead_of [] good_nil 7 q759 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s760 : nopt 7 q760 = false :=
  dead_of [] good_nil 7 q760 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s761 : nopt 7 q761 = false :=
  dead_of [] good_nil 7 q761 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s762 : nopt 7 q762 = false :=
  dead_of [] good_nil 7 q762 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s763 : nopt 7 q763 = false :=
  dead_of [] good_nil 7 q763 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s764 : nopt 7 q764 = false :=
  dead_of [] good_nil 7 q764 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s765 : nopt 7 q765 = false :=
  dead_of [] good_nil 7 q765 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s766 : nopt 7 q766 = false :=
  dead_of [(6, q124)] (good_cons s124 good_nil) 7 q766 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s767 : nopt 7 q767 = false :=
  dead_of [(6, q125)] (good_cons s125 good_nil) 7 q767 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s768 : nopt 7 q768 = false :=
  dead_of [(6, q126)] (good_cons s126 good_nil) 7 q768 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s769 : nopt 7 q769 = false :=
  dead_of [] good_nil 7 q769 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s770 : nopt 7 q770 = false :=
  dead_of [] good_nil 7 q770 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s771 : nopt 7 q771 = false :=
  dead_of [] good_nil 7 q771 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s772 : nopt 7 q772 = false :=
  dead_of [] good_nil 7 q772 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s773 : nopt 7 q773 = false :=
  dead_of [] good_nil 7 q773 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s774 : nopt 7 q774 = false :=
  dead_of [] good_nil 7 q774 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s775 : nopt 7 q775 = false :=
  dead_of [] good_nil 7 q775 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s776 : nopt 7 q776 = false :=
  dead_of [] good_nil 7 q776 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s777 : nopt 7 q777 = false :=
  dead_of [] good_nil 7 q777 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s778 : nopt 7 q778 = false :=
  dead_of [] good_nil 7 q778 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s779 : nopt 7 q779 = false :=
  dead_of [] good_nil 7 q779 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s780 : nopt 7 q780 = false :=
  dead_of [] good_nil 7 q780 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s781 : nopt 7 q781 = false :=
  dead_of [] good_nil 7 q781 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s782 : nopt 7 q782 = false :=
  dead_of [] good_nil 7 q782 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s783 : nopt 7 q783 = false :=
  dead_of [] good_nil 7 q783 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s784 : nopt 7 q784 = false :=
  dead_of [] good_nil 7 q784 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s785 : nopt 7 q785 = false :=
  dead_of [] good_nil 7 q785 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s786 : nopt 7 q786 = false :=
  dead_of [] good_nil 7 q786 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s787 : nopt 7 q787 = false :=
  dead_of [] good_nil 7 q787 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s788 : nopt 7 q788 = false :=
  dead_of [] good_nil 7 q788 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s789 : nopt 7 q789 = false :=
  dead_of [] good_nil 7 q789 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s790 : nopt 7 q790 = false :=
  dead_of [(6, q124)] (good_cons s124 good_nil) 7 q790 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s791 : nopt 7 q791 = false :=
  dead_of [(6, q125)] (good_cons s125 good_nil) 7 q791 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s792 : nopt 7 q792 = false :=
  dead_of [(6, q126)] (good_cons s126 good_nil) 7 q792 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s793 : nopt 7 q793 = false :=
  dead_of [] good_nil 7 q793 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s794 : nopt 7 q794 = false :=
  dead_of [] good_nil 7 q794 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s795 : nopt 7 q795 = false :=
  dead_of [] good_nil 7 q795 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s796 : nopt 7 q796 = false :=
  dead_of [] good_nil 7 q796 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s797 : nopt 7 q797 = false :=
  dead_of [] good_nil 7 q797 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s798 : nopt 7 q798 = false :=
  dead_of [] good_nil 7 q798 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s799 : nopt 7 q799 = false :=
  dead_of [] good_nil 7 q799 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s800 : nopt 7 q800 = false :=
  dead_of [] good_nil 7 q800 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s801 : nopt 7 q801 = false :=
  dead_of [] good_nil 7 q801 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s802 : nopt 7 q802 = false :=
  dead_of [] good_nil 7 q802 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s803 : nopt 7 q803 = false :=
  dead_of [] good_nil 7 q803 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s804 : nopt 7 q804 = false :=
  dead_of [] good_nil 7 q804 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s805 : nopt 7 q805 = false :=
  dead_of [] good_nil 7 q805 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s806 : nopt 7 q806 = false :=
  dead_of [] good_nil 7 q806 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s807 : nopt 7 q807 = false :=
  dead_of [] good_nil 7 q807 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s808 : nopt 7 q808 = false :=
  dead_of [] good_nil 7 q808 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s809 : nopt 7 q809 = false :=
  dead_of [] good_nil 7 q809 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s810 : nopt 7 q810 = false :=
  dead_of [] good_nil 7 q810 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s811 : nopt 7 q811 = false :=
  dead_of [] good_nil 7 q811 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s812 : nopt 7 q812 = false :=
  dead_of [] good_nil 7 q812 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s813 : nopt 7 q813 = false :=
  dead_of [] good_nil 7 q813 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s814 : nopt 7 q814 = false :=
  dead_of [] good_nil 7 q814 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s815 : nopt 7 q815 = false :=
  dead_of [] good_nil 7 q815 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s816 : nopt 7 q816 = false :=
  dead_of [] good_nil 7 q816 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s817 : nopt 7 q817 = false :=
  dead_of [] good_nil 7 q817 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s818 : nopt 7 q818 = false :=
  dead_of [] good_nil 7 q818 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s819 : nopt 7 q819 = false :=
  dead_of [] good_nil 7 q819 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s820 : nopt 7 q820 = false :=
  dead_of [(6, q124)] (good_cons s124 good_nil) 7 q820 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s821 : nopt 7 q821 = false :=
  dead_of [(6, q125)] (good_cons s125 good_nil) 7 q821 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s822 : nopt 7 q822 = false :=
  dead_of [(6, q126)] (good_cons s126 good_nil) 7 q822 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s823 : nopt 7 q823 = false :=
  dead_of [] good_nil 7 q823 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s824 : nopt 7 q824 = false :=
  dead_of [] good_nil 7 q824 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s825 : nopt 7 q825 = false :=
  dead_of [] good_nil 7 q825 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s826 : nopt 7 q826 = false :=
  dead_of [] good_nil 7 q826 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s827 : nopt 7 q827 = false :=
  dead_of [] good_nil 7 q827 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s828 : nopt 7 q828 = false :=
  dead_of [] good_nil 7 q828 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s829 : nopt 7 q829 = false :=
  dead_of [] good_nil 7 q829 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s830 : nopt 7 q830 = false :=
  dead_of [] good_nil 7 q830 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s831 : nopt 7 q831 = false :=
  dead_of [] good_nil 7 q831 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s832 : nopt 7 q832 = false :=
  dead_of [] good_nil 7 q832 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s833 : nopt 7 q833 = false :=
  dead_of [] good_nil 7 q833 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s834 : nopt 7 q834 = false :=
  dead_of [(6, q124)] (good_cons s124 good_nil) 7 q834 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s835 : nopt 7 q835 = false :=
  dead_of [(6, q125)] (good_cons s125 good_nil) 7 q835 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s836 : nopt 7 q836 = false :=
  dead_of [(6, q126)] (good_cons s126 good_nil) 7 q836 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s837 : nopt 7 q837 = false :=
  dead_of [] good_nil 7 q837 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s838 : nopt 7 q838 = false :=
  dead_of [] good_nil 7 q838 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s839 : nopt 7 q839 = false :=
  dead_of [] good_nil 7 q839 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s840 : nopt 7 q840 = false :=
  dead_of [] good_nil 7 q840 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s841 : nopt 7 q841 = false :=
  dead_of [] good_nil 7 q841 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s842 : nopt 7 q842 = false :=
  dead_of [(6, q124)] (good_cons s124 good_nil) 7 q842 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s843 : nopt 7 q843 = false :=
  dead_of [(6, q125)] (good_cons s125 good_nil) 7 q843 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s844 : nopt 7 q844 = false :=
  dead_of [(6, q126)] (good_cons s126 good_nil) 7 q844 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s845 : nopt 7 q845 = false :=
  dead_of [] good_nil 7 q845 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s846 : nopt 8 q846 = false :=
  dead_of [(7, q130), (7, q131), (7, q134), (7, q137), (7, q141), (7, q144), (7, q148)] (good_cons s130 (good_cons s131 (good_cons s134 (good_cons s137 (good_cons s141 (good_cons s144 (good_cons s148 good_nil))))))) 8 q846 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s847 : nopt 8 q847 = false :=
  dead_of [(7, q130), (7, q132), (7, q135), (7, q138), (7, q142), (7, q145), (7, q149)] (good_cons s130 (good_cons s132 (good_cons s135 (good_cons s138 (good_cons s142 (good_cons s145 (good_cons s149 good_nil))))))) 8 q847 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s848 : nopt 8 q848 = false :=
  dead_of [(7, q130), (7, q133), (7, q136), (7, q139), (7, q143), (7, q146), (7, q150)] (good_cons s130 (good_cons s133 (good_cons s136 (good_cons s139 (good_cons s143 (good_cons s146 (good_cons s150 good_nil))))))) 8 q848 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s849 : nopt 8 q849 = false :=
  dead_of [(7, q131), (7, q132), (7, q133), (7, q140), (7, q147), (7, q151)] (good_cons s131 (good_cons s132 (good_cons s133 (good_cons s140 (good_cons s147 (good_cons s151 good_nil)))))) 8 q849 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s850 : nopt 8 q850 = false :=
  dead_of [(7, q134), (7, q135), (7, q136), (7, q140), (7, q152), (7, q153)] (good_cons s134 (good_cons s135 (good_cons s136 (good_cons s140 (good_cons s152 (good_cons s153 good_nil)))))) 8 q850 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s851 : nopt 8 q851 = false :=
  dead_of [(7, q137), (7, q138), (7, q139), (7, q140), (7, q154), (7, q155)] (good_cons s137 (good_cons s138 (good_cons s139 (good_cons s140 (good_cons s154 (good_cons s155 good_nil)))))) 8 q851 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s852 : nopt 8 q852 = false :=
  dead_of [(7, q141), (7, q142), (7, q143), (7, q147), (7, q152), (7, q154)] (good_cons s141 (good_cons s142 (good_cons s143 (good_cons s147 (good_cons s152 (good_cons s154 good_nil)))))) 8 q852 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s853 : nopt 8 q853 = false :=
  dead_of [(7, q144), (7, q145), (7, q146), (7, q147), (7, q153), (7, q155)] (good_cons s144 (good_cons s145 (good_cons s146 (good_cons s147 (good_cons s153 (good_cons s155 good_nil)))))) 8 q853 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s854 : nopt 8 q854 = false :=
  dead_of [(7, q148), (7, q149), (7, q150), (7, q151), (7, q152), (7, q155)] (good_cons s148 (good_cons s149 (good_cons s150 (good_cons s151 (good_cons s152 (good_cons s155 good_nil)))))) 8 q854 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s855 : nopt 8 q855 = false :=
  dead_of [(7, q156)] (good_cons s156 good_nil) 8 q855 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s856 : nopt 8 q856 = false :=
  dead_of [(7, q156)] (good_cons s156 good_nil) 8 q856 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s857 : nopt 8 q857 = false :=
  dead_of [(7, q156)] (good_cons s156 good_nil) 8 q857 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s858 : nopt 8 q858 = false :=
  dead_of [(7, q156)] (good_cons s156 good_nil) 8 q858 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s859 : nopt 8 q859 = false :=
  dead_of [(7, q156)] (good_cons s156 good_nil) 8 q859 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s860 : nopt 8 q860 = false :=
  dead_of [(7, q156)] (good_cons s156 good_nil) 8 q860 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s861 : nopt 8 q861 = false :=
  dead_of [(7, q156)] (good_cons s156 good_nil) 8 q861 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s862 : nopt 8 q862 = false :=
  dead_of [(6, q0), (6, q1), (6, q2), (6, q3), (6, q4), (6, q5), (7, q130), (7, q156)] (good_cons s0 (good_cons s1 (good_cons s2 (good_cons s3 (good_cons s4 (good_cons s5 (good_cons s130 (good_cons s156 good_nil)))))))) 8 q862 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s863 : nopt 8 q863 = false :=
  dead_of [(7, q156)] (good_cons s156 good_nil) 8 q863 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s864 : nopt 8 q864 = false :=
  dead_of [(6, q7), (6, q8), (6, q10), (6, q11), (6, q13), (6, q14), (6, q16), (6, q23), (6, q24), (6, q25), (6, q28), (6, q38), (6, q40), (6, q47), (6, q48), (6, q49), (6, q52), (6, q62), (6, q66), (6, q117), (6, q118), (6, q119), (6, q120), (6, q121), (6, q122), (6, q123), (7, q127), (7, q128), (7, q129), (7, q130), (7, q157), (7, q158), (7, q159), (7, q160), (7, q161), (7, q162), (7, q163), (7, q170), (7, q174), (7, q175), (7, q176), (7, q177), (7, q178), (7, q185), (7, q198), (7, q199), (7, q200), (7, q207), (7, q217), (7, q224), (7, q225), (7, q226), (7, q227), (7, q234), (7, q250), (7, q291), (7, q332), (7, q353), (7, q354), (7, q355), (7, q356), (7, q363), (7, q379), (7, q420), (7, q481)] (good_cons s7 (good_cons s8 (good_cons s10 (good_cons s11 (good_cons s13 (good_cons s14 (good_cons s16 (good_cons s23 (good_cons s24 (good_cons s25 (good_cons s28 (good_cons s38 (good_cons s40 (good_cons s47 (good_cons s48 (good_cons s49 (good_cons s52 (good_cons s62 (good_cons s66 (good_cons s117 (good_cons s118 (good_cons s119 (good_cons s120 (good_cons s121 (good_cons s122 (good_cons s123 (good_cons s127 (good_cons s128 (good_cons s129 (good_cons s130 (good_cons s157 (good_cons s158 (good_cons s159 (good_cons s160 (good_cons s161 (good_cons s162 (good_cons s163 (good_cons s170 (good_cons s174 (good_cons s175 (good_cons s176 (good_cons s177 (good_cons s178 (good_cons s185 (good_cons s198 (good_cons s199 (good_cons s200 (good_cons s207 (good_cons s217 (good_cons s224 (good_cons s225 (good_cons s226 (good_cons s227 (good_cons s234 (good_cons s250 (good_cons s291 (good_cons s332 (good_cons s353 (good_cons s354 (good_cons s355 (good_cons s356 (good_cons s363 (good_cons s379 (good_cons s420 (good_cons s481 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 8 q864 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s865 : nopt 8 q865 = false :=
  dead_of [(7, q157)] (good_cons s157 good_nil) 8 q865 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s866 : nopt 8 q866 = false :=
  dead_of [(7, q157)] (good_cons s157 good_nil) 8 q866 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s867 : nopt 8 q867 = false :=
  dead_of [(7, q157)] (good_cons s157 good_nil) 8 q867 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s868 : nopt 8 q868 = false :=
  dead_of [(7, q159)] (good_cons s159 good_nil) 8 q868 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s869 : nopt 8 q869 = false :=
  dead_of [(7, q159)] (good_cons s159 good_nil) 8 q869 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s870 : nopt 8 q870 = false :=
  dead_of [(7, q159)] (good_cons s159 good_nil) 8 q870 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s871 : nopt 8 q871 = false :=
  dead_of [(7, q160)] (good_cons s160 good_nil) 8 q871 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s872 : nopt 8 q872 = false :=
  dead_of [(7, q160)] (good_cons s160 good_nil) 8 q872 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s873 : nopt 8 q873 = false :=
  dead_of [(7, q160)] (good_cons s160 good_nil) 8 q873 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s874 : nopt 8 q874 = false :=
  dead_of [(7, q161)] (good_cons s161 good_nil) 8 q874 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s875 : nopt 8 q875 = false :=
  dead_of [(7, q161)] (good_cons s161 good_nil) 8 q875 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s876 : nopt 8 q876 = false :=
  dead_of [(7, q161)] (good_cons s161 good_nil) 8 q876 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s877 : nopt 8 q877 = false :=
  dead_of [(7, q162)] (good_cons s162 good_nil) 8 q877 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s878 : nopt 8 q878 = false :=
  dead_of [(7, q162)] (good_cons s162 good_nil) 8 q878 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s879 : nopt 8 q879 = false :=
  dead_of [(7, q162)] (good_cons s162 good_nil) 8 q879 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s880 : nopt 8 q880 = false :=
  dead_of [(7, q164), (7, q166), (7, q168), (7, q257), (7, q386), (7, q488), (7, q644)] (good_cons s164 (good_cons s166 (good_cons s168 (good_cons s257 (good_cons s386 (good_cons s488 (good_cons s644 good_nil))))))) 8 q880 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s881 : nopt 8 q881 = false :=
  dead_of [(7, q164), (7, q167), (7, q169), (7, q258), (7, q387), (7, q489), (7, q645)] (good_cons s164 (good_cons s167 (good_cons s169 (good_cons s258 (good_cons s387 (good_cons s489 (good_cons s645 good_nil))))))) 8 q881 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s882 : nopt 8 q882 = false :=
  dead_of [(7, q164), (7, q165), (7, q170), (7, q171), (7, q192), (7, q259), (7, q388), (7, q490)] (good_cons s164 (good_cons s165 (good_cons s170 (good_cons s171 (good_cons s192 (good_cons s259 (good_cons s388 (good_cons s490 good_nil)))))))) 8 q882 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s883 : nopt 8 q883 = false :=
  dead_of [(7, q165), (7, q166), (7, q169), (7, q260), (7, q389), (7, q491), (7, q646)] (good_cons s165 (good_cons s166 (good_cons s169 (good_cons s260 (good_cons s389 (good_cons s491 (good_cons s646 good_nil))))))) 8 q883 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s884 : nopt 8 q884 = false :=
  dead_of [(7, q166), (7, q167), (7, q170), (7, q172), (7, q193), (7, q261), (7, q390), (7, q492)] (good_cons s166 (good_cons s167 (good_cons s170 (good_cons s172 (good_cons s193 (good_cons s261 (good_cons s390 (good_cons s492 good_nil)))))))) 8 q884 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s885 : nopt 8 q885 = false :=
  dead_of [(7, q168), (7, q169), (7, q170), (7, q173), (7, q194), (7, q262), (7, q391), (7, q493)] (good_cons s168 (good_cons s169 (good_cons s170 (good_cons s173 (good_cons s194 (good_cons s262 (good_cons s391 (good_cons s493 good_nil)))))))) 8 q885 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s886 : nopt 8 q886 = false :=
  dead_of [(7, q267), (7, q396), (7, q498)] (good_cons s267 (good_cons s396 (good_cons s498 good_nil))) 8 q886 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s887 : nopt 8 q887 = false :=
  dead_of [(7, q175)] (good_cons s175 good_nil) 8 q887 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s888 : nopt 8 q888 = false :=
  dead_of [(7, q175)] (good_cons s175 good_nil) 8 q888 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s889 : nopt 8 q889 = false :=
  dead_of [(7, q175)] (good_cons s175 good_nil) 8 q889 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s890 : nopt 8 q890 = false :=
  dead_of [(7, q176)] (good_cons s176 good_nil) 8 q890 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s891 : nopt 8 q891 = false :=
  dead_of [(7, q176)] (good_cons s176 good_nil) 8 q891 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s892 : nopt 8 q892 = false :=
  dead_of [(7, q176)] (good_cons s176 good_nil) 8 q892 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s893 : nopt 8 q893 = false :=
  dead_of [(7, q177)] (good_cons s177 good_nil) 8 q893 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s894 : nopt 8 q894 = false :=
  dead_of [(7, q177)] (good_cons s177 good_nil) 8 q894 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s895 : nopt 8 q895 = false :=
  dead_of [(7, q177)] (good_cons s177 good_nil) 8 q895 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s896 : nopt 8 q896 = false :=
  dead_of [(7, q178)] (good_cons s178 good_nil) 8 q896 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s897 : nopt 8 q897 = false :=
  dead_of [(7, q178)] (good_cons s178 good_nil) 8 q897 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s898 : nopt 8 q898 = false :=
  dead_of [(7, q178)] (good_cons s178 good_nil) 8 q898 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s899 : nopt 8 q899 = false :=
  dead_of [] good_nil 8 q899 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s900 : nopt 8 q900 = false :=
  dead_of [] good_nil 8 q900 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s901 : nopt 8 q901 = false :=
  dead_of [] good_nil 8 q901 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s902 : nopt 8 q902 = false :=
  dead_of [(7, q179), (7, q180), (7, q185), (7, q186), (7, q189), (7, q195), (7, q218), (7, q271), (7, q303), (7, q333), (7, q400), (7, q432), (7, q501)] (good_cons s179 (good_cons s180 (good_cons s185 (good_cons s186 (good_cons s189 (good_cons s195 (good_cons s218 (good_cons s271 (good_cons s303 (good_cons s333 (good_cons s400 (good_cons s432 (good_cons s501 good_nil))))))))))))) 8 q902 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s903 : nopt 8 q903 = false :=
  dead_of [(7, q181), (7, q182), (7, q185), (7, q187), (7, q190), (7, q196), (7, q219), (7, q273), (7, q305), (7, q334), (7, q402), (7, q434), (7, q503)] (good_cons s181 (good_cons s182 (good_cons s185 (good_cons s187 (good_cons s190 (good_cons s196 (good_cons s219 (good_cons s273 (good_cons s305 (good_cons s334 (good_cons s402 (good_cons s434 (good_cons s503 good_nil))))))))))))) 8 q903 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s904 : nopt 8 q904 = false :=
  dead_of [(7, q183), (7, q184), (7, q185), (7, q188), (7, q191), (7, q197), (7, q220), (7, q274), (7, q306), (7, q335), (7, q403), (7, q435), (7, q504)] (good_cons s183 (good_cons s184 (good_cons s185 (good_cons s188 (good_cons s191 (good_cons s197 (good_cons s220 (good_cons s274 (good_cons s306 (good_cons s335 (good_cons s403 (good_cons s435 (good_cons s504 good_nil))))))))))))) 8 q904 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s905 : nopt 8 q905 = false :=
  dead_of [] good_nil 8 q905 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s906 : nopt 8 q906 = false :=
  dead_of [(7, q397)] (good_cons s397 good_nil) 8 q906 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s907 : nopt 8 q907 = false :=
  dead_of [(7, q268)] (good_cons s268 good_nil) 8 q907 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s908 : nopt 8 q908 = false :=
  dead_of [] good_nil 8 q908 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s909 : nopt 8 q909 = false :=
  dead_of [] good_nil 8 q909 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s910 : nopt 8 q910 = false :=
  dead_of [(7, q192), (7, q193), (7, q194), (7, q283), (7, q412), (7, q510), (7, q671)] (good_cons s192 (good_cons s193 (good_cons s194 (good_cons s283 (good_cons s412 (good_cons s510 (good_cons s671 good_nil))))))) 8 q910 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s911 : nopt 8 q911 = false :=
  dead_of [(7, q198)] (good_cons s198 good_nil) 8 q911 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s912 : nopt 8 q912 = false :=
  dead_of [(7, q198)] (good_cons s198 good_nil) 8 q912 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s913 : nopt 8 q913 = false :=
  dead_of [(7, q198)] (good_cons s198 good_nil) 8 q913 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s914 : nopt 8 q914 = false :=
  dead_of [(7, q199)] (good_cons s199 good_nil) 8 q914 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s915 : nopt 8 q915 = false :=
  dead_of [(7, q199)] (good_cons s199 good_nil) 8 q915 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s916 : nopt 8 q916 = false :=
  dead_of [(7, q199)] (good_cons s199 good_nil) 8 q916 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s917 : nopt 8 q917 = false :=
  dead_of [(7, q200)] (good_cons s200 good_nil) 8 q917 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s918 : nopt 8 q918 = false :=
  dead_of [(7, q200)] (good_cons s200 good_nil) 8 q918 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s919 : nopt 8 q919 = false :=
  dead_of [(7, q200)] (good_cons s200 good_nil) 8 q919 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s920 : nopt 8 q920 = false :=
  dead_of [(6, q0), (7, q131)] (good_cons s0 (good_cons s131 good_nil)) 8 q920 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s921 : nopt 8 q921 = false :=
  dead_of [(6, q0), (7, q131), (7, q201), (7, q202), (7, q207), (7, q208), (7, q211), (7, q214), (7, q221), (7, q315), (7, q325), (7, q336), (7, q444), (7, q454), (7, q514)] (good_cons s0 (good_cons s131 (good_cons s201 (good_cons s202 (good_cons s207 (good_cons s208 (good_cons s211 (good_cons s214 (good_cons s221 (good_cons s315 (good_cons s325 (good_cons s336 (good_cons s444 (good_cons s454 (good_cons s514 good_nil))))))))))))))) 8 q921 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s922 : nopt 8 q922 = false :=
  dead_of [(6, q0), (7, q132)] (good_cons s0 (good_cons s132 good_nil)) 8 q922 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s923 : nopt 8 q923 = false :=
  dead_of [(6, q0), (7, q132), (7, q203), (7, q204), (7, q207), (7, q209), (7, q212), (7, q215), (7, q222), (7, q317), (7, q327), (7, q337), (7, q446), (7, q456), (7, q516)] (good_cons s0 (good_cons s132 (good_cons s203 (good_cons s204 (good_cons s207 (good_cons s209 (good_cons s212 (good_cons s215 (good_cons s222 (good_cons s317 (good_cons s327 (good_cons s337 (good_cons s446 (good_cons s456 (good_cons s516 good_nil))))))))))))))) 8 q923 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s924 : nopt 8 q924 = false :=
  dead_of [(6, q0), (7, q133), (7, q205), (7, q206), (7, q207), (7, q210), (7, q213), (7, q216), (7, q223), (7, q318), (7, q328), (7, q338), (7, q447), (7, q457), (7, q517)] (good_cons s0 (good_cons s133 (good_cons s205 (good_cons s206 (good_cons s207 (good_cons s210 (good_cons s213 (good_cons s216 (good_cons s223 (good_cons s318 (good_cons s328 (good_cons s338 (good_cons s447 (good_cons s457 (good_cons s517 good_nil))))))))))))))) 8 q924 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s925 : nopt 8 q925 = false :=
  dead_of [] good_nil 8 q925 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s926 : nopt 8 q926 = false :=
  dead_of [] good_nil 8 q926 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s927 : nopt 8 q927 = false :=
  dead_of [(7, q451)] (good_cons s451 good_nil) 8 q927 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s928 : nopt 8 q928 = false :=
  dead_of [(7, q322)] (good_cons s322 good_nil) 8 q928 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s929 : nopt 8 q929 = false :=
  dead_of [(7, q267), (7, q467), (7, q524)] (good_cons s267 (good_cons s467 (good_cons s524 good_nil))) 8 q929 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s930 : nopt 8 q930 = false :=
  dead_of [(7, q224)] (good_cons s224 good_nil) 8 q930 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s931 : nopt 8 q931 = false :=
  dead_of [(7, q224)] (good_cons s224 good_nil) 8 q931 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s932 : nopt 8 q932 = false :=
  dead_of [(7, q224)] (good_cons s224 good_nil) 8 q932 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s933 : nopt 8 q933 = false :=
  dead_of [(7, q225)] (good_cons s225 good_nil) 8 q933 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s934 : nopt 8 q934 = false :=
  dead_of [(7, q225)] (good_cons s225 good_nil) 8 q934 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s935 : nopt 8 q935 = false :=
  dead_of [(7, q225)] (good_cons s225 good_nil) 8 q935 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s936 : nopt 8 q936 = false :=
  dead_of [] good_nil 8 q936 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s937 : nopt 8 q937 = false :=
  dead_of [(7, q226)] (good_cons s226 good_nil) 8 q937 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s938 : nopt 8 q938 = false :=
  dead_of [(7, q226)] (good_cons s226 good_nil) 8 q938 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s939 : nopt 8 q939 = false :=
  dead_of [(7, q226)] (good_cons s226 good_nil) 8 q939 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s940 : nopt 8 q940 = false :=
  dead_of [(7, q227)] (good_cons s227 good_nil) 8 q940 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s941 : nopt 8 q941 = false :=
  dead_of [(7, q227)] (good_cons s227 good_nil) 8 q941 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s942 : nopt 8 q942 = false :=
  dead_of [(7, q227)] (good_cons s227 good_nil) 8 q942 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s943 : nopt 8 q943 = false :=
  dead_of [] good_nil 8 q943 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s944 : nopt 8 q944 = false :=
  dead_of [] good_nil 8 q944 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s945 : nopt 8 q945 = false :=
  dead_of [] good_nil 8 q945 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s946 : nopt 8 q946 = false :=
  dead_of [(7, q228), (7, q229), (7, q234), (7, q235), (7, q238), (7, q241), (7, q271), (7, q277), (7, q315), (7, q339), (7, q530), (7, q539), (7, q576)] (good_cons s228 (good_cons s229 (good_cons s234 (good_cons s235 (good_cons s238 (good_cons s241 (good_cons s271 (good_cons s277 (good_cons s315 (good_cons s339 (good_cons s530 (good_cons s539 (good_cons s576 good_nil))))))))))))) 8 q946 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s947 : nopt 8 q947 = false :=
  dead_of [(7, q230), (7, q231), (7, q234), (7, q236), (7, q239), (7, q242), (7, q273), (7, q278), (7, q317), (7, q340), (7, q532), (7, q541), (7, q578)] (good_cons s230 (good_cons s231 (good_cons s234 (good_cons s236 (good_cons s239 (good_cons s242 (good_cons s273 (good_cons s278 (good_cons s317 (good_cons s340 (good_cons s532 (good_cons s541 (good_cons s578 good_nil))))))))))))) 8 q947 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s948 : nopt 8 q948 = false :=
  dead_of [(7, q232), (7, q233), (7, q234), (7, q237), (7, q240), (7, q243), (7, q274), (7, q279), (7, q318), (7, q341), (7, q533), (7, q542), (7, q579)] (good_cons s232 (good_cons s233 (good_cons s234 (good_cons s237 (good_cons s240 (good_cons s243 (good_cons s274 (good_cons s279 (good_cons s318 (good_cons s341 (good_cons s533 (good_cons s542 (good_cons s579 good_nil))))))))))))) 8 q948 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s949 : nopt 8 q949 = false :=
  dead_of [] good_nil 8 q949 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s950 : nopt 8 q950 = false :=
  dead_of [(7, q527)] (good_cons s527 good_nil) 8 q950 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s951 : nopt 8 q951 = false :=
  dead_of [(7, q268)] (good_cons s268 good_nil) 8 q951 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s952 : nopt 8 q952 = false :=
  dead_of [] good_nil 8 q952 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s953 : nopt 8 q953 = false :=
  dead_of [] good_nil 8 q953 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s954 : nopt 8 q954 = false :=
  dead_of [] good_nil 8 q954 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s955 : nopt 8 q955 = false :=
  dead_of [] good_nil 8 q955 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s956 : nopt 8 q956 = false :=
  dead_of [] good_nil 8 q956 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s957 : nopt 8 q957 = false :=
  dead_of [] good_nil 8 q957 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s958 : nopt 8 q958 = false :=
  dead_of [(6, q1), (7, q134), (7, q558)] (good_cons s1 (good_cons s134 (good_cons s558 good_nil))) 8 q958 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s959 : nopt 8 q959 = false :=
  dead_of [(6, q1), (7, q134), (7, q244), (7, q245), (7, q250), (7, q251), (7, q254), (7, q259), (7, q264), (7, q271), (7, q280), (7, q325), (7, q342), (7, q548), (7, q559), (7, q585)] (good_cons s1 (good_cons s134 (good_cons s244 (good_cons s245 (good_cons s250 (good_cons s251 (good_cons s254 (good_cons s259 (good_cons s264 (good_cons s271 (good_cons s280 (good_cons s325 (good_cons s342 (good_cons s548 (good_cons s559 (good_cons s585 good_nil)))))))))))))))) 8 q959 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s960 : nopt 8 q960 = false :=
  dead_of [] good_nil 8 q960 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s961 : nopt 8 q961 = false :=
  dead_of [(6, q1), (7, q135), (7, q561)] (good_cons s1 (good_cons s135 (good_cons s561 good_nil))) 8 q961 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s962 : nopt 8 q962 = false :=
  dead_of [(6, q1), (7, q135), (7, q246), (7, q247), (7, q250), (7, q252), (7, q255), (7, q261), (7, q265), (7, q273), (7, q281), (7, q327), (7, q343), (7, q550), (7, q562), (7, q587)] (good_cons s1 (good_cons s135 (good_cons s246 (good_cons s247 (good_cons s250 (good_cons s252 (good_cons s255 (good_cons s261 (good_cons s265 (good_cons s273 (good_cons s281 (good_cons s327 (good_cons s343 (good_cons s550 (good_cons s562 (good_cons s587 good_nil)))))))))))))))) 8 q962 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s963 : nopt 8 q963 = false :=
  dead_of [(6, q1), (7, q136), (7, q248), (7, q249), (7, q250), (7, q253), (7, q256), (7, q262), (7, q266), (7, q274), (7, q282), (7, q328), (7, q344), (7, q551), (7, q563), (7, q588)] (good_cons s1 (good_cons s136 (good_cons s248 (good_cons s249 (good_cons s250 (good_cons s253 (good_cons s256 (good_cons s262 (good_cons s266 (good_cons s274 (good_cons s282 (good_cons s328 (good_cons s344 (good_cons s551 (good_cons s563 (good_cons s588 good_nil)))))))))))))))) 8 q963 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s964 : nopt 8 q964 = false :=
  dead_of [] good_nil 8 q964 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s965 : nopt 8 q965 = false :=
  dead_of [] good_nil 8 q965 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s966 : nopt 8 q966 = false :=
  dead_of [(7, q322), (7, q568)] (good_cons s322 (good_cons s568 good_nil)) 8 q966 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s967 : nopt 8 q967 = false :=
  dead_of [(7, q555)] (good_cons s555 good_nil) 8 q967 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s968 : nopt 8 q968 = false :=
  dead_of [] good_nil 8 q968 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s969 : nopt 8 q969 = false :=
  dead_of [] good_nil 8 q969 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s970 : nopt 8 q970 = false :=
  dead_of [(7, q268)] (good_cons s268 good_nil) 8 q970 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s971 : nopt 8 q971 = false :=
  dead_of [] good_nil 8 q971 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s972 : nopt 8 q972 = false :=
  dead_of [(7, q269), (7, q270), (7, q271), (7, q272), (7, q273), (7, q274), (7, q275), (7, q276), (7, q284), (7, q346), (7, q569), (7, q592)] (good_cons s269 (good_cons s270 (good_cons s271 (good_cons s272 (good_cons s273 (good_cons s274 (good_cons s275 (good_cons s276 (good_cons s284 (good_cons s346 (good_cons s569 (good_cons s592 good_nil)))))))))))) 8 q972 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s973 : nopt 8 q973 = false :=
  dead_of [] good_nil 8 q973 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s974 : nopt 8 q974 = false :=
  dead_of [(6, q2), (7, q137)] (good_cons s2 (good_cons s137 good_nil)) 8 q974 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s975 : nopt 8 q975 = false :=
  dead_of [(6, q2), (7, q137), (7, q285), (7, q286), (7, q291), (7, q292), (7, q295), (7, q298), (7, q303), (7, q309), (7, q325), (7, q347), (7, q597), (7, q606), (7, q619)] (good_cons s2 (good_cons s137 (good_cons s285 (good_cons s286 (good_cons s291 (good_cons s292 (good_cons s295 (good_cons s298 (good_cons s303 (good_cons s309 (good_cons s325 (good_cons s347 (good_cons s597 (good_cons s606 (good_cons s619 good_nil))))))))))))))) 8 q975 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s976 : nopt 8 q976 = false :=
  dead_of [(6, q2), (7, q138)] (good_cons s2 (good_cons s138 good_nil)) 8 q976 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s977 : nopt 8 q977 = false :=
  dead_of [(6, q2), (7, q138), (7, q287), (7, q288), (7, q291), (7, q293), (7, q296), (7, q299), (7, q305), (7, q310), (7, q327), (7, q348), (7, q599), (7, q608), (7, q621)] (good_cons s2 (good_cons s138 (good_cons s287 (good_cons s288 (good_cons s291 (good_cons s293 (good_cons s296 (good_cons s299 (good_cons s305 (good_cons s310 (good_cons s327 (good_cons s348 (good_cons s599 (good_cons s608 (good_cons s621 good_nil))))))))))))))) 8 q977 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s978 : nopt 8 q978 = false :=
  dead_of [(6, q2), (7, q139), (7, q289), (7, q290), (7, q291), (7, q294), (7, q297), (7, q300), (7, q306), (7, q311), (7, q328), (7, q349), (7, q600), (7, q609), (7, q622)] (good_cons s2 (good_cons s139 (good_cons s289 (good_cons s290 (good_cons s291 (good_cons s294 (good_cons s297 (good_cons s300 (good_cons s306 (good_cons s311 (good_cons s328 (good_cons s349 (good_cons s600 (good_cons s609 (good_cons s622 good_nil))))))))))))))) 8 q978 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s979 : nopt 8 q979 = false :=
  dead_of [] good_nil 8 q979 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s980 : nopt 8 q980 = false :=
  dead_of [] good_nil 8 q980 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s981 : nopt 8 q981 = false :=
  dead_of [(7, q322)] (good_cons s322 good_nil) 8 q981 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s982 : nopt 8 q982 = false :=
  dead_of [] good_nil 8 q982 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s983 : nopt 8 q983 = false :=
  dead_of [(7, q301), (7, q302), (7, q303), (7, q304), (7, q305), (7, q306), (7, q307), (7, q308), (7, q312), (7, q350), (7, q613), (7, q626)] (good_cons s301 (good_cons s302 (good_cons s303 (good_cons s304 (good_cons s305 (good_cons s306 (good_cons s307 (good_cons s308 (good_cons s312 (good_cons s350 (good_cons s613 (good_cons s626 good_nil)))))))))))) 8 q983 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s984 : nopt 8 q984 = false :=
  dead_of [(7, q616)] (good_cons s616 good_nil) 8 q984 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s985 : nopt 8 q985 = false :=
  dead_of [(7, q322)] (good_cons s322 good_nil) 8 q985 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s986 : nopt 8 q986 = false :=
  dead_of [] good_nil 8 q986 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s987 : nopt 8 q987 = false :=
  dead_of [(7, q313), (7, q314), (7, q315), (7, q316), (7, q317), (7, q318), (7, q319), (7, q320), (7, q321), (7, q351), (7, q628), (7, q629)] (good_cons s313 (good_cons s314 (good_cons s315 (good_cons s316 (good_cons s317 (good_cons s318 (good_cons s319 (good_cons s320 (good_cons s321 (good_cons s351 (good_cons s628 (good_cons s629 good_nil)))))))))))) 8 q987 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s988 : nopt 8 q988 = false :=
  dead_of [(7, q140), (7, q323), (7, q324), (7, q325), (7, q326), (7, q327), (7, q328), (7, q329), (7, q330), (7, q331), (7, q352), (7, q630), (7, q631)] (good_cons s140 (good_cons s323 (good_cons s324 (good_cons s325 (good_cons s326 (good_cons s327 (good_cons s328 (good_cons s329 (good_cons s330 (good_cons s331 (good_cons s352 (good_cons s630 (good_cons s631 good_nil))))))))))))) 8 q988 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s989 : nopt 8 q989 = false :=
  dead_of [(7, q345), (7, q396), (7, q524)] (good_cons s345 (good_cons s396 (good_cons s524 good_nil))) 8 q989 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s990 : nopt 8 q990 = false :=
  dead_of [(7, q353)] (good_cons s353 good_nil) 8 q990 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s991 : nopt 8 q991 = false :=
  dead_of [(7, q353)] (good_cons s353 good_nil) 8 q991 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s992 : nopt 8 q992 = false :=
  dead_of [(7, q353)] (good_cons s353 good_nil) 8 q992 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s993 : nopt 8 q993 = false :=
  dead_of [(7, q354)] (good_cons s354 good_nil) 8 q993 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s994 : nopt 8 q994 = false :=
  dead_of [(7, q354)] (good_cons s354 good_nil) 8 q994 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s995 : nopt 8 q995 = false :=
  dead_of [(7, q354)] (good_cons s354 good_nil) 8 q995 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s996 : nopt 8 q996 = false :=
  dead_of [] good_nil 8 q996 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s997 : nopt 8 q997 = false :=
  dead_of [(7, q355)] (good_cons s355 good_nil) 8 q997 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s998 : nopt 8 q998 = false :=
  dead_of [(7, q355)] (good_cons s355 good_nil) 8 q998 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s999 : nopt 8 q999 = false :=
  dead_of [(7, q355)] (good_cons s355 good_nil) 8 q999 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1000 : nopt 8 q1000 = false :=
  dead_of [(7, q356)] (good_cons s356 good_nil) 8 q1000 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1001 : nopt 8 q1001 = false :=
  dead_of [(7, q356)] (good_cons s356 good_nil) 8 q1001 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1002 : nopt 8 q1002 = false :=
  dead_of [(7, q356)] (good_cons s356 good_nil) 8 q1002 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1003 : nopt 8 q1003 = false :=
  dead_of [] good_nil 8 q1003 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1004 : nopt 8 q1004 = false :=
  dead_of [] good_nil 8 q1004 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1005 : nopt 8 q1005 = false :=
  dead_of [] good_nil 8 q1005 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1006 : nopt 8 q1006 = false :=
  dead_of [(7, q357), (7, q358), (7, q363), (7, q364), (7, q367), (7, q370), (7, q400), (7, q406), (7, q444), (7, q461), (7, q530), (7, q548), (7, q597)] (good_cons s357 (good_cons s358 (good_cons s363 (good_cons s364 (good_cons s367 (good_cons s370 (good_cons s400 (good_cons s406 (good_cons s444 (good_cons s461 (good_cons s530 (good_cons s548 (good_cons s597 good_nil))))))))))))) 8 q1006 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1007 : nopt 8 q1007 = false :=
  dead_of [(7, q359), (7, q360), (7, q363), (7, q365), (7, q368), (7, q371), (7, q402), (7, q407), (7, q446), (7, q462), (7, q532), (7, q550), (7, q599)] (good_cons s359 (good_cons s360 (good_cons s363 (good_cons s365 (good_cons s368 (good_cons s371 (good_cons s402 (good_cons s407 (good_cons s446 (good_cons s462 (good_cons s532 (good_cons s550 (good_cons s599 good_nil))))))))))))) 8 q1007 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1008 : nopt 8 q1008 = false :=
  dead_of [(7, q361), (7, q362), (7, q363), (7, q366), (7, q369), (7, q372), (7, q403), (7, q408), (7, q447), (7, q463), (7, q533), (7, q551), (7, q600)] (good_cons s361 (good_cons s362 (good_cons s363 (good_cons s366 (good_cons s369 (good_cons s372 (good_cons s403 (good_cons s408 (good_cons s447 (good_cons s463 (good_cons s533 (good_cons s551 (good_cons s600 good_nil))))))))))))) 8 q1008 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1009 : nopt 8 q1009 = false :=
  dead_of [] good_nil 8 q1009 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1010 : nopt 8 q1010 = false :=
  dead_of [(7, q527)] (good_cons s527 good_nil) 8 q1010 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1011 : nopt 8 q1011 = false :=
  dead_of [(7, q397)] (good_cons s397 good_nil) 8 q1011 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1012 : nopt 8 q1012 = false :=
  dead_of [] good_nil 8 q1012 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1013 : nopt 8 q1013 = false :=
  dead_of [] good_nil 8 q1013 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1014 : nopt 8 q1014 = false :=
  dead_of [] good_nil 8 q1014 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1015 : nopt 8 q1015 = false :=
  dead_of [] good_nil 8 q1015 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1016 : nopt 8 q1016 = false :=
  dead_of [] good_nil 8 q1016 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1017 : nopt 8 q1017 = false :=
  dead_of [(6, q3), (7, q141), (7, q558)] (good_cons s3 (good_cons s141 (good_cons s558 good_nil))) 8 q1017 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1018 : nopt 8 q1018 = false :=
  dead_of [(6, q3), (7, q141), (7, q373), (7, q374), (7, q379), (7, q380), (7, q383), (7, q388), (7, q393), (7, q400), (7, q409), (7, q454), (7, q464), (7, q539), (7, q559), (7, q606)] (good_cons s3 (good_cons s141 (good_cons s373 (good_cons s374 (good_cons s379 (good_cons s380 (good_cons s383 (good_cons s388 (good_cons s393 (good_cons s400 (good_cons s409 (good_cons s454 (good_cons s464 (good_cons s539 (good_cons s559 (good_cons s606 good_nil)))))))))))))))) 8 q1018 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1019 : nopt 8 q1019 = false :=
  dead_of [] good_nil 8 q1019 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1020 : nopt 8 q1020 = false :=
  dead_of [(6, q3), (7, q142), (7, q561)] (good_cons s3 (good_cons s142 (good_cons s561 good_nil))) 8 q1020 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1021 : nopt 8 q1021 = false :=
  dead_of [(6, q3), (7, q142), (7, q375), (7, q376), (7, q379), (7, q381), (7, q384), (7, q390), (7, q394), (7, q402), (7, q410), (7, q456), (7, q465), (7, q541), (7, q562), (7, q608)] (good_cons s3 (good_cons s142 (good_cons s375 (good_cons s376 (good_cons s379 (good_cons s381 (good_cons s384 (good_cons s390 (good_cons s394 (good_cons s402 (good_cons s410 (good_cons s456 (good_cons s465 (good_cons s541 (good_cons s562 (good_cons s608 good_nil)))))))))))))))) 8 q1021 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1022 : nopt 8 q1022 = false :=
  dead_of [(6, q3), (7, q143), (7, q377), (7, q378), (7, q379), (7, q382), (7, q385), (7, q391), (7, q395), (7, q403), (7, q411), (7, q457), (7, q466), (7, q542), (7, q563), (7, q609)] (good_cons s3 (good_cons s143 (good_cons s377 (good_cons s378 (good_cons s379 (good_cons s382 (good_cons s385 (good_cons s391 (good_cons s395 (good_cons s403 (good_cons s411 (good_cons s457 (good_cons s466 (good_cons s542 (good_cons s563 (good_cons s609 good_nil)))))))))))))))) 8 q1022 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1023 : nopt 8 q1023 = false :=
  dead_of [] good_nil 8 q1023 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1024 : nopt 8 q1024 = false :=
  dead_of [] good_nil 8 q1024 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1025 : nopt 8 q1025 = false :=
  dead_of [] good_nil 8 q1025 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1026 : nopt 8 q1026 = false :=
  dead_of [(7, q451), (7, q568)] (good_cons s451 (good_cons s568 good_nil)) 8 q1026 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1027 : nopt 8 q1027 = false :=
  dead_of [(7, q555)] (good_cons s555 good_nil) 8 q1027 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1028 : nopt 8 q1028 = false :=
  dead_of [] good_nil 8 q1028 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1029 : nopt 8 q1029 = false :=
  dead_of [] good_nil 8 q1029 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1030 : nopt 8 q1030 = false :=
  dead_of [(7, q397)] (good_cons s397 good_nil) 8 q1030 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1031 : nopt 8 q1031 = false :=
  dead_of [] good_nil 8 q1031 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1032 : nopt 8 q1032 = false :=
  dead_of [(7, q398), (7, q399), (7, q400), (7, q401), (7, q402), (7, q403), (7, q404), (7, q405), (7, q413), (7, q468), (7, q569), (7, q613)] (good_cons s398 (good_cons s399 (good_cons s400 (good_cons s401 (good_cons s402 (good_cons s403 (good_cons s404 (good_cons s405 (good_cons s413 (good_cons s468 (good_cons s569 (good_cons s613 good_nil)))))))))))) 8 q1032 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1033 : nopt 8 q1033 = false :=
  dead_of [] good_nil 8 q1033 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1034 : nopt 8 q1034 = false :=
  dead_of [(6, q4), (7, q144)] (good_cons s4 (good_cons s144 good_nil)) 8 q1034 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1035 : nopt 8 q1035 = false :=
  dead_of [(6, q4), (7, q144), (7, q414), (7, q415), (7, q420), (7, q421), (7, q424), (7, q427), (7, q432), (7, q438), (7, q454), (7, q469), (7, q576), (7, q585), (7, q619)] (good_cons s4 (good_cons s144 (good_cons s414 (good_cons s415 (good_cons s420 (good_cons s421 (good_cons s424 (good_cons s427 (good_cons s432 (good_cons s438 (good_cons s454 (good_cons s469 (good_cons s576 (good_cons s585 (good_cons s619 good_nil))))))))))))))) 8 q1035 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1036 : nopt 8 q1036 = false :=
  dead_of [(6, q4), (7, q145)] (good_cons s4 (good_cons s145 good_nil)) 8 q1036 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1037 : nopt 8 q1037 = false :=
  dead_of [(6, q4), (7, q145), (7, q416), (7, q417), (7, q420), (7, q422), (7, q425), (7, q428), (7, q434), (7, q439), (7, q456), (7, q470), (7, q578), (7, q587), (7, q621)] (good_cons s4 (good_cons s145 (good_cons s416 (good_cons s417 (good_cons s420 (good_cons s422 (good_cons s425 (good_cons s428 (good_cons s434 (good_cons s439 (good_cons s456 (good_cons s470 (good_cons s578 (good_cons s587 (good_cons s621 good_nil))))))))))))))) 8 q1037 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1038 : nopt 8 q1038 = false :=
  dead_of [(6, q4), (7, q146), (7, q418), (7, q419), (7, q420), (7, q423), (7, q426), (7, q429), (7, q435), (7, q440), (7, q457), (7, q471), (7, q579), (7, q588), (7, q622)] (good_cons s4 (good_cons s146 (good_cons s418 (good_cons s419 (good_cons s420 (good_cons s423 (good_cons s426 (good_cons s429 (good_cons s435 (good_cons s440 (good_cons s457 (good_cons s471 (good_cons s579 (good_cons s588 (good_cons s622 good_nil))))))))))))))) 8 q1038 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1039 : nopt 8 q1039 = false :=
  dead_of [] good_nil 8 q1039 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1040 : nopt 8 q1040 = false :=
  dead_of [] good_nil 8 q1040 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1041 : nopt 8 q1041 = false :=
  dead_of [(7, q451)] (good_cons s451 good_nil) 8 q1041 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1042 : nopt 8 q1042 = false :=
  dead_of [] good_nil 8 q1042 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1043 : nopt 8 q1043 = false :=
  dead_of [(7, q430), (7, q431), (7, q432), (7, q433), (7, q434), (7, q435), (7, q436), (7, q437), (7, q441), (7, q472), (7, q592), (7, q626)] (good_cons s430 (good_cons s431 (good_cons s432 (good_cons s433 (good_cons s434 (good_cons s435 (good_cons s436 (good_cons s437 (good_cons s441 (good_cons s472 (good_cons s592 (good_cons s626 good_nil)))))))))))) 8 q1043 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1044 : nopt 8 q1044 = false :=
  dead_of [(7, q616)] (good_cons s616 good_nil) 8 q1044 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1045 : nopt 8 q1045 = false :=
  dead_of [(7, q451)] (good_cons s451 good_nil) 8 q1045 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1046 : nopt 8 q1046 = false :=
  dead_of [] good_nil 8 q1046 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1047 : nopt 8 q1047 = false :=
  dead_of [(7, q442), (7, q443), (7, q444), (7, q445), (7, q446), (7, q447), (7, q448), (7, q449), (7, q450), (7, q473), (7, q628), (7, q630)] (good_cons s442 (good_cons s443 (good_cons s444 (good_cons s445 (good_cons s446 (good_cons s447 (good_cons s448 (good_cons s449 (good_cons s450 (good_cons s473 (good_cons s628 (good_cons s630 good_nil)))))))))))) 8 q1047 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1048 : nopt 8 q1048 = false :=
  dead_of [(7, q147), (7, q452), (7, q453), (7, q454), (7, q455), (7, q456), (7, q457), (7, q458), (7, q459), (7, q460), (7, q474), (7, q629), (7, q631)] (good_cons s147 (good_cons s452 (good_cons s453 (good_cons s454 (good_cons s455 (good_cons s456 (good_cons s457 (good_cons s458 (good_cons s459 (good_cons s460 (good_cons s474 (good_cons s629 (good_cons s631 good_nil))))))))))))) 8 q1048 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1049 : nopt 8 q1049 = false :=
  dead_of [] good_nil 8 q1049 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1050 : nopt 8 q1050 = false :=
  dead_of [] good_nil 8 q1050 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1051 : nopt 8 q1051 = false :=
  dead_of [] good_nil 8 q1051 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1052 : nopt 8 q1052 = false :=
  dead_of [(6, q5), (7, q148), (7, q558)] (good_cons s5 (good_cons s148 (good_cons s558 good_nil))) 8 q1052 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1053 : nopt 8 q1053 = false :=
  dead_of [(6, q5), (7, q148), (7, q475), (7, q476), (7, q481), (7, q482), (7, q485), (7, q490), (7, q495), (7, q501), (7, q507), (7, q514), (7, q521), (7, q530), (7, q559), (7, q619)] (good_cons s5 (good_cons s148 (good_cons s475 (good_cons s476 (good_cons s481 (good_cons s482 (good_cons s485 (good_cons s490 (good_cons s495 (good_cons s501 (good_cons s507 (good_cons s514 (good_cons s521 (good_cons s530 (good_cons s559 (good_cons s619 good_nil)))))))))))))))) 8 q1053 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1054 : nopt 8 q1054 = false :=
  dead_of [] good_nil 8 q1054 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1055 : nopt 8 q1055 = false :=
  dead_of [(6, q5), (7, q149), (7, q561)] (good_cons s5 (good_cons s149 (good_cons s561 good_nil))) 8 q1055 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1056 : nopt 8 q1056 = false :=
  dead_of [(6, q5), (7, q149), (7, q477), (7, q478), (7, q481), (7, q483), (7, q486), (7, q492), (7, q496), (7, q503), (7, q508), (7, q516), (7, q522), (7, q532), (7, q562), (7, q621)] (good_cons s5 (good_cons s149 (good_cons s477 (good_cons s478 (good_cons s481 (good_cons s483 (good_cons s486 (good_cons s492 (good_cons s496 (good_cons s503 (good_cons s508 (good_cons s516 (good_cons s522 (good_cons s532 (good_cons s562 (good_cons s621 good_nil)))))))))))))))) 8 q1056 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1057 : nopt 8 q1057 = false :=
  dead_of [(6, q5), (7, q150), (7, q479), (7, q480), (7, q481), (7, q484), (7, q487), (7, q493), (7, q497), (7, q504), (7, q509), (7, q517), (7, q523), (7, q533), (7, q563), (7, q622)] (good_cons s5 (good_cons s150 (good_cons s479 (good_cons s480 (good_cons s481 (good_cons s484 (good_cons s487 (good_cons s493 (good_cons s497 (good_cons s504 (good_cons s509 (good_cons s517 (good_cons s523 (good_cons s533 (good_cons s563 (good_cons s622 good_nil)))))))))))))))) 8 q1057 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1058 : nopt 8 q1058 = false :=
  dead_of [] good_nil 8 q1058 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1059 : nopt 8 q1059 = false :=
  dead_of [] good_nil 8 q1059 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1060 : nopt 8 q1060 = false :=
  dead_of [(7, q555)] (good_cons s555 good_nil) 8 q1060 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1061 : nopt 8 q1061 = false :=
  dead_of [(7, q568)] (good_cons s568 good_nil) 8 q1061 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1062 : nopt 8 q1062 = false :=
  dead_of [(7, q555)] (good_cons s555 good_nil) 8 q1062 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1063 : nopt 8 q1063 = false :=
  dead_of [] good_nil 8 q1063 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1064 : nopt 8 q1064 = false :=
  dead_of [(7, q499), (7, q500), (7, q501), (7, q502), (7, q503), (7, q504), (7, q505), (7, q506), (7, q511), (7, q525), (7, q569), (7, q626)] (good_cons s499 (good_cons s500 (good_cons s501 (good_cons s502 (good_cons s503 (good_cons s504 (good_cons s505 (good_cons s506 (good_cons s511 (good_cons s525 (good_cons s569 (good_cons s626 good_nil)))))))))))) 8 q1064 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1065 : nopt 8 q1065 = false :=
  dead_of [(7, q151), (7, q512), (7, q513), (7, q514), (7, q515), (7, q516), (7, q517), (7, q518), (7, q519), (7, q520), (7, q526), (7, q628), (7, q631)] (good_cons s151 (good_cons s512 (good_cons s513 (good_cons s514 (good_cons s515 (good_cons s516 (good_cons s517 (good_cons s518 (good_cons s519 (good_cons s520 (good_cons s526 (good_cons s628 (good_cons s631 good_nil))))))))))))) 8 q1065 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1066 : nopt 8 q1066 = false :=
  dead_of [] good_nil 8 q1066 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1067 : nopt 8 q1067 = false :=
  dead_of [(7, q568)] (good_cons s568 good_nil) 8 q1067 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1068 : nopt 8 q1068 = false :=
  dead_of [] good_nil 8 q1068 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1069 : nopt 8 q1069 = false :=
  dead_of [(7, q568)] (good_cons s568 good_nil) 8 q1069 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1070 : nopt 8 q1070 = false :=
  dead_of [(7, q568), (7, q616)] (good_cons s568 (good_cons s616 good_nil)) 8 q1070 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1071 : nopt 8 q1071 = false :=
  dead_of [(7, q555)] (good_cons s555 good_nil) 8 q1071 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1072 : nopt 8 q1072 = false :=
  dead_of [] good_nil 8 q1072 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1073 : nopt 8 q1073 = false :=
  dead_of [] good_nil 8 q1073 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1074 : nopt 8 q1074 = false :=
  dead_of [] good_nil 8 q1074 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1075 : nopt 8 q1075 = false :=
  dead_of [(7, q527)] (good_cons s527 good_nil) 8 q1075 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1076 : nopt 8 q1076 = false :=
  dead_of [(7, q528), (7, q529), (7, q530), (7, q531), (7, q532), (7, q533), (7, q534), (7, q535), (7, q536), (7, q569), (7, q570), (7, q628)] (good_cons s528 (good_cons s529 (good_cons s530 (good_cons s531 (good_cons s532 (good_cons s533 (good_cons s534 (good_cons s535 (good_cons s536 (good_cons s569 (good_cons s570 (good_cons s628 good_nil)))))))))))) 8 q1076 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1077 : nopt 8 q1077 = false :=
  dead_of [] good_nil 8 q1077 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1078 : nopt 8 q1078 = false :=
  dead_of [(7, q555)] (good_cons s555 good_nil) 8 q1078 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1079 : nopt 8 q1079 = false :=
  dead_of [] good_nil 8 q1079 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1080 : nopt 8 q1080 = false :=
  dead_of [(7, q537), (7, q538), (7, q539), (7, q540), (7, q541), (7, q542), (7, q543), (7, q544), (7, q545), (7, q569), (7, q571), (7, q629)] (good_cons s537 (good_cons s538 (good_cons s539 (good_cons s540 (good_cons s541 (good_cons s542 (good_cons s543 (good_cons s544 (good_cons s545 (good_cons s569 (good_cons s571 (good_cons s629 good_nil)))))))))))) 8 q1080 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1081 : nopt 8 q1081 = false :=
  dead_of [] good_nil 8 q1081 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1082 : nopt 8 q1082 = false :=
  dead_of [(7, q546), (7, q547), (7, q548), (7, q549), (7, q550), (7, q551), (7, q552), (7, q553), (7, q554), (7, q569), (7, q572), (7, q630)] (good_cons s546 (good_cons s547 (good_cons s548 (good_cons s549 (good_cons s550 (good_cons s551 (good_cons s552 (good_cons s553 (good_cons s554 (good_cons s569 (good_cons s572 (good_cons s630 good_nil)))))))))))) 8 q1082 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1083 : nopt 8 q1083 = false :=
  dead_of [(7, q152), (7, q556), (7, q557), (7, q558), (7, q559), (7, q560), (7, q561), (7, q562), (7, q563), (7, q564), (7, q565), (7, q566), (7, q567), (7, q568), (7, q569), (7, q573), (7, q631)] (good_cons s152 (good_cons s556 (good_cons s557 (good_cons s558 (good_cons s559 (good_cons s560 (good_cons s561 (good_cons s562 (good_cons s563 (good_cons s564 (good_cons s565 (good_cons s566 (good_cons s567 (good_cons s568 (good_cons s569 (good_cons s573 (good_cons s631 good_nil))))))))))))))))) 8 q1083 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1084 : nopt 8 q1084 = false :=
  dead_of [(7, q616)] (good_cons s616 good_nil) 8 q1084 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1085 : nopt 8 q1085 = false :=
  dead_of [] good_nil 8 q1085 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1086 : nopt 8 q1086 = false :=
  dead_of [(7, q574), (7, q575), (7, q576), (7, q577), (7, q578), (7, q579), (7, q580), (7, q581), (7, q582), (7, q592), (7, q593), (7, q629)] (good_cons s574 (good_cons s575 (good_cons s576 (good_cons s577 (good_cons s578 (good_cons s579 (good_cons s580 (good_cons s581 (good_cons s582 (good_cons s592 (good_cons s593 (good_cons s629 good_nil)))))))))))) 8 q1086 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1087 : nopt 8 q1087 = false :=
  dead_of [(7, q153), (7, q583), (7, q584), (7, q585), (7, q586), (7, q587), (7, q588), (7, q589), (7, q590), (7, q591), (7, q592), (7, q594), (7, q631)] (good_cons s153 (good_cons s583 (good_cons s584 (good_cons s585 (good_cons s586 (good_cons s587 (good_cons s588 (good_cons s589 (good_cons s590 (good_cons s591 (good_cons s592 (good_cons s594 (good_cons s631 good_nil))))))))))))) 8 q1087 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1088 : nopt 8 q1088 = false :=
  dead_of [] good_nil 8 q1088 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1089 : nopt 8 q1089 = false :=
  dead_of [(7, q595), (7, q596), (7, q597), (7, q598), (7, q599), (7, q600), (7, q601), (7, q602), (7, q603), (7, q613), (7, q614), (7, q630)] (good_cons s595 (good_cons s596 (good_cons s597 (good_cons s598 (good_cons s599 (good_cons s600 (good_cons s601 (good_cons s602 (good_cons s603 (good_cons s613 (good_cons s614 (good_cons s630 good_nil)))))))))))) 8 q1089 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1090 : nopt 8 q1090 = false :=
  dead_of [(7, q154), (7, q604), (7, q605), (7, q606), (7, q607), (7, q608), (7, q609), (7, q610), (7, q611), (7, q612), (7, q613), (7, q615), (7, q631)] (good_cons s154 (good_cons s604 (good_cons s605 (good_cons s606 (good_cons s607 (good_cons s608 (good_cons s609 (good_cons s610 (good_cons s611 (good_cons s612 (good_cons s613 (good_cons s615 (good_cons s631 good_nil))))))))))))) 8 q1090 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1091 : nopt 8 q1091 = false :=
  dead_of [(7, q155), (7, q617), (7, q618), (7, q619), (7, q620), (7, q621), (7, q622), (7, q623), (7, q624), (7, q625), (7, q626), (7, q627), (7, q631)] (good_cons s155 (good_cons s617 (good_cons s618 (good_cons s619 (good_cons s620 (good_cons s621 (good_cons s622 (good_cons s623 (good_cons s624 (good_cons s625 (good_cons s626 (good_cons s627 (good_cons s631 good_nil))))))))))))) 8 q1091 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1092 : nopt 8 q1092 = false :=
  dead_of [(7, q671)] (good_cons s671 good_nil) 8 q1092 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1093 : nopt 9 q1093 = false :=
  dead_of [(8, q846), (8, q847), (8, q848), (8, q849), (8, q850), (8, q851), (8, q852), (8, q853), (8, q854)] (good_cons s846 (good_cons s847 (good_cons s848 (good_cons s849 (good_cons s850 (good_cons s851 (good_cons s852 (good_cons s853 (good_cons s854 good_nil))))))))) 9 q1093 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1094 : nopt 9 q1094 = false :=
  dead_of [(6, q7), (6, q8), (6, q11), (6, q14), (6, q16), (6, q25), (6, q38), (6, q40), (6, q49), (6, q62), (6, q117), (6, q118), (6, q119), (6, q120), (6, q122), (6, q123), (7, q164), (7, q166), (7, q168), (7, q179), (7, q181), (7, q183), (7, q201), (7, q203), (7, q205), (7, q228), (7, q230), (7, q232), (7, q244), (7, q246), (7, q248), (7, q257), (7, q269), (7, q285), (7, q287), (7, q289), (7, q301), (7, q313), (7, q323), (7, q357), (7, q359), (7, q361), (7, q373), (7, q375), (7, q377), (7, q386), (7, q398), (7, q414), (7, q416), (7, q418), (7, q430), (7, q442), (7, q452), (7, q475), (7, q477), (7, q479), (7, q488), (7, q499), (7, q512), (7, q528), (7, q537), (7, q546), (7, q556), (7, q574), (7, q583), (7, q595), (7, q604), (7, q617), (7, q632), (7, q634), (7, q636), (7, q638), (7, q640), (7, q642), (7, q644), (7, q647), (7, q649), (7, q651), (7, q656), (7, q659), (7, q662), (7, q664), (7, q666), (7, q672), (7, q676), (7, q679), (7, q682), (7, q686), (7, q688), (7, q690), (7, q695), (7, q699), (7, q703), (7, q706), (7, q709), (7, q713), (7, q716), (7, q719), (7, q723), (7, q727), (7, q731), (7, q734), (7, q737), (7, q741), (7, q745), (7, q747), (7, q749), (7, q754), (7, q758), (7, q762), (7, q766), (7, q770), (7, q774), (7, q777), (7, q780), (7, q784), (7, q787), (7, q790), (7, q794), (7, q798), (7, q802), (7, q805), (7, q808), (7, q812), (7, q816), (7, q820), (7, q824), (7, q828), (7, q831), (7, q834), (7, q838), (7, q842), (8, q880)] (good_cons s7 (good_cons s8 (good_cons s11 (good_cons s14 (good_cons s16 (good_cons s25 (good_cons s38 (good_cons s40 (good_cons s49 (good_cons s62 (good_cons s117 (good_cons s118 (good_cons s119 (good_cons s120 (good_cons s122 (good_cons s123 (good_cons s164 (good_cons s166 (good_cons s168 (good_cons s179 (good_cons s181 (good_cons s183 (good_cons s201 (good_cons s203 (good_cons s205 (good_cons s228 (good_cons s230 (good_cons s232 (good_cons s244 (good_cons s246 (good_cons s248 (good_cons s257 (good_cons s269 (good_cons s285 (good_cons s287 (good_cons s289 (good_cons s301 (good_cons s313 (good_cons s323 (good_cons s357 (good_cons s359 (good_cons s361 (good_cons s373 (good_cons s375 (good_cons s377 (good_cons s386 (good_cons s398 (good_cons s414 (good_cons s416 (good_cons s418 (good_cons s430 (good_cons s442 (good_cons s452 (good_cons s475 (good_cons s477 (good_cons s479 (good_cons s488 (good_cons s499 (good_cons s512 (good_cons s528 (good_cons s537 (good_cons s546 (good_cons s556 (good_cons s574 (good_cons s583 (good_cons s595 (good_cons s604 (good_cons s617 (good_cons s632 (good_cons s634 (good_cons s636 (good_cons s638 (good_cons s640 (good_cons s642 (good_cons s644 (good_cons s647 (good_cons s649 (good_cons s651 (good_cons s656 (good_cons s659 (good_cons s662 (good_cons s664 (good_cons s666 (good_cons s672 (good_cons s676 (good_cons s679 (good_cons s682 (good_cons s686 (good_cons s688 (good_cons s690 (good_cons s695 (good_cons s699 (good_cons s703 (good_cons s706 (good_cons s709 (good_cons s713 (good_cons s716 (good_cons s719 (good_cons s723 (good_cons s727 (good_cons s731 (good_cons s734 (good_cons s737 (good_cons s741 (good_cons s745 (good_cons s747 (good_cons s749 (good_cons s754 (good_cons s758 (good_cons s762 (good_cons s766 (good_cons s770 (good_cons s774 (good_cons s777 (good_cons s780 (good_cons s784 (good_cons s787 (good_cons s790 (good_cons s794 (good_cons s798 (good_cons s802 (good_cons s805 (good_cons s808 (good_cons s812 (good_cons s816 (good_cons s820 (good_cons s824 (good_cons s828 (good_cons s831 (good_cons s834 (good_cons s838 (good_cons s842 (good_cons s880 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1094 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1095 : nopt 9 q1095 = false :=
  dead_of [(8, q856), (8, q857), (8, q860), (8, q955), (8, q1014), (8, q1049)] (good_cons s856 (good_cons s857 (good_cons s860 (good_cons s955 (good_cons s1014 (good_cons s1049 good_nil)))))) 9 q1095 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1096 : nopt 9 q1096 = false :=
  dead_of [(8, q855), (8, q858), (8, q861), (8, q956), (8, q1015), (8, q1050)] (good_cons s855 (good_cons s858 (good_cons s861 (good_cons s956 (good_cons s1015 (good_cons s1050 good_nil)))))) 9 q1096 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1097 : nopt 9 q1097 = false :=
  dead_of [(6, q7), (6, q8), (6, q11), (6, q14), (6, q16), (6, q25), (6, q38), (6, q40), (6, q49), (6, q62), (6, q117), (6, q118), (6, q119), (6, q120), (6, q122), (6, q123), (7, q164), (7, q167), (7, q169), (7, q179), (7, q182), (7, q184), (7, q201), (7, q204), (7, q206), (7, q228), (7, q231), (7, q233), (7, q244), (7, q247), (7, q249), (7, q258), (7, q270), (7, q285), (7, q288), (7, q290), (7, q302), (7, q314), (7, q324), (7, q357), (7, q360), (7, q362), (7, q373), (7, q376), (7, q378), (7, q387), (7, q399), (7, q414), (7, q417), (7, q419), (7, q431), (7, q443), (7, q453), (7, q475), (7, q478), (7, q480), (7, q489), (7, q500), (7, q513), (7, q529), (7, q538), (7, q547), (7, q557), (7, q575), (7, q584), (7, q596), (7, q605), (7, q618), (7, q632), (7, q635), (7, q637), (7, q638), (7, q641), (7, q643), (7, q645), (7, q647), (7, q650), (7, q652), (7, q657), (7, q660), (7, q662), (7, q665), (7, q667), (7, q673), (7, q677), (7, q680), (7, q683), (7, q686), (7, q689), (7, q691), (7, q696), (7, q700), (7, q704), (7, q707), (7, q710), (7, q714), (7, q717), (7, q720), (7, q724), (7, q728), (7, q732), (7, q735), (7, q738), (7, q742), (7, q745), (7, q748), (7, q750), (7, q755), (7, q759), (7, q763), (7, q767), (7, q771), (7, q775), (7, q778), (7, q781), (7, q785), (7, q788), (7, q791), (7, q795), (7, q799), (7, q803), (7, q806), (7, q809), (7, q813), (7, q817), (7, q821), (7, q825), (7, q829), (7, q832), (7, q835), (7, q839), (7, q843), (8, q881)] (good_cons s7 (good_cons s8 (good_cons s11 (good_cons s14 (good_cons s16 (good_cons s25 (good_cons s38 (good_cons s40 (good_cons s49 (good_cons s62 (good_cons s117 (good_cons s118 (good_cons s119 (good_cons s120 (good_cons s122 (good_cons s123 (good_cons s164 (good_cons s167 (good_cons s169 (good_cons s179 (good_cons s182 (good_cons s184 (good_cons s201 (good_cons s204 (good_cons s206 (good_cons s228 (good_cons s231 (good_cons s233 (good_cons s244 (good_cons s247 (good_cons s249 (good_cons s258 (good_cons s270 (good_cons s285 (good_cons s288 (good_cons s290 (good_cons s302 (good_cons s314 (good_cons s324 (good_cons s357 (good_cons s360 (good_cons s362 (good_cons s373 (good_cons s376 (good_cons s378 (good_cons s387 (good_cons s399 (good_cons s414 (good_cons s417 (good_cons s419 (good_cons s431 (good_cons s443 (good_cons s453 (good_cons s475 (good_cons s478 (good_cons s480 (good_cons s489 (good_cons s500 (good_cons s513 (good_cons s529 (good_cons s538 (good_cons s547 (good_cons s557 (good_cons s575 (good_cons s584 (good_cons s596 (good_cons s605 (good_cons s618 (good_cons s632 (good_cons s635 (good_cons s637 (good_cons s638 (good_cons s641 (good_cons s643 (good_cons s645 (good_cons s647 (good_cons s650 (good_cons s652 (good_cons s657 (good_cons s660 (good_cons s662 (good_cons s665 (good_cons s667 (good_cons s673 (good_cons s677 (good_cons s680 (good_cons s683 (good_cons s686 (good_cons s689 (good_cons s691 (good_cons s696 (good_cons s700 (good_cons s704 (good_cons s707 (good_cons s710 (good_cons s714 (good_cons s717 (good_cons s720 (good_cons s724 (good_cons s728 (good_cons s732 (good_cons s735 (good_cons s738 (good_cons s742 (good_cons s745 (good_cons s748 (good_cons s750 (good_cons s755 (good_cons s759 (good_cons s763 (good_cons s767 (good_cons s771 (good_cons s775 (good_cons s778 (good_cons s781 (good_cons s785 (good_cons s788 (good_cons s791 (good_cons s795 (good_cons s799 (good_cons s803 (good_cons s806 (good_cons s809 (good_cons s813 (good_cons s817 (good_cons s821 (good_cons s825 (good_cons s829 (good_cons s832 (good_cons s835 (good_cons s839 (good_cons s843 (good_cons s881 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1097 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1098 : nopt 9 q1098 = false :=
  dead_of [(8, q856), (8, q859), (8, q860), (8, q957), (8, q1016), (8, q1051)] (good_cons s856 (good_cons s859 (good_cons s860 (good_cons s957 (good_cons s1016 (good_cons s1051 good_nil)))))) 9 q1098 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1099 : nopt 9 q1099 = false :=
  dead_of [(8, q846), (8, q855), (8, q862), (8, q863), (8, q920), (8, q958), (8, q974), (8, q1017), (8, q1034), (8, q1052)] (good_cons s846 (good_cons s855 (good_cons s862 (good_cons s863 (good_cons s920 (good_cons s958 (good_cons s974 (good_cons s1017 (good_cons s1034 (good_cons s1052 good_nil)))))))))) 9 q1099 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1100 : nopt 9 q1100 = false :=
  dead_of [(6, q0), (6, q1), (6, q2), (6, q3), (6, q4), (6, q5), (6, q7), (6, q8), (6, q10), (6, q11), (6, q13), (6, q14), (6, q16), (6, q23), (6, q24), (6, q25), (6, q28), (6, q38), (6, q40), (6, q47), (6, q48), (6, q49), (6, q52), (6, q62), (6, q66), (6, q117), (6, q118), (6, q119), (6, q120), (6, q121), (6, q122), (6, q123), (7, q130), (7, q156), (7, q158), (7, q163), (7, q164), (7, q165), (7, q171), (7, q174), (7, q179), (7, q180), (7, q186), (7, q189), (7, q192), (7, q195), (7, q201), (7, q202), (7, q208), (7, q211), (7, q214), (7, q217), (7, q218), (7, q221), (7, q228), (7, q229), (7, q235), (7, q238), (7, q241), (7, q244), (7, q245), (7, q251), (7, q254), (7, q264), (7, q277), (7, q280), (7, q285), (7, q286), (7, q292), (7, q295), (7, q298), (7, q309), (7, q332), (7, q333), (7, q336), (7, q339), (7, q342), (7, q347), (7, q357), (7, q358), (7, q364), (7, q367), (7, q370), (7, q373), (7, q374), (7, q380), (7, q383), (7, q393), (7, q406), (7, q409), (7, q414), (7, q415), (7, q421), (7, q424), (7, q427), (7, q438), (7, q461), (7, q464), (7, q469), (7, q475), (7, q476), (7, q482), (7, q485), (7, q495), (7, q507), (7, q521), (7, q632), (7, q633), (7, q638), (7, q639), (7, q647), (7, q648), (7, q653), (7, q662), (7, q663), (7, q668), (7, q686), (7, q687), (7, q692), (7, q745), (7, q746), (7, q751), (8, q846), (8, q856), (8, q864), (8, q865), (8, q868), (8, q871), (8, q874), (8, q877), (8, q882), (8, q887), (8, q890), (8, q893), (8, q896), (8, q899), (8, q902), (8, q911), (8, q914), (8, q917), (8, q921), (8, q930), (8, q933), (8, q937), (8, q940), (8, q943), (8, q946), (8, q959), (8, q975), (8, q990), (8, q993), (8, q997), (8, q1000), (8, q1003), (8, q1006), (8, q1018), (8, q1035), (8, q1053)] (good_cons s0 (good_cons s1 (good_cons s2 (good_cons s3 (good_cons s4 (good_cons s5 (good_cons s7 (good_cons s8 (good_cons s10 (good_cons s11 (good_cons s13 (good_cons s14 (good_cons s16 (good_cons s23 (good_cons s24 (good_cons s25 (good_cons s28 (good_cons s38 (good_cons s40 (good_cons s47 (good_cons s48 (good_cons s49 (good_cons s52 (good_cons s62 (good_cons s66 (good_cons s117 (good_cons s118 (good_cons s119 (good_cons s120 (good_cons s121 (good_cons s122 (good_cons s123 (good_cons s130 (good_cons s156 (good_cons s158 (good_cons s163 (good_cons s164 (good_cons s165 (good_cons s171 (good_cons s174 (good_cons s179 (good_cons s180 (good_cons s186 (good_cons s189 (good_cons s192 (good_cons s195 (good_cons s201 (good_cons s202 (good_cons s208 (good_cons s211 (good_cons s214 (good_cons s217 (good_cons s218 (good_cons s221 (good_cons s228 (good_cons s229 (good_cons s235 (good_cons s238 (good_cons s241 (good_cons s244 (good_cons s245 (good_cons s251 (good_cons s254 (good_cons s264 (good_cons s277 (good_cons s280 (good_cons s285 (good_cons s286 (good_cons s292 (good_cons s295 (good_cons s298 (good_cons s309 (good_cons s332 (good_cons s333 (good_cons s336 (good_cons s339 (good_cons s342 (good_cons s347 (good_cons s357 (good_cons s358 (good_cons s364 (good_cons s367 (good_cons s370 (good_cons s373 (good_cons s374 (good_cons s380 (good_cons s383 (good_cons s393 (good_cons s406 (good_cons s409 (good_cons s414 (good_cons s415 (good_cons s421 (good_cons s424 (good_cons s427 (good_cons s438 (good_cons s461 (good_cons s464 (good_cons s469 (good_cons s475 (good_cons s476 (good_cons s482 (good_cons s485 (good_cons s495 (good_cons s507 (good_cons s521 (good_cons s632 (good_cons s633 (good_cons s638 (good_cons s639 (good_cons s647 (good_cons s648 (good_cons s653 (good_cons s662 (good_cons s663 (good_cons s668 (good_cons s686 (good_cons s687 (good_cons s692 (good_cons s745 (good_cons s746 (good_cons s751 (good_cons s846 (good_cons s856 (good_cons s864 (good_cons s865 (good_cons s868 (good_cons s871 (good_cons s874 (good_cons s877 (good_cons s882 (good_cons s887 (good_cons s890 (good_cons s893 (good_cons s896 (good_cons s899 (good_cons s902 (good_cons s911 (good_cons s914 (good_cons s917 (good_cons s921 (good_cons s930 (good_cons s933 (good_cons s937 (good_cons s940 (good_cons s943 (good_cons s946 (good_cons s959 (good_cons s975 (good_cons s990 (good_cons s993 (good_cons s997 (good_cons s1000 (good_cons s1003 (good_cons s1006 (good_cons s1018 (good_cons s1035 (good_cons s1053 good_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1101 : nopt 9 q1101 = false :=
  dead_of [(6, q7), (6, q8), (6, q11), (6, q14), (6, q16), (6, q25), (6, q38), (6, q40), (6, q49), (6, q62), (6, q117), (6, q118), (6, q119), (6, q120), (6, q122), (6, q123), (7, q165), (7, q166), (7, q169), (7, q180), (7, q181), (7, q184), (7, q202), (7, q203), (7, q206), (7, q229), (7, q230), (7, q233), (7, q245), (7, q246), (7, q249), (7, q260), (7, q272), (7, q286), (7, q287), (7, q290), (7, q304), (7, q316), (7, q326), (7, q358), (7, q359), (7, q362), (7, q374), (7, q375), (7, q378), (7, q389), (7, q401), (7, q415), (7, q416), (7, q419), (7, q433), (7, q445), (7, q455), (7, q476), (7, q477), (7, q480), (7, q491), (7, q502), (7, q515), (7, q531), (7, q540), (7, q549), (7, q560), (7, q577), (7, q586), (7, q598), (7, q607), (7, q620), (7, q633), (7, q634), (7, q637), (7, q639), (7, q640), (7, q643), (7, q646), (7, q648), (7, q649), (7, q652), (7, q658), (7, q661), (7, q663), (7, q664), (7, q667), (7, q674), (7, q678), (7, q681), (7, q684), (7, q687), (7, q688), (7, q691), (7, q697), (7, q701), (7, q705), (7, q708), (7, q711), (7, q715), (7, q718), (7, q721), (7, q725), (7, q729), (7, q733), (7, q736), (7, q739), (7, q743), (7, q746), (7, q747), (7, q750), (7, q756), (7, q760), (7, q764), (7, q768), (7, q772), (7, q776), (7, q779), (7, q782), (7, q786), (7, q789), (7, q792), (7, q796), (7, q800), (7, q804), (7, q807), (7, q810), (7, q814), (7, q818), (7, q822), (7, q826), (7, q830), (7, q833), (7, q836), (7, q840), (7, q844), (8, q883)] (good_cons s7 (good_cons s8 (good_cons s11 (good_cons s14 (good_cons s16 (good_cons s25 (good_cons s38 (good_cons s40 (good_cons s49 (good_cons s62 (good_cons s117 (good_cons s118 (good_cons s119 (good_cons s120 (good_cons s122 (good_cons s123 (good_cons s165 (good_cons s166 (good_cons s169 (good_cons s180 (good_cons s181 (good_cons s184 (good_cons s202 (good_cons s203 (good_cons s206 (good_cons s229 (good_cons s230 (good_cons s233 (good_cons s245 (good_cons s246 (good_cons s249 (good_cons s260 (good_cons s272 (good_cons s286 (good_cons s287 (good_cons s290 (good_cons s304 (good_cons s316 (good_cons s326 (good_cons s358 (good_cons s359 (good_cons s362 (good_cons s374 (good_cons s375 (good_cons s378 (good_cons s389 (good_cons s401 (good_cons s415 (good_cons s416 (good_cons s419 (good_cons s433 (good_cons s445 (good_cons s455 (good_cons s476 (good_cons s477 (good_cons s480 (good_cons s491 (good_cons s502 (good_cons s515 (good_cons s531 (good_cons s540 (good_cons s549 (good_cons s560 (good_cons s577 (good_cons s586 (good_cons s598 (good_cons s607 (good_cons s620 (good_cons s633 (good_cons s634 (good_cons s637 (good_cons s639 (good_cons s640 (good_cons s643 (good_cons s646 (good_cons s648 (good_cons s649 (good_cons s652 (good_cons s658 (good_cons s661 (good_cons s663 (good_cons s664 (good_cons s667 (good_cons s674 (good_cons s678 (good_cons s681 (good_cons s684 (good_cons s687 (good_cons s688 (good_cons s691 (good_cons s697 (good_cons s701 (good_cons s705 (good_cons s708 (good_cons s711 (good_cons s715 (good_cons s718 (good_cons s721 (good_cons s725 (good_cons s729 (good_cons s733 (good_cons s736 (good_cons s739 (good_cons s743 (good_cons s746 (good_cons s747 (good_cons s750 (good_cons s756 (good_cons s760 (good_cons s764 (good_cons s768 (good_cons s772 (good_cons s776 (good_cons s779 (good_cons s782 (good_cons s786 (good_cons s789 (good_cons s792 (good_cons s796 (good_cons s800 (good_cons s804 (good_cons s807 (good_cons s810 (good_cons s814 (good_cons s818 (good_cons s822 (good_cons s826 (good_cons s830 (good_cons s833 (good_cons s836 (good_cons s840 (good_cons s844 (good_cons s883 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1101 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1102 : nopt 9 q1102 = false :=
  dead_of [(8, q858), (8, q859), (8, q861), (8, q960), (8, q1019), (8, q1054)] (good_cons s858 (good_cons s859 (good_cons s861 (good_cons s960 (good_cons s1019 (good_cons s1054 good_nil)))))) 9 q1102 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1103 : nopt 9 q1103 = false :=
  dead_of [(8, q847), (8, q857), (8, q862), (8, q863), (8, q922), (8, q961), (8, q976), (8, q1020), (8, q1036), (8, q1055)] (good_cons s847 (good_cons s857 (good_cons s862 (good_cons s863 (good_cons s922 (good_cons s961 (good_cons s976 (good_cons s1020 (good_cons s1036 (good_cons s1055 good_nil)))))))))) 9 q1103 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1104 : nopt 9 q1104 = false :=
  dead_of [(6, q0), (6, q1), (6, q2), (6, q3), (6, q4), (6, q5), (6, q7), (6, q8), (6, q10), (6, q11), (6, q13), (6, q14), (6, q16), (6, q23), (6, q24), (6, q25), (6, q28), (6, q38), (6, q40), (6, q47), (6, q48), (6, q49), (6, q52), (6, q62), (6, q66), (6, q117), (6, q118), (6, q119), (6, q120), (6, q121), (6, q122), (6, q123), (7, q130), (7, q156), (7, q158), (7, q163), (7, q166), (7, q167), (7, q172), (7, q174), (7, q181), (7, q182), (7, q187), (7, q190), (7, q193), (7, q196), (7, q203), (7, q204), (7, q209), (7, q212), (7, q215), (7, q217), (7, q219), (7, q222), (7, q230), (7, q231), (7, q236), (7, q239), (7, q242), (7, q246), (7, q247), (7, q252), (7, q255), (7, q265), (7, q278), (7, q281), (7, q287), (7, q288), (7, q293), (7, q296), (7, q299), (7, q310), (7, q332), (7, q334), (7, q337), (7, q340), (7, q343), (7, q348), (7, q359), (7, q360), (7, q365), (7, q368), (7, q371), (7, q375), (7, q376), (7, q381), (7, q384), (7, q394), (7, q407), (7, q410), (7, q416), (7, q417), (7, q422), (7, q425), (7, q428), (7, q439), (7, q462), (7, q465), (7, q470), (7, q477), (7, q478), (7, q483), (7, q486), (7, q496), (7, q508), (7, q522), (7, q634), (7, q635), (7, q640), (7, q641), (7, q649), (7, q650), (7, q654), (7, q664), (7, q665), (7, q669), (7, q688), (7, q689), (7, q693), (7, q747), (7, q748), (7, q752), (8, q847), (8, q858), (8, q864), (8, q866), (8, q869), (8, q872), (8, q875), (8, q878), (8, q884), (8, q888), (8, q891), (8, q894), (8, q897), (8, q900), (8, q903), (8, q912), (8, q915), (8, q918), (8, q923), (8, q931), (8, q934), (8, q938), (8, q941), (8, q944), (8, q947), (8, q962), (8, q977), (8, q991), (8, q994), (8, q998), (8, q1001), (8, q1004), (8, q1007), (8, q1021), (8, q1037), (8, q1056)] (good_cons s0 (good_cons s1 (good_cons s2 (good_cons s3 (good_cons s4 (good_cons s5 (good_cons s7 (good_cons s8 (good_cons s10 (good_cons s11 (good_cons s13 (good_cons s14 (good_cons s16 (good_cons s23 (good_cons s24 (good_cons s25 (good_cons s28 (good_cons s38 (good_cons s40 (good_cons s47 (good_cons s48 (good_cons s49 (good_cons s52 (good_cons s62 (good_cons s66 (good_cons s117 (good_cons s118 (good_cons s119 (good_cons s120 (good_cons s121 (good_cons s122 (good_cons s123 (good_cons s130 (good_cons s156 (good_cons s158 (good_cons s163 (good_cons s166 (good_cons s167 (good_cons s172 (good_cons s174 (good_cons s181 (good_cons s182 (good_cons s187 (good_cons s190 (good_cons s193 (good_cons s196 (good_cons s203 (good_cons s204 (good_cons s209 (good_cons s212 (good_cons s215 (good_cons s217 (good_cons s219 (good_cons s222 (good_cons s230 (good_cons s231 (good_cons s236 (good_cons s239 (good_cons s242 (good_cons s246 (good_cons s247 (good_cons s252 (good_cons s255 (good_cons s265 (good_cons s278 (good_cons s281 (good_cons s287 (good_cons s288 (good_cons s293 (good_cons s296 (good_cons s299 (good_cons s310 (good_cons s332 (good_cons s334 (good_cons s337 (good_cons s340 (good_cons s343 (good_cons s348 (good_cons s359 (good_cons s360 (good_cons s365 (good_cons s368 (good_cons s371 (good_cons s375 (good_cons s376 (good_cons s381 (good_cons s384 (good_cons s394 (good_cons s407 (good_cons s410 (good_cons s416 (good_cons s417 (good_cons s422 (good_cons s425 (good_cons s428 (good_cons s439 (good_cons s462 (good_cons s465 (good_cons s470 (good_cons s477 (good_cons s478 (good_cons s483 (good_cons s486 (good_cons s496 (good_cons s508 (good_cons s522 (good_cons s634 (good_cons s635 (good_cons s640 (good_cons s641 (good_cons s649 (good_cons s650 (good_cons s654 (good_cons s664 (good_cons s665 (good_cons s669 (good_cons s688 (good_cons s689 (good_cons s693 (good_cons s747 (good_cons s748 (good_cons s752 (good_cons s847 (good_cons s858 (good_cons s864 (good_cons s866 (good_cons s869 (good_cons s872 (good_cons s875 (good_cons s878 (good_cons s884 (good_cons s888 (good_cons s891 (good_cons s894 (good_cons s897 (good_cons s900 (good_cons s903 (good_cons s912 (good_cons s915 (good_cons s918 (good_cons s923 (good_cons s931 (good_cons s934 (good_cons s938 (good_cons s941 (good_cons s944 (good_cons s947 (good_cons s962 (good_cons s977 (good_cons s991 (good_cons s994 (good_cons s998 (good_cons s1001 (good_cons s1004 (good_cons s1007 (good_cons s1021 (good_cons s1037 (good_cons s1056 good_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1104 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1105 : nopt 9 q1105 = false :=
  dead_of [(6, q7), (6, q8), (6, q10), (6, q11), (6, q13), (6, q14), (6, q16), (6, q23), (6, q24), (6, q25), (6, q28), (6, q38), (6, q40), (6, q47), (6, q48), (6, q49), (6, q52), (6, q62), (6, q66), (6, q117), (6, q118), (6, q119), (6, q120), (6, q121), (6, q122), (6, q123), (7, q127), (7, q128), (7, q129), (7, q156), (7, q158), (7, q163), (7, q168), (7, q169), (7, q173), (7, q174), (7, q183), (7, q184), (7, q188), (7, q191), (7, q194), (7, q197), (7, q205), (7, q206), (7, q210), (7, q213), (7, q216), (7, q217), (7, q220), (7, q223), (7, q232), (7, q233), (7, q237), (7, q240), (7, q243), (7, q248), (7, q249), (7, q253), (7, q256), (7, q266), (7, q279), (7, q282), (7, q289), (7, q290), (7, q294), (7, q297), (7, q300), (7, q311), (7, q332), (7, q335), (7, q338), (7, q341), (7, q344), (7, q349), (7, q361), (7, q362), (7, q366), (7, q369), (7, q372), (7, q377), (7, q378), (7, q382), (7, q385), (7, q395), (7, q408), (7, q411), (7, q418), (7, q419), (7, q423), (7, q426), (7, q429), (7, q440), (7, q463), (7, q466), (7, q471), (7, q479), (7, q480), (7, q484), (7, q487), (7, q497), (7, q509), (7, q523), (7, q636), (7, q637), (7, q642), (7, q643), (7, q651), (7, q652), (7, q655), (7, q666), (7, q667), (7, q670), (7, q690), (7, q691), (7, q694), (7, q749), (7, q750), (7, q753), (8, q848), (8, q862), (8, q864), (8, q867), (8, q870), (8, q873), (8, q876), (8, q879), (8, q885), (8, q889), (8, q892), (8, q895), (8, q898), (8, q901), (8, q904), (8, q913), (8, q916), (8, q919), (8, q924), (8, q932), (8, q935), (8, q939), (8, q942), (8, q945), (8, q948), (8, q963), (8, q978), (8, q992), (8, q995), (8, q999), (8, q1002), (8, q1005), (8, q1008), (8, q1022), (8, q1038), (8, q1057)] (good_cons s7 (good_cons s8 (good_cons s10 (good_cons s11 (good_cons s13 (good_cons s14 (good_cons s16 (good_cons s23 (good_cons s24 (good_cons s25 (good_cons s28 (good_cons s38 (good_cons s40 (good_cons s47 (good_cons s48 (good_cons s49 (good_cons s52 (good_cons s62 (good_cons s66 (good_cons s117 (good_cons s118 (good_cons s119 (good_cons s120 (good_cons s121 (good_cons s122 (good_cons s123 (good_cons s127 (good_cons s128 (good_cons s129 (good_cons s156 (good_cons s158 (good_cons s163 (good_cons s168 (good_cons s169 (good_cons s173 (good_cons s174 (good_cons s183 (good_cons s184 (good_cons s188 (good_cons s191 (good_cons s194 (good_cons s197 (good_cons s205 (good_cons s206 (good_cons s210 (good_cons s213 (good_cons s216 (good_cons s217 (good_cons s220 (good_cons s223 (good_cons s232 (good_cons s233 (good_cons s237 (good_cons s240 (good_cons s243 (good_cons s248 (good_cons s249 (good_cons s253 (good_cons s256 (good_cons s266 (good_cons s279 (good_cons s282 (good_cons s289 (good_cons s290 (good_cons s294 (good_cons s297 (good_cons s300 (good_cons s311 (good_cons s332 (good_cons s335 (good_cons s338 (good_cons s341 (good_cons s344 (good_cons s349 (good_cons s361 (good_cons s362 (good_cons s366 (good_cons s369 (good_cons s372 (good_cons s377 (good_cons s378 (good_cons s382 (good_cons s385 (good_cons s395 (good_cons s408 (good_cons s411 (good_cons s418 (good_cons s419 (good_cons s423 (good_cons s426 (good_cons s429 (good_cons s440 (good_cons s463 (good_cons s466 (good_cons s471 (good_cons s479 (good_cons s480 (good_cons s484 (good_cons s487 (good_cons s497 (good_cons s509 (good_cons s523 (good_cons s636 (good_cons s637 (good_cons s642 (good_cons s643 (good_cons s651 (good_cons s652 (good_cons s655 (good_cons s666 (good_cons s667 (good_cons s670 (good_cons s690 (good_cons s691 (good_cons s694 (good_cons s749 (good_cons s750 (good_cons s753 (good_cons s848 (good_cons s862 (good_cons s864 (good_cons s867 (good_cons s870 (good_cons s873 (good_cons s876 (good_cons s879 (good_cons s885 (good_cons s889 (good_cons s892 (good_cons s895 (good_cons s898 (good_cons s901 (good_cons s904 (good_cons s913 (good_cons s916 (good_cons s919 (good_cons s924 (good_cons s932 (good_cons s935 (good_cons s939 (good_cons s942 (good_cons s945 (good_cons s948 (good_cons s963 (good_cons s978 (good_cons s992 (good_cons s995 (good_cons s999 (good_cons s1002 (good_cons s1005 (good_cons s1008 (good_cons s1022 (good_cons s1038 (good_cons s1057 good_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1105 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1106 : nopt 9 q1106 = false :=
  dead_of [(8, q865), (8, q866), (8, q867), (8, q905), (8, q909), (8, q925), (8, q949), (8, q953), (8, q964), (8, q979), (8, q1009), (8, q1013), (8, q1023), (8, q1039), (8, q1058)] (good_cons s865 (good_cons s866 (good_cons s867 (good_cons s905 (good_cons s909 (good_cons s925 (good_cons s949 (good_cons s953 (good_cons s964 (good_cons s979 (good_cons s1009 (good_cons s1013 (good_cons s1023 (good_cons s1039 (good_cons s1058 good_nil))))))))))))))) 9 q1106 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1107 : nopt 9 q1107 = false :=
  dead_of [(7, q158), (7, q171), (7, q172), (7, q173), (7, q186), (7, q187), (7, q188), (7, q208), (7, q209), (7, q210), (7, q235), (7, q236), (7, q237), (7, q251), (7, q252), (7, q253), (7, q263), (7, q275), (7, q292), (7, q293), (7, q294), (7, q307), (7, q319), (7, q329), (7, q364), (7, q365), (7, q366), (7, q380), (7, q381), (7, q382), (7, q392), (7, q404), (7, q421), (7, q422), (7, q423), (7, q436), (7, q448), (7, q458), (7, q482), (7, q483), (7, q484), (7, q494), (7, q505), (7, q518), (7, q534), (7, q543), (7, q552), (7, q564), (7, q580), (7, q589), (7, q601), (7, q610), (7, q623), (7, q632), (7, q633), (7, q634), (7, q635), (7, q636), (7, q637), (7, q644), (7, q645), (7, q646), (7, q656), (7, q657), (7, q658), (7, q671), (7, q676), (7, q677), (7, q678), (7, q703), (7, q704), (7, q705), (7, q713), (7, q714), (7, q715), (7, q731), (7, q732), (7, q733), (7, q774), (7, q775), (7, q776), (7, q784), (7, q785), (7, q786), (7, q802), (7, q803), (7, q804), (7, q828), (7, q829), (7, q830), (8, q1092)] (good_cons s158 (good_cons s171 (good_cons s172 (good_cons s173 (good_cons s186 (good_cons s187 (good_cons s188 (good_cons s208 (good_cons s209 (good_cons s210 (good_cons s235 (good_cons s236 (good_cons s237 (good_cons s251 (good_cons s252 (good_cons s253 (good_cons s263 (good_cons s275 (good_cons s292 (good_cons s293 (good_cons s294 (good_cons s307 (good_cons s319 (good_cons s329 (good_cons s364 (good_cons s365 (good_cons s366 (good_cons s380 (good_cons s381 (good_cons s382 (good_cons s392 (good_cons s404 (good_cons s421 (good_cons s422 (good_cons s423 (good_cons s436 (good_cons s448 (good_cons s458 (good_cons s482 (good_cons s483 (good_cons s484 (good_cons s494 (good_cons s505 (good_cons s518 (good_cons s534 (good_cons s543 (good_cons s552 (good_cons s564 (good_cons s580 (good_cons s589 (good_cons s601 (good_cons s610 (good_cons s623 (good_cons s632 (good_cons s633 (good_cons s634 (good_cons s635 (good_cons s636 (good_cons s637 (good_cons s644 (good_cons s645 (good_cons s646 (good_cons s656 (good_cons s657 (good_cons s658 (good_cons s671 (good_cons s676 (good_cons s677 (good_cons s678 (good_cons s703 (good_cons s704 (good_cons s705 (good_cons s713 (good_cons s714 (good_cons s715 (good_cons s731 (good_cons s732 (good_cons s733 (good_cons s774 (good_cons s775 (good_cons s776 (good_cons s784 (good_cons s785 (good_cons s786 (good_cons s802 (good_cons s803 (good_cons s804 (good_cons s828 (good_cons s829 (good_cons s830 (good_cons s1092 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1107 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1108 : nopt 9 q1108 = false :=
  dead_of [(7, q397), (7, q527), (8, q868), (8, q869), (8, q870), (8, q906), (8, q950)] (good_cons s397 (good_cons s527 (good_cons s868 (good_cons s869 (good_cons s870 (good_cons s906 (good_cons s950 good_nil))))))) 9 q1108 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1109 : nopt 9 q1109 = false :=
  dead_of [(7, q268), (7, q527), (8, q871), (8, q872), (8, q873), (8, q907), (8, q1010)] (good_cons s268 (good_cons s527 (good_cons s871 (good_cons s872 (good_cons s873 (good_cons s907 (good_cons s1010 good_nil))))))) 9 q1109 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1110 : nopt 9 q1110 = false :=
  dead_of [(7, q268), (7, q397), (8, q874), (8, q875), (8, q876), (8, q951), (8, q1011)] (good_cons s268 (good_cons s397 (good_cons s874 (good_cons s875 (good_cons s876 (good_cons s951 (good_cons s1011 good_nil))))))) 9 q1110 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1111 : nopt 9 q1111 = false :=
  dead_of [(8, q877), (8, q878), (8, q879), (8, q908), (8, q926), (8, q952), (8, q965), (8, q980), (8, q1012), (8, q1024), (8, q1040), (8, q1059)] (good_cons s877 (good_cons s878 (good_cons s879 (good_cons s908 (good_cons s926 (good_cons s952 (good_cons s965 (good_cons s980 (good_cons s1012 (good_cons s1024 (good_cons s1040 (good_cons s1059 good_nil)))))))))))) 9 q1111 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1112 : nopt 9 q1112 = false :=
  dead_of [(7, q163), (7, q171), (7, q172), (7, q173), (7, q189), (7, q190), (7, q191), (7, q211), (7, q212), (7, q213), (7, q238), (7, q239), (7, q240), (7, q254), (7, q255), (7, q256), (7, q263), (7, q276), (7, q295), (7, q296), (7, q297), (7, q308), (7, q320), (7, q330), (7, q367), (7, q368), (7, q369), (7, q383), (7, q384), (7, q385), (7, q392), (7, q405), (7, q424), (7, q425), (7, q426), (7, q437), (7, q449), (7, q459), (7, q485), (7, q486), (7, q487), (7, q494), (7, q506), (7, q519), (7, q535), (7, q544), (7, q553), (7, q565), (7, q581), (7, q590), (7, q602), (7, q611), (7, q624), (7, q638), (7, q639), (7, q640), (7, q641), (7, q642), (7, q643), (7, q644), (7, q645), (7, q646), (7, q653), (7, q654), (7, q655), (7, q659), (7, q660), (7, q661), (7, q668), (7, q669), (7, q670), (7, q671), (7, q675), (7, q679), (7, q680), (7, q681), (7, q685), (7, q692), (7, q693), (7, q694), (7, q698), (7, q702), (7, q706), (7, q707), (7, q708), (7, q712), (7, q716), (7, q717), (7, q718), (7, q722), (7, q726), (7, q730), (7, q734), (7, q735), (7, q736), (7, q740), (7, q744), (7, q751), (7, q752), (7, q753), (7, q757), (7, q761), (7, q765), (7, q769), (7, q773), (7, q777), (7, q778), (7, q779), (7, q783), (7, q787), (7, q788), (7, q789), (7, q793), (7, q797), (7, q801), (7, q805), (7, q806), (7, q807), (7, q811), (7, q815), (7, q819), (7, q823), (7, q827), (7, q831), (7, q832), (7, q833), (7, q837), (7, q841), (7, q845)] (good_cons s163 (good_cons s171 (good_cons s172 (good_cons s173 (good_cons s189 (good_cons s190 (good_cons s191 (good_cons s211 (good_cons s212 (good_cons s213 (good_cons s238 (good_cons s239 (good_cons s240 (good_cons s254 (good_cons s255 (good_cons s256 (good_cons s263 (good_cons s276 (good_cons s295 (good_cons s296 (good_cons s297 (good_cons s308 (good_cons s320 (good_cons s330 (good_cons s367 (good_cons s368 (good_cons s369 (good_cons s383 (good_cons s384 (good_cons s385 (good_cons s392 (good_cons s405 (good_cons s424 (good_cons s425 (good_cons s426 (good_cons s437 (good_cons s449 (good_cons s459 (good_cons s485 (good_cons s486 (good_cons s487 (good_cons s494 (good_cons s506 (good_cons s519 (good_cons s535 (good_cons s544 (good_cons s553 (good_cons s565 (good_cons s581 (good_cons s590 (good_cons s602 (good_cons s611 (good_cons s624 (good_cons s638 (good_cons s639 (good_cons s640 (good_cons s641 (good_cons s642 (good_cons s643 (good_cons s644 (good_cons s645 (good_cons s646 (good_cons s653 (good_cons s654 (good_cons s655 (good_cons s659 (good_cons s660 (good_cons s661 (good_cons s668 (good_cons s669 (good_cons s670 (good_cons s671 (good_cons s675 (good_cons s679 (good_cons s680 (good_cons s681 (good_cons s685 (good_cons s692 (good_cons s693 (good_cons s694 (good_cons s698 (good_cons s702 (good_cons s706 (good_cons s707 (good_cons s708 (good_cons s712 (good_cons s716 (good_cons s717 (good_cons s718 (good_cons s722 (good_cons s726 (good_cons s730 (good_cons s734 (good_cons s735 (good_cons s736 (good_cons s740 (good_cons s744 (good_cons s751 (good_cons s752 (good_cons s753 (good_cons s757 (good_cons s761 (good_cons s765 (good_cons s769 (good_cons s773 (good_cons s777 (good_cons s778 (good_cons s779 (good_cons s783 (good_cons s787 (good_cons s788 (good_cons s789 (good_cons s793 (good_cons s797 (good_cons s801 (good_cons s805 (good_cons s806 (good_cons s807 (good_cons s811 (good_cons s815 (good_cons s819 (good_cons s823 (good_cons s827 (good_cons s831 (good_cons s832 (good_cons s833 (good_cons s837 (good_cons s841 (good_cons s845 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1112 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1113 : nopt 9 q1113 = false :=
  dead_of [] good_nil 9 q1113 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1114 : nopt 9 q1114 = false :=
  dead_of [(7, q171), (7, q172), (7, q173), (7, q257), (7, q258), (7, q259), (7, q260), (7, q261), (7, q262), (7, q263), (7, q267), (7, q283), (7, q345), (7, q386), (7, q387), (7, q388), (7, q389), (7, q390), (7, q391), (7, q392), (7, q396), (7, q412), (7, q467), (7, q488), (7, q489), (7, q490), (7, q491), (7, q492), (7, q493), (7, q494), (7, q498), (7, q510), (7, q524), (7, q566), (7, q644), (7, q645), (7, q646), (7, q671), (8, q880), (8, q881), (8, q882), (8, q883), (8, q884), (8, q885), (8, q886), (8, q910), (8, q929), (8, q989)] (good_cons s171 (good_cons s172 (good_cons s173 (good_cons s257 (good_cons s258 (good_cons s259 (good_cons s260 (good_cons s261 (good_cons s262 (good_cons s263 (good_cons s267 (good_cons s283 (good_cons s345 (good_cons s386 (good_cons s387 (good_cons s388 (good_cons s389 (good_cons s390 (good_cons s391 (good_cons s392 (good_cons s396 (good_cons s412 (good_cons s467 (good_cons s488 (good_cons s489 (good_cons s490 (good_cons s491 (good_cons s492 (good_cons s493 (good_cons s494 (good_cons s498 (good_cons s510 (good_cons s524 (good_cons s566 (good_cons s644 (good_cons s645 (good_cons s646 (good_cons s671 (good_cons s880 (good_cons s881 (good_cons s882 (good_cons s883 (good_cons s884 (good_cons s885 (good_cons s886 (good_cons s910 (good_cons s929 (good_cons s989 good_nil)))))))))))))))))))))))))))))))))))))))))))))))) 9 q1114 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1115 : nopt 9 q1115 = false :=
  dead_of [(7, q174), (7, q186), (7, q187), (7, q188), (7, q214), (7, q215), (7, q216), (7, q241), (7, q242), (7, q243), (7, q264), (7, q265), (7, q266), (7, q267), (7, q275), (7, q298), (7, q299), (7, q300), (7, q307), (7, q321), (7, q331), (7, q370), (7, q371), (7, q372), (7, q393), (7, q394), (7, q395), (7, q396), (7, q404), (7, q427), (7, q428), (7, q429), (7, q436), (7, q450), (7, q460), (7, q495), (7, q496), (7, q497), (7, q498), (7, q505), (7, q520), (7, q536), (7, q545), (7, q554), (7, q567), (7, q582), (7, q591), (7, q603), (7, q612), (7, q625), (7, q647), (7, q648), (7, q649), (7, q650), (7, q651), (7, q652), (7, q653), (7, q654), (7, q655), (7, q656), (7, q657), (7, q658), (7, q682), (7, q683), (7, q684), (7, q685), (7, q709), (7, q710), (7, q711), (7, q712), (7, q719), (7, q720), (7, q721), (7, q722), (7, q737), (7, q738), (7, q739), (7, q740), (7, q780), (7, q781), (7, q782), (7, q783), (7, q790), (7, q791), (7, q792), (7, q793), (7, q808), (7, q809), (7, q810), (7, q811), (7, q834), (7, q835), (7, q836), (7, q837), (8, q886)] (good_cons s174 (good_cons s186 (good_cons s187 (good_cons s188 (good_cons s214 (good_cons s215 (good_cons s216 (good_cons s241 (good_cons s242 (good_cons s243 (good_cons s264 (good_cons s265 (good_cons s266 (good_cons s267 (good_cons s275 (good_cons s298 (good_cons s299 (good_cons s300 (good_cons s307 (good_cons s321 (good_cons s331 (good_cons s370 (good_cons s371 (good_cons s372 (good_cons s393 (good_cons s394 (good_cons s395 (good_cons s396 (good_cons s404 (good_cons s427 (good_cons s428 (good_cons s429 (good_cons s436 (good_cons s450 (good_cons s460 (good_cons s495 (good_cons s496 (good_cons s497 (good_cons s498 (good_cons s505 (good_cons s520 (good_cons s536 (good_cons s545 (good_cons s554 (good_cons s567 (good_cons s582 (good_cons s591 (good_cons s603 (good_cons s612 (good_cons s625 (good_cons s647 (good_cons s648 (good_cons s649 (good_cons s650 (good_cons s651 (good_cons s652 (good_cons s653 (good_cons s654 (good_cons s655 (good_cons s656 (good_cons s657 (good_cons s658 (good_cons s682 (good_cons s683 (good_cons s684 (good_cons s685 (good_cons s709 (good_cons s710 (good_cons s711 (good_cons s712 (good_cons s719 (good_cons s720 (good_cons s721 (good_cons s722 (good_cons s737 (good_cons s738 (good_cons s739 (good_cons s740 (good_cons s780 (good_cons s781 (good_cons s782 (good_cons s783 (good_cons s790 (good_cons s791 (good_cons s792 (good_cons s793 (good_cons s808 (good_cons s809 (good_cons s810 (good_cons s811 (good_cons s834 (good_cons s835 (good_cons s836 (good_cons s837 (good_cons s886 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1115 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1116 : nopt 9 q1116 = false :=
  dead_of [(7, q397), (7, q451), (7, q555), (8, q887), (8, q888), (8, q889), (8, q906), (8, q927), (8, q967), (8, q1060)] (good_cons s397 (good_cons s451 (good_cons s555 (good_cons s887 (good_cons s888 (good_cons s889 (good_cons s906 (good_cons s927 (good_cons s967 (good_cons s1060 good_nil)))))))))) 9 q1116 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1117 : nopt 9 q1117 = false :=
  dead_of [(7, q322), (7, q451), (8, q890), (8, q891), (8, q892), (8, q908), (8, q926), (8, q954), (8, q966), (8, q981), (8, q1025), (8, q1026), (8, q1041), (8, q1061)] (good_cons s322 (good_cons s451 (good_cons s890 (good_cons s891 (good_cons s892 (good_cons s908 (good_cons s926 (good_cons s954 (good_cons s966 (good_cons s981 (good_cons s1025 (good_cons s1026 (good_cons s1041 (good_cons s1061 good_nil)))))))))))))) 9 q1117 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1118 : nopt 9 q1118 = false :=
  dead_of [(7, q268), (7, q322), (7, q555), (8, q893), (8, q894), (8, q895), (8, q907), (8, q928), (8, q1027), (8, q1062)] (good_cons s268 (good_cons s322 (good_cons s555 (good_cons s893 (good_cons s894 (good_cons s895 (good_cons s907 (good_cons s928 (good_cons s1027 (good_cons s1062 good_nil)))))))))) 9 q1118 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1119 : nopt 9 q1119 = false :=
  dead_of [(8, q896), (8, q897), (8, q898), (8, q905), (8, q909), (8, q969), (8, q971), (8, q973), (8, q982), (8, q1029), (8, q1031), (8, q1033), (8, q1042), (8, q1063)] (good_cons s896 (good_cons s897 (good_cons s898 (good_cons s905 (good_cons s909 (good_cons s969 (good_cons s971 (good_cons s973 (good_cons s982 (good_cons s1029 (good_cons s1031 (good_cons s1033 (good_cons s1042 (good_cons s1063 good_nil)))))))))))))) 9 q1119 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1120 : nopt 9 q1120 = false :=
  dead_of [(7, q268), (7, q397), (8, q899), (8, q900), (8, q901), (8, q970), (8, q1030)] (good_cons s268 (good_cons s397 (good_cons s899 (good_cons s900 (good_cons s901 (good_cons s970 (good_cons s1030 good_nil))))))) 9 q1120 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1121 : nopt 9 q1121 = false :=
  dead_of [(7, q179), (7, q180), (7, q181), (7, q182), (7, q183), (7, q184), (7, q186), (7, q187), (7, q188), (7, q189), (7, q190), (7, q191), (7, q195), (7, q196), (7, q197), (7, q218), (7, q219), (7, q220), (7, q268), (7, q269), (7, q270), (7, q272), (7, q275), (7, q276), (7, q284), (7, q301), (7, q302), (7, q304), (7, q307), (7, q308), (7, q312), (7, q333), (7, q334), (7, q335), (7, q346), (7, q350), (7, q397), (7, q398), (7, q399), (7, q401), (7, q404), (7, q405), (7, q413), (7, q430), (7, q431), (7, q433), (7, q436), (7, q437), (7, q441), (7, q468), (7, q472), (7, q499), (7, q500), (7, q502), (7, q505), (7, q506), (7, q511), (7, q525), (7, q656), (7, q657), (7, q658), (7, q659), (7, q660), (7, q661), (7, q672), (7, q673), (7, q674), (7, q675), (7, q695), (7, q696), (7, q697), (7, q698), (7, q754), (7, q755), (7, q756), (7, q757), (8, q902), (8, q903), (8, q904), (8, q905), (8, q906), (8, q907), (8, q908), (8, q936), (8, q968), (8, q972), (8, q983), (8, q996), (8, q1028), (8, q1032), (8, q1043), (8, q1064)] (good_cons s179 (good_cons s180 (good_cons s181 (good_cons s182 (good_cons s183 (good_cons s184 (good_cons s186 (good_cons s187 (good_cons s188 (good_cons s189 (good_cons s190 (good_cons s191 (good_cons s195 (good_cons s196 (good_cons s197 (good_cons s218 (good_cons s219 (good_cons s220 (good_cons s268 (good_cons s269 (good_cons s270 (good_cons s272 (good_cons s275 (good_cons s276 (good_cons s284 (good_cons s301 (good_cons s302 (good_cons s304 (good_cons s307 (good_cons s308 (good_cons s312 (good_cons s333 (good_cons s334 (good_cons s335 (good_cons s346 (good_cons s350 (good_cons s397 (good_cons s398 (good_cons s399 (good_cons s401 (good_cons s404 (good_cons s405 (good_cons s413 (good_cons s430 (good_cons s431 (good_cons s433 (good_cons s436 (good_cons s437 (good_cons s441 (good_cons s468 (good_cons s472 (good_cons s499 (good_cons s500 (good_cons s502 (good_cons s505 (good_cons s506 (good_cons s511 (good_cons s525 (good_cons s656 (good_cons s657 (good_cons s658 (good_cons s659 (good_cons s660 (good_cons s661 (good_cons s672 (good_cons s673 (good_cons s674 (good_cons s675 (good_cons s695 (good_cons s696 (good_cons s697 (good_cons s698 (good_cons s754 (good_cons s755 (good_cons s756 (good_cons s757 (good_cons s902 (good_cons s903 (good_cons s904 (good_cons s905 (good_cons s906 (good_cons s907 (good_cons s908 (good_cons s936 (good_cons s968 (good_cons s972 (good_cons s983 (good_cons s996 (good_cons s1028 (good_cons s1032 (good_cons s1043 (good_cons s1064 good_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1121 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1122 : nopt 9 q1122 = false :=
  dead_of [(6, q10), (6, q13), (6, q23), (6, q24), (6, q28), (6, q47), (6, q48), (6, q52), (6, q66), (6, q120), (6, q121), (7, q192), (7, q193), (7, q194), (7, q195), (7, q196), (7, q197), (7, q214), (7, q215), (7, q216), (7, q277), (7, q278), (7, q279), (7, q280), (7, q281), (7, q282), (7, q283), (7, q284), (7, q309), (7, q310), (7, q311), (7, q312), (7, q321), (7, q331), (7, q406), (7, q407), (7, q408), (7, q409), (7, q410), (7, q411), (7, q412), (7, q413), (7, q438), (7, q439), (7, q440), (7, q441), (7, q450), (7, q460), (7, q507), (7, q508), (7, q509), (7, q510), (7, q511), (7, q520), (7, q570), (7, q571), (7, q572), (7, q573), (7, q593), (7, q594), (7, q614), (7, q615), (7, q627), (7, q662), (7, q663), (7, q664), (7, q665), (7, q666), (7, q667), (7, q668), (7, q669), (7, q670), (7, q671), (7, q672), (7, q673), (7, q674), (7, q675), (7, q682), (7, q683), (7, q684), (7, q685), (7, q723), (7, q724), (7, q725), (7, q726), (7, q727), (7, q728), (7, q729), (7, q730), (7, q741), (7, q742), (7, q743), (7, q744), (7, q794), (7, q795), (7, q796), (7, q797), (7, q798), (7, q799), (7, q800), (7, q801), (7, q812), (7, q813), (7, q814), (7, q815), (7, q838), (7, q839), (7, q840), (7, q841), (8, q910), (8, q1092)] (good_cons s10 (good_cons s13 (good_cons s23 (good_cons s24 (good_cons s28 (good_cons s47 (good_cons s48 (good_cons s52 (good_cons s66 (good_cons s120 (good_cons s121 (good_cons s192 (good_cons s193 (good_cons s194 (good_cons s195 (good_cons s196 (good_cons s197 (good_cons s214 (good_cons s215 (good_cons s216 (good_cons s277 (good_cons s278 (good_cons s279 (good_cons s280 (good_cons s281 (good_cons s282 (good_cons s283 (good_cons s284 (good_cons s309 (good_cons s310 (good_cons s311 (good_cons s312 (good_cons s321 (good_cons s331 (good_cons s406 (good_cons s407 (good_cons s408 (good_cons s409 (good_cons s410 (good_cons s411 (good_cons s412 (good_cons s413 (good_cons s438 (good_cons s439 (good_cons s440 (good_cons s441 (good_cons s450 (good_cons s460 (good_cons s507 (good_cons s508 (good_cons s509 (good_cons s510 (good_cons s511 (good_cons s520 (good_cons s570 (good_cons s571 (good_cons s572 (good_cons s573 (good_cons s593 (good_cons s594 (good_cons s614 (good_cons s615 (good_cons s627 (good_cons s662 (good_cons s663 (good_cons s664 (good_cons s665 (good_cons s666 (good_cons s667 (good_cons s668 (good_cons s669 (good_cons s670 (good_cons s671 (good_cons s672 (good_cons s673 (good_cons s674 (good_cons s675 (good_cons s682 (good_cons s683 (good_cons s684 (good_cons s685 (good_cons s723 (good_cons s724 (good_cons s725 (good_cons s726 (good_cons s727 (good_cons s728 (good_cons s729 (good_cons s730 (good_cons s741 (good_cons s742 (good_cons s743 (good_cons s744 (good_cons s794 (good_cons s795 (good_cons s796 (good_cons s797 (good_cons s798 (good_cons s799 (good_cons s800 (good_cons s801 (good_cons s812 (good_cons s813 (good_cons s814 (good_cons s815 (good_cons s838 (good_cons s839 (good_cons s840 (good_cons s841 (good_cons s910 (good_cons s1092 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1122 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1123 : nopt 9 q1123 = false :=
  dead_of [(7, q451), (7, q616), (8, q911), (8, q912), (8, q913), (8, q927), (8, q984)] (good_cons s451 (good_cons s616 (good_cons s911 (good_cons s912 (good_cons s913 (good_cons s927 (good_cons s984 good_nil))))))) 9 q1123 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1124 : nopt 9 q1124 = false :=
  dead_of [(7, q322), (7, q616), (8, q914), (8, q915), (8, q916), (8, q928), (8, q1044)] (good_cons s322 (good_cons s616 (good_cons s914 (good_cons s915 (good_cons s916 (good_cons s928 (good_cons s1044 good_nil))))))) 9 q1124 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1125 : nopt 9 q1125 = false :=
  dead_of [(7, q322), (7, q451), (8, q917), (8, q918), (8, q919), (8, q985), (8, q1045)] (good_cons s322 (good_cons s451 (good_cons s917 (good_cons s918 (good_cons s919 (good_cons s985 (good_cons s1045 good_nil))))))) 9 q1125 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1126 : nopt 9 q1126 = false :=
  dead_of [(7, q201), (7, q202), (7, q203), (7, q204), (7, q205), (7, q206), (7, q208), (7, q209), (7, q210), (7, q211), (7, q212), (7, q213), (7, q214), (7, q215), (7, q216), (7, q221), (7, q222), (7, q223), (7, q313), (7, q314), (7, q316), (7, q319), (7, q320), (7, q321), (7, q322), (7, q323), (7, q324), (7, q326), (7, q329), (7, q330), (7, q331), (7, q336), (7, q337), (7, q338), (7, q351), (7, q352), (7, q442), (7, q443), (7, q445), (7, q448), (7, q449), (7, q450), (7, q451), (7, q452), (7, q453), (7, q455), (7, q458), (7, q459), (7, q460), (7, q473), (7, q474), (7, q512), (7, q513), (7, q515), (7, q518), (7, q519), (7, q520), (7, q526), (7, q676), (7, q677), (7, q678), (7, q679), (7, q680), (7, q681), (7, q682), (7, q683), (7, q684), (7, q685), (7, q699), (7, q700), (7, q701), (7, q702), (7, q758), (7, q759), (7, q760), (7, q761), (8, q849), (8, q920), (8, q921), (8, q922), (8, q923), (8, q924), (8, q925), (8, q927), (8, q928), (8, q986), (8, q987), (8, q988), (8, q1046), (8, q1047), (8, q1048), (8, q1065)] (good_cons s201 (good_cons s202 (good_cons s203 (good_cons s204 (good_cons s205 (good_cons s206 (good_cons s208 (good_cons s209 (good_cons s210 (good_cons s211 (good_cons s212 (good_cons s213 (good_cons s214 (good_cons s215 (good_cons s216 (good_cons s221 (good_cons s222 (good_cons s223 (good_cons s313 (good_cons s314 (good_cons s316 (good_cons s319 (good_cons s320 (good_cons s321 (good_cons s322 (good_cons s323 (good_cons s324 (good_cons s326 (good_cons s329 (good_cons s330 (good_cons s331 (good_cons s336 (good_cons s337 (good_cons s338 (good_cons s351 (good_cons s352 (good_cons s442 (good_cons s443 (good_cons s445 (good_cons s448 (good_cons s449 (good_cons s450 (good_cons s451 (good_cons s452 (good_cons s453 (good_cons s455 (good_cons s458 (good_cons s459 (good_cons s460 (good_cons s473 (good_cons s474 (good_cons s512 (good_cons s513 (good_cons s515 (good_cons s518 (good_cons s519 (good_cons s520 (good_cons s526 (good_cons s676 (good_cons s677 (good_cons s678 (good_cons s679 (good_cons s680 (good_cons s681 (good_cons s682 (good_cons s683 (good_cons s684 (good_cons s685 (good_cons s699 (good_cons s700 (good_cons s701 (good_cons s702 (good_cons s758 (good_cons s759 (good_cons s760 (good_cons s761 (good_cons s849 (good_cons s920 (good_cons s921 (good_cons s922 (good_cons s923 (good_cons s924 (good_cons s925 (good_cons s927 (good_cons s928 (good_cons s986 (good_cons s987 (good_cons s988 (good_cons s1046 (good_cons s1047 (good_cons s1048 (good_cons s1065 good_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1126 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1127 : nopt 9 q1127 = false :=
  dead_of [(7, q217), (7, q218), (7, q219), (7, q220), (7, q221), (7, q222), (7, q223), (7, q235), (7, q236), (7, q237), (7, q264), (7, q265), (7, q266), (7, q267), (7, q275), (7, q309), (7, q310), (7, q311), (7, q312), (7, q319), (7, q331), (7, q461), (7, q462), (7, q463), (7, q464), (7, q465), (7, q466), (7, q467), (7, q468), (7, q469), (7, q470), (7, q471), (7, q472), (7, q473), (7, q474), (7, q521), (7, q522), (7, q523), (7, q524), (7, q525), (7, q526), (7, q534), (7, q543), (7, q554), (7, q567), (7, q580), (7, q591), (7, q614), (7, q615), (7, q627), (7, q686), (7, q687), (7, q688), (7, q689), (7, q690), (7, q691), (7, q692), (7, q693), (7, q694), (7, q695), (7, q696), (7, q697), (7, q698), (7, q699), (7, q700), (7, q701), (7, q702), (7, q703), (7, q704), (7, q705), (7, q719), (7, q720), (7, q721), (7, q722), (7, q741), (7, q742), (7, q743), (7, q744), (7, q816), (7, q817), (7, q818), (7, q819), (7, q820), (7, q821), (7, q822), (7, q823), (7, q824), (7, q825), (7, q826), (7, q827), (7, q842), (7, q843), (7, q844), (7, q845), (8, q929)] (good_cons s217 (good_cons s218 (good_cons s219 (good_cons s220 (good_cons s221 (good_cons s222 (good_cons s223 (good_cons s235 (good_cons s236 (good_cons s237 (good_cons s264 (good_cons s265 (good_cons s266 (good_cons s267 (good_cons s275 (good_cons s309 (good_cons s310 (good_cons s311 (good_cons s312 (good_cons s319 (good_cons s331 (good_cons s461 (good_cons s462 (good_cons s463 (good_cons s464 (good_cons s465 (good_cons s466 (good_cons s467 (good_cons s468 (good_cons s469 (good_cons s470 (good_cons s471 (good_cons s472 (good_cons s473 (good_cons s474 (good_cons s521 (good_cons s522 (good_cons s523 (good_cons s524 (good_cons s525 (good_cons s526 (good_cons s534 (good_cons s543 (good_cons s554 (good_cons s567 (good_cons s580 (good_cons s591 (good_cons s614 (good_cons s615 (good_cons s627 (good_cons s686 (good_cons s687 (good_cons s688 (good_cons s689 (good_cons s690 (good_cons s691 (good_cons s692 (good_cons s693 (good_cons s694 (good_cons s695 (good_cons s696 (good_cons s697 (good_cons s698 (good_cons s699 (good_cons s700 (good_cons s701 (good_cons s702 (good_cons s703 (good_cons s704 (good_cons s705 (good_cons s719 (good_cons s720 (good_cons s721 (good_cons s722 (good_cons s741 (good_cons s742 (good_cons s743 (good_cons s744 (good_cons s816 (good_cons s817 (good_cons s818 (good_cons s819 (good_cons s820 (good_cons s821 (good_cons s822 (good_cons s823 (good_cons s824 (good_cons s825 (good_cons s826 (good_cons s827 (good_cons s842 (good_cons s843 (good_cons s844 (good_cons s845 (good_cons s929 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1127 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1128 : nopt 9 q1128 = false :=
  dead_of [(7, q527), (7, q555), (7, q616), (8, q930), (8, q931), (8, q932), (8, q950), (8, q967), (8, q984), (8, q1060)] (good_cons s527 (good_cons s555 (good_cons s616 (good_cons s930 (good_cons s931 (good_cons s932 (good_cons s950 (good_cons s967 (good_cons s984 (good_cons s1060 good_nil)))))))))) 9 q1128 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1129 : nopt 9 q1129 = false :=
  dead_of [(7, q322), (7, q616), (8, q933), (8, q934), (8, q935), (8, q936), (8, q952), (8, q966), (8, q980), (8, q981), (8, q1068), (8, q1069), (8, q1070), (8, q1084)] (good_cons s322 (good_cons s616 (good_cons s933 (good_cons s934 (good_cons s935 (good_cons s936 (good_cons s952 (good_cons s966 (good_cons s980 (good_cons s981 (good_cons s1068 (good_cons s1069 (good_cons s1070 (good_cons s1084 good_nil)))))))))))))) 9 q1129 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1130 : nopt 9 q1130 = false :=
  dead_of [(7, q268), (7, q322), (7, q555), (8, q937), (8, q938), (8, q939), (8, q951), (8, q985), (8, q1071), (8, q1078)] (good_cons s268 (good_cons s322 (good_cons s555 (good_cons s937 (good_cons s938 (good_cons s939 (good_cons s951 (good_cons s985 (good_cons s1071 (good_cons s1078 good_nil)))))))))) 9 q1130 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1131 : nopt 9 q1131 = false :=
  dead_of [(8, q940), (8, q941), (8, q942), (8, q949), (8, q953), (8, q968), (8, q969), (8, q973), (8, q986), (8, q1073), (8, q1074), (8, q1077), (8, q1079), (8, q1085)] (good_cons s940 (good_cons s941 (good_cons s942 (good_cons s949 (good_cons s953 (good_cons s968 (good_cons s969 (good_cons s973 (good_cons s986 (good_cons s1073 (good_cons s1074 (good_cons s1077 (good_cons s1079 (good_cons s1085 good_nil)))))))))))))) 9 q1131 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1132 : nopt 9 q1132 = false :=
  dead_of [(7, q268), (7, q527), (8, q943), (8, q944), (8, q945), (8, q970), (8, q1075)] (good_cons s268 (good_cons s527 (good_cons s943 (good_cons s944 (good_cons s945 (good_cons s970 (good_cons s1075 good_nil))))))) 9 q1132 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1133 : nopt 9 q1133 = false :=
  dead_of [(7, q228), (7, q229), (7, q230), (7, q231), (7, q232), (7, q233), (7, q235), (7, q236), (7, q237), (7, q238), (7, q239), (7, q240), (7, q241), (7, q242), (7, q243), (7, q268), (7, q269), (7, q270), (7, q272), (7, q275), (7, q276), (7, q277), (7, q278), (7, q279), (7, q284), (7, q313), (7, q314), (7, q316), (7, q319), (7, q320), (7, q321), (7, q339), (7, q340), (7, q341), (7, q346), (7, q351), (7, q527), (7, q528), (7, q529), (7, q531), (7, q534), (7, q535), (7, q536), (7, q537), (7, q538), (7, q540), (7, q543), (7, q544), (7, q545), (7, q570), (7, q571), (7, q574), (7, q575), (7, q577), (7, q580), (7, q581), (7, q582), (7, q593), (7, q703), (7, q704), (7, q705), (7, q706), (7, q707), (7, q708), (7, q709), (7, q710), (7, q711), (7, q712), (7, q723), (7, q724), (7, q725), (7, q726), (7, q762), (7, q763), (7, q764), (7, q765), (8, q946), (8, q947), (8, q948), (8, q949), (8, q950), (8, q951), (8, q952), (8, q954), (8, q971), (8, q972), (8, q987), (8, q1066), (8, q1072), (8, q1076), (8, q1080), (8, q1086)] (good_cons s228 (good_cons s229 (good_cons s230 (good_cons s231 (good_cons s232 (good_cons s233 (good_cons s235 (good_cons s236 (good_cons s237 (good_cons s238 (good_cons s239 (good_cons s240 (good_cons s241 (good_cons s242 (good_cons s243 (good_cons s268 (good_cons s269 (good_cons s270 (good_cons s272 (good_cons s275 (good_cons s276 (good_cons s277 (good_cons s278 (good_cons s279 (good_cons s284 (good_cons s313 (good_cons s314 (good_cons s316 (good_cons s319 (good_cons s320 (good_cons s321 (good_cons s339 (good_cons s340 (good_cons s341 (good_cons s346 (good_cons s351 (good_cons s527 (good_cons s528 (good_cons s529 (good_cons s531 (good_cons s534 (good_cons s535 (good_cons s536 (good_cons s537 (good_cons s538 (good_cons s540 (good_cons s543 (good_cons s544 (good_cons s545 (good_cons s570 (good_cons s571 (good_cons s574 (good_cons s575 (good_cons s577 (good_cons s580 (good_cons s581 (good_cons s582 (good_cons s593 (good_cons s703 (good_cons s704 (good_cons s705 (good_cons s706 (good_cons s707 (good_cons s708 (good_cons s709 (good_cons s710 (good_cons s711 (good_cons s712 (good_cons s723 (good_cons s724 (good_cons s725 (good_cons s726 (good_cons s762 (good_cons s763 (good_cons s764 (good_cons s765 (good_cons s946 (good_cons s947 (good_cons s948 (good_cons s949 (good_cons s950 (good_cons s951 (good_cons s952 (good_cons s954 (good_cons s971 (good_cons s972 (good_cons s987 (good_cons s1066 (good_cons s1072 (good_cons s1076 (good_cons s1080 (good_cons s1086 good_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1133 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1134 : nopt 9 q1134 = false :=
  dead_of [(7, q244), (7, q245), (7, q246), (7, q247), (7, q248), (7, q249), (7, q251), (7, q252), (7, q253), (7, q254), (7, q255), (7, q256), (7, q257), (7, q258), (7, q259), (7, q260), (7, q261), (7, q262), (7, q263), (7, q264), (7, q265), (7, q266), (7, q267), (7, q268), (7, q269), (7, q270), (7, q272), (7, q275), (7, q276), (7, q280), (7, q281), (7, q282), (7, q283), (7, q284), (7, q322), (7, q323), (7, q324), (7, q326), (7, q329), (7, q330), (7, q331), (7, q342), (7, q343), (7, q344), (7, q345), (7, q346), (7, q352), (7, q546), (7, q547), (7, q549), (7, q552), (7, q553), (7, q554), (7, q555), (7, q556), (7, q557), (7, q560), (7, q564), (7, q565), (7, q566), (7, q567), (7, q572), (7, q573), (7, q583), (7, q584), (7, q586), (7, q589), (7, q590), (7, q591), (7, q594), (7, q713), (7, q714), (7, q715), (7, q716), (7, q717), (7, q718), (7, q719), (7, q720), (7, q721), (7, q722), (7, q727), (7, q728), (7, q729), (7, q730), (7, q766), (7, q767), (7, q768), (7, q769), (8, q850), (8, q955), (8, q956), (8, q957), (8, q958), (8, q959), (8, q960), (8, q961), (8, q962), (8, q963), (8, q964), (8, q965), (8, q966), (8, q967), (8, q969), (8, q970), (8, q972), (8, q988), (8, q1067), (8, q1081), (8, q1082), (8, q1083), (8, q1087)] (good_cons s244 (good_cons s245 (good_cons s246 (good_cons s247 (good_cons s248 (good_cons s249 (good_cons s251 (good_cons s252 (good_cons s253 (good_cons s254 (good_cons s255 (good_cons s256 (good_cons s257 (good_cons s258 (good_cons s259 (good_cons s260 (good_cons s261 (good_cons s262 (good_cons s263 (good_cons s264 (good_cons s265 (good_cons s266 (good_cons s267 (good_cons s268 (good_cons s269 (good_cons s270 (good_cons s272 (good_cons s275 (good_cons s276 (good_cons s280 (good_cons s281 (good_cons s282 (good_cons s283 (good_cons s284 (good_cons s322 (good_cons s323 (good_cons s324 (good_cons s326 (good_cons s329 (good_cons s330 (good_cons s331 (good_cons s342 (good_cons s343 (good_cons s344 (good_cons s345 (good_cons s346 (good_cons s352 (good_cons s546 (good_cons s547 (good_cons s549 (good_cons s552 (good_cons s553 (good_cons s554 (good_cons s555 (good_cons s556 (good_cons s557 (good_cons s560 (good_cons s564 (good_cons s565 (good_cons s566 (good_cons s567 (good_cons s572 (good_cons s573 (good_cons s583 (good_cons s584 (good_cons s586 (good_cons s589 (good_cons s590 (good_cons s591 (good_cons s594 (good_cons s713 (good_cons s714 (good_cons s715 (good_cons s716 (good_cons s717 (good_cons s718 (good_cons s719 (good_cons s720 (good_cons s721 (good_cons s722 (good_cons s727 (good_cons s728 (good_cons s729 (good_cons s730 (good_cons s766 (good_cons s767 (good_cons s768 (good_cons s769 (good_cons s850 (good_cons s955 (good_cons s956 (good_cons s957 (good_cons s958 (good_cons s959 (good_cons s960 (good_cons s961 (good_cons s962 (good_cons s963 (good_cons s964 (good_cons s965 (good_cons s966 (good_cons s967 (good_cons s969 (good_cons s970 (good_cons s972 (good_cons s988 (good_cons s1067 (good_cons s1081 (good_cons s1082 (good_cons s1083 (good_cons s1087 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1134 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1135 : nopt 9 q1135 = false :=
  dead_of [(7, q285), (7, q286), (7, q287), (7, q288), (7, q289), (7, q290), (7, q292), (7, q293), (7, q294), (7, q295), (7, q296), (7, q297), (7, q298), (7, q299), (7, q300), (7, q301), (7, q302), (7, q304), (7, q307), (7, q308), (7, q309), (7, q310), (7, q311), (7, q312), (7, q322), (7, q323), (7, q324), (7, q326), (7, q329), (7, q330), (7, q331), (7, q347), (7, q348), (7, q349), (7, q350), (7, q352), (7, q595), (7, q596), (7, q598), (7, q601), (7, q602), (7, q603), (7, q604), (7, q605), (7, q607), (7, q610), (7, q611), (7, q612), (7, q614), (7, q615), (7, q616), (7, q617), (7, q618), (7, q620), (7, q623), (7, q624), (7, q625), (7, q627), (7, q731), (7, q732), (7, q733), (7, q734), (7, q735), (7, q736), (7, q737), (7, q738), (7, q739), (7, q740), (7, q741), (7, q742), (7, q743), (7, q744), (7, q770), (7, q771), (7, q772), (7, q773), (8, q851), (8, q974), (8, q975), (8, q976), (8, q977), (8, q978), (8, q979), (8, q982), (8, q983), (8, q984), (8, q985), (8, q988), (8, q1088), (8, q1089), (8, q1090), (8, q1091)] (good_cons s285 (good_cons s286 (good_cons s287 (good_cons s288 (good_cons s289 (good_cons s290 (good_cons s292 (good_cons s293 (good_cons s294 (good_cons s295 (good_cons s296 (good_cons s297 (good_cons s298 (good_cons s299 (good_cons s300 (good_cons s301 (good_cons s302 (good_cons s304 (good_cons s307 (good_cons s308 (good_cons s309 (good_cons s310 (good_cons s311 (good_cons s312 (good_cons s322 (good_cons s323 (good_cons s324 (good_cons s326 (good_cons s329 (good_cons s330 (good_cons s331 (good_cons s347 (good_cons s348 (good_cons s349 (good_cons s350 (good_cons s352 (good_cons s595 (good_cons s596 (good_cons s598 (good_cons s601 (good_cons s602 (good_cons s603 (good_cons s604 (good_cons s605 (good_cons s607 (good_cons s610 (good_cons s611 (good_cons s612 (good_cons s614 (good_cons s615 (good_cons s616 (good_cons s617 (good_cons s618 (good_cons s620 (good_cons s623 (good_cons s624 (good_cons s625 (good_cons s627 (good_cons s731 (good_cons s732 (good_cons s733 (good_cons s734 (good_cons s735 (good_cons s736 (good_cons s737 (good_cons s738 (good_cons s739 (good_cons s740 (good_cons s741 (good_cons s742 (good_cons s743 (good_cons s744 (good_cons s770 (good_cons s771 (good_cons s772 (good_cons s773 (good_cons s851 (good_cons s974 (good_cons s975 (good_cons s976 (good_cons s977 (good_cons s978 (good_cons s979 (good_cons s982 (good_cons s983 (good_cons s984 (good_cons s985 (good_cons s988 (good_cons s1088 (good_cons s1089 (good_cons s1090 (good_cons s1091 good_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1135 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1136 : nopt 9 q1136 = false :=
  dead_of [(7, q332), (7, q333), (7, q334), (7, q335), (7, q336), (7, q337), (7, q338), (7, q339), (7, q340), (7, q341), (7, q342), (7, q343), (7, q344), (7, q345), (7, q346), (7, q347), (7, q348), (7, q349), (7, q350), (7, q351), (7, q352), (7, q364), (7, q365), (7, q366), (7, q393), (7, q394), (7, q395), (7, q396), (7, q404), (7, q438), (7, q439), (7, q440), (7, q441), (7, q448), (7, q460), (7, q521), (7, q522), (7, q523), (7, q524), (7, q525), (7, q526), (7, q534), (7, q545), (7, q552), (7, q567), (7, q593), (7, q594), (7, q601), (7, q612), (7, q627), (7, q745), (7, q746), (7, q747), (7, q748), (7, q749), (7, q750), (7, q751), (7, q752), (7, q753), (7, q754), (7, q755), (7, q756), (7, q757), (7, q758), (7, q759), (7, q760), (7, q761), (7, q762), (7, q763), (7, q764), (7, q765), (7, q766), (7, q767), (7, q768), (7, q769), (7, q770), (7, q771), (7, q772), (7, q773), (7, q774), (7, q775), (7, q776), (7, q790), (7, q791), (7, q792), (7, q793), (7, q812), (7, q813), (7, q814), (7, q815), (7, q842), (7, q843), (7, q844), (7, q845), (8, q989)] (good_cons s332 (good_cons s333 (good_cons s334 (good_cons s335 (good_cons s336 (good_cons s337 (good_cons s338 (good_cons s339 (good_cons s340 (good_cons s341 (good_cons s342 (good_cons s343 (good_cons s344 (good_cons s345 (good_cons s346 (good_cons s347 (good_cons s348 (good_cons s349 (good_cons s350 (good_cons s351 (good_cons s352 (good_cons s364 (good_cons s365 (good_cons s366 (good_cons s393 (good_cons s394 (good_cons s395 (good_cons s396 (good_cons s404 (good_cons s438 (good_cons s439 (good_cons s440 (good_cons s441 (good_cons s448 (good_cons s460 (good_cons s521 (good_cons s522 (good_cons s523 (good_cons s524 (good_cons s525 (good_cons s526 (good_cons s534 (good_cons s545 (good_cons s552 (good_cons s567 (good_cons s593 (good_cons s594 (good_cons s601 (good_cons s612 (good_cons s627 (good_cons s745 (good_cons s746 (good_cons s747 (good_cons s748 (good_cons s749 (good_cons s750 (good_cons s751 (good_cons s752 (good_cons s753 (good_cons s754 (good_cons s755 (good_cons s756 (good_cons s757 (good_cons s758 (good_cons s759 (good_cons s760 (good_cons s761 (good_cons s762 (good_cons s763 (good_cons s764 (good_cons s765 (good_cons s766 (good_cons s767 (good_cons s768 (good_cons s769 (good_cons s770 (good_cons s771 (good_cons s772 (good_cons s773 (good_cons s774 (good_cons s775 (good_cons s776 (good_cons s790 (good_cons s791 (good_cons s792 (good_cons s793 (good_cons s812 (good_cons s813 (good_cons s814 (good_cons s815 (good_cons s842 (good_cons s843 (good_cons s844 (good_cons s845 (good_cons s989 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1136 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1137 : nopt 9 q1137 = false :=
  dead_of [(7, q527), (7, q555), (7, q616), (8, q990), (8, q991), (8, q992), (8, q1010), (8, q1027), (8, q1044), (8, q1062)] (good_cons s527 (good_cons s555 (good_cons s616 (good_cons s990 (good_cons s991 (good_cons s992 (good_cons s1010 (good_cons s1027 (good_cons s1044 (good_cons s1062 good_nil)))))))))) 9 q1137 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1138 : nopt 9 q1138 = false :=
  dead_of [(7, q451), (7, q616), (8, q993), (8, q994), (8, q995), (8, q996), (8, q1012), (8, q1026), (8, q1040), (8, q1041), (8, q1066), (8, q1067), (8, q1070), (8, q1084)] (good_cons s451 (good_cons s616 (good_cons s993 (good_cons s994 (good_cons s995 (good_cons s996 (good_cons s1012 (good_cons s1026 (good_cons s1040 (good_cons s1041 (good_cons s1066 (good_cons s1067 (good_cons s1070 (good_cons s1084 good_nil)))))))))))))) 9 q1138 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1139 : nopt 9 q1139 = false :=
  dead_of [(7, q397), (7, q451), (7, q555), (8, q997), (8, q998), (8, q999), (8, q1011), (8, q1045), (8, q1071), (8, q1078)] (good_cons s397 (good_cons s451 (good_cons s555 (good_cons s997 (good_cons s998 (good_cons s999 (good_cons s1011 (good_cons s1045 (good_cons s1071 (good_cons s1078 good_nil)))))))))) 9 q1139 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1140 : nopt 9 q1140 = false :=
  dead_of [(8, q1000), (8, q1001), (8, q1002), (8, q1009), (8, q1013), (8, q1028), (8, q1029), (8, q1033), (8, q1046), (8, q1072), (8, q1074), (8, q1077), (8, q1081), (8, q1088)] (good_cons s1000 (good_cons s1001 (good_cons s1002 (good_cons s1009 (good_cons s1013 (good_cons s1028 (good_cons s1029 (good_cons s1033 (good_cons s1046 (good_cons s1072 (good_cons s1074 (good_cons s1077 (good_cons s1081 (good_cons s1088 good_nil)))))))))))))) 9 q1140 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1141 : nopt 9 q1141 = false :=
  dead_of [(7, q397), (7, q527), (8, q1003), (8, q1004), (8, q1005), (8, q1030), (8, q1075)] (good_cons s397 (good_cons s527 (good_cons s1003 (good_cons s1004 (good_cons s1005 (good_cons s1030 (good_cons s1075 good_nil))))))) 9 q1141 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1142 : nopt 9 q1142 = false :=
  dead_of [(7, q357), (7, q358), (7, q359), (7, q360), (7, q361), (7, q362), (7, q364), (7, q365), (7, q366), (7, q367), (7, q368), (7, q369), (7, q370), (7, q371), (7, q372), (7, q397), (7, q398), (7, q399), (7, q401), (7, q404), (7, q405), (7, q406), (7, q407), (7, q408), (7, q413), (7, q442), (7, q443), (7, q445), (7, q448), (7, q449), (7, q450), (7, q461), (7, q462), (7, q463), (7, q468), (7, q473), (7, q527), (7, q528), (7, q529), (7, q531), (7, q534), (7, q535), (7, q536), (7, q546), (7, q547), (7, q549), (7, q552), (7, q553), (7, q554), (7, q570), (7, q572), (7, q595), (7, q596), (7, q598), (7, q601), (7, q602), (7, q603), (7, q614), (7, q774), (7, q775), (7, q776), (7, q777), (7, q778), (7, q779), (7, q780), (7, q781), (7, q782), (7, q783), (7, q794), (7, q795), (7, q796), (7, q797), (7, q816), (7, q817), (7, q818), (7, q819), (8, q1006), (8, q1007), (8, q1008), (8, q1009), (8, q1010), (8, q1011), (8, q1012), (8, q1025), (8, q1031), (8, q1032), (8, q1047), (8, q1068), (8, q1073), (8, q1076), (8, q1082), (8, q1089)] (good_cons s357 (good_cons s358 (good_cons s359 (good_cons s360 (good_cons s361 (good_cons s362 (good_cons s364 (good_cons s365 (good_cons s366 (good_cons s367 (good_cons s368 (good_cons s369 (good_cons s370 (good_cons s371 (good_cons s372 (good_cons s397 (good_cons s398 (good_cons s399 (good_cons s401 (good_cons s404 (good_cons s405 (good_cons s406 (good_cons s407 (good_cons s408 (good_cons s413 (good_cons s442 (good_cons s443 (good_cons s445 (good_cons s448 (good_cons s449 (good_cons s450 (good_cons s461 (good_cons s462 (good_cons s463 (good_cons s468 (good_cons s473 (good_cons s527 (good_cons s528 (good_cons s529 (good_cons s531 (good_cons s534 (good_cons s535 (good_cons s536 (good_cons s546 (good_cons s547 (good_cons s549 (good_cons s552 (good_cons s553 (good_cons s554 (good_cons s570 (good_cons s572 (good_cons s595 (good_cons s596 (good_cons s598 (good_cons s601 (good_cons s602 (good_cons s603 (good_cons s614 (good_cons s774 (good_cons s775 (good_cons s776 (good_cons s777 (good_cons s778 (good_cons s779 (good_cons s780 (good_cons s781 (good_cons s782 (good_cons s783 (good_cons s794 (good_cons s795 (good_cons s796 (good_cons s797 (good_cons s816 (good_cons s817 (good_cons s818 (good_cons s819 (good_cons s1006 (good_cons s1007 (good_cons s1008 (good_cons s1009 (good_cons s1010 (good_cons s1011 (good_cons s1012 (good_cons s1025 (good_cons s1031 (good_cons s1032 (good_cons s1047 (good_cons s1068 (good_cons s1073 (good_cons s1076 (good_cons s1082 (good_cons s1089 good_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1142 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1143 : nopt 9 q1143 = false :=
  dead_of [(7, q373), (7, q374), (7, q375), (7, q376), (7, q377), (7, q378), (7, q380), (7, q381), (7, q382), (7, q383), (7, q384), (7, q385), (7, q386), (7, q387), (7, q388), (7, q389), (7, q390), (7, q391), (7, q392), (7, q393), (7, q394), (7, q395), (7, q396), (7, q397), (7, q398), (7, q399), (7, q401), (7, q404), (7, q405), (7, q409), (7, q410), (7, q411), (7, q412), (7, q413), (7, q451), (7, q452), (7, q453), (7, q455), (7, q458), (7, q459), (7, q460), (7, q464), (7, q465), (7, q466), (7, q467), (7, q468), (7, q474), (7, q537), (7, q538), (7, q540), (7, q543), (7, q544), (7, q545), (7, q555), (7, q556), (7, q557), (7, q560), (7, q564), (7, q565), (7, q566), (7, q567), (7, q571), (7, q573), (7, q604), (7, q605), (7, q607), (7, q610), (7, q611), (7, q612), (7, q615), (7, q784), (7, q785), (7, q786), (7, q787), (7, q788), (7, q789), (7, q790), (7, q791), (7, q792), (7, q793), (7, q798), (7, q799), (7, q800), (7, q801), (7, q820), (7, q821), (7, q822), (7, q823), (8, q852), (8, q1014), (8, q1015), (8, q1016), (8, q1017), (8, q1018), (8, q1019), (8, q1020), (8, q1021), (8, q1022), (8, q1023), (8, q1024), (8, q1026), (8, q1027), (8, q1029), (8, q1030), (8, q1032), (8, q1048), (8, q1069), (8, q1079), (8, q1080), (8, q1083), (8, q1090)] (good_cons s373 (good_cons s374 (good_cons s375 (good_cons s376 (good_cons s377 (good_cons s378 (good_cons s380 (good_cons s381 (good_cons s382 (good_cons s383 (good_cons s384 (good_cons s385 (good_cons s386 (good_cons s387 (good_cons s388 (good_cons s389 (good_cons s390 (good_cons s391 (good_cons s392 (good_cons s393 (good_cons s394 (good_cons s395 (good_cons s396 (good_cons s397 (good_cons s398 (good_cons s399 (good_cons s401 (good_cons s404 (good_cons s405 (good_cons s409 (good_cons s410 (good_cons s411 (good_cons s412 (good_cons s413 (good_cons s451 (good_cons s452 (good_cons s453 (good_cons s455 (good_cons s458 (good_cons s459 (good_cons s460 (good_cons s464 (good_cons s465 (good_cons s466 (good_cons s467 (good_cons s468 (good_cons s474 (good_cons s537 (good_cons s538 (good_cons s540 (good_cons s543 (good_cons s544 (good_cons s545 (good_cons s555 (good_cons s556 (good_cons s557 (good_cons s560 (good_cons s564 (good_cons s565 (good_cons s566 (good_cons s567 (good_cons s571 (good_cons s573 (good_cons s604 (good_cons s605 (good_cons s607 (good_cons s610 (good_cons s611 (good_cons s612 (good_cons s615 (good_cons s784 (good_cons s785 (good_cons s786 (good_cons s787 (good_cons s788 (good_cons s789 (good_cons s790 (good_cons s791 (good_cons s792 (good_cons s793 (good_cons s798 (good_cons s799 (good_cons s800 (good_cons s801 (good_cons s820 (good_cons s821 (good_cons s822 (good_cons s823 (good_cons s852 (good_cons s1014 (good_cons s1015 (good_cons s1016 (good_cons s1017 (good_cons s1018 (good_cons s1019 (good_cons s1020 (good_cons s1021 (good_cons s1022 (good_cons s1023 (good_cons s1024 (good_cons s1026 (good_cons s1027 (good_cons s1029 (good_cons s1030 (good_cons s1032 (good_cons s1048 (good_cons s1069 (good_cons s1079 (good_cons s1080 (good_cons s1083 (good_cons s1090 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1143 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1144 : nopt 9 q1144 = false :=
  dead_of [(7, q414), (7, q415), (7, q416), (7, q417), (7, q418), (7, q419), (7, q421), (7, q422), (7, q423), (7, q424), (7, q425), (7, q426), (7, q427), (7, q428), (7, q429), (7, q430), (7, q431), (7, q433), (7, q436), (7, q437), (7, q438), (7, q439), (7, q440), (7, q441), (7, q451), (7, q452), (7, q453), (7, q455), (7, q458), (7, q459), (7, q460), (7, q469), (7, q470), (7, q471), (7, q472), (7, q474), (7, q574), (7, q575), (7, q577), (7, q580), (7, q581), (7, q582), (7, q583), (7, q584), (7, q586), (7, q589), (7, q590), (7, q591), (7, q593), (7, q594), (7, q616), (7, q617), (7, q618), (7, q620), (7, q623), (7, q624), (7, q625), (7, q627), (7, q802), (7, q803), (7, q804), (7, q805), (7, q806), (7, q807), (7, q808), (7, q809), (7, q810), (7, q811), (7, q812), (7, q813), (7, q814), (7, q815), (7, q824), (7, q825), (7, q826), (7, q827), (8, q853), (8, q1034), (8, q1035), (8, q1036), (8, q1037), (8, q1038), (8, q1039), (8, q1042), (8, q1043), (8, q1044), (8, q1045), (8, q1048), (8, q1085), (8, q1086), (8, q1087), (8, q1091)] (good_cons s414 (good_cons s415 (good_cons s416 (good_cons s417 (good_cons s418 (good_cons s419 (good_cons s421 (good_cons s422 (good_cons s423 (good_cons s424 (good_cons s425 (good_cons s426 (good_cons s427 (good_cons s428 (good_cons s429 (good_cons s430 (good_cons s431 (good_cons s433 (good_cons s436 (good_cons s437 (good_cons s438 (good_cons s439 (good_cons s440 (good_cons s441 (good_cons s451 (good_cons s452 (good_cons s453 (good_cons s455 (good_cons s458 (good_cons s459 (good_cons s460 (good_cons s469 (good_cons s470 (good_cons s471 (good_cons s472 (good_cons s474 (good_cons s574 (good_cons s575 (good_cons s577 (good_cons s580 (good_cons s581 (good_cons s582 (good_cons s583 (good_cons s584 (good_cons s586 (good_cons s589 (good_cons s590 (good_cons s591 (good_cons s593 (good_cons s594 (good_cons s616 (good_cons s617 (good_cons s618 (good_cons s620 (good_cons s623 (good_cons s624 (good_cons s625 (good_cons s627 (good_cons s802 (good_cons s803 (good_cons s804 (good_cons s805 (good_cons s806 (good_cons s807 (good_cons s808 (good_cons s809 (good_cons s810 (good_cons s811 (good_cons s812 (good_cons s813 (good_cons s814 (good_cons s815 (good_cons s824 (good_cons s825 (good_cons s826 (good_cons s827 (good_cons s853 (good_cons s1034 (good_cons s1035 (good_cons s1036 (good_cons s1037 (good_cons s1038 (good_cons s1039 (good_cons s1042 (good_cons s1043 (good_cons s1044 (good_cons s1045 (good_cons s1048 (good_cons s1085 (good_cons s1086 (good_cons s1087 (good_cons s1091 good_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1144 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem s1145 : nopt 9 q1145 = false :=
  dead_of [(7, q475), (7, q476), (7, q477), (7, q478), (7, q479), (7, q480), (7, q482), (7, q483), (7, q484), (7, q485), (7, q486), (7, q487), (7, q488), (7, q489), (7, q490), (7, q491), (7, q492), (7, q493), (7, q494), (7, q495), (7, q496), (7, q497), (7, q498), (7, q499), (7, q500), (7, q502), (7, q505), (7, q506), (7, q507), (7, q508), (7, q509), (7, q510), (7, q511), (7, q512), (7, q513), (7, q515), (7, q518), (7, q519), (7, q520), (7, q521), (7, q522), (7, q523), (7, q524), (7, q525), (7, q526), (7, q527), (7, q528), (7, q529), (7, q531), (7, q534), (7, q535), (7, q536), (7, q555), (7, q556), (7, q557), (7, q560), (7, q564), (7, q565), (7, q566), (7, q567), (7, q570), (7, q573), (7, q616), (7, q617), (7, q618), (7, q620), (7, q623), (7, q624), (7, q625), (7, q627), (7, q828), (7, q829), (7, q830), (7, q831), (7, q832), (7, q833), (7, q834), (7, q835), (7, q836), (7, q837), (7, q838), (7, q839), (7, q840), (7, q841), (7, q842), (7, q843), (7, q844), (7, q845), (8, q854), (8, q1049), (8, q1050), (8, q1051), (8, q1052), (8, q1053), (8, q1054), (8, q1055), (8, q1056), (8, q1057), (8, q1058), (8, q1059), (8, q1061), (8, q1063), (8, q1064), (8, q1065), (8, q1070), (8, q1071), (8, q1074), (8, q1075), (8, q1076), (8, q1083), (8, q1091)] (good_cons s475 (good_cons s476 (good_cons s477 (good_cons s478 (good_cons s479 (good_cons s480 (good_cons s482 (good_cons s483 (good_cons s484 (good_cons s485 (good_cons s486 (good_cons s487 (good_cons s488 (good_cons s489 (good_cons s490 (good_cons s491 (good_cons s492 (good_cons s493 (good_cons s494 (good_cons s495 (good_cons s496 (good_cons s497 (good_cons s498 (good_cons s499 (good_cons s500 (good_cons s502 (good_cons s505 (good_cons s506 (good_cons s507 (good_cons s508 (good_cons s509 (good_cons s510 (good_cons s511 (good_cons s512 (good_cons s513 (good_cons s515 (good_cons s518 (good_cons s519 (good_cons s520 (good_cons s521 (good_cons s522 (good_cons s523 (good_cons s524 (good_cons s525 (good_cons s526 (good_cons s527 (good_cons s528 (good_cons s529 (good_cons s531 (good_cons s534 (good_cons s535 (good_cons s536 (good_cons s555 (good_cons s556 (good_cons s557 (good_cons s560 (good_cons s564 (good_cons s565 (good_cons s566 (good_cons s567 (good_cons s570 (good_cons s573 (good_cons s616 (good_cons s617 (good_cons s618 (good_cons s620 (good_cons s623 (good_cons s624 (good_cons s625 (good_cons s627 (good_cons s828 (good_cons s829 (good_cons s830 (good_cons s831 (good_cons s832 (good_cons s833 (good_cons s834 (good_cons s835 (good_cons s836 (good_cons s837 (good_cons s838 (good_cons s839 (good_cons s840 (good_cons s841 (good_cons s842 (good_cons s843 (good_cons s844 (good_cons s845 (good_cons s854 (good_cons s1049 (good_cons s1050 (good_cons s1051 (good_cons s1052 (good_cons s1053 (good_cons s1054 (good_cons s1055 (good_cons s1056 (good_cons s1057 (good_cons s1058 (good_cons s1059 (good_cons s1061 (good_cons s1063 (good_cons s1064 (good_cons s1065 (good_cons s1070 (good_cons s1071 (good_cons s1074 (good_cons s1075 (good_cons s1076 (good_cons s1083 (good_cons s1091 good_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 9 q1145 (by decide +kernel)

def Ltop : List (ℕ × List ℕ) := [(9, q1093), (9, q1094), (9, q1095), (9, q1096), (9, q1097), (9, q1098), (9, q1099), (9, q1100), (9, q1101), (9, q1102), (9, q1103), (9, q1104), (9, q1105), (9, q1106), (9, q1107), (9, q1108), (9, q1109), (9, q1110), (9, q1111), (9, q1112), (9, q1113), (9, q1114), (9, q1115), (9, q1116), (9, q1117), (9, q1118), (9, q1119), (9, q1120), (9, q1121), (9, q1122), (9, q1123), (9, q1124), (9, q1125), (9, q1126), (9, q1127), (9, q1128), (9, q1129), (9, q1130), (9, q1131), (9, q1132), (9, q1133), (9, q1134), (9, q1135), (9, q1136), (9, q1137), (9, q1138), (9, q1139), (9, q1140), (9, q1141), (9, q1142), (9, q1143), (9, q1144), (9, q1145)]

theorem gtop : Good Ltop := (good_cons s1093 (good_cons s1094 (good_cons s1095 (good_cons s1096 (good_cons s1097 (good_cons s1098 (good_cons s1099 (good_cons s1100 (good_cons s1101 (good_cons s1102 (good_cons s1103 (good_cons s1104 (good_cons s1105 (good_cons s1106 (good_cons s1107 (good_cons s1108 (good_cons s1109 (good_cons s1110 (good_cons s1111 (good_cons s1112 (good_cons s1113 (good_cons s1114 (good_cons s1115 (good_cons s1116 (good_cons s1117 (good_cons s1118 (good_cons s1119 (good_cons s1120 (good_cons s1121 (good_cons s1122 (good_cons s1123 (good_cons s1124 (good_cons s1125 (good_cons s1126 (good_cons s1127 (good_cons s1128 (good_cons s1129 (good_cons s1130 (good_cons s1131 (good_cons s1132 (good_cons s1133 (good_cons s1134 (good_cons s1135 (good_cons s1136 (good_cons s1137 (good_cons s1138 (good_cons s1139 (good_cons s1140 (good_cons s1141 (good_cons s1142 (good_cons s1143 (good_cons s1144 (good_cons s1145 good_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))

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

end PEqualNP.Outside.L_meta_66069

theorem PEqualNP.Outside.L_meta_66069 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20428205 (5 * i.val + j.val)) C) :=
  fun ⟨C, h1, _, h3, h4⟩ => PEqualNP.Outside.L_meta_66069.main ⟨C, h1, h3, h4⟩
