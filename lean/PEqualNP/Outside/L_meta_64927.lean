import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64927
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1) 64) 0x0) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc0e070381c0e0703) 64) 0x81c0e070381c0e07) 64) 0xc0000000000000ff) 64) 0x80000000000001ff
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x70381c0e070381c) 64) 0xe070381c0e07038) 64) 0x1ff00) 64) 0x3fe00
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x804020100804020) 64) 0x1008040201008040) 64) 0xffffffe0000) 64) 0x1ffffffc0000
def bigNat_5 : Nat := 0x0
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x30180c06030180c0) 64) 0x6030180c06030180) 64) 0x3ffff00000000000) 64) 0x7fffe00000000000
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4120904824120904) 64) 0x8241209048241209) 64) 0x1ff00003fe0000) 64) 0x3fe00007fc0000
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1209048241209048) 64) 0x2412090482412090) 64) 0xc0000007fc0000ff) 64) 0x8000000ff80001ff
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa05028140a050281) 64) 0x40a05028140a0502) 64) 0xff80001ff00) 64) 0x1ff00003fe00
def bigNat_10 : Nat := 0x0
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc86432190c86432) 64) 0x190c86432190c864) 64) 0x3fe0000000000000) 64) 0x7fc0000000000000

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
def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 128 := x.setWidth 128 &&& ~~~((x >>> 128).setWidth 128)
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def target : W := (0 : BitVec 128) ++ (-1 : BitVec 128)

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (128 + i.val) = false

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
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

theorem sep_spec (a : W) (i : Fin 128) : (sep a).getLsbD i.val = true ↔ differs i a := by
  have hi : i.val < 128 := i.isLt
  simp [sep, differs, hi, Nat.add_comm]

theorem cuts_spec (ws : List W) (i : Fin 128) :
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
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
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

def M60 : ℕ := bigNat_0
def P60 : ℕ := bigNat_1

def nsep (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 128) P60))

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

theorem negOne60 : (-1 : BitVec 128).toNat = M60 := by decide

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
  z = 0 ∨ z = BitVec.allOnes 256 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem or_all (x : W) : x ||| BitVec.allOnes 256 = BitVec.allOnes 256 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.or_true]

theorem all_or (x : W) : BitVec.allOnes 256 ||| x = BitVec.allOnes 256 := by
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

def bit (k : Fin 256) (z : W) : Bool := z[k.val]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem bit_zero (k : Fin 256) : (0 : W)[k.val] = false := by
  change (0#256)[k.val] = false
  simp

theorem bit_ones (k : Fin 256) : (BitVec.allOnes 256)[k.val] = true := by
  rw [BitVec.getElem_allOnes]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (BitVec.allOnes 256)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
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
    show ∀ x : W, x &&& BitVec.allOnes 256 = x from fun x => BitVec.and_allOnes]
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
    · exact False.elim ((by decide : target ≠ BitVec.allOnes 256) ones)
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


def inputs : List W := [bigNat_2,bigNat_3,bigNat_4,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_11]
def seed : List W := [bigNat_2,bigNat_3,bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11]
def cellU : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 1, 1, 1, 2, 4, 4, 0, 0, 0, 1, 1, 1, 2, 4, 4, 0, 0, 0, 1, 1, 1, 2, 4, 4, 0, 0, 0, 1, 1, 1, 2, 4, 4, 0, 0, 0, 1, 1, 1, 2, 4, 4, 0, 0, 0, 1, 1, 1, 2, 4, 4, 0, 0, 0, 1, 1, 1, 2, 4, 4, 0, 0, 0, 1, 1, 1, 2, 4, 4, 0, 0, 0, 1, 1, 1, 2, 4, 4, 0, 0, 0, 1, 1, 1, 2, 4, 4, 0, 0, 0, 1, 1, 1, 2, 4, 4, 0, 0, 0, 1, 1, 1, 2, 4, 4, 0, 0, 0, 1, 1, 1, 2, 4, 4, 0, 0, 0, 1, 1, 1, 2, 4, 4, 0, 0]

def cellV : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 1, 0, 2, 4, 0, 1, 4, 4, 1, 2, 0, 2, 4, 0, 1, 4, 4, 1, 2, 0, 2, 4, 0, 1, 4, 4, 1, 2, 0, 2, 4, 0, 1, 4, 4, 1, 2, 0, 2, 4, 0, 1, 4, 4, 1, 2, 0, 2, 4, 0, 1, 4, 4, 1, 2, 0, 2, 4, 0, 1, 4, 4, 1, 2, 0, 2, 4, 0, 1, 4, 4, 1, 2, 0, 2, 4, 0, 1, 4, 4, 1, 2, 0, 2, 4, 0, 1, 4, 4, 1, 2, 0, 2, 4, 0, 1, 4, 4, 1, 2, 0, 2, 4, 0, 1, 4, 4, 1, 2, 0, 2, 4, 0, 1, 4, 4, 1, 2, 0, 2, 4, 0, 1, 4, 4, 1, 2, 0, 2]

def uOf (k : Fin 256) : Fin 5 := Fin.ofNat 5 (cellU.getD k.val 0)

def vOf (k : Fin 256) : Fin 5 := Fin.ofNat 5 (cellV.getD k.val 0)

def graph : Fin 5 → Fin 5 → Bool := (fun (u : Fin 5) (v : Fin 5) => (18332802 : ℕ).testBit (5 * u.val + v.val))

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 256,
    seed.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 256, graph (uOf k) (vOf k) = bit k target := by
  decide +kernel


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem projectionLength (gs : List Gate) (x : List Bool) : (gs.foldl stp x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih => simp [List.foldl_append, stp, ih]; omega

theorem getD_snoc (l : List Bool) (b : Bool) (w : ℕ) :
    (l ++ [b]).getD w false = if w < l.length then l.getD w false else if w = l.length then b else false := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; simp

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (hl : x.length = y.length) (hxy : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (gs.foldl stp x).getD i false = true → (gs.foldl stp y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => simpa using hxy
  | append_singleton gs g ih =>
    have ih := ih fun g' h => hg g' (by simp [h])
    intro i
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, stp]
    rw [getD_snoc, getD_snoc, projectionLength, projectionLength, hl]
    split_ifs
    · exact ih i
    · rcases hg g (by simp) with h | h
      · simp only [h, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id]
        exact fun hh a ha => ih a (hh a ha)
      · simp only [h, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id]
        exact fun ⟨a, ha, hh⟩ => ⟨a, ha, ih a hh⟩
    · simp


theorem oe {n m : ℕ} (u : Fin n) (v : Fin m) (w : ℕ) :
    (oneEach u v).getD w false = true ↔ (w = u.val ∨ w = n + v.val) := by
  simp only [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_ofFn,
    List.getElem?_ofFn]
  split_ifs with h1 h2 <;> simp [Fin.ext_iff] <;> omega

abbrev Sig := BitVec 256
def val (s : List Sig) (i : ℕ) := s.getD i 0
def andOp : GateOp → Bool
  | .and => true
  | _ => false
def comb (op : GateOp) (a b : Sig) : Sig := if andOp op then a &&& b else a ||| b
def calcG (s : List Sig) (g : Gate) : Sig :=
  match g.inputs with
  | [] => if andOp g.op then (BitVec.allOnes 256) else 0
  | [a] => val s a
  | a::b::_ => comb g.op (val s a) (val s b)
def advance (s : List Sig) (g : Gate) := s++[calcG s g]
def fixed (v : Sig) : Bool := v==0 || v==(BitVec.allOnes 256)
def pay (s : List Sig) (g : Gate) : Bool :=
  match g.inputs with
  | a::b::_ => !(fixed (val s a)) && !(fixed (val s b))
  | _ => false
def payments : List Sig → List Gate → ℕ
  | _, [] => 0
  | s, g::gs => (if pay s g then 1 else 0) + payments (advance s g) gs
theorem combFixed (op : GateOp) (a b : Sig) (ha : fixed a) (hb : fixed b) :
    fixed (comb op a b) := by
  simp [fixed] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> cases h : andOp op <;> simp [comb,h,fixed]
theorem getOld (s : List Sig) (g : Gate) (i : ℕ) (h : i≠s.length) :
    val (advance s g) i = val s i := by
  unfold val advance
  by_cases hi : i<s.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
  · have h₁ : s.length ≤ i := by omega
    have h₂ : (s++[calcG s g]).length ≤ i := by simp;omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h₁,List.getElem?_eq_none h₂]
theorem getNew (s : List Sig) (g : Gate) :
    val (advance s g) s.length = calcG s g := by simp [val,advance,List.getD_eq_getElem?_getD]
def cold (s : List Sig) (R : Finset ℕ) := R.filter (fun i => fixed (val s i))
def pull (n : ℕ) (g : Gate) (R : Finset ℕ) : Finset ℕ :=
  if n∈R then R.erase n ∪ g.inputs.toFinset else R
theorem coldNew (s : List Sig) (g : Gate) (R : Finset ℕ) :
    cold s (R.erase s.length) = (cold (advance s g) R).erase s.length := by
  ext i
  by_cases h : i=s.length
  · subst i; simp [cold]
  · simp [cold,h,getOld s g i h,and_assoc,and_left_comm,and_comm]
theorem coldCost (s : List Sig) (g : Gate) (R : Finset ℕ) (arity : g.inputs.length ≤ 2) :
    (cold s (pull s.length g R)).card + (if pay s g then 1 else 0)
       ≤  (cold (advance s g) R).card + 1 := by
  by_cases h : s.length∈R
  · rw [pull,if_pos h]
    have un : cold s (R.erase s.length ∪ g.inputs.toFinset) =
        cold s (R.erase s.length) ∪ cold s g.inputs.toFinset := Finset.filter_union _ _ _
    rw [un,coldNew s g R]
    have bound := Finset.card_union_le ((cold (advance s g) R).erase s.length) (cold s g.inputs.toFinset)
    have le := Finset.card_le_card (Finset.erase_subset s.length (cold (advance s g) R))
    suffices v : (cold s g.inputs.toFinset).card + (if pay s g then 1 else 0)  ≤  1 ∨
        ((cold s g.inputs.toFinset).card  ≤  2 ∧ pay s g=false ∧ fixed (calcG s g)) by
      rcases v with v|⟨v,p,c⟩
      · omega
      · have cm : s.length∈cold (advance s g) R := by simp [cold,getNew,h,c]
        have drop := Finset.card_erase_add_one cm
        rw [p];simp only [Bool.false_eq_true,if_false];omega
    rcases g with ⟨op,ins⟩
    cases ins with
    | nil => left; simp [cold,pay]
    | cons a tail =>
      cases tail with
      | nil => left; simp [cold,pay]; exact (Finset.card_filter_le _ _).trans (by simp)
      | cons b tail =>
        cases tail with
        | cons x xs => simp at arity
        | nil =>
          by_cases aC : fixed (val s a)
          · by_cases bC : fixed (val s b)
            · right
              refine ⟨?_,by simp [pay,aC],combFixed op _ _ aC bC⟩
              exact (Finset.card_filter_le _ _).trans (by simp; exact Finset.card_insert_le _ _)
            · left; simp [cold,pay,aC,bC,Finset.filter_insert,Finset.filter_singleton]
          · by_cases bC : fixed (val s b)
            · left; simp [cold,pay,aC,bC,Finset.filter_insert,Finset.filter_singleton]
            · left; simp [cold,pay,aC,bC,Finset.filter_insert,Finset.filter_singleton]
  · have e : cold s R = cold (advance s g) R := by
      ext i
      by_cases hi : i=s.length
      · subst i; simp [cold,h]
      · simp [cold,getOld s g i hi]
    rw [pull,if_neg h,e];split <;> omega

theorem aLen (gs : List Gate) (s : List Sig) : (gs.foldl advance s).length = s.length+gs.length := by
  induction gs generalizing s with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons,ih,advance];omega
theorem paySnoc (gs : List Gate) (s : List Sig) (g : Gate) :
    payments s (gs++[g])=payments s gs+(if pay (gs.foldl advance s) g then 1 else 0) := by
  induction gs generalizing s with
  | nil => simp [payments] <;> rfl
  | cons a gs ih => simp [payments,List.foldl_cons,ih,Nat.add_assoc] <;> rfl

theorem costCone (s : List Sig) (gs : List Gate) (hg : ∀ g∈gs, g.inputs.length ≤ 2) (R : Finset ℕ) :
    ∃ S : Finset ℕ, (cold s S).card+payments s gs ≤ (cold (gs.foldl advance s) R).card+gs.length ∧
      ∀ (x y : List Bool), x.length=s.length → y.length=s.length →
      (∀ i∈S, x.getD i false=y.getD i false) →
      ∀ w∈R, (gs.foldl stp x).getD w false=(gs.foldl stp y).getD w false := by
  induction gs using List.reverseRecOn generalizing R with
  | nil => exact ⟨R,by simp [payments],fun _ _ _ _ h => h⟩
  | append_singleton gs g ih =>
    let bank := gs.foldl advance s
    let t := s.length+gs.length
    have hl : bank.length=t := aLen gs s
    let R0 := pull t g R
    obtain ⟨S,hcount,heq⟩ := ih (fun a ha => hg a (by simp [ha])) R0
    refine ⟨S,?_,?_⟩
    · have hc := coldCost bank g R (hg g (by simp))
      rw [hl] at hc
      change (cold s S).card+payments s gs ≤ (cold bank R0).card+gs.length at hcount
      change (cold bank R0).card+_ ≤ _ at hc
      rw [paySnoc]
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_cons,List.length_nil]
      change (cold s S).card+(payments s gs+_) ≤ (cold (advance bank g) R).card+_
      change _+(if pay bank g then 1 else 0) ≤ _ at hc
      change (cold s S).card+(payments s gs+(if pay bank g then 1 else 0)) ≤ _ 
      omega
    · intro x y hx hy hxy w hw
      have e := heq x y hx hy hxy
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,stp]
      rw [getD_snoc,getD_snoc,projectionLength,projectionLength,hx,hy]
      split_ifs with h1 h3
      · exact e w (by simp only [R0,pull];split_ifs <;> simp_all [t] <;> omega)
      · have ht : t∈R := by simpa [t] using h3 ▸ hw
        congr 1
        exact List.map_congr_left fun i hi => e i (by simp [R0,pull,ht,hi])
      · rfl


theorem val_new_mem (s b : List Sig) (g : Gate) (h₀ : (0:Sig)∈b) (h₁ : ((BitVec.allOnes 256):Sig)∈b)
    (hs : ∀ i, val s i∈b) (hp : pay s g=false) : calcG s g∈b := by
  have z : ((0 : W)) ∈ b := h₀
  have o : ((BitVec.allOnes 256)) ∈ b := h₁
  have ta (x : Sig) : (BitVec.allOnes 256) &&& x = x := BitVec.allOnes_and
  have atp (x : Sig) : x &&& (BitVec.allOnes 256) = x := BitVec.and_allOnes
  have toP (x : Sig) : (BitVec.allOnes 256) ||| x = (BitVec.allOnes 256) := BitVec.allOnes_or
  have ot (x : Sig) : x ||| (BitVec.allOnes 256) = (BitVec.allOnes 256) := BitVec.or_allOnes
  rcases g with ⟨op,inputs⟩
  cases inputs with
  | nil => cases h : andOp op <;> simp [calcG,h,z,o] <;> first | exact z | exact o
  | cons a tl =>
    cases tl with
    | nil => exact hs a
    | cons c tl =>
      change comb op (val s a) (val s c)∈b
      simp [pay] at hp
      by_cases aC : fixed (val s a)
      · simp [fixed] at aC
        rcases aC with aa|aa <;> cases hop : andOp op <;> simp [comb,aa,hop,hs,z,o,ta,atp,toP,ot] <;> first | exact z | exact o | exact hs _ | exact (show (BitVec.allOnes 256) ||| _ ∈ b by rw [toP]; exact o) | exact (show _ ||| (BitVec.allOnes 256) ∈ b by rw [ot]; exact o) | exact (show (BitVec.allOnes 256) &&& _ ∈ b by rw [ta]; exact hs _) | exact (show _ &&& (BitVec.allOnes 256) ∈ b by rw [atp]; exact hs _)
      · have cC : fixed (val s c) := by
          by_contra h
          simp [pay,aC,h] at hp
        simp [fixed] at cC
        rcases cC with cc|cc <;> cases hop : andOp op <;> simp [comb,cc,hop,hs,z,o,ta,atp,toP,ot] <;> first | exact z | exact o | exact hs _ | exact (show (BitVec.allOnes 256) ||| _ ∈ b by rw [toP]; exact o) | exact (show _ ||| (BitVec.allOnes 256) ∈ b by rw [ot]; exact o) | exact (show (BitVec.allOnes 256) &&& _ ∈ b by rw [ta]; exact hs _) | exact (show _ &&& (BitVec.allOnes 256) ∈ b by rw [atp]; exact hs _)

theorem action_calc (w : List W) (g : Gate) (hg : legal g) : action w g = calcG w g := by
  obtain ⟨op, args⟩ := g
  rcases hg with ⟨hop, cap⟩
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;> simp only [action,calcG,andOp,comb,val,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,ite_true, Bool.false_eq_true,ite_false,BitVec.and_allOnes,show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero]

theorem hold_free (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hp : pay w g = false) : holds av (calcG w g) := by
  classical
  let b := (0:W)::(BitVec.allOnes 256)::av.toList
  have eq (x : W) : x∈b ↔ holds av x := by simp [b,holds]
  exact (eq _).mp (val_new_mem w b g (by simp [b]) (by simp [b])
    (fun i => (eq _).mpr (available_read hw i)) hp)

theorem compilePay (gs : List Gate) (out : ℕ) (hg : ∀ g∈gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u∈w, holds av u)
    (he : val (gs.foldl advance w) out = target) :
    build basicOps target (payments w gs) av := by
  induction gs generalizing w av with
  | nil =>
    change w.getD out 0 = target at he
    have h := he ▸ available_read hw out
    rcases h with h | h | h
    · exact False.elim ((by decide : target ≠ 0) h)
    · exact False.elim ((by decide : target ≠ BitVec.allOnes 256) h)
    · exact h
  | cons g gs ih =>
    let z := calcG w g
    have leg := hg g (by simp)
    have cont (A : Finset W) (hold : ∀ u∈w, holds A u) (new : holds A z) :=
      ih (fun t ht => hg t (by simp [ht])) (advance w g) A (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) he
    cases h : pay w g with
    | false =>
      simpa [payments,h] using cont av hw (hold_free w av hw g h)
    | true =>
      rw [payments,h,if_pos rfl,Nat.one_add]
      have hr := gate_reach w av hw g leg
      rw [action_calc w g leg] at hr
      rcases hr with existing | ⟨a,ha,b,hb,ne,new,op,rep⟩
      · exact Or.inl (cont av hw existing)
      · exact Or.inr ⟨a,ha,b,hb,ne,new,op,
          cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem roots_ok_11 :
    (rootsN (8 + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_0 : ((allKids 8 (inputs.map BitVec.toNat)).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_3 : (((allKids 8 (inputs.map BitVec.toNat)).drop 3).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_6 : (((allKids 8 (inputs.map BitVec.toNat)).drop 6).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_9 : (((allKids 8 (inputs.map BitVec.toNat)).drop 9).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_12 : (((allKids 8 (inputs.map BitVec.toNat)).drop 12).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_15 : (((allKids 8 (inputs.map BitVec.toNat)).drop 15).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_18 : (((allKids 8 (inputs.map BitVec.toNat)).drop 18).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_21 : (((allKids 8 (inputs.map BitVec.toNat)).drop 21).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_24 : (((allKids 8 (inputs.map BitVec.toNat)).drop 24).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_27 : (((allKids 8 (inputs.map BitVec.toNat)).drop 27).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_30 : (((allKids 8 (inputs.map BitVec.toNat)).drop 30).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_33 : (((allKids 8 (inputs.map BitVec.toNat)).drop 33).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_36 : (((allKids 8 (inputs.map BitVec.toNat)).drop 36).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_39 : (((allKids 8 (inputs.map BitVec.toNat)).drop 39).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_42 : (((allKids 8 (inputs.map BitVec.toNat)).drop 42).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_45 : (((allKids 8 (inputs.map BitVec.toNat)).drop 45).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_48 : (((allKids 8 (inputs.map BitVec.toNat)).drop 48).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_51 : (((allKids 8 (inputs.map BitVec.toNat)).drop 51).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_54 : (((allKids 8 (inputs.map BitVec.toNat)).drop 54).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_57 : (((allKids 8 (inputs.map BitVec.toNat)).drop 57).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_60 : (((allKids 8 (inputs.map BitVec.toNat)).drop 60).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_63 : (((allKids 8 (inputs.map BitVec.toNat)).drop 63).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_66 : (((allKids 8 (inputs.map BitVec.toNat)).drop 66).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_69 : (((allKids 8 (inputs.map BitVec.toNat)).drop 69).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_72 : (((allKids 8 (inputs.map BitVec.toNat)).drop 72).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_75 : (((allKids 8 (inputs.map BitVec.toNat)).drop 75).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_78 : (((allKids 8 (inputs.map BitVec.toNat)).drop 78).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_81 : (((allKids 8 (inputs.map BitVec.toNat)).drop 81).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_84 : (((allKids 8 (inputs.map BitVec.toNat)).drop 84).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_87 : (((allKids 8 (inputs.map BitVec.toNat)).drop 87).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_90 : (((allKids 8 (inputs.map BitVec.toNat)).drop 90).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_93 : (((allKids 8 (inputs.map BitVec.toNat)).drop 93).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_96 : (((allKids 8 (inputs.map BitVec.toNat)).drop 96).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_99 : (((allKids 8 (inputs.map BitVec.toNat)).drop 99).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_102 : (((allKids 8 (inputs.map BitVec.toNat)).drop 102).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_105 : (((allKids 8 (inputs.map BitVec.toNat)).drop 105).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_108 : (((allKids 8 (inputs.map BitVec.toNat)).drop 108).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_111 : (((allKids 8 (inputs.map BitVec.toNat)).drop 111).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_114 : (((allKids 8 (inputs.map BitVec.toNat)).drop 114).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_117 : (((allKids 8 (inputs.map BitVec.toNat)).drop 117).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_120 : (((allKids 8 (inputs.map BitVec.toNat)).drop 120).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_123 : (((allKids 8 (inputs.map BitVec.toNat)).drop 123).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_126 : (((allKids 8 (inputs.map BitVec.toNat)).drop 126).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_129 : (((allKids 8 (inputs.map BitVec.toNat)).drop 129).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_132 : (((allKids 8 (inputs.map BitVec.toNat)).drop 132).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_135 : (((allKids 8 (inputs.map BitVec.toNat)).drop 135).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_138 : (((allKids 8 (inputs.map BitVec.toNat)).drop 138).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_141 : (((allKids 8 (inputs.map BitVec.toNat)).drop 141).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_144 : (((allKids 8 (inputs.map BitVec.toNat)).drop 144).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_147 : (((allKids 8 (inputs.map BitVec.toNat)).drop 147).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_150 : (((allKids 8 (inputs.map BitVec.toNat)).drop 150).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_153 : (((allKids 8 (inputs.map BitVec.toNat)).drop 153).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_156 : (((allKids 8 (inputs.map BitVec.toNat)).drop 156).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_159 : (((allKids 8 (inputs.map BitVec.toNat)).drop 159).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_162 : (((allKids 8 (inputs.map BitVec.toNat)).drop 162).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_165 : (((allKids 8 (inputs.map BitVec.toNat)).drop 165).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_168 : (((allKids 8 (inputs.map BitVec.toNat)).drop 168).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_171 : (((allKids 8 (inputs.map BitVec.toNat)).drop 171).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_174 : (((allKids 8 (inputs.map BitVec.toNat)).drop 174).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_177 : (((allKids 8 (inputs.map BitVec.toNat)).drop 177).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_180 : (((allKids 8 (inputs.map BitVec.toNat)).drop 180).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_183 : (((allKids 8 (inputs.map BitVec.toNat)).drop 183).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_186 : (((allKids 8 (inputs.map BitVec.toNat)).drop 186).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_189 : (((allKids 8 (inputs.map BitVec.toNat)).drop 189).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_192 : (((allKids 8 (inputs.map BitVec.toNat)).drop 192).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_195 : (((allKids 8 (inputs.map BitVec.toNat)).drop 195).take 3).all (dead 8) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem block_198 : ((allKids 8 (inputs.map BitVec.toNat)).drop 198).all (dead 8) = true := by decide +kernel

theorem tail_195 : ((allKids 8 (inputs.map BitVec.toNat)).drop 195).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 195 3 198 rfl block_195 block_198

theorem tail_192 : ((allKids 8 (inputs.map BitVec.toNat)).drop 192).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 192 3 195 rfl block_192 tail_195

theorem tail_189 : ((allKids 8 (inputs.map BitVec.toNat)).drop 189).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 189 3 192 rfl block_189 tail_192

theorem tail_186 : ((allKids 8 (inputs.map BitVec.toNat)).drop 186).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 186 3 189 rfl block_186 tail_189

theorem tail_183 : ((allKids 8 (inputs.map BitVec.toNat)).drop 183).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 183 3 186 rfl block_183 tail_186

theorem tail_180 : ((allKids 8 (inputs.map BitVec.toNat)).drop 180).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 180 3 183 rfl block_180 tail_183

theorem tail_177 : ((allKids 8 (inputs.map BitVec.toNat)).drop 177).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 177 3 180 rfl block_177 tail_180

theorem tail_174 : ((allKids 8 (inputs.map BitVec.toNat)).drop 174).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 174 3 177 rfl block_174 tail_177

theorem tail_171 : ((allKids 8 (inputs.map BitVec.toNat)).drop 171).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 171 3 174 rfl block_171 tail_174

theorem tail_168 : ((allKids 8 (inputs.map BitVec.toNat)).drop 168).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 168 3 171 rfl block_168 tail_171

theorem tail_165 : ((allKids 8 (inputs.map BitVec.toNat)).drop 165).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 165 3 168 rfl block_165 tail_168

theorem tail_162 : ((allKids 8 (inputs.map BitVec.toNat)).drop 162).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 162 3 165 rfl block_162 tail_165

theorem tail_159 : ((allKids 8 (inputs.map BitVec.toNat)).drop 159).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 159 3 162 rfl block_159 tail_162

theorem tail_156 : ((allKids 8 (inputs.map BitVec.toNat)).drop 156).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 156 3 159 rfl block_156 tail_159

theorem tail_153 : ((allKids 8 (inputs.map BitVec.toNat)).drop 153).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 153 3 156 rfl block_153 tail_156

theorem tail_150 : ((allKids 8 (inputs.map BitVec.toNat)).drop 150).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 150 3 153 rfl block_150 tail_153

theorem tail_147 : ((allKids 8 (inputs.map BitVec.toNat)).drop 147).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 147 3 150 rfl block_147 tail_150

theorem tail_144 : ((allKids 8 (inputs.map BitVec.toNat)).drop 144).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 144 3 147 rfl block_144 tail_147

theorem tail_141 : ((allKids 8 (inputs.map BitVec.toNat)).drop 141).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 141 3 144 rfl block_141 tail_144

theorem tail_138 : ((allKids 8 (inputs.map BitVec.toNat)).drop 138).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 138 3 141 rfl block_138 tail_141

theorem tail_135 : ((allKids 8 (inputs.map BitVec.toNat)).drop 135).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 135 3 138 rfl block_135 tail_138

theorem tail_132 : ((allKids 8 (inputs.map BitVec.toNat)).drop 132).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 132 3 135 rfl block_132 tail_135

theorem tail_129 : ((allKids 8 (inputs.map BitVec.toNat)).drop 129).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 129 3 132 rfl block_129 tail_132

theorem tail_126 : ((allKids 8 (inputs.map BitVec.toNat)).drop 126).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 126 3 129 rfl block_126 tail_129

theorem tail_123 : ((allKids 8 (inputs.map BitVec.toNat)).drop 123).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 123 3 126 rfl block_123 tail_126

theorem tail_120 : ((allKids 8 (inputs.map BitVec.toNat)).drop 120).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 120 3 123 rfl block_120 tail_123

theorem tail_117 : ((allKids 8 (inputs.map BitVec.toNat)).drop 117).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 117 3 120 rfl block_117 tail_120

theorem tail_114 : ((allKids 8 (inputs.map BitVec.toNat)).drop 114).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 114 3 117 rfl block_114 tail_117

theorem tail_111 : ((allKids 8 (inputs.map BitVec.toNat)).drop 111).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 111 3 114 rfl block_111 tail_114

theorem tail_108 : ((allKids 8 (inputs.map BitVec.toNat)).drop 108).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 108 3 111 rfl block_108 tail_111

theorem tail_105 : ((allKids 8 (inputs.map BitVec.toNat)).drop 105).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 105 3 108 rfl block_105 tail_108

theorem tail_102 : ((allKids 8 (inputs.map BitVec.toNat)).drop 102).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 102 3 105 rfl block_102 tail_105

theorem tail_99 : ((allKids 8 (inputs.map BitVec.toNat)).drop 99).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 99 3 102 rfl block_99 tail_102

theorem tail_96 : ((allKids 8 (inputs.map BitVec.toNat)).drop 96).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 96 3 99 rfl block_96 tail_99

theorem tail_93 : ((allKids 8 (inputs.map BitVec.toNat)).drop 93).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 93 3 96 rfl block_93 tail_96

theorem tail_90 : ((allKids 8 (inputs.map BitVec.toNat)).drop 90).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 90 3 93 rfl block_90 tail_93

theorem tail_87 : ((allKids 8 (inputs.map BitVec.toNat)).drop 87).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 87 3 90 rfl block_87 tail_90

theorem tail_84 : ((allKids 8 (inputs.map BitVec.toNat)).drop 84).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 84 3 87 rfl block_84 tail_87

theorem tail_81 : ((allKids 8 (inputs.map BitVec.toNat)).drop 81).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 81 3 84 rfl block_81 tail_84

theorem tail_78 : ((allKids 8 (inputs.map BitVec.toNat)).drop 78).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 78 3 81 rfl block_78 tail_81

theorem tail_75 : ((allKids 8 (inputs.map BitVec.toNat)).drop 75).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 75 3 78 rfl block_75 tail_78

theorem tail_72 : ((allKids 8 (inputs.map BitVec.toNat)).drop 72).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 72 3 75 rfl block_72 tail_75

theorem tail_69 : ((allKids 8 (inputs.map BitVec.toNat)).drop 69).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 69 3 72 rfl block_69 tail_72

theorem tail_66 : ((allKids 8 (inputs.map BitVec.toNat)).drop 66).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 66 3 69 rfl block_66 tail_69

theorem tail_63 : ((allKids 8 (inputs.map BitVec.toNat)).drop 63).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 63 3 66 rfl block_63 tail_66

theorem tail_60 : ((allKids 8 (inputs.map BitVec.toNat)).drop 60).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 60 3 63 rfl block_60 tail_63

theorem tail_57 : ((allKids 8 (inputs.map BitVec.toNat)).drop 57).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 57 3 60 rfl block_57 tail_60

theorem tail_54 : ((allKids 8 (inputs.map BitVec.toNat)).drop 54).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 54 3 57 rfl block_54 tail_57

theorem tail_51 : ((allKids 8 (inputs.map BitVec.toNat)).drop 51).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 51 3 54 rfl block_51 tail_54

theorem tail_48 : ((allKids 8 (inputs.map BitVec.toNat)).drop 48).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 48 3 51 rfl block_48 tail_51

theorem tail_45 : ((allKids 8 (inputs.map BitVec.toNat)).drop 45).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 45 3 48 rfl block_45 tail_48

theorem tail_42 : ((allKids 8 (inputs.map BitVec.toNat)).drop 42).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 42 3 45 rfl block_42 tail_45

theorem tail_39 : ((allKids 8 (inputs.map BitVec.toNat)).drop 39).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 39 3 42 rfl block_39 tail_42

theorem tail_36 : ((allKids 8 (inputs.map BitVec.toNat)).drop 36).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 36 3 39 rfl block_36 tail_39

theorem tail_33 : ((allKids 8 (inputs.map BitVec.toNat)).drop 33).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 33 3 36 rfl block_33 tail_36

theorem tail_30 : ((allKids 8 (inputs.map BitVec.toNat)).drop 30).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 30 3 33 rfl block_30 tail_33

theorem tail_27 : ((allKids 8 (inputs.map BitVec.toNat)).drop 27).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 27 3 30 rfl block_27 tail_30

theorem tail_24 : ((allKids 8 (inputs.map BitVec.toNat)).drop 24).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 24 3 27 rfl block_24 tail_27

theorem tail_21 : ((allKids 8 (inputs.map BitVec.toNat)).drop 21).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 21 3 24 rfl block_21 tail_24

theorem tail_18 : ((allKids 8 (inputs.map BitVec.toNat)).drop 18).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 18 3 21 rfl block_18 tail_21

theorem tail_15 : ((allKids 8 (inputs.map BitVec.toNat)).drop 15).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 15 3 18 rfl block_15 tail_18

theorem tail_12 : ((allKids 8 (inputs.map BitVec.toNat)).drop 12).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 12 3 15 rfl block_12 tail_15

theorem tail_9 : ((allKids 8 (inputs.map BitVec.toNat)).drop 9).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 9 3 12 rfl block_9 tail_12

theorem tail_6 : ((allKids 8 (inputs.map BitVec.toNat)).drop 6).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 6 3 9 rfl block_6 tail_9

theorem tail_3 : ((allKids 8 (inputs.map BitVec.toNat)).drop 3).all (dead 8) = true :=
  all_next (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 3 3 6 rfl block_3 tail_6

theorem kids_ok_11 : (allKids 8 (inputs.map BitVec.toNat)).all (dead 8) = true :=
  all_first (dead 8) (allKids 8 (inputs.map BitVec.toNat)) 3 block_0 tail_3


theorem sampled (C : Circuit) (hm : Monotone2 C) (rep : Represents graph C) :
    val (C.gates.foldl advance seed) C.output = target := by
  have ev (gs : List Gate) (legalG : ∀ g∈gs, legal g) (w : List W) (k : Fin 256) :
      (gs.foldl advance w).map (bit k) = gs.foldl step (w.map (bit k)) := by
    induction gs generalizing w with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons,List.foldl_cons,ih (fun a ha => legalG a (by simp [ha]))]
      congr 1
      rw [action_spec w g (legalG g (by simp)) k,action_calc w g (legalG g (by simp))]
      rfl
  apply BitVec.eq_of_getElem_eq
  intro i hi
  let k : Fin 256 := ⟨i,hi⟩
  change bit k (val _ _) = bit k target
  unfold val
  rw [← read_bit _ _ k,ev C.gates (fun g hg => hm g hg),sample_inputs]
  exact (rep (uOf k) (vOf k)).trans (sample_target k)

def rawOutside : Finset (Fin 10) := ([3,8] : List (Fin 10)).toFinset
theorem forces : ∀ k∈rawOutside, ∃ u v u' v' : Fin 5, graph u v=true ∧ graph u' v'=false ∧
    (u.val=k.val ∨ u=u') ∧ (5+v.val=k.val ∨ v=v') := by decide +kernel
theorem outsideFixed : ∀ k∈rawOutside, fixed (val seed k.val)=true := by decide +kernel
theorem impossible (C : Circuit) (hM : Monotone2 C) (hR : Represents graph C) (small : C.size ≤ 11) : False := by
  let emb : Fin 10 ↪ Nat := ⟨Fin.val,Fin.val_injective⟩
  let K := rawOutside.map emb
  have hK : ∀ k∈K, ∃ u v u' v' : Fin 5, graph u v=true ∧ graph u' v'=false ∧
      (u.val=k ∨ u=u') ∧ (5+v.val=k ∨ v=v') := by
    intro k hk
    obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hk
    exact forces x hx
  obtain ⟨R',hc,hR'⟩:=costCone seed C.gates (fun g hg => (hM g hg).2) {C.output}
  have hsub : K ⊆ R' := by
    intro k hk
    by_contra hk'
    obtain ⟨u, v, u', v', h1, h2, h3, h4⟩ := hK k hk
    have e1 := hR u v
    have e2 := hR u' v'
    have hx : (oneEach u v).length = seed.length := by simp [oneEach,seed]
    have hyD : ∀ i, ((oneEach u v).set k false).getD i false =
        if i = k then false else (oneEach u v).getD i false := by
      intro i
      rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
      by_cases h : k = i
      · subst h; simp only [ite_true]; split_ifs <;> rfl
      · simp [h, Ne.symm h]
    have eq := hR' (oneEach u v) ((oneEach u v).set k false) hx (by simp [hx])
      (fun i hi => by
        rw [hyD]; split_ifs with h
        · exact absurd (h ▸ hi) hk'
        · rfl) _ (Finset.mem_singleton_self _)
    have := mono C.gates (fun g hg => by simpa using (hM g hg).1) ((oneEach u v).set k false)
      (oneEach u' v') (by simp [oneEach]) (fun i hi => by
        rw [hyD] at hi
        split_ifs at hi with h
        rw [oe] at hi ⊢
        rcases hi with rfl | rfl
        · rcases h3 with h3 | rfl
          · exact absurd h3 h
          · exact Or.inl rfl
        · rcases h4 with h4 | rfl
          · exact absurd h4 h
          · exact Or.inr rfl) C.output
    simp only [Circuit.eval, Circuit.wires] at e1 e2
    change (C.gates.foldl stp _).getD _ _ = _ at e1 e2
    rw [e1, h1] at eq
    rw [e2, h2] at this
    exact absurd (this eq.symm) (by simp)

  have incl : K ⊆ cold seed R' := by
    intro k hk
    have hr := hsub hk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hk
    exact Finset.mem_filter.mpr ⟨hr,outsideFixed x hx⟩
  have kr := Finset.card_le_card incl
  have kc : K.card=2 := by rw [Finset.card_map];decide +kernel
  have sig := sampled C hM hR
  have finalEmpty : cold (C.gates.foldl advance seed) {C.output}=∅ := by
    ext x
    simp only [cold,Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
    rintro rfl
    rw [sig]
    decide +kernel
  rw [finalEmpty,Finset.card_empty,zero_add] at hc
  change C.gates.length ≤ 11 at small
  have budget : payments seed C.gates ≤ 9 := by omega

  have hold : ∀ w∈seed, holds inputs.toFinset w := by
    intro w hw
    simp only [seed,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold holds <;> decide +kernel
  have run := compilePay C.gates C.output (fun g hg => hM g hg) seed inputs.toFinset hold sig
  have lift : ∀ {a b : ℕ}, a ≤ b → build basicOps target a inputs.toFinset →
      build basicOps target b inputs.toFinset := by
    intro a b h hr
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact refute 8 inputs (by decide) roots_ok_11 kids_ok_11 target rfl (lift budget run)

end PEqualNP.Outside.L_meta_64927

theorem PEqualNP.Outside.L_meta_64927 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332802 (5 * i.val + j.val)) C)) := by
  rintro ⟨C,mono,_,size,rep⟩
  exact PEqualNP.Outside.L_meta_64927.impossible C mono rep size
