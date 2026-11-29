import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_23510

def bigNat_0 : Nat := 0xffffffffffffffff
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft ((0x1)) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft ((0x303030303030303)) 64) 0xffff
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft ((0xc0c0c0c0c0c0c0c)) 64) 0xffff0000
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft ((0x3030303030303030)) 64) 0xffff00000000
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft ((0xc0c0c0c0c0c0c0c0)) 64) 0xffff000000000000
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft ((0x4141414141414141)) 64) 0xff00ff0000
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft ((0x606060606060606)) 64) 0xffff0000000000
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft ((0x1818181818181818)) 64) 0xff000000000000ff
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft ((0xa0a0a0a0a0a0a0a0)) 64) 0xff00ff00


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
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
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

def M60 : ℕ := bigNat_0
def P60 : ℕ := bigNat_1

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

noncomputable section Sym

def permN (prm : List ℕ) (x : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => ((x >>> p) &&& 1) ||| (ih <<< 1)) prm

def symN (prm : List ℕ) (x : ℕ) : ℕ := permN prm x % 2 ^ 128

def symW (prm : List ℕ) (w : W) : W := BitVec.ofNat 128 (permN prm w.toNat)

def okSym (prm : List ℕ) : Bool :=
  decide (prm.length = 128) && ((List.range 128).all (fun i => decide (i ∈ prm)) &&
    decide (permN prm M60 = M60))

def symCover (syms reps : List (List ℕ)) (c : List ℕ) : Bool :=
  syms.any (fun prm => reps.any (fun e => decide (isort (c.map (symN prm)) = isort e)))

theorem testBit_permN (x : ℕ) (prm : List ℕ) : ∀ j : ℕ,
    (permN prm x).testBit j = (decide (j < prm.length) && x.testBit (prm.getD j 0)) := by
  induction prm with
  | nil =>
    intro j
    have e : permN [] x = 0 := rfl
    rw [e, Nat.zero_testBit]
    simp
  | cons p ps ih =>
    intro j
    have e : permN (p :: ps) x = ((x >>> p) &&& 1) ||| (permN ps x <<< 1) := rfl
    rw [e, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    cases j with
    | zero => simp
    | succ i =>
      have h1 : (1 : ℕ).testBit (i + 1) = false := by
        rw [Nat.testBit_add_one]
        exact Nat.zero_testBit i
      simp [h1, ih]

theorem getLsbD_symW (prm : List ℕ) (w : W) (j : ℕ) :
    (symW prm w).getLsbD j =
      (decide (j < 128) && (decide (j < prm.length) && w.getLsbD (prm.getD j 0))) := by
  unfold symW
  rw [BitVec.getLsbD_ofNat, testBit_permN, BitVec.testBit_toNat]

theorem symW_and (prm : List ℕ) (a b : W) : symW prm (a &&& b) = symW prm a &&& symW prm b := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro j _
  simp only [BitVec.getLsbD_and, getLsbD_symW]
  generalize decide (j < 128) = c1
  generalize decide (j < prm.length) = c2
  generalize a.getLsbD (prm.getD j 0) = c3
  generalize b.getLsbD (prm.getD j 0) = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl

theorem symW_or (prm : List ℕ) (a b : W) : symW prm (a ||| b) = symW prm a ||| symW prm b := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro j _
  simp only [BitVec.getLsbD_or, getLsbD_symW]
  generalize decide (j < 128) = c1
  generalize decide (j < prm.length) = c2
  generalize a.getLsbD (prm.getD j 0) = c3
  generalize b.getLsbD (prm.getD j 0) = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl

theorem symW_inj {prm : List ℕ} (hl : prm.length = 128) (hall : ∀ i, i < 128 → i ∈ prm) :
    Function.Injective (symW prm) := by
  intro a b e
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp (hall i hi)
  have hj2 : j < 128 := hl ▸ hj
  have hd : prm.getD j 0 = i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hji]
  have ha := getLsbD_symW prm a j
  have hb := getLsbD_symW prm b j
  rw [e, hb, hd] at ha
  simpa [hj2, hj] using ha.symm

theorem okSym_spec {prm : List ℕ} (h : okSym prm = true) :
    prm.length = 128 ∧ (∀ i, i < 128 → i ∈ prm) ∧ permN prm M60 = M60 := by
  simp only [okSym, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, fun i hi => h2 i hi, h3⟩

theorem target_toNat : target.toNat = M60 := by decide +kernel

theorem M60_mod : M60 % 2 ^ 128 = M60 := by decide +kernel

theorem symW_target {prm : List ℕ} (h : permN prm M60 = M60) : symW prm target = target := by
  apply BitVec.eq_of_toNat_eq
  unfold symW
  rw [BitVec.toNat_ofNat, target_toNat, h, M60_mod]

theorem symW_toNat (prm : List ℕ) (w : W) : (symW prm w).toNat = symN prm w.toNat := by
  unfold symW symN
  rw [BitVec.toNat_ofNat]

theorem map_symW (prm : List ℕ) (l : List W) :
    (l.map (symW prm)).map BitVec.toNat = (l.map BitVec.toNat).map (symN prm) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, symW_toNat, ih]

theorem toFinset_map_symW (prm : List ℕ) (l : List W) :
    (l.map (symW prm)).toFinset = l.toFinset.image (symW prm) := by
  ext x
  simp

theorem symCover_spec {syms reps : List (List ℕ)} {c : List ℕ} (h : symCover syms reps c = true) :
    ∃ prm ∈ syms, ∃ e ∈ reps, isort (c.map (symN prm)) = isort e := by
  simp only [symCover, List.any_eq_true, decide_eq_true_eq] at h
  exact h

theorem live_map {f : W → W} (hf : Function.Injective f)
    (hand : ∀ a b, f (a &&& b) = f a &&& f b) (hor : ∀ a b, f (a ||| b) = f a ||| f b)
    {g : W} (hg : f g = g) : ∀ (k : ℕ) (s : Finset W),
    live basicOps g k s → live basicOps g k (s.image f) := by
  intro k
  induction k with
  | zero =>
    intro s h
    change s = {g} at h
    change s.image f = {g}
    rw [h, Finset.image_singleton, hg]
  | succ k ih =>
    intro s h
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact Or.inl (ih _ skip)
    · refine Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => hab (hf e), f z, ?_, ?_, rest.image f, ?_, ?_⟩
      · simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
          or_false] at hz ⊢
        rcases hz with rfl | rfl
        · exact .inl (hand a b)
        · exact .inr (hor a b)
      · rw [hf.mem_finset_image]
        exact hout
      · rw [Finset.image_insert, Finset.image_insert]
      · have t2 := ih _ tail
        rwa [Finset.image_insert] at t2

theorem refuteS (m : ℕ) (inputs : List W) (hnd : inputs.Nodup) (syms reps : List (List ℕ))
    (hs : syms.all okSym = true)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hc : (allKids m (inputs.map BitVec.toNat)).all (symCover syms reps) = true)
    (hr : reps.all (dead m) = true) :
    ∀ t, t = target → build basicOps t (m + 1) inputs.toFinset → False := by
  intro g hg hb
  classical
  obtain ⟨s, hs0, hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs0 hw)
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
  · obtain ⟨prm, hpm, e, hem, heq⟩ :=
      symCover_spec (List.all_eq_true.mp hc _ (List.mem_flatMap.mpr ⟨_, hroot, hmem⟩))
    obtain ⟨hlen, hall, hM⟩ := okSym_spec (List.all_eq_true.mp hs prm hpm)
    have hinj := symW_inj hlen hall
    have hdn : (cW.map (symW prm)).Nodup := List.Nodup.map hinj hcn
    have hdl : live basicOps g m (cW.map (symW prm)).toFinset := by
      rw [toFinset_map_symW]
      exact live_map hinj (symW_and prm) (symW_or prm) (by rw [hg]; exact symW_target hM) m _ hcl
    have hp := isortW_perm (cW.map (symW prm))
    have e2 : (isortW (cW.map (symW prm))).toFinset = (cW.map (symW prm)).toFinset :=
      List.toFinset_eq_of_perm _ _ hp
    have run := nopt_complete hg m (isortW (cW.map (symW prm))) (hp.nodup_iff.mpr hdn) (e2 ▸ hdl)
    rw [isortW_map, map_symW, heq] at run
    have hd := List.all_eq_true.mp hr e hem
    rw [dead_eq, run] at hd
    exact absurd hd (by decide)

end Sym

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

def inputs : List W := [bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9]

def cellU : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3]

def cellV : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1, 1, 2, 2, 3, 0, 3, 0, 1, 1, 2, 2, 3, 0, 3, 0, 1, 1, 2, 2, 3, 0, 3, 0, 1, 1, 2, 2, 3, 0, 3, 0, 1, 1, 2, 2, 3, 0, 3, 0, 1, 1, 2, 2, 3, 0, 3, 0, 1, 1, 2, 2, 3, 0, 3, 0, 1, 1, 2, 2, 3, 0, 3]

def uOf (k : Fin 128) : Fin 4 := Fin.ofNat 4 (cellU.getD k.val 0)

def vOf (k : Fin 128) : Fin 4 := Fin.ofNat 4 (cellV.getD k.val 0)

def graph : Fin 4 → Fin 4 → Bool := (fun u v : Fin 4 => decide (v.val ≠ u.val ∧ v.val ≠ (u.val + 1) % 4))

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
    (rootsN (9 + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

def symsL : List (List ℕ) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
   27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50,
   51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
   75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98,
   99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117,
   118, 119, 120, 121, 122, 123, 124, 125, 126, 127],
  [41, 42, 43, 44, 45, 47, 40, 46, 49, 50, 51, 52, 53, 55, 48, 54, 1, 2, 3, 4, 5, 7, 0, 6, 57, 58,
   59, 60, 61, 63, 56, 62, 9, 10, 11, 12, 13, 15, 8, 14, 25, 26, 27, 28, 29, 31, 24, 30, 17, 18, 19,
   20, 21, 23, 16, 22, 33, 34, 35, 36, 37, 39, 32, 38, 105, 106, 107, 108, 109, 111, 104, 110, 113,
   114, 115, 116, 117, 119, 112, 118, 65, 66, 67, 68, 69, 71, 64, 70, 121, 122, 123, 124, 125, 127,
   120, 126, 73, 74, 75, 76, 77, 79, 72, 78, 89, 90, 91, 92, 93, 95, 88, 94, 81, 82, 83, 84, 85, 87,
   80, 86, 97, 98, 99, 100, 101, 103, 96, 102],
  [32, 38, 39, 37, 36, 35, 33, 34, 16, 22, 23, 21, 20, 19, 17, 18, 8, 14, 15, 13, 12, 11, 9, 10, 24,
   30, 31, 29, 28, 27, 25, 26, 0, 6, 7, 5, 4, 3, 1, 2, 56, 62, 63, 61, 60, 59, 57, 58, 48, 54, 55,
   53, 52, 51, 49, 50, 40, 46, 47, 45, 44, 43, 41, 42, 96, 102, 103, 101, 100, 99, 97, 98, 80, 86,
   87, 85, 84, 83, 81, 82, 72, 78, 79, 77, 76, 75, 73, 74, 88, 94, 95, 93, 92, 91, 89, 90, 64, 70,
   71, 69, 68, 67, 65, 66, 120, 126, 127, 125, 124, 123, 121, 122, 112, 118, 119, 117, 116, 115,
   113, 114, 104, 110, 111, 109, 108, 107, 105, 106],
  [9, 8, 14, 15, 13, 12, 10, 11, 1, 0, 6, 7, 5, 4, 2, 3, 49, 48, 54, 55, 53, 52, 50, 51, 57, 56, 62,
   63, 61, 60, 58, 59, 41, 40, 46, 47, 45, 44, 42, 43, 33, 32, 38, 39, 37, 36, 34, 35, 17, 16, 22,
   23, 21, 20, 18, 19, 25, 24, 30, 31, 29, 28, 26, 27, 73, 72, 78, 79, 77, 76, 74, 75, 65, 64, 70,
   71, 69, 68, 66, 67, 113, 112, 118, 119, 117, 116, 114, 115, 121, 120, 126, 127, 125, 124, 122,
   123, 105, 104, 110, 111, 109, 108, 106, 107, 97, 96, 102, 103, 101, 100, 98, 99, 81, 80, 86, 87,
   85, 84, 82, 83, 89, 88, 94, 95, 93, 92, 90, 91],
  [19, 18, 17, 16, 22, 23, 20, 21, 27, 26, 25, 24, 30, 31, 28, 29, 3, 2, 1, 0, 6, 7, 4, 5, 11, 10,
   9, 8, 14, 15, 12, 13, 59, 58, 57, 56, 62, 63, 60, 61, 51, 50, 49, 48, 54, 55, 52, 53, 43, 42, 41,
   40, 46, 47, 44, 45, 35, 34, 33, 32, 38, 39, 36, 37, 83, 82, 81, 80, 86, 87, 84, 85, 91, 90, 89,
   88, 94, 95, 92, 93, 67, 66, 65, 64, 70, 71, 68, 69, 75, 74, 73, 72, 78, 79, 76, 77, 123, 122,
   121, 120, 126, 127, 124, 125, 115, 114, 113, 112, 118, 119, 116, 117, 107, 106, 105, 104, 110,
   111, 108, 109, 99, 98, 97, 96, 102, 103, 100, 101],
  [50, 49, 48, 54, 55, 53, 51, 52, 42, 41, 40, 46, 47, 45, 43, 44, 18, 17, 16, 22, 23, 21, 19, 20,
   34, 33, 32, 38, 39, 37, 35, 36, 26, 25, 24, 30, 31, 29, 27, 28, 10, 9, 8, 14, 15, 13, 11, 12, 2,
   1, 0, 6, 7, 5, 3, 4, 58, 57, 56, 62, 63, 61, 59, 60, 114, 113, 112, 118, 119, 117, 115, 116, 106,
   105, 104, 110, 111, 109, 107, 108, 82, 81, 80, 86, 87, 85, 83, 84, 98, 97, 96, 102, 103, 101, 99,
   100, 90, 89, 88, 94, 95, 93, 91, 92, 74, 73, 72, 78, 79, 77, 75, 76, 66, 65, 64, 70, 71, 69, 67,
   68, 122, 121, 120, 126, 127, 125, 123, 124],
  [59, 60, 61, 63, 62, 56, 58, 57, 3, 4, 5, 7, 6, 0, 2, 1, 27, 28, 29, 31, 30, 24, 26, 25, 11, 12,
   13, 15, 14, 8, 10, 9, 19, 20, 21, 23, 22, 16, 18, 17, 35, 36, 37, 39, 38, 32, 34, 33, 43, 44, 45,
   47, 46, 40, 42, 41, 51, 52, 53, 55, 54, 48, 50, 49, 123, 124, 125, 127, 126, 120, 122, 121, 67,
   68, 69, 71, 70, 64, 66, 65, 91, 92, 93, 95, 94, 88, 90, 89, 75, 76, 77, 79, 78, 72, 74, 73, 83,
   84, 85, 87, 86, 80, 82, 81, 99, 100, 101, 103, 102, 96, 98, 97, 107, 108, 109, 111, 110, 104,
   106, 105, 115, 116, 117, 119, 118, 112, 114, 113],
  [26, 27, 28, 29, 31, 30, 25, 24, 18, 19, 20, 21, 23, 22, 17, 16, 42, 43, 44, 45, 47, 46, 41, 40,
   34, 35, 36, 37, 39, 38, 33, 32, 50, 51, 52, 53, 55, 54, 49, 48, 58, 59, 60, 61, 63, 62, 57, 56,
   2, 3, 4, 5, 7, 6, 1, 0, 10, 11, 12, 13, 15, 14, 9, 8, 90, 91, 92, 93, 95, 94, 89, 88, 82, 83, 84,
   85, 87, 86, 81, 80, 106, 107, 108, 109, 111, 110, 105, 104, 98, 99, 100, 101, 103, 102, 97, 96,
   114, 115, 116, 117, 119, 118, 113, 112, 122, 123, 124, 125, 127, 126, 121, 120, 66, 67, 68, 69,
   71, 70, 65, 64, 74, 75, 76, 77, 79, 78, 73, 72],
  [45, 44, 43, 42, 41, 40, 47, 46, 37, 36, 35, 34, 33, 32, 39, 38, 29, 28, 27, 26, 25, 24, 31, 30,
   21, 20, 19, 18, 17, 16, 23, 22, 13, 12, 11, 10, 9, 8, 15, 14, 5, 4, 3, 2, 1, 0, 7, 6, 61, 60, 59,
   58, 57, 56, 63, 62, 53, 52, 51, 50, 49, 48, 55, 54, 109, 108, 107, 106, 105, 104, 111, 110, 101,
   100, 99, 98, 97, 96, 103, 102, 93, 92, 91, 90, 89, 88, 95, 94, 85, 84, 83, 82, 81, 80, 87, 86,
   77, 76, 75, 74, 73, 72, 79, 78, 69, 68, 67, 66, 65, 64, 71, 70, 125, 124, 123, 122, 121, 120,
   127, 126, 117, 116, 115, 114, 113, 112, 119, 118],
  [36, 37, 39, 38, 32, 33, 35, 34, 44, 45, 47, 46, 40, 41, 43, 42, 60, 61, 63, 62, 56, 57, 59, 58,
   52, 53, 55, 54, 48, 49, 51, 50, 4, 5, 7, 6, 0, 1, 3, 2, 12, 13, 15, 14, 8, 9, 11, 10, 28, 29, 31,
   30, 24, 25, 27, 26, 20, 21, 23, 22, 16, 17, 19, 18, 100, 101, 103, 102, 96, 97, 99, 98, 108, 109,
   111, 110, 104, 105, 107, 106, 124, 125, 127, 126, 120, 121, 123, 122, 116, 117, 119, 118, 112,
   113, 115, 114, 68, 69, 71, 70, 64, 65, 67, 66, 76, 77, 79, 78, 72, 73, 75, 74, 92, 93, 95, 94,
   88, 89, 91, 90, 84, 85, 87, 86, 80, 81, 83, 82],
  [4, 3, 2, 1, 0, 6, 5, 7, 60, 59, 58, 57, 56, 62, 61, 63, 44, 43, 42, 41, 40, 46, 45, 47, 52, 51,
   50, 49, 48, 54, 53, 55, 36, 35, 34, 33, 32, 38, 37, 39, 20, 19, 18, 17, 16, 22, 21, 23, 28, 27,
   26, 25, 24, 30, 29, 31, 12, 11, 10, 9, 8, 14, 13, 15, 68, 67, 66, 65, 64, 70, 69, 71, 124, 123,
   122, 121, 120, 126, 125, 127, 108, 107, 106, 105, 104, 110, 109, 111, 116, 115, 114, 113, 112,
   118, 117, 119, 100, 99, 98, 97, 96, 102, 101, 103, 84, 83, 82, 81, 80, 86, 85, 87, 92, 91, 90,
   89, 88, 94, 93, 95, 76, 75, 74, 73, 72, 78, 77, 79],
  [13, 15, 14, 8, 9, 10, 12, 11, 29, 31, 30, 24, 25, 26, 28, 27, 37, 39, 38, 32, 33, 34, 36, 35, 21,
   23, 22, 16, 17, 18, 20, 19, 45, 47, 46, 40, 41, 42, 44, 43, 53, 55, 54, 48, 49, 50, 52, 51, 61,
   63, 62, 56, 57, 58, 60, 59, 5, 7, 6, 0, 1, 2, 4, 3, 77, 79, 78, 72, 73, 74, 76, 75, 93, 95, 94,
   88, 89, 90, 92, 91, 101, 103, 102, 96, 97, 98, 100, 99, 85, 87, 86, 80, 81, 82, 84, 83, 109, 111,
   110, 104, 105, 106, 108, 107, 117, 119, 118, 112, 113, 114, 116, 115, 125, 127, 126, 120, 121,
   122, 124, 123, 69, 71, 70, 64, 65, 66, 68, 67],
  [55, 54, 48, 49, 50, 51, 53, 52, 63, 62, 56, 57, 58, 59, 61, 60, 15, 14, 8, 9, 10, 11, 13, 12, 7,
   6, 0, 1, 2, 3, 5, 4, 31, 30, 24, 25, 26, 27, 29, 28, 23, 22, 16, 17, 18, 19, 21, 20, 39, 38, 32,
   33, 34, 35, 37, 36, 47, 46, 40, 41, 42, 43, 45, 44, 119, 118, 112, 113, 114, 115, 117, 116, 127,
   126, 120, 121, 122, 123, 125, 124, 79, 78, 72, 73, 74, 75, 77, 76, 71, 70, 64, 65, 66, 67, 69,
   68, 95, 94, 88, 89, 90, 91, 93, 92, 87, 86, 80, 81, 82, 83, 85, 84, 103, 102, 96, 97, 98, 99,
   101, 100, 111, 110, 104, 105, 106, 107, 109, 108],
  [22, 16, 17, 18, 19, 20, 23, 21, 38, 32, 33, 34, 35, 36, 39, 37, 54, 48, 49, 50, 51, 52, 55, 53,
   46, 40, 41, 42, 43, 44, 47, 45, 62, 56, 57, 58, 59, 60, 63, 61, 6, 0, 1, 2, 3, 4, 7, 5, 14, 8, 9,
   10, 11, 12, 15, 13, 30, 24, 25, 26, 27, 28, 31, 29, 86, 80, 81, 82, 83, 84, 87, 85, 102, 96, 97,
   98, 99, 100, 103, 101, 118, 112, 113, 114, 115, 116, 119, 117, 110, 104, 105, 106, 107, 108, 111,
   109, 126, 120, 121, 122, 123, 124, 127, 125, 70, 64, 65, 66, 67, 68, 71, 69, 78, 72, 73, 74, 75,
   76, 79, 77, 94, 88, 89, 90, 91, 92, 95, 93],
  [62, 63, 61, 60, 59, 58, 56, 57, 54, 55, 53, 52, 51, 50, 48, 49, 38, 39, 37, 36, 35, 34, 32, 33,
   46, 47, 45, 44, 43, 42, 40, 41, 22, 23, 21, 20, 19, 18, 16, 17, 30, 31, 29, 28, 27, 26, 24, 25,
   14, 15, 13, 12, 11, 10, 8, 9, 6, 7, 5, 4, 3, 2, 0, 1, 126, 127, 125, 124, 123, 122, 120, 121,
   118, 119, 117, 116, 115, 114, 112, 113, 102, 103, 101, 100, 99, 98, 96, 97, 110, 111, 109, 108,
   107, 106, 104, 105, 86, 87, 85, 84, 83, 82, 80, 81, 94, 95, 93, 92, 91, 90, 88, 89, 78, 79, 77,
   76, 75, 74, 72, 73, 70, 71, 69, 68, 67, 66, 64, 65],
  [31, 29, 28, 27, 26, 25, 30, 24, 15, 13, 12, 11, 10, 9, 14, 8, 63, 61, 60, 59, 58, 57, 62, 56, 7,
   5, 4, 3, 2, 1, 6, 0, 55, 53, 52, 51, 50, 49, 54, 48, 47, 45, 44, 43, 42, 41, 46, 40, 39, 37, 36,
   35, 34, 33, 38, 32, 23, 21, 20, 19, 18, 17, 22, 16, 95, 93, 92, 91, 90, 89, 94, 88, 79, 77, 76,
   75, 74, 73, 78, 72, 127, 125, 124, 123, 122, 121, 126, 120, 71, 69, 68, 67, 66, 65, 70, 64, 119,
   117, 116, 115, 114, 113, 118, 112, 111, 109, 108, 107, 106, 105, 110, 104, 103, 101, 100, 99, 98,
   97, 102, 96, 87, 85, 84, 83, 82, 81, 86, 80]]

def repsL : List (List ℕ) := [
  [0x0, 0x303030303030303000000000000ffff, 0x60606060606060600ffff0000000000,
   0xc0c0c0c0c0c0c0c00000000ffff0000, 0x1818181818181818ff000000000000ff,
   0x30303030303030300000ffff00000000, 0x4141414141414141000000ff00ff0000,
   0xa0a0a0a0a0a0a0a000000000ff00ff00, 0xc0c0c0c0c0c0c0c0ffff000000000000],
  [0x303030303030303000000000000ffff, 0x60606060606060600ffff0000000000,
   0xc0c0c0c0c0c0c0c00000000ffff0000, 0xf0f0f0f0f0f0f0f00000000ffffffff,
   0x1818181818181818ff000000000000ff, 0x30303030303030300000ffff00000000,
   0x4141414141414141000000ff00ff0000, 0xa0a0a0a0a0a0a0a000000000ff00ff00,
   0xc0c0c0c0c0c0c0c0ffff000000000000],
  [0x303030303030303000000000000ffff, 0x60606060606060600ffff0000000000,
   0xc0c0c0c0c0c0c0c00000000ffff0000, 0x1818181818181818ff000000000000ff,
   0x30303030303030300000ffff00000000, 0x33333333333333330000ffff0000ffff,
   0x4141414141414141000000ff00ff0000, 0xa0a0a0a0a0a0a0a000000000ff00ff00,
   0xc0c0c0c0c0c0c0c0ffff000000000000],
  [0x1010101010101010000000000000000, 0x303030303030303000000000000ffff,
   0x60606060606060600ffff0000000000, 0xc0c0c0c0c0c0c0c00000000ffff0000,
   0x1818181818181818ff000000000000ff, 0x30303030303030300000ffff00000000,
   0x4141414141414141000000ff00ff0000, 0xa0a0a0a0a0a0a0a000000000ff00ff00,
   0xc0c0c0c0c0c0c0c0ffff000000000000],
  [0x303030303030303000000000000ffff, 0x60606060606060600ffff0000000000,
   0xc0c0c0c0c0c0c0c00000000ffff0000, 0x1818181818181818ff000000000000ff,
   0x30303030303030300000ffff00000000, 0x4141414141414141000000ff00ff0000,
   0xe0e0e0e0e0e0e0e0ffff0000ff00ff00],
  [0x303030303030303000000000000ffff, 0x60606060606060600ffff0000000000,
   0xc0c0c0c0c0c0c0c00000000ffff0000, 0x1818181818181818ff000000000000ff,
   0x30303030303030300000ffff00000000, 0x4141414141414141000000ff00ff0000,
   0xa0a0a0a0a0a0a0a000000000ff00ff00, 0xc1c1c1c1c1c1c1c1ffff00ff00ff0000],
  [0x303030303030303000000000000ffff, 0x60606060606060600ffff0000000000,
   0x70707070707070700ffff000000ffff, 0xc0c0c0c0c0c0c0c00000000ffff0000,
   0x1818181818181818ff000000000000ff, 0x30303030303030300000ffff00000000,
   0x4141414141414141000000ff00ff0000, 0xa0a0a0a0a0a0a0a000000000ff00ff00,
   0xc0c0c0c0c0c0c0c0ffff000000000000],
  [0xff, 0x303030303030303000000000000ffff, 0x60606060606060600ffff0000000000,
   0xc0c0c0c0c0c0c0c00000000ffff0000, 0x1818181818181818ff000000000000ff,
   0x30303030303030300000ffff00000000, 0x4141414141414141000000ff00ff0000,
   0xa0a0a0a0a0a0a0a000000000ff00ff00, 0xc0c0c0c0c0c0c0c0ffff000000000000],
  [0x303030303030303000000000000ffff, 0x60606060606060600ffff0000000000,
   0xc0c0c0c0c0c0c0c00000000ffff0000, 0x1818181818181818ff000000000000ff,
   0x1b1b1b1b1b1b1b1bff0000000000ffff, 0x30303030303030300000ffff00000000,
   0x4141414141414141000000ff00ff0000, 0xa0a0a0a0a0a0a0a000000000ff00ff00,
   0xc0c0c0c0c0c0c0c0ffff000000000000]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsL.all okSym = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cover_ok : (allKids 9 (inputs.map BitVec.toNat)).all (symCover symsL repsL) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem reps_0 : (repsL.take 5).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem reps_1 : (repsL.drop 5).all (dead 9) = true := by
  decide +kernel

theorem reps_ok : repsL.all (dead 9) = true :=
  all_first (dead 9) repsL 5 reps_0 reps_1

theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 10 :=
  no_rep 10 (refuteS 9 inputs (by decide) symsL repsL syms_ok roots_ok cover_ok reps_ok
    target rfl)

end PEqualNP.Outside.L_meta_23510

theorem PEqualNP.Outside.L_meta_23510 : ¬ PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 4 => decide (v.val ≠ u.val ∧ v.val ≠ (u.val + 1) % 4)) 10 :=
  PEqualNP.Outside.L_meta_23510.main
