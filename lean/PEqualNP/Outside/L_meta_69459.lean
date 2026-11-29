import PEqualNP.Defs

-- Generic separating-pair verifier adapted from ptrdsh,
-- open-goat/pequalnp-proofs PR 71787, commit eaff2af4cf2aaa5a921976d4c7ef0db1125c758e (Apache-2.0).
-- The sampled cells and exact gate bound below are new for this table.

namespace PEqualNP.Outside.L_meta_69459
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1) 64) 0x0) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x400001004001c387) 64) 0xffffffffffffff00) 64) 0x1fffff
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xf0000f0001f00) 64) 0x8081020083e20400) 64) 0x0) 64) 0x3fe00000
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1f0001f0003e001) 64) 0x102040104040808) 64) 0x0) 64) 0x0
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1e0001e0003c0002) 64) 0x204083e08081010) 64) 0x0) 64) 0xffc0000000
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe0000e0000c00004) 64) 0x1c38704010000020) 64) 0x0) 64) 0x3fffff0000000000
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xf0000f0000f8) 64) 0x2040808020102040) 64) 0xff) 64) 0xc000000000000000
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2011120111402108) 64) 0x40810c1c0204081) 64) 0x0) 64) 0xffc0000000
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x222202222044210) 64) 0x8f0200408102) 64) 0x0) 64) 0xff0000000000
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4440444400000020) 64) 0x81020043c000078) 64) 0xfffff00) 64) 0x3fe0007f
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x884000004088440) 64) 0x47000800803c00) 64) 0xfffff0000000) 64) 0x7f000000003f80
def bigNat_12 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x808848110880) 64) 0x23800010011e0000) 64) 0xffff000000000000) 64) 0x3f800000001fc000
def bigNat_13 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x9108091080a21007) 64) 0xd020402002010204) 64) 0xff) 64) 0xc000000000000000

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

def inputs : List W := [bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13]

def cellU : List ℕ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2, 3, 4, 5, 0, 0, 0, 1, 2, 3, 5, 0, 0,
  0, 1, 2, 3, 5, 1, 1, 1, 1, 1, 2, 3, 4, 5, 0, 1,
  2, 3, 3, 3, 3, 3, 4, 5, 0, 1, 2, 3, 4, 4, 4, 5,
  1, 2, 3, 4, 4, 4, 5, 1, 2, 3, 4, 4, 4, 5, 0, 1,
  2, 3, 4, 5, 5, 5, 5, 5, 1, 1, 1, 1, 1, 2, 2, 2,
  2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 1, 1, 1, 1,
  2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5,
  1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4]

def cellV : List ℕ := [
  2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4,
  4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1,
  3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  0, 1, 5, 2, 2, 2, 2, 0, 1, 5, 3, 3, 3, 3, 0, 1,
  5, 4, 4, 4, 4, 0, 1, 3, 4, 5, 2, 2, 2, 2, 0, 0,
  0, 1, 2, 3, 4, 5, 0, 0, 1, 1, 1, 1, 0, 2, 5, 1,
  3, 3, 3, 0, 2, 5, 3, 4, 4, 4, 0, 2, 5, 4, 5, 5,
  5, 5, 5, 0, 1, 2, 3, 4, 0, 1, 3, 4, 5, 0, 1, 3,
  4, 5, 1, 3, 4, 5, 0, 5, 0, 1, 3, 4, 0, 1, 4, 5,
  0, 1, 2, 4, 5, 1, 2, 4, 5, 0, 2, 5, 0, 1, 2, 4,
  0, 1, 3, 5, 0, 1, 2, 3, 5, 1, 2, 3, 5, 0, 2, 5]

def uOf (k : Fin 256) : Fin 6 := Fin.ofNat 6 (cellU.getD k.val 0)

def vOf (k : Fin 256) : Fin 6 := Fin.ofNat 6 (cellV.getD k.val 0)

def graph (i j : Fin 6) : Bool := Nat.testBit 34796208412 (6 * i.val + j.val)

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 256,
    inputs.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 256, graph (uOf k) (vOf k) = bit k target := by
  decide +kernel

theorem no_rep (s : ℕ) (impossible : build basicOps target s inputs.toFinset → False) :
    ¬ PEqualNP.Represents.RepSizeAtMost graph s := by
  rintro ⟨C, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ C.gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hmono g hgm
    exact ⟨by simpa using hop, hlen⟩
  have he : ∀ k : Fin 256,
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
    (rootsN (10 + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

def unitChildren : List (List ℕ) := allKids 10 (inputs.map BitVec.toNat)

private theorem all_take_drop (xs : List (List ℕ)) (n : ℕ)
    (ht : (xs.take n).all (dead 10) = true)
    (hd : (xs.drop n).all (dead 10) = true) : xs.all (dead 10) = true := by
  have h : (xs.take n ++ xs.drop n).all (dead 10) = true := by
    simp only [List.all_append, ht, hd, Bool.true_and]
  simpa only [List.take_append_drop] using h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitTail107 :
    (unitChildren.drop 107).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild106 :
    ((unitChildren.drop 106).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail106 : (unitChildren.drop 106).all (dead 10) = true := by
  have h : ((unitChildren.drop 106).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail107
  exact all_take_drop (unitChildren.drop 106) 1 unitChild106 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild105 :
    ((unitChildren.drop 105).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail105 : (unitChildren.drop 105).all (dead 10) = true := by
  have h : ((unitChildren.drop 105).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail106
  exact all_take_drop (unitChildren.drop 105) 1 unitChild105 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild104 :
    ((unitChildren.drop 104).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail104 : (unitChildren.drop 104).all (dead 10) = true := by
  have h : ((unitChildren.drop 104).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail105
  exact all_take_drop (unitChildren.drop 104) 1 unitChild104 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild103 :
    ((unitChildren.drop 103).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail103 : (unitChildren.drop 103).all (dead 10) = true := by
  have h : ((unitChildren.drop 103).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail104
  exact all_take_drop (unitChildren.drop 103) 1 unitChild103 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild102 :
    ((unitChildren.drop 102).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail102 : (unitChildren.drop 102).all (dead 10) = true := by
  have h : ((unitChildren.drop 102).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail103
  exact all_take_drop (unitChildren.drop 102) 1 unitChild102 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild101 :
    ((unitChildren.drop 101).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail101 : (unitChildren.drop 101).all (dead 10) = true := by
  have h : ((unitChildren.drop 101).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail102
  exact all_take_drop (unitChildren.drop 101) 1 unitChild101 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild100 :
    ((unitChildren.drop 100).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail100 : (unitChildren.drop 100).all (dead 10) = true := by
  have h : ((unitChildren.drop 100).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail101
  exact all_take_drop (unitChildren.drop 100) 1 unitChild100 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild99 :
    ((unitChildren.drop 99).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail99 : (unitChildren.drop 99).all (dead 10) = true := by
  have h : ((unitChildren.drop 99).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail100
  exact all_take_drop (unitChildren.drop 99) 1 unitChild99 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild98 :
    ((unitChildren.drop 98).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail98 : (unitChildren.drop 98).all (dead 10) = true := by
  have h : ((unitChildren.drop 98).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail99
  exact all_take_drop (unitChildren.drop 98) 1 unitChild98 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild97 :
    ((unitChildren.drop 97).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail97 : (unitChildren.drop 97).all (dead 10) = true := by
  have h : ((unitChildren.drop 97).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail98
  exact all_take_drop (unitChildren.drop 97) 1 unitChild97 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild96 :
    ((unitChildren.drop 96).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail96 : (unitChildren.drop 96).all (dead 10) = true := by
  have h : ((unitChildren.drop 96).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail97
  exact all_take_drop (unitChildren.drop 96) 1 unitChild96 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild95 :
    ((unitChildren.drop 95).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail95 : (unitChildren.drop 95).all (dead 10) = true := by
  have h : ((unitChildren.drop 95).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail96
  exact all_take_drop (unitChildren.drop 95) 1 unitChild95 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild94 :
    ((unitChildren.drop 94).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail94 : (unitChildren.drop 94).all (dead 10) = true := by
  have h : ((unitChildren.drop 94).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail95
  exact all_take_drop (unitChildren.drop 94) 1 unitChild94 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild93 :
    ((unitChildren.drop 93).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail93 : (unitChildren.drop 93).all (dead 10) = true := by
  have h : ((unitChildren.drop 93).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail94
  exact all_take_drop (unitChildren.drop 93) 1 unitChild93 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild92 :
    ((unitChildren.drop 92).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail92 : (unitChildren.drop 92).all (dead 10) = true := by
  have h : ((unitChildren.drop 92).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail93
  exact all_take_drop (unitChildren.drop 92) 1 unitChild92 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild91 :
    ((unitChildren.drop 91).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail91 : (unitChildren.drop 91).all (dead 10) = true := by
  have h : ((unitChildren.drop 91).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail92
  exact all_take_drop (unitChildren.drop 91) 1 unitChild91 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild90 :
    ((unitChildren.drop 90).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail90 : (unitChildren.drop 90).all (dead 10) = true := by
  have h : ((unitChildren.drop 90).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail91
  exact all_take_drop (unitChildren.drop 90) 1 unitChild90 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild89 :
    ((unitChildren.drop 89).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail89 : (unitChildren.drop 89).all (dead 10) = true := by
  have h : ((unitChildren.drop 89).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail90
  exact all_take_drop (unitChildren.drop 89) 1 unitChild89 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild88 :
    ((unitChildren.drop 88).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail88 : (unitChildren.drop 88).all (dead 10) = true := by
  have h : ((unitChildren.drop 88).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail89
  exact all_take_drop (unitChildren.drop 88) 1 unitChild88 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild87 :
    ((unitChildren.drop 87).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail87 : (unitChildren.drop 87).all (dead 10) = true := by
  have h : ((unitChildren.drop 87).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail88
  exact all_take_drop (unitChildren.drop 87) 1 unitChild87 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild86 :
    ((unitChildren.drop 86).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail86 : (unitChildren.drop 86).all (dead 10) = true := by
  have h : ((unitChildren.drop 86).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail87
  exact all_take_drop (unitChildren.drop 86) 1 unitChild86 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild85 :
    ((unitChildren.drop 85).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail85 : (unitChildren.drop 85).all (dead 10) = true := by
  have h : ((unitChildren.drop 85).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail86
  exact all_take_drop (unitChildren.drop 85) 1 unitChild85 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild84 :
    ((unitChildren.drop 84).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail84 : (unitChildren.drop 84).all (dead 10) = true := by
  have h : ((unitChildren.drop 84).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail85
  exact all_take_drop (unitChildren.drop 84) 1 unitChild84 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild83 :
    ((unitChildren.drop 83).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail83 : (unitChildren.drop 83).all (dead 10) = true := by
  have h : ((unitChildren.drop 83).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail84
  exact all_take_drop (unitChildren.drop 83) 1 unitChild83 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild82 :
    ((unitChildren.drop 82).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail82 : (unitChildren.drop 82).all (dead 10) = true := by
  have h : ((unitChildren.drop 82).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail83
  exact all_take_drop (unitChildren.drop 82) 1 unitChild82 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild81 :
    ((unitChildren.drop 81).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail81 : (unitChildren.drop 81).all (dead 10) = true := by
  have h : ((unitChildren.drop 81).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail82
  exact all_take_drop (unitChildren.drop 81) 1 unitChild81 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild80 :
    ((unitChildren.drop 80).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail80 : (unitChildren.drop 80).all (dead 10) = true := by
  have h : ((unitChildren.drop 80).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail81
  exact all_take_drop (unitChildren.drop 80) 1 unitChild80 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild79 :
    ((unitChildren.drop 79).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail79 : (unitChildren.drop 79).all (dead 10) = true := by
  have h : ((unitChildren.drop 79).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail80
  exact all_take_drop (unitChildren.drop 79) 1 unitChild79 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild78 :
    ((unitChildren.drop 78).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail78 : (unitChildren.drop 78).all (dead 10) = true := by
  have h : ((unitChildren.drop 78).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail79
  exact all_take_drop (unitChildren.drop 78) 1 unitChild78 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild77 :
    ((unitChildren.drop 77).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail77 : (unitChildren.drop 77).all (dead 10) = true := by
  have h : ((unitChildren.drop 77).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail78
  exact all_take_drop (unitChildren.drop 77) 1 unitChild77 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild76 :
    ((unitChildren.drop 76).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail76 : (unitChildren.drop 76).all (dead 10) = true := by
  have h : ((unitChildren.drop 76).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail77
  exact all_take_drop (unitChildren.drop 76) 1 unitChild76 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild75 :
    ((unitChildren.drop 75).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail75 : (unitChildren.drop 75).all (dead 10) = true := by
  have h : ((unitChildren.drop 75).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail76
  exact all_take_drop (unitChildren.drop 75) 1 unitChild75 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild74 :
    ((unitChildren.drop 74).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail74 : (unitChildren.drop 74).all (dead 10) = true := by
  have h : ((unitChildren.drop 74).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail75
  exact all_take_drop (unitChildren.drop 74) 1 unitChild74 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild73 :
    ((unitChildren.drop 73).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail73 : (unitChildren.drop 73).all (dead 10) = true := by
  have h : ((unitChildren.drop 73).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail74
  exact all_take_drop (unitChildren.drop 73) 1 unitChild73 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild72 :
    ((unitChildren.drop 72).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail72 : (unitChildren.drop 72).all (dead 10) = true := by
  have h : ((unitChildren.drop 72).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail73
  exact all_take_drop (unitChildren.drop 72) 1 unitChild72 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild71 :
    ((unitChildren.drop 71).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail71 : (unitChildren.drop 71).all (dead 10) = true := by
  have h : ((unitChildren.drop 71).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail72
  exact all_take_drop (unitChildren.drop 71) 1 unitChild71 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild70 :
    ((unitChildren.drop 70).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail70 : (unitChildren.drop 70).all (dead 10) = true := by
  have h : ((unitChildren.drop 70).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail71
  exact all_take_drop (unitChildren.drop 70) 1 unitChild70 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild69 :
    ((unitChildren.drop 69).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail69 : (unitChildren.drop 69).all (dead 10) = true := by
  have h : ((unitChildren.drop 69).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail70
  exact all_take_drop (unitChildren.drop 69) 1 unitChild69 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild68 :
    ((unitChildren.drop 68).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail68 : (unitChildren.drop 68).all (dead 10) = true := by
  have h : ((unitChildren.drop 68).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail69
  exact all_take_drop (unitChildren.drop 68) 1 unitChild68 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild67 :
    ((unitChildren.drop 67).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail67 : (unitChildren.drop 67).all (dead 10) = true := by
  have h : ((unitChildren.drop 67).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail68
  exact all_take_drop (unitChildren.drop 67) 1 unitChild67 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild66 :
    ((unitChildren.drop 66).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail66 : (unitChildren.drop 66).all (dead 10) = true := by
  have h : ((unitChildren.drop 66).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail67
  exact all_take_drop (unitChildren.drop 66) 1 unitChild66 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild65 :
    ((unitChildren.drop 65).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail65 : (unitChildren.drop 65).all (dead 10) = true := by
  have h : ((unitChildren.drop 65).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail66
  exact all_take_drop (unitChildren.drop 65) 1 unitChild65 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild64 :
    ((unitChildren.drop 64).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail64 : (unitChildren.drop 64).all (dead 10) = true := by
  have h : ((unitChildren.drop 64).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail65
  exact all_take_drop (unitChildren.drop 64) 1 unitChild64 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild63 :
    ((unitChildren.drop 63).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail63 : (unitChildren.drop 63).all (dead 10) = true := by
  have h : ((unitChildren.drop 63).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail64
  exact all_take_drop (unitChildren.drop 63) 1 unitChild63 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild62 :
    ((unitChildren.drop 62).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail62 : (unitChildren.drop 62).all (dead 10) = true := by
  have h : ((unitChildren.drop 62).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail63
  exact all_take_drop (unitChildren.drop 62) 1 unitChild62 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild61 :
    ((unitChildren.drop 61).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail61 : (unitChildren.drop 61).all (dead 10) = true := by
  have h : ((unitChildren.drop 61).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail62
  exact all_take_drop (unitChildren.drop 61) 1 unitChild61 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild60 :
    ((unitChildren.drop 60).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail60 : (unitChildren.drop 60).all (dead 10) = true := by
  have h : ((unitChildren.drop 60).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail61
  exact all_take_drop (unitChildren.drop 60) 1 unitChild60 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild59 :
    ((unitChildren.drop 59).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail59 : (unitChildren.drop 59).all (dead 10) = true := by
  have h : ((unitChildren.drop 59).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail60
  exact all_take_drop (unitChildren.drop 59) 1 unitChild59 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild58 :
    ((unitChildren.drop 58).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail58 : (unitChildren.drop 58).all (dead 10) = true := by
  have h : ((unitChildren.drop 58).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail59
  exact all_take_drop (unitChildren.drop 58) 1 unitChild58 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild57 :
    ((unitChildren.drop 57).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail57 : (unitChildren.drop 57).all (dead 10) = true := by
  have h : ((unitChildren.drop 57).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail58
  exact all_take_drop (unitChildren.drop 57) 1 unitChild57 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild56 :
    ((unitChildren.drop 56).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail56 : (unitChildren.drop 56).all (dead 10) = true := by
  have h : ((unitChildren.drop 56).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail57
  exact all_take_drop (unitChildren.drop 56) 1 unitChild56 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild55 :
    ((unitChildren.drop 55).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail55 : (unitChildren.drop 55).all (dead 10) = true := by
  have h : ((unitChildren.drop 55).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail56
  exact all_take_drop (unitChildren.drop 55) 1 unitChild55 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild54 :
    ((unitChildren.drop 54).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail54 : (unitChildren.drop 54).all (dead 10) = true := by
  have h : ((unitChildren.drop 54).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail55
  exact all_take_drop (unitChildren.drop 54) 1 unitChild54 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild53 :
    ((unitChildren.drop 53).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail53 : (unitChildren.drop 53).all (dead 10) = true := by
  have h : ((unitChildren.drop 53).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail54
  exact all_take_drop (unitChildren.drop 53) 1 unitChild53 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild52 :
    ((unitChildren.drop 52).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail52 : (unitChildren.drop 52).all (dead 10) = true := by
  have h : ((unitChildren.drop 52).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail53
  exact all_take_drop (unitChildren.drop 52) 1 unitChild52 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild51 :
    ((unitChildren.drop 51).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail51 : (unitChildren.drop 51).all (dead 10) = true := by
  have h : ((unitChildren.drop 51).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail52
  exact all_take_drop (unitChildren.drop 51) 1 unitChild51 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild50 :
    ((unitChildren.drop 50).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail50 : (unitChildren.drop 50).all (dead 10) = true := by
  have h : ((unitChildren.drop 50).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail51
  exact all_take_drop (unitChildren.drop 50) 1 unitChild50 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild49 :
    ((unitChildren.drop 49).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail49 : (unitChildren.drop 49).all (dead 10) = true := by
  have h : ((unitChildren.drop 49).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail50
  exact all_take_drop (unitChildren.drop 49) 1 unitChild49 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild48 :
    ((unitChildren.drop 48).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail48 : (unitChildren.drop 48).all (dead 10) = true := by
  have h : ((unitChildren.drop 48).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail49
  exact all_take_drop (unitChildren.drop 48) 1 unitChild48 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild47 :
    ((unitChildren.drop 47).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail47 : (unitChildren.drop 47).all (dead 10) = true := by
  have h : ((unitChildren.drop 47).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail48
  exact all_take_drop (unitChildren.drop 47) 1 unitChild47 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild46 :
    ((unitChildren.drop 46).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail46 : (unitChildren.drop 46).all (dead 10) = true := by
  have h : ((unitChildren.drop 46).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail47
  exact all_take_drop (unitChildren.drop 46) 1 unitChild46 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild45 :
    ((unitChildren.drop 45).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail45 : (unitChildren.drop 45).all (dead 10) = true := by
  have h : ((unitChildren.drop 45).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail46
  exact all_take_drop (unitChildren.drop 45) 1 unitChild45 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild44 :
    ((unitChildren.drop 44).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail44 : (unitChildren.drop 44).all (dead 10) = true := by
  have h : ((unitChildren.drop 44).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail45
  exact all_take_drop (unitChildren.drop 44) 1 unitChild44 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild43 :
    ((unitChildren.drop 43).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail43 : (unitChildren.drop 43).all (dead 10) = true := by
  have h : ((unitChildren.drop 43).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail44
  exact all_take_drop (unitChildren.drop 43) 1 unitChild43 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild42 :
    ((unitChildren.drop 42).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail42 : (unitChildren.drop 42).all (dead 10) = true := by
  have h : ((unitChildren.drop 42).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail43
  exact all_take_drop (unitChildren.drop 42) 1 unitChild42 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild41 :
    ((unitChildren.drop 41).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail41 : (unitChildren.drop 41).all (dead 10) = true := by
  have h : ((unitChildren.drop 41).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail42
  exact all_take_drop (unitChildren.drop 41) 1 unitChild41 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild40 :
    ((unitChildren.drop 40).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail40 : (unitChildren.drop 40).all (dead 10) = true := by
  have h : ((unitChildren.drop 40).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail41
  exact all_take_drop (unitChildren.drop 40) 1 unitChild40 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild39 :
    ((unitChildren.drop 39).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail39 : (unitChildren.drop 39).all (dead 10) = true := by
  have h : ((unitChildren.drop 39).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail40
  exact all_take_drop (unitChildren.drop 39) 1 unitChild39 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild38 :
    ((unitChildren.drop 38).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail38 : (unitChildren.drop 38).all (dead 10) = true := by
  have h : ((unitChildren.drop 38).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail39
  exact all_take_drop (unitChildren.drop 38) 1 unitChild38 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild37 :
    ((unitChildren.drop 37).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail37 : (unitChildren.drop 37).all (dead 10) = true := by
  have h : ((unitChildren.drop 37).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail38
  exact all_take_drop (unitChildren.drop 37) 1 unitChild37 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild36 :
    ((unitChildren.drop 36).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail36 : (unitChildren.drop 36).all (dead 10) = true := by
  have h : ((unitChildren.drop 36).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail37
  exact all_take_drop (unitChildren.drop 36) 1 unitChild36 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild35 :
    ((unitChildren.drop 35).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail35 : (unitChildren.drop 35).all (dead 10) = true := by
  have h : ((unitChildren.drop 35).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail36
  exact all_take_drop (unitChildren.drop 35) 1 unitChild35 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild34 :
    ((unitChildren.drop 34).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail34 : (unitChildren.drop 34).all (dead 10) = true := by
  have h : ((unitChildren.drop 34).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail35
  exact all_take_drop (unitChildren.drop 34) 1 unitChild34 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild33 :
    ((unitChildren.drop 33).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail33 : (unitChildren.drop 33).all (dead 10) = true := by
  have h : ((unitChildren.drop 33).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail34
  exact all_take_drop (unitChildren.drop 33) 1 unitChild33 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild32 :
    ((unitChildren.drop 32).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail32 : (unitChildren.drop 32).all (dead 10) = true := by
  have h : ((unitChildren.drop 32).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail33
  exact all_take_drop (unitChildren.drop 32) 1 unitChild32 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild31 :
    ((unitChildren.drop 31).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail31 : (unitChildren.drop 31).all (dead 10) = true := by
  have h : ((unitChildren.drop 31).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail32
  exact all_take_drop (unitChildren.drop 31) 1 unitChild31 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild30 :
    ((unitChildren.drop 30).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail30 : (unitChildren.drop 30).all (dead 10) = true := by
  have h : ((unitChildren.drop 30).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail31
  exact all_take_drop (unitChildren.drop 30) 1 unitChild30 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild29 :
    ((unitChildren.drop 29).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail29 : (unitChildren.drop 29).all (dead 10) = true := by
  have h : ((unitChildren.drop 29).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail30
  exact all_take_drop (unitChildren.drop 29) 1 unitChild29 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild28 :
    ((unitChildren.drop 28).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail28 : (unitChildren.drop 28).all (dead 10) = true := by
  have h : ((unitChildren.drop 28).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail29
  exact all_take_drop (unitChildren.drop 28) 1 unitChild28 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild27 :
    ((unitChildren.drop 27).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail27 : (unitChildren.drop 27).all (dead 10) = true := by
  have h : ((unitChildren.drop 27).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail28
  exact all_take_drop (unitChildren.drop 27) 1 unitChild27 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild26 :
    ((unitChildren.drop 26).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail26 : (unitChildren.drop 26).all (dead 10) = true := by
  have h : ((unitChildren.drop 26).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail27
  exact all_take_drop (unitChildren.drop 26) 1 unitChild26 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild25 :
    ((unitChildren.drop 25).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail25 : (unitChildren.drop 25).all (dead 10) = true := by
  have h : ((unitChildren.drop 25).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail26
  exact all_take_drop (unitChildren.drop 25) 1 unitChild25 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild24 :
    ((unitChildren.drop 24).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail24 : (unitChildren.drop 24).all (dead 10) = true := by
  have h : ((unitChildren.drop 24).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail25
  exact all_take_drop (unitChildren.drop 24) 1 unitChild24 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild23 :
    ((unitChildren.drop 23).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail23 : (unitChildren.drop 23).all (dead 10) = true := by
  have h : ((unitChildren.drop 23).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail24
  exact all_take_drop (unitChildren.drop 23) 1 unitChild23 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild22 :
    ((unitChildren.drop 22).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail22 : (unitChildren.drop 22).all (dead 10) = true := by
  have h : ((unitChildren.drop 22).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail23
  exact all_take_drop (unitChildren.drop 22) 1 unitChild22 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild21 :
    ((unitChildren.drop 21).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail21 : (unitChildren.drop 21).all (dead 10) = true := by
  have h : ((unitChildren.drop 21).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail22
  exact all_take_drop (unitChildren.drop 21) 1 unitChild21 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild20 :
    ((unitChildren.drop 20).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail20 : (unitChildren.drop 20).all (dead 10) = true := by
  have h : ((unitChildren.drop 20).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail21
  exact all_take_drop (unitChildren.drop 20) 1 unitChild20 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild19 :
    ((unitChildren.drop 19).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail19 : (unitChildren.drop 19).all (dead 10) = true := by
  have h : ((unitChildren.drop 19).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail20
  exact all_take_drop (unitChildren.drop 19) 1 unitChild19 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild18 :
    ((unitChildren.drop 18).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail18 : (unitChildren.drop 18).all (dead 10) = true := by
  have h : ((unitChildren.drop 18).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail19
  exact all_take_drop (unitChildren.drop 18) 1 unitChild18 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild17 :
    ((unitChildren.drop 17).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail17 : (unitChildren.drop 17).all (dead 10) = true := by
  have h : ((unitChildren.drop 17).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail18
  exact all_take_drop (unitChildren.drop 17) 1 unitChild17 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild16 :
    ((unitChildren.drop 16).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail16 : (unitChildren.drop 16).all (dead 10) = true := by
  have h : ((unitChildren.drop 16).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail17
  exact all_take_drop (unitChildren.drop 16) 1 unitChild16 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild15 :
    ((unitChildren.drop 15).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail15 : (unitChildren.drop 15).all (dead 10) = true := by
  have h : ((unitChildren.drop 15).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail16
  exact all_take_drop (unitChildren.drop 15) 1 unitChild15 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild14 :
    ((unitChildren.drop 14).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail14 : (unitChildren.drop 14).all (dead 10) = true := by
  have h : ((unitChildren.drop 14).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail15
  exact all_take_drop (unitChildren.drop 14) 1 unitChild14 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild13 :
    ((unitChildren.drop 13).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail13 : (unitChildren.drop 13).all (dead 10) = true := by
  have h : ((unitChildren.drop 13).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail14
  exact all_take_drop (unitChildren.drop 13) 1 unitChild13 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild12 :
    ((unitChildren.drop 12).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail12 : (unitChildren.drop 12).all (dead 10) = true := by
  have h : ((unitChildren.drop 12).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail13
  exact all_take_drop (unitChildren.drop 12) 1 unitChild12 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild11 :
    ((unitChildren.drop 11).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail11 : (unitChildren.drop 11).all (dead 10) = true := by
  have h : ((unitChildren.drop 11).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail12
  exact all_take_drop (unitChildren.drop 11) 1 unitChild11 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild10 :
    ((unitChildren.drop 10).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail10 : (unitChildren.drop 10).all (dead 10) = true := by
  have h : ((unitChildren.drop 10).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail11
  exact all_take_drop (unitChildren.drop 10) 1 unitChild10 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild9 :
    ((unitChildren.drop 9).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail9 : (unitChildren.drop 9).all (dead 10) = true := by
  have h : ((unitChildren.drop 9).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail10
  exact all_take_drop (unitChildren.drop 9) 1 unitChild9 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild8 :
    ((unitChildren.drop 8).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail8 : (unitChildren.drop 8).all (dead 10) = true := by
  have h : ((unitChildren.drop 8).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail9
  exact all_take_drop (unitChildren.drop 8) 1 unitChild8 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild7 :
    ((unitChildren.drop 7).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail7 : (unitChildren.drop 7).all (dead 10) = true := by
  have h : ((unitChildren.drop 7).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail8
  exact all_take_drop (unitChildren.drop 7) 1 unitChild7 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild6 :
    ((unitChildren.drop 6).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail6 : (unitChildren.drop 6).all (dead 10) = true := by
  have h : ((unitChildren.drop 6).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail7
  exact all_take_drop (unitChildren.drop 6) 1 unitChild6 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild5 :
    ((unitChildren.drop 5).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail5 : (unitChildren.drop 5).all (dead 10) = true := by
  have h : ((unitChildren.drop 5).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail6
  exact all_take_drop (unitChildren.drop 5) 1 unitChild5 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild4 :
    ((unitChildren.drop 4).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail4 : (unitChildren.drop 4).all (dead 10) = true := by
  have h : ((unitChildren.drop 4).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail5
  exact all_take_drop (unitChildren.drop 4) 1 unitChild4 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild3 :
    ((unitChildren.drop 3).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail3 : (unitChildren.drop 3).all (dead 10) = true := by
  have h : ((unitChildren.drop 3).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail4
  exact all_take_drop (unitChildren.drop 3) 1 unitChild3 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild2 :
    ((unitChildren.drop 2).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail2 : (unitChildren.drop 2).all (dead 10) = true := by
  have h : ((unitChildren.drop 2).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail3
  exact all_take_drop (unitChildren.drop 2) 1 unitChild2 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild1 :
    ((unitChildren.drop 1).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail1 : (unitChildren.drop 1).all (dead 10) = true := by
  have h : ((unitChildren.drop 1).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail2
  exact all_take_drop (unitChildren.drop 1) 1 unitChild1 h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem unitChild0 :
    ((unitChildren.drop 0).take 1).all (dead 10) = true := by
  decide +kernel

private theorem unitTail0 : (unitChildren.drop 0).all (dead 10) = true := by
  have h : ((unitChildren.drop 0).drop 1).all (dead 10) = true := by
    simpa only [List.drop_drop] using unitTail1
  exact all_take_drop (unitChildren.drop 0) 1 unitChild0 h

theorem kids_ok : (allKids 10 (inputs.map BitVec.toNat)).all (dead 10) = true := by
  simpa only [List.drop_zero, unitChildren] using unitTail0

theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 11 :=
  no_rep 11 (refute 10 inputs (by decide) roots_ok kids_ok target rfl)

end PEqualNP.Outside.L_meta_69459

theorem PEqualNP.Outside.L_meta_69459 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34796208412 (6 * i.val + j.val)) C) := by
  rintro ⟨C, hm, -, hs, hr⟩
  exact PEqualNP.Outside.L_meta_69459.main ⟨C, hm, hs, hr⟩
