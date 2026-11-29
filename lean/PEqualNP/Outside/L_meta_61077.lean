import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61077
private def bigNat_0 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fffff : ℕ) 64) (0xffffffffffffffff : ℕ)) 64) (0xffffffffffffffff : ℕ))
private def bigNat_1 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x400000 : ℕ) 64) (0x0 : ℕ)) 64) (0x0 : ℕ))
private def bigNat_2 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffffffffff : ℕ) 64) (0xffffffffffffffff : ℕ)) 64) (0xffffffffffffffff : ℕ)) 64) (0xffffffffffffffff : ℕ)) 64) (0xffffffffffffffff : ℕ))
private def bigNat_3 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x6000c001 : ℕ) 64) (0x80030006000c0018 : ℕ)) 64) (0x30006000c00000 : ℕ)) 64) (0x0 : ℕ)) 64) (0x1fffffffffff : ℕ))
private def bigNat_4 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x180030006 : ℕ) 64) (0xc001800300060 : ℕ)) 64) (0xc0018003000000 : ℕ)) 64) (0x3ffffff : ℕ)) 64) (0xffffe00000000000 : ℕ))
private def bigNat_5 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1e003c0078 : ℕ) 64) (0xf001e003c00780 : ℕ)) 64) (0xf001e003c000000 : ℕ)) 64) (0x1fffc000000 : ℕ)) 64) (0x0 : ℕ))
private def bigNat_6 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1e003c00780 : ℕ) 64) (0xf001e003c007800 : ℕ)) 64) (0xf001e003c0000000 : ℕ)) 64) (0xfffe0000000000 : ℕ)) 64) (0x0 : ℕ))
private def bigNat_7 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe001c003800 : ℕ) 64) (0x7000e001c0038007 : ℕ)) 64) (0xe001c003fffff : ℕ)) 64) (0xff00000000000000 : ℕ)) 64) (0x0 : ℕ))
private def bigNat_8 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2220444088 : ℕ) 64) (0x8111022204440888 : ℕ)) 64) (0x111022204440007f : ℕ)) 64) (0xff00000000000000 : ℕ)) 64) (0xfffe00000000000 : ℕ))
private def bigNat_9 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4480890112 : ℕ) 64) (0x224044808901120 : ℕ)) 64) (0x22404480893fff80 : ℕ)) 64) (0x0 : ℕ)) 64) (0x7fff : ℕ))
private def bigNat_10 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x28845108a21 : ℕ) 64) (0x144228845108a211 : ℕ)) 64) (0x4422884510800000 : ℕ)) 64) (0x7ff : ℕ)) 64) (0xf000000000000000 : ℕ))
private def bigNat_11 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x5110a221444 : ℕ) 64) (0x28885110a2214442 : ℕ)) 64) (0x8885110a22000000 : ℕ)) 64) (0x0 : ℕ)) 64) (0x3fff8000 : ℕ))
private def bigNat_12 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x80010002000 : ℕ) 64) (0x4000800100020004 : ℕ)) 64) (0x8001000000000 : ℕ)) 64) (0xfffffffffff800 : ℕ)) 64) (0x1fffc0000000 : ℕ))

abbrev W := BitVec 300
abbrev B := BitVec 150

def zero : W := 0
def one : W := BitVec.allOnes 300
def target : W := (0 : B) ++ (-1 : B)
def negW (a : W) : W := ~~~a
def binW (isOr : Bool) (a b : W) : W := if isOr then a ||| b else a &&& b
def sepW (d : Bool) (a : W) : B :=
  if d then a.setWidth 150 ^^^ (a >>> 150).setWidth 150
  else a.setWidth 150 &&& ~~~((a >>> 150).setWidth 150)
def cutsW (d : Bool) (ws : List W) : B := ws.foldr (fun w v => sepW d w ||| v) 0
def proper (a : W) : Prop := a ≠ zero ∧ a ≠ one

section LiveAON

theorem binW_comm (d : Bool) (a b : W) : binW d a b = binW d b a := by
  cases d <;> simp [binW, BitVec.and_comm, BitVec.or_comm]

theorem target_proper : proper target := by
  unfold proper target zero one; decide +kernel

def Live : ℕ → ℕ → Finset W → Prop
  | 0, t, S => t = 0 ∧ S = {target}
  | k + 1, t, S =>
    (∃ u U a, t = u + 1 ∧ S = insert a U ∧ proper a ∧ negW a ∉ insert a U ∧
      Live k u (insert (negW a) U)) ∨
    (∃ U a b d, S = insert a (insert b U) ∧ proper a ∧ proper b ∧ a ≠ b ∧
      binW d a b ∉ insert a (insert b U) ∧ Live k t (insert (binW d a b) U))

theorem Live.stop : Live 0 0 {target} := ⟨rfl, rfl⟩

theorem Live.unary {k t : ℕ} {U : Finset W} {a : W} (ha : proper a)
    (hfresh : negW a ∉ insert a U) (tail : Live k t (insert (negW a) U)) :
    Live (k + 1) (t + 1) (insert a U) := Or.inl ⟨_, _, _, rfl, rfl, ha, hfresh, tail⟩

theorem Live.binary {k t : ℕ} {U : Finset W} {a b : W} {d : Bool}
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : binW d a b ∉ insert a (insert b U)) (tail : Live k t (insert (binW d a b) U)) :
    Live (k + 1) t (insert a (insert b U)) := Or.inr ⟨_, _, _, _, rfl, ha, hb, hab, hfresh, tail⟩

theorem liveInd {P : ∀ k t S, Live k t S → Prop}
    (stop : P 0 0 {target} Live.stop)
    (unary : ∀ {k t : ℕ} {U : Finset W} {a : W} (ha : proper a)
      (hfresh : negW a ∉ insert a U) (tail : Live k t (insert (negW a) U)),
      P k t (insert (negW a) U) tail → P (k + 1) (t + 1) (insert a U) (Live.unary ha hfresh tail))
    (binary : ∀ {k t : ℕ} {U : Finset W} {a b : W} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : binW d a b ∉ insert a (insert b U)) (tail : Live k t (insert (binW d a b) U)),
      P k t (insert (binW d a b) U) tail → P (k + 1) t (insert a (insert b U)) (Live.binary ha hb hab hfresh tail))
    {k t S} (h : Live k t S) : P k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    exact stop
  | succ k ih =>
    rcases h with ⟨u, U, a, rfl, rfl, ha, hf, tail⟩ | ⟨U, a, b, d, rfl, ha, hb, hab, hf, tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveCases {P : ∀ k t S, Live k t S → Prop}
    (stop : P 0 0 {target} Live.stop)
    (unary : ∀ {k t : ℕ} {U : Finset W} {a : W} (ha : proper a)
      (hfresh : negW a ∉ insert a U) (tail : Live k t (insert (negW a) U)),
      P (k + 1) (t + 1) (insert a U) (Live.unary ha hfresh tail))
    (binary : ∀ {k t : ℕ} {U : Finset W} {a b : W} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : binW d a b ∉ insert a (insert b U)) (tail : Live k t (insert (binW d a b) U)),
      P (k + 1) t (insert a (insert b U)) (Live.binary ha hb hab hfresh tail))
    {k t S} (h : Live k t S) : P k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    exact stop
  | succ k _ =>
    rcases h with ⟨u, U, a, rfl, rfl, ha, hf, tail⟩ | ⟨U, a, b, d, rfl, ha, hb, hab, hf, tail⟩
    · exact unary ha hf tail
    · exact binary ha hb hab hf tail

theorem live_proper {k t S} (h : Live k t S) : ∀ a ∈ S, proper a := by
  induction h using liveInd with
  | stop => simpa using target_proper
  | unary ha _ _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb _ _ _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem live_size {k t S} (h : Live k t S) : t ≤ k ∧ S.card + t ≤ k + 1 := by
  induction h using liveInd with
  | stop => simp
  | @unary k t U a _ hf _ ih =>
    have hu : negW a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega, by omega⟩
  | @binary k t U a b d _ _ _ hf _ ih =>
    have hu : binW d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega, by omega⟩

theorem sepW_bit (d : Bool) (a : W) (i : Fin 150) :
    (sepW d a).getLsbD i.val =
      if d then (a.getLsbD i.val ^^ a.getLsbD (150 + i.val))
      else (a.getLsbD i.val && !(a.getLsbD (150 + i.val))) := by
  have hi : i.val < 150 := i.isLt
  cases d <;> simp [sepW, hi, Nat.add_comm]

theorem sep_unary (t : ℕ) (a : W) (i : Fin 150)
    (h : (sepW (decide (0 < t)) (negW a)).getLsbD i.val = true) :
    (sepW true a).getLsbD i.val = true := by
  have h1 : i.val < 300 := by omega
  have h2 : 150 + i.val < 300 := by omega
  rw [sepW_bit] at h ⊢
  simp only [negW, BitVec.getLsbD_not, h1, h2, decide_true, Bool.true_and] at h
  cases ht : decide (0 < t) <;> cases hx : a.getLsbD i.val <;> cases hy : a.getLsbD (150 + i.val) <;>
    simp_all

theorem sep_binary (t d : Bool) (a b : W) (i : Fin 150)
    (h : (sepW t (binW d a b)).getLsbD i.val = true) :
    (sepW t a).getLsbD i.val = true ∨ (sepW t b).getLsbD i.val = true := by
  rw [sepW_bit] at h
  rw [sepW_bit, sepW_bit]
  cases d <;> simp only [binW, Bool.false_eq_true, ite_true, ite_false, BitVec.getLsbD_and, BitVec.getLsbD_or] at h <;>
    cases t <;> cases ax : a.getLsbD i.val <;> cases ay : a.getLsbD (150 + i.val) <;>
    cases bx : b.getLsbD i.val <;> cases byy : b.getLsbD (150 + i.val) <;> simp_all

theorem sep_weaken (t : ℕ) (a : W) (i : Fin 150)
    (h : (sepW (decide (0 < t)) a).getLsbD i.val = true) :
    (sepW true a).getLsbD i.val = true := by
  rw [sepW_bit] at h ⊢
  cases ht : decide (0 < t) <;> cases ax : a.getLsbD i.val <;> cases ay : a.getLsbD (150 + i.val) <;>
    simp_all

theorem target_sep (i : Fin 150) : (sepW false target).getLsbD i.val = true := by
  revert i; decide +kernel

theorem live_sep {k t S} (h : Live k t S) (i : Fin 150) :
    ∃ a ∈ S, (sepW (decide (0 < t)) a).getLsbD i.val = true := by
  induction h using liveInd with
  | stop =>
    exact ⟨target, by simp, target_sep i⟩
  | unary _ _ _ ih =>
    obtain ⟨x, hx, h⟩ := ih
    simp only [Finset.mem_insert] at hx
    simp only [Nat.zero_lt_succ, decide_true]
    rcases hx with rfl | hU
    · exact ⟨_, Finset.mem_insert_self _ _, sep_unary _ _ i h⟩
    · exact ⟨x, Finset.mem_insert_of_mem hU, sep_weaken _ _ i h⟩
  | binary _ _ _ _ _ ih =>
    obtain ⟨x, hx, h⟩ := ih
    rcases Finset.mem_insert.mp hx with rfl | hU
    · rcases sep_binary _ _ _ _ i h with h | h
      · exact ⟨_, Finset.mem_insert_self _ _, h⟩
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h⟩
    · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU), h⟩

theorem cutsW_spec (d : Bool) (ws : List W) (i : Fin 150) :
    (cutsW d ws).getLsbD i.val = true ↔ ∃ w ∈ ws, (sepW d w).getLsbD i.val = true := by
  induction ws with
  | nil => simp [cutsW]
  | cons a rest ih =>
    change (sepW d a ||| cutsW d rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    simp

theorem live_cover {k t S} {ws : List W} (h : Live k t S) (he : ws.toFinset = S) :
    cutsW (decide (0 < t)) ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  obtain ⟨a, ha, hsep⟩ := live_sep h ⟨j, hj⟩
  have hmem : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ ha)
  have hbit := (cutsW_spec (decide (0 < t)) ws ⟨j, hj⟩).mpr ⟨a, hmem, hsep⟩
  change (cutsW (decide (0 < t)) ws)[j] = (BitVec.allOnes 150)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem live_cover_true {k t S} {ws : List W} (h : Live k t S) (he : ws.toFinset = S) :
    cutsW true ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  obtain ⟨a, ha, hsep⟩ := live_sep h ⟨j, hj⟩
  have hmem : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ ha)
  have hbit := (cutsW_spec true ws ⟨j, hj⟩).mpr ⟨a, hmem, sep_weaken t a ⟨j, hj⟩ hsep⟩
  change (cutsW true ws)[j] = (BitVec.allOnes 150)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def keepChoices1 (a : W) (r : List W) : List (List W) := [r, a :: r]

theorem recover_kept1 {ws r : List W} {a : W} {needed : Finset W}
    (hp : ws.Perm (a :: r)) (hn : ws.Nodup) (hs : ws.toFinset = insert a needed) :
    ∃ kept ∈ keepChoices1 a r, kept.Nodup ∧ kept.toFinset = needed := by
  have har := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a r.toFinset := by
    ext v; simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a := by
    intro v
    have he : v ∈ insert a r.toFinset ↔ v ∈ insert a needed := by rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons] at har
    grind
  by_cases ha : a ∈ needed
  · refine ⟨a :: r, by simp [keepChoices1], har, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices1], (List.nodup_cons.mp har).2, ?_⟩
    ext v; simp [henne]; grind

def keepChoices2 (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept2 {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices2 a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v; simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : v ∈ insert a (insert b r.toFinset) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices2], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices2], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices2], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices2], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

end LiveAON

noncomputable section Fast

def M60 : ℕ := bigNat_0
def P60 : ℕ := bigNat_1
def M2  : ℕ := bigNat_2

def nneg (x : ℕ) : ℕ := Nat.sub M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 150) P60))

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x 150) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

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

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => call next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (nsep d a) (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => call next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => call next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def nopt0 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    (fun ws => nisGoal ws)
    (fun k1 ih ws =>
      Bool.rec
        (Bool.rec false (bScan false (Nat.succ k1) ih ws) (Nat.ble (len ws) (Nat.succ (Nat.succ k1))))
        true (nisGoal ws))

def noptStep (tn : ℕ) (prev : ℕ → List ℕ → Bool) : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    (fun _ => false)
    (fun k1 ih ws =>
      Bool.rec false
        (orB (uScan (decide (0 < tn)) (Nat.sub (Nat.succ k1) tn) (prev k1) ws)
             (bScan true (Nat.sub k1 tn) ih ws))
        (Bool.rec false (Nat.ble (len ws) (Nat.sub (Nat.succ k1) tn)) (Nat.ble tn k1)))

def noptT : ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool) nopt0 noptStep

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (d : Bool) (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep d x)) 0

def baseOfU (d : Bool) (pre post : List ℕ) : ℕ := Nat.lor (cutR d pre) (ncuts d post)
def rOfU (pre post : List ℕ) : List ℕ := pre.reverse ++ post

def baseOfB (d : Bool) (pre mid post : List ℕ) : ℕ :=
  Nat.lor (Nat.lor (cutR d pre) (cutR d mid)) (ncuts d post)
def rOfB (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ := [Nat.land a b, Nat.lor a b]

abbrev USplit := List ℕ × ℕ × List ℕ
abbrev BSplit := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def uSplitAux : List ℕ → List ℕ → List USplit
  | [], _ => []
  | a :: post, pre => (pre, a, post) :: uSplitAux post (a :: pre)

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List BSplit
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List BSplit
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (t : USplit) : List (List ℕ) :=
  let a := t.2.1
  let w := nneg a
  let base := baseOfU d t.1 t.2.2
  let r := rOfU t.1 t.2.2
  if isFresh w ws = true then
    (if Nat.ble sz maxNext = true then
       if Nat.beq (Nat.lor (nsep d w) base) M60 = true then [ins w r] else [] else []) ++
    (if Nat.ble (Nat.succ sz) maxNext = true then
       if Nat.beq (Nat.lor (Nat.lor (nsep d w) base) (nsep d a)) M60 = true then [ins w (ins a r)] else [] else [])
  else []

def kidsU (d : Bool) (maxNext : ℕ) (ws : List ℕ) : List (List ℕ) :=
  (uSplitAux ws []).flatMap (kidsUOne d maxNext (len ws) ws)

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ)
    (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws = true then
    (if Nat.ble (Nat.sub sz 1) maxNext = true then
       if Nat.beq (Nat.lor (nsep d w) base) M60 = true then [ins w r] else [] else []) ++
    ((if Nat.ble sz maxNext = true then
       if Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 = true then [ins w (ins a r)] else [] else []) ++
    ((if Nat.ble sz maxNext = true then
       if Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 = true then [ins w (ins b r)] else [] else []) ++
     (if Nat.ble (Nat.succ sz) maxNext = true then [ins w (ins a (ins b r))] else [])))
  else []

def kidsBPair (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (t : BSplit) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsBOne d maxNext sz ws t.2.1 t.2.2.2.1 (nsep d t.2.1) (nsep d t.2.2.2.1)
      (baseOfB d t.1 t.2.2.1 t.2.2.2.2) (rOfB t.1 t.2.2.1 t.2.2.2.2))

def kidsB (d : Bool) (maxNext : ℕ) (ws : List ℕ) : List (List ℕ) :=
  (outerS ws []).flatMap (kidsBPair d maxNext (len ws) ws)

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
    rw [e, ih]; simp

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
  unfold call; cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a (nsep d a) (baseOfU d pre post) pre post =
      (kidsUOne d maxNext sz ws (pre, a, post)).any next := by
  unfold uOne kidsUOne rOfU
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec]
  cases isFresh (nneg a) ws
  · simp
  · simp only [ite_true, List.any_append]
    generalize Nat.ble sz maxNext = b1
    generalize Nat.beq (Nat.lor (nsep d (nneg a)) (baseOfU d pre post)) M60 = c1
    generalize Nat.ble (Nat.succ sz) maxNext = b2
    generalize Nat.beq (Nat.lor (Nat.lor (nsep d (nneg a)) (baseOfU d pre post)) (nsep d a)) M60 = c2
    cases b1 <;> cases c1 <;> cases b2 <;> cases c2 <;> simp

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rest pre : List ℕ,
    uAux d maxNext sz next ws rest pre (cutR d pre) =
      ((uSplitAux rest pre).flatMap (kidsUOne d maxNext sz ws)).any next := by
  intro rest
  induction rest with
  | nil => intro pre; rfl
  | cons a post ih =>
    intro pre
    have e : uAux d maxNext sz next ws (a :: post) pre (cutR d pre) =
        Bool.rec (uAux d maxNext sz next ws post (a :: pre) (Nat.lor (cutR d pre) (nsep d a)))
          true (uOne d maxNext sz next ws a (nsep d a) (Nat.lor (cutR d pre) (ncuts d post)) pre post) := rfl
    have c : Nat.lor (cutR d pre) (nsep d a) = cutR d (a :: pre) := rfl
    have hb : Nat.lor (cutR d pre) (ncuts d post) = baseOfU d pre post := rfl
    rw [e, brec, c, hb, ih, uOne_eq]
    simp only [uSplitAux, List.flatMap_cons, List.any_append]
    cases (kidsUOne d maxNext sz ws (pre, a, post)).any next <;> simp

theorem uScan_eq (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    uScan d maxNext next ws = (kidsU d maxNext ws).any next := by
  have z : (0 : ℕ) = cutR d [] := rfl
  unfold uScan kidsU
  rw [z, uAux_eq]

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOfB pre mid post) w).any next := by
  unfold bOne kidsBOne rOfB
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec]
  cases isFresh w ws
  · simp
  · simp only [ite_true, List.any_append]
    generalize Nat.ble (Nat.sub sz 1) maxNext = b1
    generalize Nat.beq (Nat.lor (nsep d w) base) M60 = c1
    generalize Nat.ble sz maxNext = b2
    generalize Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 = c2
    generalize Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 = c3
    generalize Nat.ble (Nat.succ sz) maxNext = b4
    cases b1 <;> cases c1 <;> cases b2 <;> cases c2 <;> cases c3 <;> cases b4 <;> simp

theorem bPair_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    bPair d maxNext sz next ws a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsBOne d maxNext sz ws a b sa sb base (rOfB pre mid post))).any next := by
  unfold bPair opsN
  simp only [orB_eq, bOne_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : BSplit) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep d t.2.1) (nsep d t.2.2.2.1) (baseOfB d t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a : ℕ) (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux d P a (nsep d a) pre (cutR d pre) rest mid (cutR d mid) =
      (innerS pre a rest mid).any (HP d P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux d P a (nsep d a) pre (cutR d pre) (b :: post) mid (cutR d mid) =
        Bool.rec (innerAux d P a (nsep d a) pre (cutR d pre) post (b :: mid)
            (Nat.lor (cutR d mid) (nsep d b)))
          true (P a b (nsep d a) (nsep d b) (Nat.lor (Nat.lor (cutR d pre) (cutR d mid)) (ncuts d post))
            pre mid post) := rfl
    have c : Nat.lor (cutR d mid) (nsep d b) = cutR d (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOfB]
    cases P a b (nsep d a) (nsep d b) (Nat.lor (Nat.lor (cutR d pre) (cutR d mid)) (ncuts d post))
      pre mid post <;> simp

theorem outerAux_eq (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux d P ws pre (cutR d pre) = (outerS ws pre).any (HP d P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux d P (a :: rest) pre (cutR d pre) =
        Bool.rec (outerAux d P rest (a :: pre) (Nat.lor (cutR d pre) (nsep d a))) true
          (innerAux d P a (nsep d a) pre (cutR d pre) rest [] 0) := rfl
    have c : Nat.lor (cutR d pre) (nsep d a) = cutR d (a :: pre) := rfl
    have z : (0 : ℕ) = cutR d [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP d P) <;> simp

theorem HP_bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    HP d (bPair d maxNext sz next ws) = fun t => (kidsBPair d maxNext sz ws t).any next := by
  funext t
  simp only [HP, bPair_eq, kidsBPair]

theorem bScan_eq (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    bScan d maxNext next ws = (kidsB d maxNext ws).any next := by
  have z : (0 : ℕ) = cutR d [] := rfl
  unfold bScan kidsB
  rw [z, outerAux_eq, HP_bPair, List.any_flatMap]

theorem noptT_zero_zero (ws : List ℕ) : noptT 0 0 ws = nisGoal ws := rfl

theorem noptT_zero_succ (k : ℕ) (ws : List ℕ) :
    noptT 0 (k + 1) ws =
      (nisGoal ws || (Nat.ble (len ws) (k + 2) && (kidsB false (k + 1) ws).any (noptT 0 k))) := by
  have e : noptT 0 (k + 1) ws =
      Bool.rec (Bool.rec false (bScan false (k + 1) (noptT 0 k) ws) (Nat.ble (len ws) (k + 2)))
        true (nisGoal ws) := rfl
  rw [e, brec, brec, bScan_eq]
  cases nisGoal ws <;> cases Nat.ble (len ws) (k + 2) <;> simp

theorem noptT_succ_succ (tn k : ℕ) (ws : List ℕ) :
    noptT (tn + 1) (k + 1) ws =
      (Nat.ble tn k && Nat.ble (len ws) (k + 1 - tn) &&
        ((kidsU (decide (0 < tn)) (k + 1 - tn) ws).any (noptT tn k) ||
         (kidsB true (k - tn) ws).any (noptT (tn + 1) k))) := by
  have e : noptT (tn + 1) (k + 1) ws =
      Bool.rec false
        (orB (uScan (decide (0 < tn)) (Nat.sub (Nat.succ k) tn) (noptT tn k) ws)
             (bScan true (Nat.sub k tn) (noptT (tn + 1) k) ws))
        (Bool.rec false (Nat.ble (len ws) (Nat.sub (Nat.succ k) tn)) (Nat.ble tn k)) := rfl
  rw [e, brec, brec, orB_eq, uScan_eq, bScan_eq]
  cases Nat.ble tn k <;> cases Nat.ble (len ws) (k + 1 - tn) <;> simp

end Fast

noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOneP : (-1 : B).toNat = M60 := by decide +kernel
theorem oneW_toNat : one.toNat = M2 := by decide +kernel
set_option maxRecDepth 32000 in
theorem zeroW_toNat : zero.toNat = 0 := by decide +kernel

theorem nneg_toNat (w : W) : nneg w.toNat = (negW w).toNat := by
  have hM2 : M2 = 2 ^ 300 - 1 := by decide +kernel
  simp only [nneg, negW, BitVec.toNat_not, hM2]
  rfl

theorem nsep_toNat (d : Bool) (w : W) : nsep d w.toNat = (sepW d w).toNat := by
  cases d
  · simp only [nsep, nsep0, sepW, Bool.false_eq_true, ite_false, BitVec.toNat_and, BitVec.toNat_not,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    rfl
  · simp only [nsep, nsep1, sepW, ite_true, BitVec.toNat_xor,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    rfl

theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) :
    ncuts d (w :: ws) = Nat.lor (nsep d w) (ncuts d ws) := rfl

theorem cutsW_cons (d : Bool) (a : W) (l : List W) :
    cutsW d (a :: l) = sepW d a ||| cutsW d l := rfl

theorem ncuts_map (d : Bool) (l : List W) :
    ncuts d (l.map BitVec.toNat) = (cutsW d l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cutsW_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = Nat.lor (ncuts d l1) (ncuts d l2) := by
  induction l1 with
  | nil =>
    have e : ncuts d ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (d : Bool) (l : List ℕ) : cutR d l = ncuts d l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR d (a :: l) = Nat.lor (cutR d l) (nsep d a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (d : Bool) (l : List ℕ) : ncuts d l.reverse = ncuts d l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts d [a] = nsep d a ||| 0 := rfl
    have e2 : ncuts d (a :: l) = nsep d a ||| ncuts d l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts d l ||| (nsep d a ||| 0)) = (nsep d a ||| ncuts d l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOfU_map (d : Bool) (xs zs : List W) :
    baseOfU d (xs.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cutsW d (xs ++ zs)).toNat := by
  rw [← ncuts_map, List.map_append, ncuts_append]
  unfold baseOfU
  rw [cutR_eq, ncuts_reverse]

theorem baseOfB_map (d : Bool) (xs ys zs : List W) :
    baseOfB d (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cutsW d (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOfB
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]; rfl

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = true ↔ w ∈ ws := by
  induction ws with
  | nil => simp [memN]
  | cons x xs ih =>
    have e : memN w (x :: xs) = Bool.rec (memN w xs) true (Nat.beq w x) := rfl
    rw [e, brec]
    cases h : Nat.beq w x
    · simp only [Bool.false_eq_true, ite_false, ih, List.mem_cons]
      have hne : w ≠ x := by intro he; subst he; simp at h
      simp [hne]
    · simp only [ite_true, true_iff, List.mem_cons]
      exact Or.inl (Nat.eq_of_beq_eq_true h)

theorem isFresh_true {w : W} {ws : List W} (hp : proper w) (hn : w ∉ ws) :
    isFresh w.toNat (ws.map BitVec.toNat) = true := by
  have hz : Nat.beq w.toNat 0 = false := by
    cases h : Nat.beq w.toNat 0
    · rfl
    · exfalso; apply hp.1; apply BitVec.eq_of_toNat_eq; exact Nat.eq_of_beq_eq_true h
  have ho : Nat.beq w.toNat M2 = false := by
    cases h : Nat.beq w.toNat M2
    · rfl
    · exfalso; apply hp.2; apply BitVec.eq_of_toNat_eq
      rw [oneW_toNat]; exact Nat.eq_of_beq_eq_true h
  have hm : memN w.toNat (ws.map BitVec.toNat) = false := by
    cases h : memN w.toNat (ws.map BitVec.toNat)
    · rfl
    · exfalso
      obtain ⟨x, hx, he⟩ := List.mem_map.mp ((memN_eq _ _).mp h)
      have : x = w := BitVec.eq_of_toNat_eq he
      exact hn (this ▸ hx)
  simp [isFresh, hz, ho, hm]

theorem opsN_map (op : Bool) (a b : W) : (binW op a b).toNat ∈ opsN a.toNat b.toNat := by
  cases op <;> simp [binW, opsN, BitVec.toNat_and, BitVec.toNat_or]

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

theorem mem_uSplitAux (a : ℕ) (zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, zs) ∈ uSplitAux (xs ++ a :: zs) pre := by
  intro xs
  induction xs with
  | nil => intro pre; simp [uSplitAux]
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, uSplitAux, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (x :: pre))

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

theorem nisGoal_target : nisGoal [target.toNat] = true := by decide +kernel

theorem guard1 {d : Bool} {z : W} {r : List W} (h : cutsW d (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep d z.toNat) (cutsW d r).toNat) M60 = true := by
  rw [cutsW_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOneP] at e
  exact beq_of_eq e

theorem guard2 {d : Bool} {z a : W} {r : List W} (h : cutsW d (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep d z.toNat) (cutsW d r).toNat) (nsep d a.toNat)) M60 = true := by
  rw [cutsW_cons, cutsW_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOneP] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep d z.toNat ||| (cutsW d r).toNat ||| nsep d a.toNat) =
    (nsep d z.toNat ||| (nsep d a.toNat ||| (cutsW d r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cutsW d r).toNat]

theorem uChild_exists {m tn k1 : ℕ} {ws : List W} {a : W} {U : Finset W}
    (hm : m ≤ k1) (hn : ws.Nodup) (hs : ws.toFinset = insert a U)
    (hfresh : negW a ∉ insert a U) (tail : Live m tn (insert (negW a) U)) :
    ∃ cW : List W, cW.Nodup ∧ Live m tn cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsU (decide (0 < tn)) (k1 + 1 - tn) (ws.map BitVec.toNat) := by
  have ha : a ∈ ws := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_self _ _)
  obtain ⟨xs, zs, hsplit⟩ := List.append_of_mem ha
  have perm : ws.Perm (a :: (xs ++ zs)) := hsplit ▸ List.perm_middle
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept1 perm hn hs
  have hznew : negW a ∉ kept := fun hu =>
    hfresh (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
  have hnd : (negW a :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : Live m tn (negW a :: kept).toFinset := by simpa [hfin] using tail
  have hsz := live_size hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hsz
  have hcut := live_cover hl2 rfl
  have hlen1 := perm.length_eq
  simp only [List.length_cons] at hlen1
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++ a.toNat :: zs.map BitVec.toNat := by
    rw [hsplit]; simp
  have ht := mem_uSplitAux a.toNat (zs.map BitVec.toNat) (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hfr : isFresh (nneg a.toNat) (ws.map BitVec.toNat) = true := by
    rw [nneg_toNat]
    exact isFresh_true (live_proper tail _ (Finset.mem_insert_self _ _))
      (fun h => hfresh (hs ▸ List.mem_toFinset.mpr h))
  have hr : rOfU (xs.map BitVec.toNat).reverse (zs.map BitVec.toNat) = (xs ++ zs).map BitVec.toNat := by
    simp [rOfU]
  have hbase := baseOfU_map (decide (0 < tn)) xs zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (negW a :: kept)) : cW.Nodup ∧ Live m tn cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_⟩
    rw [List.toFinset_eq_of_perm _ _ hp]; exact hl2
  simp only [keepChoices1, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · refine ⟨insW (negW a) (xs ++ zs), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2, ?_⟩
    rw [insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, ?_⟩
    unfold kidsUOne
    dsimp only
    rw [if_pos hfr]
    refine List.mem_append_left _ ?_
    have hle : Nat.ble (len (ws.map BitVec.toNat)) (k1 + 1 - tn) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; omega
    rw [if_pos hle, hr, hbase, nneg_toNat, if_pos (guard1 hcut)]
    exact List.mem_singleton.mpr rfl
  · have hp : (insW (negW a) (insW a (xs ++ zs))).Perm (negW a :: a :: (xs ++ zs)) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons _)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2, ?_⟩
    rw [insW_map, insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, ?_⟩
    unfold kidsUOne
    dsimp only
    rw [if_pos hfr]
    refine List.mem_append_right _ ?_
    have hle : Nat.ble (Nat.succ (len (ws.map BitVec.toNat))) (k1 + 1 - tn) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; simp only [List.length_cons] at hsz; omega
    rw [if_pos hle, hr, hbase, nneg_toNat, if_pos (guard2 hcut)]
    exact List.mem_singleton.mpr rfl

theorem bChild_of_split {m t k1 : ℕ} {ws xs ys zs : List W} {a b : W} {op : Bool} {U : Finset W}
    (hm : m ≤ k1) (hn : ws.Nodup) (hsplit : ws = xs ++ a :: (ys ++ b :: zs))
    (hs : ws.toFinset = insert a (insert b U))
    (hfresh : binW op a b ∉ insert a (insert b U)) (tail : Live m t (insert (binW op a b) U)) :
    ∃ cW : List W, cW.Nodup ∧ Live m t cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsB (decide (0 < t)) (k1 + 1 - t) (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept2 perm hn hs
  let z := binW op a b
  have hznew : z ∉ kept := fun hu =>
    hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : Live m t (z :: kept).toFinset := by simpa [z, hfin] using tail
  have hsz := live_size hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hsz
  have hcut := live_cover hl2 rfl
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]; simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := opsN_map op a b
  have hfr : isFresh z.toNat (ws.map BitVec.toNat) = true :=
    isFresh_true (live_proper tail _ (Finset.mem_insert_self _ _))
      (fun h => hfresh (hs ▸ List.mem_toFinset.mpr h))
  have hr : rOfB (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (xs ++ (ys ++ zs)).map BitVec.toNat := by simp [rOfB]
  have hbase := baseOfB_map (decide (0 < t)) xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) : cW.Nodup ∧ Live m t cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_⟩
    rw [List.toFinset_eq_of_perm _ _ hp]; exact hl2
  simp only [keepChoices2, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2, ?_⟩
    rw [insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, List.mem_flatMap.mpr ⟨z.toNat, hzN, ?_⟩⟩
    unfold kidsBOne
    rw [if_pos hfr]
    refine List.mem_append_left _ ?_
    have hle : Nat.ble (Nat.sub (len (ws.map BitVec.toNat)) 1) (k1 + 1 - t) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; change ws.length - 1 ≤ k1 + 1 - t; omega
    rw [if_pos hle, hr, hbase, if_pos (guard1 hcut)]
    exact List.mem_singleton.mpr rfl
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2, ?_⟩
    rw [insW_map, insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, List.mem_flatMap.mpr ⟨z.toNat, hzN, ?_⟩⟩
    unfold kidsBOne
    rw [if_pos hfr]
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    have hle : Nat.ble (len (ws.map BitVec.toNat)) (k1 + 1 - t) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; simp only [List.length_cons] at hsz; omega
    rw [if_pos hle, hr, hbase, if_pos (guard2 hcut)]
    exact List.mem_singleton.mpr rfl
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2, ?_⟩
    rw [insW_map, insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, List.mem_flatMap.mpr ⟨z.toNat, hzN, ?_⟩⟩
    unfold kidsBOne
    rw [if_pos hfr]
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
    have hle : Nat.ble (len (ws.map BitVec.toNat)) (k1 + 1 - t) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; simp only [List.length_cons] at hsz; omega
    rw [if_pos hle, hr, hbase, if_pos (guard2 hcut)]
    exact List.mem_singleton.mpr rfl
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, List.mem_flatMap.mpr ⟨z.toNat, hzN, ?_⟩⟩
    unfold kidsBOne
    rw [if_pos hfr]
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
    have hle : Nat.ble (Nat.succ (len (ws.map BitVec.toNat))) (k1 + 1 - t) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; simp only [List.length_cons] at hsz; omega
    rw [if_pos hle, hr]
    exact List.mem_singleton.mpr rfl

theorem bChild_exists {m t k1 : ℕ} {ws : List W} {a b : W} {op : Bool} {U : Finset W}
    (hm : m ≤ k1) (hn : ws.Nodup) (hab : a ≠ b) (hs : ws.toFinset = insert a (insert b U))
    (hfresh : binW op a b ∉ insert a (insert b U)) (tail : Live m t (insert (binW op a b) U)) :
    ∃ cW : List W, cW.Nodup ∧ Live m t cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsB (decide (0 < t)) (k1 + 1 - t) (ws.map BitVec.toNat) := by
  have ha : a ∈ ws := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_self _ _)
  have hb : b ∈ ws := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  rcases split_two ha hb hab with ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
  · exact bChild_of_split hm hn e hs hfresh tail
  · exact bChild_of_split (a := b) (b := a) (U := U) hm hn e (by rw [hs, Finset.insert_comm])
      (by rwa [binW_comm op b a, Finset.insert_comm])
      (by rwa [binW_comm op b a])

theorem noptT_complete : ∀ (k : ℕ) (m t : ℕ) (S : Finset W) (ws : List W),
    m ≤ k → ws.Nodup → ws.toFinset = S → Live m t S → noptT t k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro m t S ws hm hn hs hl
    have hm0 : m = 0 := by omega
    subst hm0
    obtain ⟨rfl, hS⟩ := hl
    rw [singleton_list hn (hs.trans hS)]
    exact nisGoal_target
  | succ k ih =>
    intro m t S ws hm hn hs hl
    have hsz := live_size hl
    rw [← hs, List.toFinset_card_of_nodup hn] at hsz
    have hlenN : len (ws.map BitVec.toNat) = ws.length := by rw [len_eq, List.length_map]
    induction hl using liveCases with
    | stop =>
      rw [noptT_zero_succ, singleton_list hn hs]
      simp [nisGoal_target]
    | @unary m' tn U a _ hf tail =>
      rw [noptT_succ_succ]
      have htk : Nat.ble tn k = true := Nat.ble_eq_true_of_le (by omega)
      have hlk : Nat.ble (len (ws.map BitVec.toNat)) (k + 1 - tn) = true := by
        rw [hlenN]; apply Nat.ble_eq_true_of_le; omega
      obtain ⟨cW, hcn, hcl, hmem⟩ := uChild_exists (by omega : m' ≤ k) hn hs hf tail
      have hrec := ih m' tn cW.toFinset cW (by omega) hcn rfl hcl
      simp only [htk, hlk, Bool.true_and, Bool.or_eq_true]
      exact Or.inl (List.any_eq_true.mpr ⟨_, hmem, hrec⟩)
    | @binary m' t U a b op _ _ hab hf tail =>
      obtain ⟨cW, hcn, hcl, hmem⟩ := bChild_exists (by omega : m' ≤ k) hn hab hs hf tail
      have hrec := ih m' t cW.toFinset cW (by omega) hcn rfl hcl
      cases t with
      | zero =>
        rw [noptT_zero_succ]
        have hlk : Nat.ble (len (ws.map BitVec.toNat)) (k + 2) = true := by
          rw [hlenN]; apply Nat.ble_eq_true_of_le; omega
        rw [hlk, Bool.true_and, Bool.or_eq_true]
        exact Or.inr (List.any_eq_true.mpr ⟨_, by simpa using hmem, hrec⟩)
      | succ tn =>
        rw [noptT_succ_succ]
        have htk : Nat.ble tn k = true := Nat.ble_eq_true_of_le (by omega)
        have hlk : Nat.ble (len (ws.map BitVec.toNat)) (k + 1 - tn) = true := by
          rw [hlenN]; apply Nat.ble_eq_true_of_le; omega
        simp only [htk, hlk, Bool.true_and, Bool.or_eq_true]
        refine Or.inr (List.any_eq_true.mpr ⟨_, ?_, hrec⟩)
        have : k + 1 - (tn + 1) = k - tn := by omega
        simpa [this] using hmem

def pickBitsN : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: l, m => if m % 2 = 1 then a :: pickBitsN l (m / 2) else pickBitsN l (m / 2)

def pickBitsW : List W → ℕ → List W
  | [], _ => []
  | a :: l, m => if m % 2 = 1 then a :: pickBitsW l (m / 2) else pickBitsW l (m / 2)

theorem pickBitsW_map (l : List W) (m : ℕ) :
    (pickBitsW l m).map BitVec.toNat = pickBitsN (l.map BitVec.toNat) m := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih =>
    simp only [pickBitsW, pickBitsN, List.map_cons]
    split_ifs <;> simp [ih]

theorem filter_eq_pickBitsW (p : W → Bool) (l : List W) :
    ∃ m < 2 ^ l.length, l.filter p = pickBitsW l m := by
  induction l with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons a l ih =>
    obtain ⟨m, hm, heq⟩ := ih
    cases hp : p a
    · refine ⟨2 * m, by simp [Nat.pow_succ]; omega, ?_⟩
      simp [List.filter_cons, hp, pickBitsW, heq]
    · refine ⟨2 * m + 1, by simp [Nat.pow_succ]; omega, ?_⟩
      simp [List.filter_cons, hp, pickBitsW, heq, Nat.mul_add_div]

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
    rw [e, ih, frc_eq, insK_eq]; rfl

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

def rootsA (k t : ℕ) (insN : List ℕ) : List (List ℕ) :=
  ((List.range 1024).map (pickBitsN insN)).filter
    (fun ws => Nat.ble ws.length (k + 1 - t) && Nat.beq (ncuts (decide (0 < t)) ws) M60)

def kidsA (k1 t : ℕ) (ws : List ℕ) : List (Bool × List ℕ) :=
  (if 0 < t then (kidsU (decide (0 < t - 1)) (k1 + 1 - (t - 1)) ws).map (fun c => (true, c)) else []) ++
  (kidsB (decide (0 < t)) (k1 + 1 - t) ws).map (fun c => (false, c))

def allKidsA (k1 t : ℕ) (insN : List ℕ) : List (Bool × List ℕ) :=
  (rootsA (k1 + 1) t insN).flatMap (fun ws => kidsA k1 t (isort ws))

def deadA (k1 t : ℕ) (p : Bool × List ℕ) : Bool :=
  sortK p.2 (fun c2 => Bool.rec true false (Bool.rec (noptT t k1 c2) (noptT (t - 1) k1 c2) p.1))

theorem deadA_eq (k1 t : ℕ) (isU : Bool) (c : List ℕ) :
    deadA k1 t (isU, c) = !(if isU then noptT (t - 1) k1 (isort c) else noptT t k1 (isort c)) := by
  unfold deadA
  rw [sortK_eq, brec, brec]
  cases isU
  · cases noptT t k1 (isort c) <;> rfl
  · cases noptT (t - 1) k1 (isort c) <;> rfl

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]; exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]; rfl

theorem all_first {α : Type} (p : α → Bool) (l : List α) (n : ℕ)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  have e : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← e, List.all_append, h1, h2]; rfl

theorem all_next {α : Type} (p : α → Bool) (l : List α) (i n j : ℕ) (hj : i + n = j)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop j).all p = true) :
    (l.drop i).all p = true := by
  subst hj; exact all_chunk p l i n h1 h2

end Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def bit (k : Fin 300) (z : W) : Bool := z[k.val]

def gv (w : List W) (g : Gate) : W :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (binW false) one
  | .or => xs.foldr (binW true) zero
  | .not => negW (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List W) : List W :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List W) (v : W) : Prop := v ∈ w ∨ ¬proper v

theorem get_rep (w : List W) (i : ℕ) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun h => h.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)

theorem or_one (x : W) : x ||| one = one := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_or, one, BitVec.getElem_allOnes, Bool.or_true]

theorem binW_laws (a : W) :
    binW false a one = a ∧ binW true a zero = a ∧
    binW false a zero = zero ∧ binW true a one = one ∧
    binW false a a = a ∧ binW true a a = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact BitVec.and_allOnes
  · exact BitVec.or_zero
  · exact BitVec.and_zero
  · exact or_one a
  · exact BitVec.and_self
  · exact BitVec.or_self

theorem negW_laws : negW zero = one ∧ negW one = zero := by
  constructor
  · apply BitVec.eq_of_getElem_eq; intro i hi; simp [negW, zero, one]
  · apply BitVec.eq_of_getElem_eq; intro i hi; simp [negW, zero, one]

theorem operand_cases {w : List W} {a : W} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)

def isNot (op : GateOp) : Bool := match op with | .not => true | _ => false

def witness (allow : Bool) (w : List W) (z : W) : Prop :=
  (allow = true ∧ ∃ a ∈ w, proper a ∧ z = negW a) ∨
  (∃ d a b, a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = binW d a b)

theorem bin_rep {w a b} (d : Bool) (ha : represented w a) (hb : represented w b) :
    represented w (binW d a b) ∨ witness false w (binW d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a0, az, ao, aa, aa'⟩ := binW_laws a
  obtain ⟨b1, b0, bz, bo, bb, bb'⟩ := binW_laws b
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · rw [binW_comm]; cases d <;> simp_all
  · rw [binW_comm]; cases d <;> simp_all
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · cases d <;> simp_all
  · cases d <;> simp_all
  by_cases he : a = b
  · subst b; cases d <;> simp_all
  exact Or.inr (Or.inr ⟨d, a, b, ham, hbm, hap, hbp, he, rfl⟩)

theorem gate_rep (w : List W) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨ witness (isNot g.op) w (gv w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  have nx (a : W) (ha : represented w a) : represented w (negW a) ∨ witness true w (negW a) := by
    rcases operand_cases ha with rfl | rfl | ⟨hm, hp⟩
    · exact Or.inl (negW_laws.1 ▸ ro)
    · exact Or.inl (negW_laws.2 ▸ rz)
    · exact Or.inr (Or.inl ⟨rfl, a, hm, hp, rfl⟩)
  cases l with
  | nil =>
    rcases ho with rfl | rfl | rfl
    · exact Or.inl ro
    · exact Or.inl rz
    · exact nx _ rz
  | cons i l =>
    cases l with
    | nil =>
      rcases ho with rfl | rfl | rfl
      · simpa only [gv, isNot, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          (binW_laws _).1] using Or.inl (b := witness false w (w.getD i zero)) (get_rep w i)
      · simpa only [gv, isNot, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          (binW_laws _).2.1] using Or.inl (b := witness false w (w.getD i zero)) (get_rep w i)
      · exact nx _ (get_rep w i)
    | cons j l =>
      cases l with
      | cons _ _ => simp at hl
      | nil =>
        rcases ho with rfl | rfl | rfl
        · simpa only [gv, isNot, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
            (binW_laws _).1] using bin_rep false (get_rep w i) (get_rep w j)
        · simpa only [gv, isNot, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
            (binW_laws _).2.1] using bin_rep true (get_rep w i) (get_rep w j)
        · exact nx _ (get_rep w i)

theorem pull_gate {flag : Bool} {w : List W} {z : W} {k t S} (h : Live k t S)
    (hz : represented w z ∨ witness flag w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ t' ≤ t + flag.toNat ∧ Live k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | (⟨flagOn, a, ha, hp', eq⟩ | ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (negW a)
        have ht : Live k t (insert (negW a) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : negW a ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, by simp [flagOn], Live.unary hp' hf ht,
          by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binW d a b)
        have ht : Live k t (insert (binW d a b) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binW d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, by omega, Live.binary pa pb hab hf ht,
          by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

theorem extract (gs : List Gate) (w : List W)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ t ≤ gs.countP (fun g => isNot g.op) ∧ Live k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, {target}, by simp, by simp, Live.stop, by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k, t, S, hk, hcount, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (by simp [ha])) hout
    obtain ⟨l, u, T, hl, hcnt, hu, hT⟩ := pull_gate ht (gate_rep w g (legal g (by simp))) hs
    refine ⟨l, u, T, by simp; omega, ?_, hu, hT⟩
    cases hf : isNot g.op <;> simp [List.countP_cons, hf] at hcnt ⊢ <;> omega

theorem bit_zero (k : Fin 300) : bit k zero = false := by
  change (0#300)[k.val] = false; simp
theorem bit_one (k : Fin 300) : bit k one = true := by
  change (BitVec.allOnes 300)[k.val] = true; rw [BitVec.getElem_allOnes]
theorem bit_negW (k : Fin 300) (a : W) : bit k (negW a) = !(bit k a) := by
  simp [bit, negW]
theorem bit_binW (k : Fin 300) (d : Bool) (a b : W) :
    bit k (binW d a b) = if d then bit k a || bit k b else bit k a && bit k b := by
  cases d <;> simp [bit, binW]

theorem b_read (k : Fin 300) (w : List W) (j : ℕ) :
    (w.map (bit k)).getD j false = bit k (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero k).symm
  | some _ => rfl

theorem run_bit (k : Fin 300) (g : Gate) (w : List W)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit k (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit k)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one k
    | cons a l ih =>
      change bit k (binW false _ _) = (_ && _)
      rw [bit_binW]; exact congrArg (fun x => bit k (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero k
    | cons a l ih =>
      change bit k (binW true _ _) = (_ || _)
      rw [bit_binW]; exact congrArg (fun x => bit k (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit k (negW zero) = !false
      rw [bit_negW, bit_zero]
    | cons _ _ => exact bit_negW k _

theorem execute_bits (gs : List Gate) (k : Fin 300) (w : List W)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit k) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)])
      (w.map (bit k)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit k g w (hg g (by simp))]

def inputs : List W := [BitVec.ofNat 300 bigNat_3, BitVec.ofNat 300 bigNat_4, BitVec.ofNat 300 bigNat_5, BitVec.ofNat 300 bigNat_6, BitVec.ofNat 300 bigNat_7, BitVec.ofNat 300 bigNat_8, BitVec.ofNat 300 bigNat_9, BitVec.ofNat 300 bigNat_10, BitVec.ofNat 300 bigNat_11, BitVec.ofNat 300 bigNat_12]

def cellU : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4]

def cellV : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 4, 0, 2, 1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 4, 0, 2, 1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 4, 0, 2, 1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 4, 0, 2, 1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 4, 0, 2, 1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 4, 0, 2, 1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 4, 0, 2, 1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 4, 0, 2, 1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 4, 0, 2, 1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 4]

def uOf (k : Fin 300) : Fin 5 := Fin.ofNat 5 (cellU.getD k.val 0)

def vOf (k : Fin 300) : Fin 5 := Fin.ofNat 5 (cellV.getD k.val 0)

def graph : Fin 5 → Fin 5 → Bool :=
  (fun (u : Fin 5) (v : Fin 5) => (3687098 : ℕ).testBit (5 * u.val + v.val))

theorem inputs_nodup : inputs.Nodup := by decide +kernel

theorem inputs_len : inputs.length = 10 := rfl

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 300,
    inputs.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 300, graph (uOf k) (vOf k) = bit k target := by
  decide +kernel

theorem circuit_target (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents graph C) :
    target ∈ execute C.gates inputs := by
  let w := execute C.gates inputs
  have project (k : Fin 300) : bit k (w.getD C.output zero) = bit k target := by
    rw [← b_read]
    change ((execute C.gates inputs).map (bit k)).getD C.output false = _
    rw [execute_bits _ _ _ (fun g hg => (h g hg).1), sample_inputs k]
    exact (hrep (uOf k) (vOf k)).trans (sample_target k)
  have et : w.getD C.output zero = target := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    exact project ⟨i, hi⟩
  have rep := get_rep w C.output
  rw [et] at rep
  exact rep.resolve_right (fun hn => hn target_proper)

theorem refuteA_t (k1 t : ℕ)
    (h0 : t = 0 → (rootsA (k1 + 1) 0 (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKidsA k1 t (inputs.map BitVec.toNat)).all (deadA k1 t) = true)
    (m : ℕ) (hm : m ≤ k1 + 1) (S : Finset W) (hl : Live m t S) (hsub : ∀ a ∈ S, a ∈ inputs) :
    False := by
  classical
  let v := inputs.filter (fun a => decide (a ∈ S))
  have hv_nd : v.Nodup := inputs_nodup.filter _
  have hv_eq : v.toFinset = S := by
    ext a
    simp only [v, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
  obtain ⟨idx, hidx, hvm⟩ := filter_eq_pickBitsW (fun a => decide (a ∈ S)) inputs
  have hidx_lt : idx < 1024 := by simpa [inputs_len] using hidx
  have hsz := live_size hl
  rw [← hv_eq, List.toFinset_card_of_nodup hv_nd] at hsz
  have hcov := live_cover hl hv_eq
  have hroot : v.map BitVec.toNat ∈ rootsA (k1 + 1) t (inputs.map BitVec.toNat) := by
    unfold rootsA
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx_lt, ?_⟩, ?_⟩
    · rw [← pickBitsW_map, ← hvm]
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · apply Nat.ble_eq_true_of_le
        rw [List.length_map]; omega
      · rw [ncuts_map, hcov, negOneP]
        exact Nat.beq_refl _
  let vs := isortW v
  have hvp : vs.Perm v := isortW_perm v
  have hvs_nd : vs.Nodup := hvp.nodup_iff.mpr hv_nd
  have hvs_eq : vs.toFinset = S := (List.toFinset_eq_of_perm _ _ hvp).trans hv_eq
  have hvs_map : vs.map BitVec.toNat = isort (v.map BitVec.toNat) := isortW_map v
  induction hl using liveCases with
  | stop =>
    have h1 := List.all_eq_true.mp (h0 rfl) _ hroot
    have hv_sing : v = [target] := singleton_list hv_nd hv_eq
    rw [hv_sing] at h1
    simp only [List.map_cons, List.map_nil, nisGoal_target] at h1
    exact absurd h1 (by decide)
  | @unary m' tn U a _ hf tail =>
    obtain ⟨cW, hcn, hcl, hmem⟩ := uChild_exists (by omega : m' ≤ k1) hvs_nd hvs_eq hf tail
    have hmem_a : (true, cW.map BitVec.toNat) ∈ kidsA k1 (tn + 1) (isort (v.map BitVec.toNat)) := by
      unfold kidsA
      refine List.mem_append_left _ ?_
      rw [if_pos (Nat.zero_lt_succ tn)]
      refine List.mem_map.mpr ⟨cW.map BitVec.toNat, ?_, rfl⟩
      simpa [hvs_map] using hmem
    have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem_a⟩)
    have hcp := isortW_perm cW
    have hce : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hcp
    have run := noptT_complete k1 m' tn cW.toFinset (isortW cW) (by omega) (hcp.nodup_iff.mpr hcn) hce hcl
    rw [isortW_map] at run
    rw [deadA_eq] at hd
    simp [run] at hd
  | @binary m' t U a b op _ _ hab hf tail =>
    obtain ⟨cW, hcn, hcl, hmem⟩ := bChild_exists (by omega : m' ≤ k1) hvs_nd hab hvs_eq hf tail
    have hmem_a : (false, cW.map BitVec.toNat) ∈ kidsA k1 t (isort (v.map BitVec.toNat)) := by
      unfold kidsA
      refine List.mem_append_right _ ?_
      refine List.mem_map.mpr ⟨cW.map BitVec.toNat, ?_, rfl⟩
      simpa [hvs_map] using hmem
    have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem_a⟩)
    have hcp := isortW_perm cW
    have hce : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hcp
    have run := noptT_complete k1 m' t cW.toFinset (isortW cW) (by omega) (hcp.nodup_iff.mpr hcn) hce hcl
    rw [isortW_map] at run
    rw [deadA_eq] at hd
    simp [run] at hd

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem min_card_cover :
    ∀ m : Fin 1024,
      Nat.beq (ncuts true (pickBitsN (inputs.map BitVec.toNat) m.val)) M60 = true →
      7 ≤ (pickBitsN (inputs.map BitVec.toNat) m.val).length := by
  decide +kernel

theorem live_tmax {m t : ℕ} {S : Finset W} (hl : Live m t S) (hm : m ≤ 9)
    (hsub : ∀ a ∈ S, a ∈ inputs) : t ≤ 3 := by
  classical
  let v := inputs.filter (fun a => decide (a ∈ S))
  have hv_nd : v.Nodup := inputs_nodup.filter _
  have hv_eq : v.toFinset = S := by
    ext a
    simp only [v, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
  obtain ⟨idx, hidx, hvm⟩ := filter_eq_pickBitsW (fun a => decide (a ∈ S)) inputs
  have hidx_lt : idx < 1024 := by simpa [inputs_len] using hidx
  have hcov := live_cover_true hl hv_eq
  have hsz := live_size hl
  rw [← hv_eq, List.toFinset_card_of_nodup hv_nd] at hsz
  have hbeq : Nat.beq (ncuts true (pickBitsN (inputs.map BitVec.toNat) idx)) M60 = true := by
    rw [← pickBitsW_map, ← hvm, ncuts_map, hcov, negOneP]
    exact Nat.beq_refl _
  have hmin := min_card_cover ⟨idx, hidx_lt⟩ hbeq
  rw [← pickBitsW_map, ← hvm, List.length_map] at hmin
  change 7 ≤ v.length at hmin
  omega

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem roots_ok_0 : (rootsA 9 0 (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert0_0 : {_u : Unit // (allKidsA 8 0 (inputs.map BitVec.toNat)).all (deadA 8 0) = true} := ⟨(), by decide +kernel⟩
theorem kids_ok_t0 : (allKidsA 8 0 (inputs.map BitVec.toNat)).all (deadA 8 0) = true := cert0_0.2

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_0 : {_u : Unit // ((allKidsA 8 1 (inputs.map BitVec.toNat)).take 60).all (deadA 8 1) = true} := ⟨cert0_0.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_1 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 60).take 60).all (deadA 8 1) = true} := ⟨cert1_0.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_2 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 120).take 60).all (deadA 8 1) = true} := ⟨cert1_1.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_3 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 180).take 60).all (deadA 8 1) = true} := ⟨cert1_2.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_4 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 240).take 60).all (deadA 8 1) = true} := ⟨cert1_3.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_5 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 300).take 60).all (deadA 8 1) = true} := ⟨cert1_4.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_6 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 360).take 60).all (deadA 8 1) = true} := ⟨cert1_5.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_7 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 420).take 60).all (deadA 8 1) = true} := ⟨cert1_6.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_8 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 480).take 60).all (deadA 8 1) = true} := ⟨cert1_7.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_9 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 540).take 60).all (deadA 8 1) = true} := ⟨cert1_8.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_10 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 600).take 60).all (deadA 8 1) = true} := ⟨cert1_9.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_11 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 660).take 60).all (deadA 8 1) = true} := ⟨cert1_10.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_12 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 720).take 60).all (deadA 8 1) = true} := ⟨cert1_11.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_13 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 780).take 60).all (deadA 8 1) = true} := ⟨cert1_12.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_14 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 840).take 60).all (deadA 8 1) = true} := ⟨cert1_13.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_15 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 900).take 60).all (deadA 8 1) = true} := ⟨cert1_14.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_16 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 960).take 60).all (deadA 8 1) = true} := ⟨cert1_15.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_17 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1020).take 60).all (deadA 8 1) = true} := ⟨cert1_16.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_18 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1080).take 60).all (deadA 8 1) = true} := ⟨cert1_17.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_19 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1140).take 60).all (deadA 8 1) = true} := ⟨cert1_18.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_20 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1200).take 60).all (deadA 8 1) = true} := ⟨cert1_19.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_21 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1260).take 60).all (deadA 8 1) = true} := ⟨cert1_20.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_22 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1320).take 60).all (deadA 8 1) = true} := ⟨cert1_21.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_23 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1380).take 60).all (deadA 8 1) = true} := ⟨cert1_22.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_24 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1440).take 60).all (deadA 8 1) = true} := ⟨cert1_23.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_25 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1500).take 60).all (deadA 8 1) = true} := ⟨cert1_24.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_26 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1560).take 60).all (deadA 8 1) = true} := ⟨cert1_25.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_27 : {_u : Unit // (((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1620).take 60).all (deadA 8 1) = true} := ⟨cert1_26.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert1_28 : {_u : Unit // ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1680).all (deadA 8 1) = true} := ⟨cert1_27.1, by decide +kernel⟩
theorem merge1_27 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1620).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 1620 60 1680 rfl cert1_27.2 cert1_28.2
theorem merge1_26 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1560).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 1560 60 1620 rfl cert1_26.2 merge1_27
theorem merge1_25 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1500).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 1500 60 1560 rfl cert1_25.2 merge1_26
theorem merge1_24 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1440).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 1440 60 1500 rfl cert1_24.2 merge1_25
theorem merge1_23 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1380).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 1380 60 1440 rfl cert1_23.2 merge1_24
theorem merge1_22 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1320).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 1320 60 1380 rfl cert1_22.2 merge1_23
theorem merge1_21 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1260).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 1260 60 1320 rfl cert1_21.2 merge1_22
theorem merge1_20 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1200).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 1200 60 1260 rfl cert1_20.2 merge1_21
theorem merge1_19 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1140).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 1140 60 1200 rfl cert1_19.2 merge1_20
theorem merge1_18 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1080).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 1080 60 1140 rfl cert1_18.2 merge1_19
theorem merge1_17 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 1020).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 1020 60 1080 rfl cert1_17.2 merge1_18
theorem merge1_16 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 960).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 960 60 1020 rfl cert1_16.2 merge1_17
theorem merge1_15 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 900).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 900 60 960 rfl cert1_15.2 merge1_16
theorem merge1_14 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 840).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 840 60 900 rfl cert1_14.2 merge1_15
theorem merge1_13 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 780).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 780 60 840 rfl cert1_13.2 merge1_14
theorem merge1_12 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 720).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 720 60 780 rfl cert1_12.2 merge1_13
theorem merge1_11 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 660).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 660 60 720 rfl cert1_11.2 merge1_12
theorem merge1_10 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 600).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 600 60 660 rfl cert1_10.2 merge1_11
theorem merge1_9 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 540).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 540 60 600 rfl cert1_9.2 merge1_10
theorem merge1_8 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 480).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 480 60 540 rfl cert1_8.2 merge1_9
theorem merge1_7 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 420).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 420 60 480 rfl cert1_7.2 merge1_8
theorem merge1_6 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 360).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 360 60 420 rfl cert1_6.2 merge1_7
theorem merge1_5 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 300).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 300 60 360 rfl cert1_5.2 merge1_6
theorem merge1_4 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 240).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 240 60 300 rfl cert1_4.2 merge1_5
theorem merge1_3 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 180).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 180 60 240 rfl cert1_3.2 merge1_4
theorem merge1_2 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 120).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 120 60 180 rfl cert1_2.2 merge1_3
theorem merge1_1 : ((allKidsA 8 1 (inputs.map BitVec.toNat)).drop 60).all (deadA 8 1) = true := all_next (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 60 60 120 rfl cert1_1.2 merge1_2
theorem merge1_0 : (allKidsA 8 1 (inputs.map BitVec.toNat)).all (deadA 8 1) = true := all_first (deadA 8 1) (allKidsA 8 1 (inputs.map BitVec.toNat)) 60 cert1_0.2 merge1_1
theorem kids_ok_t1 : (allKidsA 8 1 (inputs.map BitVec.toNat)).all (deadA 8 1) = true := merge1_0

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert2_0 : {_u : Unit // ((allKidsA 8 2 (inputs.map BitVec.toNat)).take 60).all (deadA 8 2) = true} := ⟨cert1_28.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert2_1 : {_u : Unit // (((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 60).take 60).all (deadA 8 2) = true} := ⟨cert2_0.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert2_2 : {_u : Unit // (((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 120).take 60).all (deadA 8 2) = true} := ⟨cert2_1.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert2_3 : {_u : Unit // (((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 180).take 60).all (deadA 8 2) = true} := ⟨cert2_2.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert2_4 : {_u : Unit // (((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 240).take 60).all (deadA 8 2) = true} := ⟨cert2_3.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert2_5 : {_u : Unit // (((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 300).take 60).all (deadA 8 2) = true} := ⟨cert2_4.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert2_6 : {_u : Unit // (((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 360).take 60).all (deadA 8 2) = true} := ⟨cert2_5.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert2_7 : {_u : Unit // (((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 420).take 60).all (deadA 8 2) = true} := ⟨cert2_6.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert2_8 : {_u : Unit // (((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 480).take 60).all (deadA 8 2) = true} := ⟨cert2_7.1, by decide +kernel⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert2_9 : {_u : Unit // ((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 540).all (deadA 8 2) = true} := ⟨cert2_8.1, by decide +kernel⟩
theorem merge2_8 : ((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 480).all (deadA 8 2) = true := all_next (deadA 8 2) (allKidsA 8 2 (inputs.map BitVec.toNat)) 480 60 540 rfl cert2_8.2 cert2_9.2
theorem merge2_7 : ((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 420).all (deadA 8 2) = true := all_next (deadA 8 2) (allKidsA 8 2 (inputs.map BitVec.toNat)) 420 60 480 rfl cert2_7.2 merge2_8
theorem merge2_6 : ((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 360).all (deadA 8 2) = true := all_next (deadA 8 2) (allKidsA 8 2 (inputs.map BitVec.toNat)) 360 60 420 rfl cert2_6.2 merge2_7
theorem merge2_5 : ((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 300).all (deadA 8 2) = true := all_next (deadA 8 2) (allKidsA 8 2 (inputs.map BitVec.toNat)) 300 60 360 rfl cert2_5.2 merge2_6
theorem merge2_4 : ((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 240).all (deadA 8 2) = true := all_next (deadA 8 2) (allKidsA 8 2 (inputs.map BitVec.toNat)) 240 60 300 rfl cert2_4.2 merge2_5
theorem merge2_3 : ((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 180).all (deadA 8 2) = true := all_next (deadA 8 2) (allKidsA 8 2 (inputs.map BitVec.toNat)) 180 60 240 rfl cert2_3.2 merge2_4
theorem merge2_2 : ((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 120).all (deadA 8 2) = true := all_next (deadA 8 2) (allKidsA 8 2 (inputs.map BitVec.toNat)) 120 60 180 rfl cert2_2.2 merge2_3
theorem merge2_1 : ((allKidsA 8 2 (inputs.map BitVec.toNat)).drop 60).all (deadA 8 2) = true := all_next (deadA 8 2) (allKidsA 8 2 (inputs.map BitVec.toNat)) 60 60 120 rfl cert2_1.2 merge2_2
theorem merge2_0 : (allKidsA 8 2 (inputs.map BitVec.toNat)).all (deadA 8 2) = true := all_first (deadA 8 2) (allKidsA 8 2 (inputs.map BitVec.toNat)) 60 cert2_0.2 merge2_1
theorem kids_ok_t2 : (allKidsA 8 2 (inputs.map BitVec.toNat)).all (deadA 8 2) = true := merge2_0

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
noncomputable def cert3_0 : {_u : Unit // (allKidsA 8 3 (inputs.map BitVec.toNat)).all (deadA 8 3) = true} := ⟨cert2_9.1, by decide +kernel⟩
theorem kids_ok_t3 : (allKidsA 8 3 (inputs.map BitVec.toNat)).all (deadA 8 3) = true := cert3_0.2

theorem main (C : Circuit) (hlegal : PEqualNP.MetaComplexity.FanInTwo C)
    (hsize : C.size ≤ 9)
    (hrep : PEqualNP.Represents.Represents graph C) : False := by
  obtain ⟨m, t, S, hm, _, hlive, hsub⟩ := extract C.gates inputs hlegal (circuit_target C hlegal hrep)
  have hmk : m ≤ 9 := hm.trans hsize
  have ht : t ≤ 3 := live_tmax hlive hmk hsub
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact refuteA_t 8 0 (fun _ => roots_ok_0) kids_ok_t0 m hmk S hlive hsub
  · exact refuteA_t 8 1 (by decide) kids_ok_t1 m hmk S hlive hsub
  · exact refuteA_t 8 2 (by decide) kids_ok_t2 m hmk S hlive hsub
  · exact refuteA_t 8 3 (by decide) kids_ok_t3 m hmk S hlive hsub

end PEqualNP.Outside.L_meta_61077

theorem PEqualNP.Outside.L_meta_61077 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (3687098 : ℕ).testBit (5 * u.val + v.val)) C)) := by
  rintro ⟨C, hlegal, hsize, hrep⟩
  exact PEqualNP.Outside.L_meta_61077.main C hlegal hsize hrep
