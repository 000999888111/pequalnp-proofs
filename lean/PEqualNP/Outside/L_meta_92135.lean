import Mathlib
import PEqualNP.Defs

-- Checked certificate adapted from PEqualNP.Outside.L_meta_45672, Git blob 04b2f7a172e737954da37fca6bb4e21aad49d469.
namespace PEqualNP.Outside.L_meta_92135_aux.Known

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

abbrev W := BitVec 112

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 56 := ((x >>> 56) ^^^ x).setWidth 56
def cuts (ws : List W) : BitVec 56 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 56) ++ (0 : BitVec 56)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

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

def differs (i : Fin 56) (w : W) : Prop :=
  w.getLsbD (56+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 56) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 56+i.val < 112 := by omega
  have hi' : i.val < 112 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 56) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 56)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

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

def M120 : ℕ := 0xffffffffffffffffffffffffffff
def M60 : ℕ := 0xffffffffffffff
def P60 : ℕ := 0x100000000000000
def gN : ℕ := 0xffffffffffffff00000000000000

def nsep (x : ℕ) : ℕ := Nat.mod (Nat.xor (Nat.shiftRight x 56) x) P60

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Bool.rec (Nat.beq w M60) true (Nat.beq w gN)) (fun _ _ _ => false) t) ws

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
  (orB (one0 next base pre mid post (Nat.lor a b))
  (orB (one0 next base pre mid post (Nat.land a (Nat.sub M120 b)))
    (one0 next base pre mid post (Nat.land b (Nat.sub M120 a)))))

def reb (pre mid post : List ℕ) (k : List ℕ → Bool) : Bool :=
  revK mid post (fun m => revK pre m k)

def oneG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    Bool :=
  frc w (fun w2 =>
    orB (Bool.rec false (reb pre mid post (fun r => insK w2 r (fun c => call next c)))
      (Nat.beq (Nat.lor (nsep w2) base) M60))
    (orB (Bool.rec false
        (reb pre mid post (fun r => insK a r (fun r1 => insK w2 r1 (fun c => call next c))))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60))
    (orB (Bool.rec false
        (reb pre mid post (fun r => insK b r (fun r1 => insK w2 r1 (fun c => call next c))))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60))
      (Bool.rec false
        (reb pre mid post (fun r =>
          insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c)))))
        (Nat.ble 2 extra)))))

def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (oneG next extra a b sa sb base pre mid post (Nat.land a b))
  (orB (oneG next extra a b sa sb base pre mid post (Nat.lor a b))
  (orB (oneG next extra a b sa sb base pre mid post (Nat.land a (Nat.sub M120 b)))
    (oneG next extra a b sa sb base pre mid post (Nat.land b (Nat.sub M120 a)))))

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
  [Nat.land a b, Nat.lor a b, Nat.land a (Nat.sub M120 b), Nat.land b (Nat.sub M120 a)]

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
  unfold oneG kidsG rOf reb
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

theorem negOne60 : (-1 : BitVec 56).toNat = M60 := by decide

theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ushiftRight]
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
  simp only [opsN, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or,
    BitVec.toNat_not]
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

theorem nisGoal_goal {g : W} (hg : g = goal ∨ g = ~~~goal) : nisGoal [g.toNat] = true := by
  rcases hg with rfl | rfl <;> decide +kernel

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

theorem child_of_split {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws xs ys zs : List W}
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

theorem child_exists {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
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

theorem nopt_complete {g : W} (hg : g = goal ∨ g = ~~~goal) : ∀ (k : ℕ) (ws : List W),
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
    ∀ t, t = goal ∨ t = ~~~goal → build basicOps t (m + 1) inputs.toFinset → False := by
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

end Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 112 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 112)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 112) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 112) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 112) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#112)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩
def inputs : List W := [0xff8ffc1fe27f80ab0b3016425300, 0xfc7c4478e1e47954644468a1a471, 0x33f3c3e79f9c0732d2c345990c05, 0xff03fe07f83ff0db02ea07682ea, 0xfffe0007fff000ddde0007ddf, 0x1fffffff0000001befffbf]

def complementInputs : List W := inputs.map (fun w => ~~~w)

def targetFun (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4008241824 * 2 ^ 32 + 3940608640) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_rows : ∀ j : Fin 112,
    targetFun (fun i => (complementInputs.getD i.val 0)[j.val]) = (~~~goal)[j.val] := by
  decide +kernel

theorem bound_from_impossible (n : ℕ)
    (impossible : ∀ t, t = goal ∨ t = ~~~goal → build basicOps t n inputs.toFinset → False)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = targetFun x) :
    n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ complementInputs, holds inputs.toFinset u := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact .inr (.inr ⟨w, List.mem_toFinset.mpr hw, .inr rfl⟩)
  have evaluate (k : Fin 112) :
      (gs.foldl step (complementInputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (complementInputs.getD i.val 0)
    have width : complementInputs.length = 6 := rfl
    have same : List.ofFn x = complementInputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < complementInputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (complementInputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample_rows k
  obtain ⟨t,ht,run⟩ := compile gs o hg complementInputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible t ht (lift low run)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem roots_ok :
    (rootsN (8 + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 0).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 1).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 2).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_3 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 3).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 4).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 5).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 6).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 7).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 8).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 9).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 10).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 11).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 12).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 13).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_14 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 14).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_15 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 15).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_16 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 16).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_17 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 17).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_18 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 18).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_19 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 19).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_20 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 20).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_21 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 21).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_22 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 22).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_23 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 23).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_24 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 24).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_25 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 25).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_26 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 26).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_27 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 27).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_28 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 28).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_29 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 29).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_30 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 30).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_31 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 31).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_32 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 32).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_33 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 33).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_34 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 34).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_35 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 35).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_36 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 36).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_37 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 37).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_38 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 38).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_39 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 39).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_40 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 40).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_41 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 41).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_42 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 42).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_43 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 43).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_44 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 44).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_45 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 45).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_46 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 46).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_47 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 47).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_48 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 48).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 49).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_50 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 50).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_51 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 51).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_52 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 52).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_53 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 53).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_54 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 54).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_55 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 55).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_56 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 56).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_57 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 57).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_58 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 58).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_59 :
    ((allKids 8 (inputs.map BitVec.toNat)).drop 59).all (dead 8) = true := by
  decide +kernel

theorem kids_ok : (allKids 8 (inputs.map BitVec.toNat)).all (dead 8) = true :=
  all_chunk _ _ 0 1 part_0 (all_chunk _ _ 1 1 part_1 (all_chunk _ _ 2 1 part_2 (all_chunk _ _ 3 1 part_3 (all_chunk _ _ 4 1 part_4 (all_chunk _ _ 5 1 part_5 (all_chunk _ _ 6 1 part_6 (all_chunk _ _ 7 1 part_7 (all_chunk _ _ 8 1 part_8 (all_chunk _ _ 9 1 part_9 (all_chunk _ _ 10 1 part_10 (all_chunk _ _ 11 1 part_11 (all_chunk _ _ 12 1 part_12 (all_chunk _ _ 13 1 part_13 (all_chunk _ _ 14 1 part_14 (all_chunk _ _ 15 1 part_15 (all_chunk _ _ 16 1 part_16 (all_chunk _ _ 17 1 part_17 (all_chunk _ _ 18 1 part_18 (all_chunk _ _ 19 1 part_19 (all_chunk _ _ 20 1 part_20 (all_chunk _ _ 21 1 part_21 (all_chunk _ _ 22 1 part_22 (all_chunk _ _ 23 1 part_23 (all_chunk _ _ 24 1 part_24 (all_chunk _ _ 25 1 part_25 (all_chunk _ _ 26 1 part_26 (all_chunk _ _ 27 1 part_27 (all_chunk _ _ 28 1 part_28 (all_chunk _ _ 29 1 part_29 (all_chunk _ _ 30 1 part_30 (all_chunk _ _ 31 1 part_31 (all_chunk _ _ 32 1 part_32 (all_chunk _ _ 33 1 part_33 (all_chunk _ _ 34 1 part_34 (all_chunk _ _ 35 1 part_35 (all_chunk _ _ 36 1 part_36 (all_chunk _ _ 37 1 part_37 (all_chunk _ _ 38 1 part_38 (all_chunk _ _ 39 1 part_39 (all_chunk _ _ 40 1 part_40 (all_chunk _ _ 41 1 part_41 (all_chunk _ _ 42 1 part_42 (all_chunk _ _ 43 1 part_43 (all_chunk _ _ 44 1 part_44 (all_chunk _ _ 45 1 part_45 (all_chunk _ _ 46 1 part_46 (all_chunk _ _ 47 1 part_47 (all_chunk _ _ 48 1 part_48 (all_chunk _ _ 49 1 part_49 (all_chunk _ _ 50 1 part_50 (all_chunk _ _ 51 1 part_51 (all_chunk _ _ 52 1 part_52 (all_chunk _ _ 53 1 part_53 (all_chunk _ _ 54 1 part_54 (all_chunk _ _ 55 1 part_55 (all_chunk _ _ 56 1 part_56 (all_chunk _ _ 57 1 part_57 (all_chunk _ _ 58 1 part_58 (part_59)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem no_d_binary (t : W) (ht : t = goal ∨ t = ~~~goal)
    (run : build basicOps t 9 inputs.toFinset) : False :=
  refute 8 inputs (by decide) roots_ok kids_ok t ht run

def wgates : List Gate :=
  [⟨.and, [0, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [10, 15]⟩]

def wout : ℕ := 16

theorem witness_mono : PEqualNP.MetaComplexity.Monotone2 ⟨wgates, wout⟩ := by simp [Monotone2, wgates]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wgates, wout⟩ (List.ofFn x) = targetFun x := by
  decide +kernel

end PEqualNP.Outside.L_meta_92135_aux.Known

namespace PEqualNP.Outside.L_meta_92135_aux
lemma known :
∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241824 * 2 ^ 32 + 3940608640) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3940608640) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  obtain ⟨C, hfan, hsz, hev⟩ := hs
  by_cases hasNot : ∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have fits : ∀ g' ∈ C.gates, PEqualNP.Outside.L_meta_92135_aux.Known.legal g' := fun g' hg' => by
      have h' := hfan g' hg'
      exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h'.1, h'.2⟩
    have short : PEqualNP.Outside.L_meta_92135_aux.Known.binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists
        (p := PEqualNP.Outside.L_meta_92135_aux.Known.isBinary)).mpr
        ⟨g, mem, by simp [PEqualNP.Outside.L_meta_92135_aux.Known.isBinary, op]⟩
    have bound := PEqualNP.Outside.L_meta_92135_aux.Known.bound_from_impossible
      9 PEqualNP.Outside.L_meta_92135_aux.Known.no_d_binary C.gates C.output fits hev
    have hcsz : C.gates.length ≤ s := hsz
    refine ⟨⟨PEqualNP.Outside.L_meta_92135_aux.Known.wgates, PEqualNP.Outside.L_meta_92135_aux.Known.wout⟩, PEqualNP.Outside.L_meta_92135_aux.Known.witness_mono, ?_, PEqualNP.Outside.L_meta_92135_aux.Known.witness_eval⟩
    change 11 ≤ s
    omega
  · refine ⟨C, ?_, hsz, hev⟩
    intro g hg
    obtain ⟨ops, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ops ⊢
    rcases ops with h | h | h
    · exact ⟨Or.inl h, hlen⟩
    · exact ⟨Or.inr h, hlen⟩
    · exact False.elim (hasNot ⟨g, hg, h⟩)
end PEqualNP.Outside.L_meta_92135_aux

namespace PEqualNP.Outside.L_meta_92135_aux.CircuitDual

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def existing (m : Nat) (i : Nat) : Bool := decide (i < m)

def dualGate (m : Nat) (g : Gate) : Gate :=
  match g.op with
  | .and => if g.inputs.all (existing m) then ⟨.or, g.inputs⟩ else ⟨.and, []⟩
  | .or => ⟨.and, g.inputs.filter (existing m)⟩
  | .not =>
      match g.inputs with
      | [] => ⟨.or, []⟩
      | i :: _ => if i < m then ⟨.not, [i]⟩ else ⟨.or, []⟩
  | .mod _ | .maj => ⟨.or, []⟩

def dualGates : Nat → List Gate → List Gate
  | _, [] => []
  | m, g :: gs => dualGate m g :: dualGates (m + 1) gs

def dual (n : Nat) (c : Circuit) : Circuit := ⟨dualGates n c.gates, c.output⟩

private theorem read_missing (w : List Bool) (i : Nat) (h : w.length ≤ i) :
    w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

private theorem read_complement (w : List Bool) (i : Nat) (h : i < w.length) :
    (w.map Bool.not).getD i false = !(w.getD i false) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem and_dual (w : List Bool) (args : List Nat) :
    (if args.all (existing w.length) then args.any (fun i => (w.map Bool.not).getD i false) else true) =
      !(args.all fun i => w.getD i false) := by
  induction args with
  | nil => rfl
  | cons i args ih =>
    by_cases h : i < w.length
    · have hi : existing w.length i = true := by simp [existing, h]
      cases hasAll : args.all (existing w.length)
      · simp only [hasAll, Bool.false_eq_true, ite_false] at ih
        simp only [List.all_cons, hi, Bool.true_and, hasAll, Bool.false_eq_true, ite_false,
          Bool.not_and, ← ih, Bool.or_true]
      · simp only [hasAll, ite_true] at ih
        simp only [List.all_cons, List.any_cons, hi, Bool.true_and, hasAll, ite_true,
          Bool.not_and, read_complement w i h, ih]
    · have hi : existing w.length i = false := by simp [existing, h]
      simp only [List.all_cons, hi, Bool.false_and, Bool.false_eq_true, ite_false,
        read_missing w i (Nat.le_of_not_lt h), Bool.not_false]

private theorem or_dual (w : List Bool) (args : List Nat) :
    (args.filter (existing w.length)).all (fun i => (w.map Bool.not).getD i false) =
      !(args.any fun i => w.getD i false) := by
  induction args with
  | nil => rfl
  | cons i args ih =>
    by_cases h : i < w.length
    · have hi : existing w.length i := by simpa [existing] using h
      rw [List.filter_cons_of_pos hi]
      simp only [List.all_cons, List.any_cons, read_complement w i h, Bool.not_or, ih]
    · have hi : ¬ existing w.length i := by simpa [existing] using h
      rw [List.filter_cons_of_neg hi]
      simp only [List.any_cons, read_missing w i (Nat.le_of_not_lt h), Bool.false_or, ih]

def gateValue (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

private theorem gate_dual (w : List Bool) (g : Gate)
    (kind : g.op = .and ∨ g.op = .or ∨ g.op = .not) :
    gateValue (w.map Bool.not) (dualGate w.length g) = !(gateValue w g) := by
  rcases g with ⟨op, args⟩
  change op = .and ∨ op = .or ∨ op = .not at kind
  rcases kind with rfl | rfl | rfl
  · have h := and_dual w args
    cases allExisting : args.all (existing w.length) <;>
      simpa [dualGate, gateValue, GateOp.eval, Function.comp_def, allExisting] using h
  · simpa [dualGate, gateValue, GateOp.eval, Function.comp_def] using or_dual w args
  · cases args with
    | nil => rfl
    | cons i rest =>
      by_cases h : i < w.length
      · simp [dualGate, gateValue, GateOp.eval, h]
      · simp [dualGate, gateValue, GateOp.eval, h]

def extend (w : List Bool) (g : Gate) : List Bool := w ++ [gateValue w g]

private theorem fold_dual (gs : List Gate) (w : List Bool)
    (allowed : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not) :
    (dualGates w.length gs).foldl extend (w.map Bool.not) = (gs.foldl extend w).map Bool.not := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hstep : extend (w.map Bool.not) (dualGate w.length g) = (extend w g).map Bool.not := by
      simp [extend, gate_dual w g (allowed g (by simp))]
    have hlen : (extend w g).length = w.length + 1 := by simp [extend]
    simp only [dualGates, List.foldl_cons]
    rw [hstep, ← hlen]
    exact ih _ (fun d hd => allowed d (List.mem_cons_of_mem _ hd))

private theorem fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl extend w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, extend, List.length_append, List.length_cons, List.length_nil]
    omega

theorem wires_length (c : Circuit) (x : List Bool) : (c.wires x).length = x.length + c.size :=
  fold_length c.gates x

theorem output_in_bounds_of_true (c : Circuit) (x : List Bool) (h : c.eval x = true) :
    c.output < x.length + c.size := by
  by_contra hi
  rw [← wires_length c x] at hi
  change (c.wires x).getD c.output false = true at h
  rw [read_missing (c.wires x) c.output (Nat.le_of_not_lt hi)] at h
  cases h

theorem eval_dual {n : Nat} (c : Circuit) (fan : FanInTwo c) (out : c.output < n + c.size)
    (x : Fin n → Bool) :
    (dual n c).eval (List.ofFn x) = !(c.eval (List.ofFn fun i => !(x i))) := by
  have h := fold_dual c.gates (List.ofFn fun i => !(x i))
    (fun g hg => by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (fan g hg).1)
  simp only [List.length_ofFn, List.map_ofFn, Function.comp_def, Bool.not_not] at h
  change ((dualGates n c.gates).foldl extend (List.ofFn x)).getD c.output false =
    !((c.gates.foldl extend (List.ofFn fun i => !(x i))).getD c.output false)
  rw [h]
  apply read_complement
  simpa [fold_length, Circuit.size] using out

private theorem dualGates_length (m : Nat) (gs : List Gate) : (dualGates m gs).length = gs.length := by
  induction gs generalizing m with
  | nil => rfl
  | cons g gs ih => simp [dualGates, ih]

theorem dual_size (n : Nat) (c : Circuit) : (dual n c).size = c.size := dualGates_length n c.gates

private theorem dualGate_arity (m : Nat) (g : Gate) : (dualGate m g).inputs.length ≤ g.inputs.length := by
  rcases g with ⟨op,args⟩
  cases op with
  | and => cases h : args.all (existing m) <;> simp [dualGate, h]
  | or => exact List.length_filter_le _ _
  | not =>
    cases args with
    | nil => simp [dualGate]
    | cons i args => by_cases hi : i < m <;> simp [dualGate, hi]
  | mod | maj => simp [dualGate]

private theorem dualGate_kind (m : Nat) (g : Gate) :
    ((dualGate m g).op = .and ∨ (dualGate m g).op = .or ∨ (dualGate m g).op = .not) ∧
    (g.op ≠ .not → (dualGate m g).op = .and ∨ (dualGate m g).op = .or) := by
  rcases g with ⟨op,args⟩
  cases op with
  | and => cases h : args.all (existing m) <;> simp [dualGate, h]
  | or => simp [dualGate]
  | not =>
    cases args with
    | nil => simp [dualGate]
    | cons i args => by_cases hi : i < m <;> simp [dualGate, hi]
  | mod | maj => simp [dualGate]

private theorem dualGates_preserve (P : Gate → Prop)
    (transfer : ∀ m g, P g → P (dualGate m g)) (m : Nat) (gs : List Gate)
    (allowed : ∀ g ∈ gs, P g) : ∀ g ∈ dualGates m gs, P g := by
  induction gs generalizing m with
  | nil => simp [dualGates]
  | cons g gs ih =>
    intro d hd
    rcases List.mem_cons.mp hd with hd | hd
    · exact hd ▸ transfer m g (allowed g (by simp))
    · exact ih _ (fun e he => allowed e (List.mem_cons_of_mem _ he)) d hd

theorem dual_fanInTwo (n : Nat) (c : Circuit) (h : FanInTwo c) : FanInTwo (dual n c) := by
  apply dualGates_preserve _ _ _ _ h
  intro m g hg
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (dualGate_kind m g).1,
    Nat.le_trans (dualGate_arity m g) hg.2⟩

theorem dual_monotone2 (n : Nat) (c : Circuit) (h : Monotone2 c) : Monotone2 (dual n c) := by
  apply dualGates_preserve _ _ _ _ h
  intro m g hg
  have hkind : g.op = .and ∨ g.op = .or := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg.1
  have hnot : g.op ≠ .not := by rcases hkind with hkind | hkind <;> simp [hkind]
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (dualGate_kind m g).2 hnot,
    Nat.le_trans (dualGate_arity m g) hg.2⟩

theorem monotone_fanInTwo (c : Circuit) (h : Monotone2 c) : FanInTwo c := by
  intro g hg
  obtain ⟨kind, arity⟩ := h g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at kind ⊢
  exact ⟨kind.elim Or.inl (fun e => Or.inr (Or.inl e)), arity⟩

end PEqualNP.Outside.L_meta_92135_aux.CircuitDual

namespace PEqualNP.Outside.L_meta_92135_aux.Permutation

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wireMap {n : Nat} (rename : Fin n → Fin n) (wire : Nat) : Nat :=
  if h : wire < n then (rename ⟨wire, h⟩).val else wire

def relabelGate {n : Nat} (rename : Fin n → Fin n) (gate : Gate) : Gate :=
  ⟨gate.op, gate.inputs.map (wireMap rename)⟩

def relabel {n : Nat} (rename : Fin n → Fin n) (circuit : Circuit) : Circuit :=
  ⟨circuit.gates.map (relabelGate rename), wireMap rename circuit.output⟩

theorem relabel_size {n : Nat} (rename : Fin n → Fin n) (circuit : Circuit) :
    (relabel rename circuit).size = circuit.size := by
  simp [relabel, Circuit.size]

theorem relabel_fanInTwo {n : Nat} (rename : Fin n → Fin n) (circuit : Circuit)
    (fan : FanInTwo circuit) : FanInTwo (relabel rename circuit) := by
  intro gate belongs
  obtain ⟨old, belongsOld, rfl⟩ := List.mem_map.mp belongs
  exact ⟨(fan old belongsOld).1, by simpa [relabelGate] using (fan old belongsOld).2⟩

theorem relabel_monotone2 {n : Nat} (rename : Fin n → Fin n) (circuit : Circuit)
    (mono : Monotone2 circuit) : Monotone2 (relabel rename circuit) := by
  intro gate belongs
  obtain ⟨old, belongsOld, rfl⟩ := List.mem_map.mp belongs
  exact ⟨(mono old belongsOld).1, by simpa [relabelGate] using (mono old belongsOld).2⟩

private def extend (wires : List Bool) (gate : Gate) : List Bool :=
  wires ++ [gate.op.eval (gate.inputs.map fun wire => wires.getD wire false)]

private def wiresAgree {n : Nat} (rename : Fin n → Fin n) (old current : List Bool) : Prop :=
  n ≤ old.length ∧ current.length = old.length ∧
    ∀ wire, current.getD (wireMap rename wire) false = old.getD wire false

private theorem agree_extend {n : Nat} (rename : Fin n → Fin n) (gate : Gate)
    (old current : List Bool) (agree : wiresAgree rename old current) :
    wiresAgree rename (extend old gate) (extend current (relabelGate rename gate)) := by
  obtain ⟨inputLength, equalLength, readAgree⟩ := agree
  have evalAgree : (relabelGate rename gate).op.eval
      ((relabelGate rename gate).inputs.map fun wire => current.getD wire false) =
      gate.op.eval (gate.inputs.map fun wire => old.getD wire false) := by
    simp only [relabelGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro wire _
    exact readAgree wire
  refine ⟨by simp [extend]; omega, by simp [extend, equalLength], ?_⟩
  intro wire
  simp only [extend, evalAgree]
  rcases Nat.lt_trichotomy wire old.length with before | next | after
  · have mappedBefore : wireMap rename wire < current.length := by
      unfold wireMap
      split
      · have := (rename ⟨wire, by assumption⟩).isLt
        omega
      · omega
    rw [List.getD_append _ _ _ _ mappedBefore, List.getD_append _ _ _ _ before]
    exact readAgree wire
  · have noRename : ¬ wire < n := by omega
    rw [show wireMap rename wire = wire from by simp [wireMap, noRename]]
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    simp [next, equalLength]
  · have noRename : ¬ wire < n := by omega
    have oldMissing : (old ++ [gate.op.eval (gate.inputs.map fun wire => old.getD wire false)]).length ≤ wire := by
      simp
      omega
    have newMissing : (current ++ [gate.op.eval (gate.inputs.map fun wire => old.getD wire false)]).length ≤ wire := by
      simpa [equalLength] using oldMissing
    rw [show wireMap rename wire = wire from by simp [wireMap, noRename]]
    rw [List.getD_eq_default _ _ newMissing, List.getD_eq_default _ _ oldMissing]

private theorem agree_fold {n : Nat} (rename : Fin n → Fin n) (gates : List Gate)
    (old current : List Bool) (agree : wiresAgree rename old current) :
    wiresAgree rename (gates.foldl extend old)
      ((gates.map (relabelGate rename)).foldl extend current) := by
  induction gates generalizing old current with
  | nil => exact agree
  | cons gate gates ih => exact ih _ _ (agree_extend rename gate old current agree)

private theorem agree_inputs {n : Nat} (rename : Fin n → Fin n) (input : Fin n → Bool) :
    wiresAgree rename (List.ofFn (input ∘ rename)) (List.ofFn input) := by
  refine ⟨by simp, by simp, ?_⟩
  intro wire
  unfold wireMap
  split
  · rename_i existsWire
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using existsWire)]
    simp
  · rename_i missing
    rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt missing),
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt missing)]

theorem eval_relabel {n : Nat} (rename : Fin n → Fin n) (circuit : Circuit)
    (input : Fin n → Bool) :
    (relabel rename circuit).eval (List.ofFn input) =
      circuit.eval (List.ofFn (input ∘ rename)) :=
  (agree_fold rename circuit.gates _ _ (agree_inputs rename input)).2.2 circuit.output

theorem transport {n : Nat} {f g : (Fin n → Bool) → Bool} (rename : Fin n ≃ Fin n)
    (known : ∀ s, HasCircuitSize n g s →
      ∃ c : Circuit, Monotone2 c ∧ c.size ≤ s ∧ ∀ x, c.eval (List.ofFn x) = g x)
    (same : ∀ x, f x = g (x ∘ rename)) :
    ∀ s, HasCircuitSize n f s →
      ∃ c : Circuit, Monotone2 c ∧ c.size ≤ s ∧ ∀ x, c.eval (List.ofFn x) = f x := by
  intro s existsCircuit
  obtain ⟨c, fan, small, correct⟩ := existsCircuit
  have existsSource : HasCircuitSize n g s := by
    refine ⟨relabel rename.symm c, relabel_fanInTwo rename.symm c fan,
      (relabel_size rename.symm c).le.trans small, ?_⟩
    intro x
    rw [eval_relabel, correct, same]
    congr 1
    funext i
    simp
  obtain ⟨d, mono, small, correct⟩ := known s existsSource
  refine ⟨relabel rename d, relabel_monotone2 rename d mono,
    (relabel_size rename d).le.trans small, ?_⟩
  intro x
  rw [eval_relabel, correct, same]

private theorem tableIndex_succ {n : Nat} (input : Fin (n + 1) → Bool) :
    tableIndex input = tableIndex (fun i : Fin n => input i.castSucc) +
      (if input (Fin.last n) then 2 ^ n else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem tableIndex_lt : ∀ {n : Nat} (input : Fin n → Bool), tableIndex input < 2 ^ n := by
  intro n
  induction n with
  | zero => intro input; simp [tableIndex]
  | succ n ih =>
    intro input
    rw [tableIndex_succ, pow_succ]
    have := ih (fun i : Fin n => input i.castSucc)
    split <;> omega

private theorem tableIndex_bit : ∀ {n : Nat} (input : Fin n → Bool) (i : Fin n),
    (tableIndex input).testBit i.val = input i := by
  intro n
  induction n with
  | zero => intro input i; exact i.elim0
  | succ n ih =>
    intro input i
    have small := tableIndex_lt (fun i : Fin n => input i.castSucc)
    rw [tableIndex_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last]
      cases last : input (Fin.last n) with
      | false => simp [Nat.testBit_lt_two_pow small]
      | true =>
        simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow small]
        rfl
    · have sameIndex : j.castSucc.val = j.val := rfl
      rw [sameIndex]
      cases last : input (Fin.last n) with
      | false => simpa [last] using ih (fun i : Fin n => input i.castSucc) j
      | true =>
        simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt]
        exact ih _ j

theorem table_agreement {n : Nat} {target source : Nat} (rename : Fin n → Fin n)
    (inputMap outputMap : Bool → Bool)
    (check : ∀ row : Fin (2 ^ n), target.testBit row.val = outputMap
      (source.testBit (tableIndex fun i => inputMap (row.val.testBit (rename i).val))))
    (input : Fin n → Bool) : target.testBit (tableIndex input) = outputMap
      (source.testBit (tableIndex fun i => inputMap (input (rename i)))) := by
  exact (by simpa only [tableIndex_bit] using check ⟨tableIndex input, tableIndex_lt input⟩)

end PEqualNP.Outside.L_meta_92135_aux.Permutation

namespace PEqualNP.Outside.L_meta_92135_aux

def layout : Fin 6 ≃ Fin 6 where
  toFun := fun i => ([0, 3, 2, 1, 4, 5] : List (Fin 6)).get i
  invFun := fun i => ([0, 3, 2, 1, 4, 5] : List (Fin 6)).get i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

end PEqualNP.Outside.L_meta_92135_aux

namespace PEqualNP.Outside.L_meta_92135_aux.Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem wireCount (gs : List Gate) (xs : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) xs).length =
      xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

theorem outputBound (C : Circuit) (x : Fin 6 → Bool)
    (h : C.eval (List.ofFn x) = true) : C.output < 6 + C.size := by
  have hw : (C.wires (List.ofFn x)).length = 6 + C.size := by
    simp only [Circuit.wires, Circuit.size, wireCount, List.length_ofFn]
  by_contra hn
  have hm : (C.wires (List.ofFn x))[C.output]? = none :=
    List.getElem?_eq_none (by rw [hw]; omega)
  rw [Circuit.eval, List.getD_eq_getElem?_getD, hm] at h
  cases h

theorem transport {f g : (Fin 6 → Bool) → Bool}
    (dualFan : ∀ C : Circuit, FanInTwo C → C.output < 6 + C.size →
      ∃ D : Circuit, FanInTwo D ∧ D.size = C.size ∧
        ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = !(C.eval (List.ofFn fun i => !x i)))
    (dualMono : ∀ C : Circuit, Monotone2 C → C.output < 6 + C.size →
      ∃ D : Circuit, Monotone2 D ∧ D.size = C.size ∧
        ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = !(C.eval (List.ofFn fun i => !x i)))
    (known : ∀ s, HasCircuitSize 6 g s →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = g x)
    (same : ∀ x, f x = !(g (fun i => !x i)))
    (fTrue : ∃ x, f x = true) (gTrue : ∃ x, g x = true) :
    ∀ s, HasCircuitSize 6 f s →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = f x := by
  intro s h
  obtain ⟨C, hFan, hSize, hEval⟩ := h
  obtain ⟨fx, hf⟩ := fTrue
  obtain ⟨D, hDFan, hDSize, hDEval⟩ := dualFan C hFan (outputBound C fx ((hEval fx).trans hf))
  have hReverse (x : Fin 6 → Bool) : (!(f (fun i => !x i))) = g x := by
    rw [same]
    simp
  have hG : HasCircuitSize 6 g s :=
    ⟨D, hDFan, hDSize ▸ hSize, fun x => (hDEval x).trans (by rw [hEval, hReverse])⟩
  obtain ⟨E, hEMono, hESize, hEEval⟩ := known s hG
  obtain ⟨gx, hg⟩ := gTrue
  obtain ⟨F, hFMono, hFSize, hFEval⟩ := dualMono E hEMono (outputBound E gx ((hEEval gx).trans hg))
  exact ⟨F, hFMono, hFSize ▸ hESize, fun x => (hFEval x).trans (by rw [hEEval, ← same])⟩

end PEqualNP.Outside.L_meta_92135_aux.Bridge

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_92135 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241888 * 2 ^ 32 + 3941132928) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241888 * 2 ^ 32 + 3941132928) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_92135_aux.Bridge.transport
    (f := fun x => Nat.testBit (4008241888 * 2 ^ 32 + 3941132928) (PEqualNP.MetaComplexity.tableIndex x))
    (g := fun x => Nat.testBit (4008241824 * 2 ^ 32 + 3940608640) (PEqualNP.MetaComplexity.tableIndex (x ∘ PEqualNP.Outside.L_meta_92135_aux.layout)))
    (fun C fan bound => ⟨PEqualNP.Outside.L_meta_92135_aux.CircuitDual.dual 6 C,
      PEqualNP.Outside.L_meta_92135_aux.CircuitDual.dual_fanInTwo 6 C fan, PEqualNP.Outside.L_meta_92135_aux.CircuitDual.dual_size 6 C,
      PEqualNP.Outside.L_meta_92135_aux.CircuitDual.eval_dual C fan bound⟩)
    (fun C mono bound => ⟨PEqualNP.Outside.L_meta_92135_aux.CircuitDual.dual 6 C,
      PEqualNP.Outside.L_meta_92135_aux.CircuitDual.dual_monotone2 6 C mono, PEqualNP.Outside.L_meta_92135_aux.CircuitDual.dual_size 6 C,
      PEqualNP.Outside.L_meta_92135_aux.CircuitDual.eval_dual C (PEqualNP.Outside.L_meta_92135_aux.CircuitDual.monotone_fanInTwo C mono) bound⟩)
    (PEqualNP.Outside.L_meta_92135_aux.Permutation.transport PEqualNP.Outside.L_meta_92135_aux.layout PEqualNP.Outside.L_meta_92135_aux.known (fun _ => rfl))
    (fun x => PEqualNP.Outside.L_meta_92135_aux.Permutation.table_agreement PEqualNP.Outside.L_meta_92135_aux.layout Bool.not Bool.not (by decide +kernel) x)
    ⟨fun _ => true, by decide +kernel⟩ ⟨fun _ => true, by decide +kernel⟩
