import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7455
open PEqualNP.UniformTemplate

-- Width-two bit semantics and the final coloring encoding are adapted from
-- lean/PEqualNP/Outside/L_lib_7453.lean (Apache-2.0).

def near (n m : ℕ) (a : ℕ → Bool) (x : ℕ) : Bool :=
  (List.range n).any fun v => adj m v x && a v

def free (a b c : ℕ → Bool) (x : ℕ) : Bool := !(a x || b x || c x)

def pick (n : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  free a b c x && !(List.range n).any (fun v => decide (v < x) && free a b c v)
def take0 (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  pick n a b c x && !near n m a x
def take1 (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  pick n a b c x && (near n m a x && !near n m b x)
def take2 (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  pick n a b c x && ((near n m a x && near n m b x) && !near n m c x)
def takeF (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  pick n a b c x && ((near n m a x && near n m b x) && near n m c x)
def need (n m : ℕ) (a b c : ℕ → Bool) : Bool := (List.range n).any (takeF n m a b c)
def affected (n m : ℕ) (a b c d : ℕ → Bool) (x : ℕ) : Bool :=
  near n m (pick n a b c) x && d x
def blocked (n m : ℕ) (s b c : ℕ → Bool) : Bool :=
  (List.range n).any (fun x => s x && (near n m b x && near n m c x))
def fix0 (n m : ℕ) (a b c : ℕ → Bool) : Bool :=
  need n m a b c && !blocked n m (affected n m a b c a) b c
def fix1 (n m : ℕ) (a b c : ℕ → Bool) : Bool :=
  (need n m a b c && blocked n m (affected n m a b c a) b c) &&
    !blocked n m (affected n m a b c b) a c
def fix2 (n m : ℕ) (a b c : ℕ → Bool) : Bool :=
  ((need n m a b c && blocked n m (affected n m a b c a) b c) &&
    blocked n m (affected n m a b c b) a c) && !blocked n m (affected n m a b c c) a b
def stuck (n m : ℕ) (a b c : ℕ → Bool) : Bool :=
  ((need n m a b c && blocked n m (affected n m a b c a) b c) &&
    blocked n m (affected n m a b c b) a c) && blocked n m (affected n m a b c c) a b
def out0 (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  (a x && !(fix0 n m a b c && affected n m a b c a x)) ||
    (((take0 n m a b c x || (fix0 n m a b c && pick n a b c x)) ||
      ((fix1 n m a b c && (affected n m a b c b x && !near n m a x)) ||
       (fix2 n m a b c && (affected n m a b c c x && !near n m a x)))))
def out1 (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  (b x && !(fix1 n m a b c && affected n m a b c b x)) ||
    ((take1 n m a b c x || (fix1 n m a b c && pick n a b c x)) ||
      ((fix0 n m a b c && (affected n m a b c a x && !near n m b x)) ||
       (fix2 n m a b c && (affected n m a b c c x && (near n m a x && !near n m b x)))))
def out2 (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  (c x && !(fix2 n m a b c && affected n m a b c c x)) ||
    ((take2 n m a b c x || (fix2 n m a b c && pick n a b c x)) ||
      ((fix0 n m a b c && (affected n m a b c a x && (near n m b x && !near n m c x))) ||
       (fix1 n m a b c && (affected n m a b c b x && (near n m a x && !near n m c x)))))
def nextF (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : Bool := f || stuck n m a b c

lemma someB {n : ℕ} {p : ℕ → Bool} : (List.range n).any p = true ↔ ∃ x < n, p x = true := by
  simp [List.any_eq_true]

lemma pick_is_free {n x : ℕ} {a b c : ℕ → Bool} (h : pick n a b c x = true) :
    free a b c x = true := (Bool.and_eq_true_iff.mp h).1

lemma pick_lower {n x y : ℕ} {a b c : ℕ → Bool} (h : pick n a b c x = true)
    (hy : y < n) (hyx : y < x) (hc : free a b c y = true) : False := by
  have he : (List.range n).any (fun v => decide (v < x) && free a b c v) = true :=
    someB.mpr ⟨y, hy, by simp [hyx, hc]⟩
  simp [pick, he] at h

lemma pick_unique {n x y : ℕ} {a b c : ℕ → Bool} (hx : x < n) (hy : y < n)
    (hp : pick n a b c x = true) (hq : pick n a b c y = true) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact (pick_lower hq hx h (pick_is_free hp)).elim
  · exact h
  · exact (pick_lower hp hy h (pick_is_free hq)).elim

lemma pick_exists {n : ℕ} {a b c : ℕ → Bool} (h : ∃ x < n, free a b c x = true) :
    ∃ x < n, pick n a b c x = true := by
  let s := (Finset.range n).filter (fun x => free a b c x = true)
  have hs : s.Nonempty := by
    obtain ⟨x, hx, hc⟩ := h
    exact ⟨x, by simp [s, hx, hc]⟩
  let x := s.min' hs
  have hx : x ∈ s := Finset.min'_mem _ _
  have hx' : x < n ∧ free a b c x = true := by simpa [s] using hx
  refine ⟨x, hx'.1, ?_⟩
  have hnone : (List.range n).any (fun v => decide (v < x) && free a b c v) = false := by
    apply Bool.eq_false_iff.2
    intro hy
    obtain ⟨y, hy, hp⟩ := someB.mp hy
    have hp' : y < x ∧ free a b c y = true := by simpa using hp
    exact (Nat.not_lt_of_ge (Finset.min'_le s y (by simp [s, hy, hp'.2]))) hp'.1
  simp [pick, hx'.2, hnone]

lemma pick_free {n x : ℕ} {a b c : ℕ → Bool} (h : pick n a b c x = true) :
    a x = false ∧ b x = false ∧ c x = false := by
  simpa [free, Bool.or_eq_false_iff, and_assoc] using pick_is_free h

lemma adj_sym (m x y : ℕ) : adj m x y = adj m y x := by
  by_cases h : x = y
  · subst y
    rfl
  · have hxy : (x == y) = false := beq_eq_false_iff_ne.mpr h
    have hyx : (y == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    change (!(x == y) && m.testBit (pairIdx x y)) =
      (!(y == x) && m.testBit (pairIdx y x))
    simp [hxy, hyx, pairIdx, min_comm, max_comm]

lemma adj_self (m x : ℕ) : adj m x x = false := by simp [adj]

def proper (n m : ℕ) (a : ℕ → Bool) : Prop :=
  ∀ x < n, ∀ y < n, a x = true → a y = true → adj m x y = false

def separate (n : ℕ) (a b : ℕ → Bool) : Prop :=
  ∀ x < n, a x = true → b x = true → False

def good (n m : ℕ) (a b c : ℕ → Bool) : Prop :=
  proper n m a ∧ proper n m b ∧ proper n m c ∧ separate n a b ∧ separate n a c ∧ separate n b c

lemma proper_step {n m : ℕ} {p d e : ℕ → Bool}
    (h : proper n m d)
    (hu : ∀ x < n, ∀ y < n, p x = true → p y = true → x = y)
    (he : ∀ x, e x = true → p x = true ∧ near n m d x = false) :
    proper n m (fun x => d x || e x) := by
  have hn : ∀ x y : ℕ, x < n → d x = true → near n m d y = false → adj m x y = false := by
    intro x y hx hd hnear
    apply Bool.eq_false_iff.2
    intro ha
    have hac : near n m d y = true := someB.mpr ⟨x, hx, by simp [ha, hd]⟩
    simp [hnear] at hac
  intro x hx y hy hdx hdy
  simp only [Bool.or_eq_true] at hdx hdy
  rcases hdx with dx | ex <;> rcases hdy with dy | ey
  · exact h x hx y hy dx dy
  · exact hn x y hx dx (he y ey).2
  · rw [adj_sym m x y]
    exact hn y x hy dy (he x ex).2
  · rw [hu x hx y hy (he x ex).1 (he y ey).1, adj_self]

lemma separate_step {n : ℕ} {a b p q : ℕ → Bool}
    (h : separate n a b)
    (hp : ∀ x, p x = true → b x = false)
    (hq : ∀ x, q x = true → a x = false)
    (hpq : ∀ x, p x = true → q x = true → False) :
    separate n (fun x => a x || p x) (fun x => b x || q x) := by
  intro x hx ha hb
  simp only [Bool.or_eq_true] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact h x hx ha hb
  · simp [hq x hb] at ha
  · simp [hp x ha] at hb
  · exact hpq x ha hb

lemma greedy_good {n m : ℕ} {a b c : ℕ → Bool} (h : good n m a b c) :
    good n m (fun x => a x || take0 n m a b c x)
      (fun x => b x || take1 n m a b c x) (fun x => c x || take2 n m a b c x) := by
  rcases h with ⟨h0, h1, h2, h01, h02, h12⟩
  have e0 : ∀ x, take0 n m a b c x = true → pick n a b c x = true ∧ near n m a x = false := by
    intro x h
    simpa [take0] using h
  have e1 : ∀ x, take1 n m a b c x = true →
      pick n a b c x = true ∧ near n m a x = true ∧ near n m b x = false := by
    intro x h
    simpa [take1] using h
  have e2 : ∀ x, take2 n m a b c x = true →
      pick n a b c x = true ∧ near n m a x = true ∧ near n m b x = true ∧ near n m c x = false := by
    intro x h
    simpa [take2, and_assoc] using h
  have hu : ∀ x < n, ∀ y < n, pick n a b c x = true → pick n a b c y = true → x = y :=
    fun _ hx _ hy => pick_unique hx hy
  refine ⟨proper_step h0 hu e0,
    proper_step h1 hu (fun x hx => ⟨(e1 x hx).1, (e1 x hx).2.2⟩),
    proper_step h2 hu (fun x hx => ⟨(e2 x hx).1, (e2 x hx).2.2.2⟩), ?_, ?_, ?_⟩
  · exact separate_step h01 (fun x hx => (pick_free (e0 x hx).1).2.1)
      (fun x hx => (pick_free (e1 x hx).1).1)
      (fun x hx hy => by simpa [(e0 x hx).2] using (e1 x hy).2.1)
  · exact separate_step h02 (fun x hx => (pick_free (e0 x hx).1).2.2)
      (fun x hx => (pick_free (e2 x hx).1).1)
      (fun x hx hy => by simpa [(e0 x hx).2] using (e2 x hy).2.1)
  · exact separate_step h12 (fun x hx => (pick_free (e1 x hx).1).2.2)
      (fun x hx => (pick_free (e2 x hx).1).2.1)
      (fun x hx hy => by simpa [(e1 x hx).2.2] using (e2 x hy).2.2.1)

def remSet (n : ℕ) (a b c : ℕ → Bool) : Finset ℕ :=
  (Finset.range n).filter fun x => free a b c x = true

lemma rem_mem {n x : ℕ} {a b c : ℕ → Bool} :
    x ∈ remSet n a b c ↔ x < n ∧ a x = false ∧ b x = false ∧ c x = false := by
  simp [remSet, free, and_assoc]

def removed (n m : ℕ) (p a : ℕ → Bool) (x : ℕ) : Bool :=
  near n m p x && a x
def retain (n m : ℕ) (p a : ℕ → Bool) (x : ℕ) : Bool :=
  (a x && !removed n m p a x) || p x
def moveFirst (n m : ℕ) (p a b : ℕ → Bool) (x : ℕ) : Bool :=
  b x || (removed n m p a x && !near n m b x)
def moveSecond (n m : ℕ) (p a b c : ℕ → Bool) (x : ℕ) : Bool :=
  c x || (removed n m p a x && (near n m b x && !near n m c x))

lemma near_false {n m x y : ℕ} {a : ℕ → Bool}
    (hx : x < n) (ha : a x = true) (hnear : near n m a y = false) :
    adj m x y = false := by
  apply Bool.eq_false_iff.2
  intro hadj
  have hc : near n m a y = true := someB.mpr ⟨x, hx, by simp [hadj, ha]⟩
  rw [hnear] at hc
  contradiction

lemma proper_add {n m : ℕ} {d e : ℕ → Bool}
    (hd : proper n m d) (he : proper n m e)
    (hde : ∀ x < n, ∀ y < n, d x = true → e y = true → adj m x y = false) :
    proper n m (fun x => d x || e x) := by
  intro x hx y hy h1 h2
  rcases Bool.or_eq_true_iff.mp h1 with h1 | h1 <;> rcases Bool.or_eq_true_iff.mp h2 with h2 | h2
  · exact hd x hx y hy h1 h2
  · exact hde x hx y hy h1 h2
  · rw [adj_sym]
    exact hde y hy x hx h2 h1
  · exact he x hx y hy h1 h2

lemma good_swap {n m : ℕ} {a b c : ℕ → Bool} (h : good n m a b c) :
    good n m b a c := by
  rcases h with ⟨ha,hb,hc,hab,hac,hbc⟩
  exact ⟨hb,ha,hc,fun x hx h1 h2 => hab x hx h2 h1,hbc,hac⟩

lemma good_cycle {n m : ℕ} {a b c : ℕ → Bool} (h : good n m a b c) :
    good n m c a b := by
  rcases h with ⟨ha,hb,hc,hab,hac,hbc⟩
  exact ⟨hc,ha,hb,fun x hx h1 h2 => hac x hx h2 h1,
    fun x hx h1 h2 => hbc x hx h2 h1,hab⟩

lemma good_congr {n m : ℕ} {a b c a' b' c' : ℕ → Bool}
    (ha : ∀ x < n, a x = a' x) (hb : ∀ x < n, b x = b' x)
    (hc : ∀ x < n, c x = c' x) (h : good n m a' b' c') : good n m a b c := by
  rcases h with ⟨pa,pb,pc,sab,sac,sbc⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy; rw [ha x hx,ha y hy]; exact pa x hx y hy
  · intro x hx y hy; rw [hb x hx,hb y hy]; exact pb x hx y hy
  · intro x hx y hy; rw [hc x hx,hc y hy]; exact pc x hx y hy
  · intro x hx; rw [ha x hx,hb x hx]; exact sab x hx
  · intro x hx; rw [ha x hx,hc x hx]; exact sac x hx
  · intro x hx; rw [hb x hx,hc x hx]; exact sbc x hx

lemma repair_good {n m : ℕ} {p a b c : ℕ → Bool}
    (h : good n m a b c)
    (hp : ∀ x < n, p x = true → a x = false ∧ b x = false ∧ c x = false)
    (hu : ∀ x < n, ∀ y < n, p x = true → p y = true → x = y) :
    good n m (retain n m p a) (moveFirst n m p a b) (moveSecond n m p a b c) := by
  rcases h with ⟨ha,hb,hc,hab,hac,hbc⟩
  have hrem (x : ℕ) (hr : removed n m p a x = true) : a x = true :=
    (Bool.and_eq_true_iff.mp hr).2
  have hkeep (x : ℕ) (hr : a x && !removed n m p a x = true) :
      a x = true ∧ near n m p x = false := by
    have hax := (Bool.and_eq_true_iff.mp hr).1
    exact ⟨hax, by simpa [removed,hax] using (Bool.and_eq_true_iff.mp hr).2⟩
  have first (x : ℕ) (hx : (removed n m p a x && !near n m b x) = true) :
      a x = true ∧ near n m b x = false :=
    ⟨hrem x (Bool.and_eq_true_iff.mp hx).1, by simpa using (Bool.and_eq_true_iff.mp hx).2⟩
  have second (x : ℕ) (hx : (removed n m p a x && (near n m b x && !near n m c x)) = true) :
      a x = true ∧ near n m b x = true ∧ near n m c x = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
    exact ⟨hrem x hx.1,hx.2⟩
  refine ⟨proper_add (fun x hx y hy px py => ha x hx y hy (hkeep x px).1 (hkeep y py).1)
      (fun x hx y hy px py => by rw [hu x hx y hy px py,adj_self])
      (fun x hx y hy px py => by rw [adj_sym]; exact near_false hy py (hkeep x px).2),
    proper_add hb (fun x hx y hy px py => ha x hx y hy (first x px).1 (first y py).1)
      (fun x hx y _ px py => near_false hx px (first y py).2),
    proper_add hc (fun x hx y hy px py => ha x hx y hy (second x px).1 (second y py).1)
      (fun x hx y _ px py => near_false hx px (second y py).2.2), ?_,?_,?_⟩
  · intro x hx h0 h1
    rcases Bool.or_eq_true_iff.mp h0 with k | px <;> rcases Bool.or_eq_true_iff.mp h1 with bx | move
    · exact hab x hx (hkeep x k).1 bx
    · have off := (Bool.and_eq_true_iff.mp k).2
      simp [(Bool.and_eq_true_iff.mp move).1] at off
    · simp [(hp x hx px).2.1] at bx
    · have hmove := (first x move).1
      simp [(hp x hx px).1] at hmove
  · intro x hx h0 h2
    rcases Bool.or_eq_true_iff.mp h0 with k | px <;> rcases Bool.or_eq_true_iff.mp h2 with cx | move
    · exact hac x hx (hkeep x k).1 cx
    · have off := (Bool.and_eq_true_iff.mp k).2
      simp [(Bool.and_eq_true_iff.mp move).1] at off
    · simp [(hp x hx px).2.2] at cx
    · have hm := (second x move).1
      simp [(hp x hx px).1] at hm
  · intro x hx h1 h2
    rcases Bool.or_eq_true_iff.mp h1 with bx | move1 <;> rcases Bool.or_eq_true_iff.mp h2 with cx | move2
    · exact hbc x hx bx cx
    · exact hab x hx (second x move2).1 bx
    · exact hac x hx (first x move1).1 cx
    · have hbn := (second x move2).2.1
      simp [(first x move1).2] at hbn

lemma repair_covers {n m x : ℕ} {p a b c : ℕ → Bool} (hx : x < n)
    (h : blocked n m (removed n m p a) b c = false) :
    free (retain n m p a) (moveFirst n m p a b) (moveSecond n m p a b c) x =
      (free a b c x && !p x) := by
  have hs : removed n m p a x = true →
      near n m b x = true → near n m c x = false := by
    intro hs hb
    apply Bool.eq_false_iff.2
    intro hc
    have hh : blocked n m (removed n m p a) b c = true :=
      someB.mpr ⟨x,hx,by simp [hs,hb,hc]⟩
    simp [h] at hh
  cases hN : near n m p x <;> cases ha : a x <;>
    cases hB : near n m b x <;> cases hC : near n m c x <;>
    cases hb : b x <;> cases hc : c x <;> cases hp : p x <;>
    simp_all [retain,moveFirst,moveSecond,removed,free]

lemma no_direct {n m : ℕ} {a b c : ℕ → Bool} (h : need n m a b c = true)
    (x : ℕ) (hx : x < n) :
    take0 n m a b c x = false ∧ take1 n m a b c x = false ∧ take2 n m a b c x = false := by
  obtain ⟨v,hv,hvT⟩ := someB.mp h
  have hvT' := hvT
  simp only [takeF,Bool.and_eq_true] at hvT'
  cases hp : pick n a b c x with
  | false => simp [take0,take1,take2,hp]
  | true =>
    have hvx := pick_unique hx hv hp hvT'.1
    subst v
    simp [take0,take1,take2,hp,hvT'.2.1.1,hvT'.2.1.2,hvT'.2.2]

lemma direct_covers {n m x : ℕ} {a b c : ℕ → Bool} (hx : x < n)
    (h : need n m a b c = false) :
    free (fun x => a x || take0 n m a b c x)
      (fun x => b x || take1 n m a b c x)
      (fun x => c x || take2 n m a b c x) x = (free a b c x && !pick n a b c x) := by
  have hnot : takeF n m a b c x = false := by
    apply Bool.eq_false_iff.2
    intro ht
    have hh : need n m a b c = true := someB.mpr ⟨x,hx,ht⟩
    simp [h] at hh
  cases hp : pick n a b c x <;>
    cases hA : near n m a x <;> cases hB : near n m b x <;> cases hC : near n m c x <;>
    simp_all [takeF,free,take0,take1,take2]

lemma step {n m : ℕ} {a b c : ℕ → Bool} (hg : good n m a b c) :
    good n m (out0 n m a b c) (out1 n m a b c) (out2 n m a b c) ∧
    (stuck n m a b c = false → ∀ x < n,
      free (out0 n m a b c) (out1 n m a b c) (out2 n m a b c) x =
        (free a b c x && !pick n a b c x)) := by
  have p := fun x (_ : x < n) (hx : pick n a b c x = true) => pick_free hx
  have u := fun x (hx : x < n) y (hy : y < n) => pick_unique (a := a) (b := b) (c := c) hx hy
  cases nd : need n m a b c with
  | false =>
    have nf0 : fix0 n m a b c = false := by simp [fix0,nd]
    have nf1 : fix1 n m a b c = false := by simp [fix1,nd]
    have nf2 : fix2 n m a b c = false := by simp [fix2,nd]
    have o0 x : out0 n m a b c x = (a x || take0 n m a b c x) := by simp [out0,nf0,nf1,nf2]
    have o1 x : out1 n m a b c x = (b x || take1 n m a b c x) := by simp [out1,nf0,nf1,nf2]
    have o2 x : out2 n m a b c x = (c x || take2 n m a b c x) := by simp [out2,nf0,nf1,nf2]
    refine ⟨good_congr (fun x _ => o0 x) (fun x _ => o1 x) (fun x _ => o2 x) (greedy_good hg),
      fun _ x hx => ?_⟩
    simpa [free,o0,o1,o2] using direct_covers hx nd
  | true =>
    have neq (x : ℕ) (hx : x < n) := no_direct nd x hx
    cases ba : blocked n m (affected n m a b c a) b c with
    | false =>
      have f0 : fix0 n m a b c = true := by simp [fix0,nd,ba]
      have f1 : fix1 n m a b c = false := by simp [fix1,nd,ba]
      have f2 : fix2 n m a b c = false := by simp [fix2,nd,ba]
      have o0 (x : ℕ) (hx : x < n) : out0 n m a b c x = retain n m (pick n a b c) a x :=
        by simp [out0,retain,removed,affected,f0,f1,f2,(neq x hx).1]
      have o1 (x : ℕ) (hx : x < n) : out1 n m a b c x = moveFirst n m (pick n a b c) a b x :=
        by simp [out1,moveFirst,removed,affected,f0,f1,f2,(neq x hx).2.1]
      have o2 (x : ℕ) (hx : x < n) : out2 n m a b c x = moveSecond n m (pick n a b c) a b c x :=
        by simp [out2,moveSecond,removed,affected,f0,f1,f2,(neq x hx).2.2]
      exact ⟨good_congr o0 o1 o2 (repair_good hg p u), fun _ x hx =>
        by simpa [free,o0 x hx,o1 x hx,o2 x hx] using repair_covers (p := pick n a b c) (a := a) hx ba⟩
    | true =>
      cases bb : blocked n m (affected n m a b c b) a c with
      | false =>
        have f0 : fix0 n m a b c = false := by simp [fix0,nd,ba]
        have f1 : fix1 n m a b c = true := by simp [fix1,nd,ba,bb]
        have f2 : fix2 n m a b c = false := by simp [fix2,nd,ba,bb]
        have o0 (x : ℕ) (hx : x < n) : out0 n m a b c x = moveFirst n m (pick n a b c) b a x :=
          by simp [out0,moveFirst,removed,affected,f0,f1,f2,(neq x hx).1]
        have o1 (x : ℕ) (hx : x < n) : out1 n m a b c x = retain n m (pick n a b c) b x :=
          by simp [out1,retain,removed,affected,f0,f1,f2,(neq x hx).2.1]
        have o2 (x : ℕ) (hx : x < n) : out2 n m a b c x = moveSecond n m (pick n a b c) b a c x :=
          by simp [out2,moveSecond,removed,affected,f0,f1,f2,(neq x hx).2.2]
        have pp (x : ℕ) (hx : x < n) (hpx : pick n a b c x = true) : b x = false ∧ a x = false ∧ c x = false :=
          ⟨(p x hx hpx).2.1,(p x hx hpx).1,(p x hx hpx).2.2⟩
        exact ⟨good_congr o0 o1 o2 (good_swap (repair_good (good_swap hg) pp u)),
          fun _ x hx => by
            simpa [free,o0 x hx,o1 x hx,o2 x hx,Bool.or_comm] using repair_covers (p := pick n a b c) (a := b) hx bb⟩
      | true =>
        cases bc : blocked n m (affected n m a b c c) a b with
        | false =>
          have f0 : fix0 n m a b c = false := by simp [fix0,nd,ba]
          have f1 : fix1 n m a b c = false := by simp [fix1,nd,ba,bb]
          have f2 : fix2 n m a b c = true := by simp [fix2,nd,ba,bb,bc]
          have o0 (x : ℕ) (hx : x < n) : out0 n m a b c x = moveFirst n m (pick n a b c) c a x :=
            by simp [out0,moveFirst,removed,affected,f0,f1,f2,(neq x hx).1]
          have o1 (x : ℕ) (hx : x < n) : out1 n m a b c x = moveSecond n m (pick n a b c) c a b x :=
            by simp [out1,moveSecond,removed,affected,f0,f1,f2,(neq x hx).2.1]
          have o2 (x : ℕ) (hx : x < n) : out2 n m a b c x = retain n m (pick n a b c) c x :=
            by simp [out2,retain,removed,affected,f0,f1,f2,(neq x hx).2.2]
          have pp (x : ℕ) (hx : x < n) (hpx : pick n a b c x = true) : c x = false ∧ a x = false ∧ b x = false :=
            ⟨(p x hx hpx).2.2,(p x hx hpx).1,(p x hx hpx).2.1⟩
          exact ⟨good_congr o0 o1 o2 (good_cycle (good_cycle (repair_good (good_cycle hg) pp u))),
            fun _ x hx => by
              simpa [free,o0 x hx,o1 x hx,o2 x hx,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] using
                repair_covers (p := pick n a b c) (a := c) hx bc⟩
        | true =>
          have f0 : fix0 n m a b c = false := by simp [fix0,nd,ba]
          have f1 : fix1 n m a b c = false := by simp [fix1,nd,ba,bb]
          have f2 : fix2 n m a b c = false := by simp [fix2,nd,ba,bb,bc]
          have o0 (x : ℕ) (hx : x < n) : out0 n m a b c x = a x :=
            by simp [out0,f0,f1,f2,(neq x hx).1]
          have o1 (x : ℕ) (hx : x < n) : out1 n m a b c x = b x :=
            by simp [out1,f0,f1,f2,(neq x hx).2.1]
          have o2 (x : ℕ) (hx : x < n) : out2 n m a b c x = c x :=
            by simp [out2,f0,f1,f2,(neq x hx).2.2]
          exact ⟨good_congr o0 o1 o2 hg, fun h => by simp [stuck,nd,ba,bb,bc] at h⟩

lemma good_step {n m : ℕ} {a b c : ℕ → Bool} (h : good n m a b c) :
    good n m (out0 n m a b c) (out1 n m a b c) (out2 n m a b c) := (step h).1

lemma rem_progress {n m : ℕ} {a b c : ℕ → Bool} {f : Bool}
    (hg : good n m a b c) (hf : nextF n m a b c f = false) :
    (remSet n (out0 n m a b c) (out1 n m a b c) (out2 n m a b c)).card ≤
      (remSet n a b c).card - 1 := by
  let r := remSet n a b c
  let s := remSet n (out0 n m a b c) (out1 n m a b c) (out2 n m a b c)
  have he := (step hg).2 (Bool.or_eq_false_iff.mp hf).2
  have sub : s ⊆ r := by
    intro x hx
    obtain ⟨hxn,hx⟩ := Finset.mem_filter.mp hx
    have hn := Finset.mem_range.mp hxn
    have hfree := (Bool.and_eq_true_iff.mp ((he x hn).symm ▸ hx)).1
    exact Finset.mem_filter.mpr ⟨hxn,hfree⟩
  change s.card ≤ r.card - 1
  by_cases hr : r.Nonempty
  · obtain ⟨x,hx,hp⟩ := pick_exists (a := a) (b := b) (c := c) (by
      obtain ⟨y,hy⟩ := hr
      exact ⟨y,Finset.mem_range.mp (Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩)
    have hxr : x ∈ r := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx,pick_is_free hp⟩
    have hxs : x ∉ s := by
      intro hxs
      have hh := (Finset.mem_filter.mp hxs).2
      have hc := he x hx
      simp [hp,hh] at hc
    have hlt : s.card < r.card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2 ⟨x,hxr,hxs⟩)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hr
    rw [hr] at sub
    rw [Finset.subset_empty.mp sub,hr]
    simp

lemma color_of_total {n m : ℕ} {a b c : ℕ → Bool} (h : good n m a b c)
    (ht : ∀ x < n, free a b c x = false) :
    ∃ col : ℕ → ℕ, (∀ x < n, col x < 3) ∧
      (∀ x < n, ∀ y < n, adj m x y = true → col x ≠ col y) := by
  let col := fun x => if a x then 0 else if b x then 1 else 2
  refine ⟨col, ?_, ?_⟩
  · intro x hx
    simp only [col]
    split <;> first | decide | split <;> decide
  · intro x hx y hy hadj heq
    have htx := ht x hx
    have hty := ht y hy
    have h0 := h.1 x hx y hy
    have h1 := h.2.1 x hx y hy
    have h2 := h.2.2.1 x hx y hy
    cases hax : a x <;> cases hay : a y <;> cases hbx : b x <;> cases hby : b y <;>
      simp [col, hax, hay, hbx, hby, hadj, free] at heq htx hty h0 h1 h2
    exact (Bool.eq_false_iff.mp (h2 htx)) hty


lemma encode_col {n m : ℕ} (col : ℕ → ℕ) (hcol : ∀ u < n, col u < 3)
    (hproper : ∀ u < n, ∀ v < n, adj m u v = true → col u ≠ col v) :
    threeCol n m = true := by
  let ds := (List.range n).map col
  have hds : ∀ d ∈ ds, d < 3 := by
    intro d hd
    rcases List.mem_map.mp (show d ∈ (List.range n).map col from hd) with ⟨u, hu, rfl⟩
    exact hcol u (List.mem_range.mp hu)
  have hc : Nat.ofDigits 3 ds < 3 ^ n := by
    simpa only [ds, List.length_map, List.length_range] using
      Nat.ofDigits_lt_base_pow_length (by decide : 1 < (3 : ℕ)) hds
  have hdig (u : ℕ) (hu : u < n) : dig 3 (Nat.ofDigits 3 ds) (u + 1) = col u := by
    have hidx : u < ds.length := by
      simpa only [ds, List.length_map, List.length_range] using hu
    have hh : (ds.drop u).head! = col u := by
      apply List.head!_of_head?
      rw [List.head?_drop, List.getElem?_eq_getElem hidx]
      simp only [ds, List.getElem_map, List.getElem_range]
    rw [dig, Nat.add_sub_cancel,
      Nat.ofDigits_div_pow_eq_ofDigits_drop u (by decide) ds hds,
      Nat.ofDigits_mod_eq_head!, hh, Nat.mod_eq_of_lt (hcol u hu)]
  unfold threeCol
  refine List.any_eq_true.mpr ⟨Nat.ofDigits 3 ds, List.mem_range.mpr hc, ?_⟩
  refine List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun v hv => ?_
  have hu' := List.mem_range.mp hu
  have hv' := List.mem_range.mp hv
  cases he : adj m u v with
  | false => simp
  | true =>
    have hne : (col u == col v) = false := beq_eq_false_iff_ne.mpr (hproper u hu' v hv' he)
    simp [hdig u hu', hdig v hv', hne]

def template : List Rule :=
  [.prev 84, .prev 94, .prev 104, .prev 105, .eq 1 2, .lt 2 1,
   .E 1 2, .or 1 2, .or 8 3, .and 5 9, .ex 1 10, .not 9,
   .not 11, .and 6 13, .ex 2 14, .not 15, .and 12 16, .and 5 17,
   .ex 1 18, .and 7 19, .ex 2 20, .and 5 1, .ex 1 22, .and 7 23,
   .ex 2 24, .and 5 2, .ex 1 26, .and 7 27, .ex 2 28, .and 5 3,
   .ex 1 30, .and 7 31, .ex 2 32, .not 25, .not 29, .not 33,
   .and 17 34, .and 25 35, .and 17 38, .and 25 29, .and 40 36, .and 17 41,
   .and 40 33, .and 17 43, .ex 1 44, .and 21 1, .and 21 2, .and 21 3,
   .and 29 33, .and 46 49, .ex 1 50, .not 51, .and 45 52, .and 46 35,
   .and 29 36, .and 46 55, .and 25 33, .and 47 57, .ex 1 58, .and 45 51,
   .not 59, .and 60 61, .and 47 34, .and 25 36, .and 47 64, .and 48 40,
   .ex 1 66, .and 60 59, .not 67, .and 68 69, .and 48 34, .and 25 35,
   .and 48 72, .and 68 67, .and 53 46, .not 75, .and 1 76, .and 53 17,
   .or 37 78, .and 62 63, .and 70 71, .or 80 81, .or 79 82, .or 77 83,
   .and 62 47, .not 85, .and 2 86, .and 62 17, .or 39 88, .and 53 54,
   .and 70 73, .or 90 91, .or 89 92, .or 87 93, .and 70 48, .not 95,
   .and 3 96, .and 70 17, .or 42 98, .and 53 56, .and 62 65, .or 100 101,
   .or 99 102, .or 97 103, .or 4 74, .not 105]

theorem template_length : template.length = 106 := rfl

-- Adapted from L_meta_119917.lean at 0b115906dd6e0fe272b42515b56f61d1b5e0cc15.
private theorem roundMaskBit (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

-- The in-bounds cases of getD_snoc from the same source.
private theorem roundRelEarly (cur : List ℕ) (z i : ℕ) (hi : 0 < i)
    (hj : i ≤ cur.length) : getRel (cur ++ [z]) i = getRel cur i := by
  unfold getRel
  exact List.getD_append _ _ _ _ (by omega)

private theorem roundRelLast (cur : List ℕ) (z : ℕ) :
    getRel (cur ++ [z]) (cur.length + 1) = z := by
  unfold getRel
  rw [Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (Nat.le_refl _)]
  simp

private theorem roundTupleLt {n x y : ℕ} (hx : x < n) (hy : y < n) :
    x + n * y < n ^ 2 := by
  calc
    x + n * y < n * (y + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left n (Nat.succ_le_of_lt hy)

private theorem roundDigOne {n x : ℕ} (y : ℕ) (hx : x < n) :
    dig n (x + n * y) 1 = x := by
  simp [dig, Nat.mod_eq_of_lt hx]

private theorem roundDigTwo {n x y : ℕ} (hx : x < n) (hy : y < n) :
    dig n (x + n * y) 2 = y := by
  have hn : 0 < n := by omega
  simp [dig, Nat.add_mul_div_left x y hn, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem roundSetOne {n x : ℕ} (y v : ℕ) (hx : x < n) :
    setDig n (x + n * y) 1 v = v + n * y := by
  simp only [setDig, roundDigOne y hx, show 1 - 1 = 0 by decide, Nat.pow_zero, Nat.mul_one]
  omega

private theorem roundSetTwo {n x y : ℕ} (v : ℕ) (hx : x < n) (hy : y < n) :
    setDig n (x + n * y) 2 v = x + n * v := by
  simp only [setDig, roundDigTwo hx hy, show 2 - 1 = 1 by decide, Nat.pow_one]
  rw [Nat.mul_comm y n, Nat.mul_comm v n]
  omega

private theorem roundAnyCongr {n : ℕ} {p q : ℕ → Bool} (h : ∀ v < n, p v = q v) :
    (List.range n).any p = (List.range n).any q := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  simp only [List.mem_range]
  constructor
  · rintro ⟨v, hv, hp⟩
    exact ⟨v, hv, (h v hv).symm.trans hp⟩
  · rintro ⟨v, hv, hq⟩
    exact ⟨v, hv, (h v hv).trans hq⟩

private abbrev RoundRelation := ℕ → ℕ → Bool
private abbrev RoundRegisters := ℕ → RoundRelation

private abbrev RoundBits (n : ℕ) (mask : ℕ) (p : RoundRelation) : Prop :=
  ∀ x y, x < n → y < n → mask.testBit (x + n * y) = p x y

def Rep (n : ℕ) (s : List ℕ) (a b c : ℕ → Bool) (f : Bool) : Prop :=
  RoundBits n (getRel s 84) (fun x _ => a x) ∧
  RoundBits n (getRel s 94) (fun x _ => b x) ∧
  RoundBits n (getRel s 104) (fun x _ => c x) ∧
  RoundBits n (getRel s 105) (fun _ _ => f) ∧
  (0 < n → getRel s 106 = 2 ^ (n ^ 2) - 1 → f = false)

private def roundCoord (d x y : ℕ) : ℕ := if d = 1 then x else y

private theorem roundDigCoord {n x y d : ℕ} (hx : x < n) (hy : y < n)
    (hd : d = 1 ∨ d = 2) : dig n (x + n * y) d = roundCoord d x y := by
  rcases hd with rfl | rfl
  · simpa [roundCoord] using roundDigOne y hx
  · simpa [roundCoord] using roundDigTwo hx hy

private abbrev InPrefix (j i : ℕ) : Prop := 0 < i ∧ i ≤ j

private def RuleReads (j : ℕ) : Rule → Prop
  | .E a b | .eq a b | .lt a b => (a = 1 ∨ a = 2) ∧ (b = 1 ∨ b = 2)
  | .and i k | .or i k => InPrefix j i ∧ InPrefix j k
  | .not i => InPrefix j i
  | .ex d i => (d = 1 ∨ d = 2) ∧ InPrefix j i
  | .prev _ => True

private def evalRoundBool (n m : ℕ) (prv cur : RoundRegisters) : Rule → RoundRelation
  | .E a b => fun x y => adj m (roundCoord a x y) (roundCoord b x y)
  | .eq a b => fun x y => roundCoord a x y == roundCoord b x y
  | .lt a b => fun x y => decide (roundCoord a x y < roundCoord b x y)
  | .and i k => fun x y => cur i x y && cur k x y
  | .or i k => fun x y => cur i x y || cur k x y
  | .not i => fun x y => !cur i x y
  | .ex d i => fun x y => if d = 1 then (List.range n).any (fun v => cur i v y)
      else (List.range n).any (fun v => cur i x v)
  | .prev i => prv i

private def storedBits (n : ℕ) (s : List ℕ) : RoundRegisters :=
  fun i x y => (getRel s i).testBit (x + n * y)

private theorem evalRoundBit (n m : ℕ) (prv cur : List ℕ) (q : RoundRegisters)
    (rl : Rule) (hr : RuleReads cur.length rl)
    (hc : ∀ i, InPrefix cur.length i → RoundBits n (getRel cur i) (q i)) :
    RoundBits n (evalRule n 2 m prv cur rl) (evalRoundBool n m (storedBits n prv) q rl) := by
  intro x y hx hy
  have ht := roundTupleLt hx hy
  cases rl with
  | E a b =>
    simp only [RuleReads] at hr
    simp [evalRule, evalRoundBool, roundMaskBit, ht, roundDigCoord hx hy hr.1,
      roundDigCoord hx hy hr.2]
  | eq a b =>
    simp only [RuleReads] at hr
    simp [evalRule, evalRoundBool, roundMaskBit, ht, roundDigCoord hx hy hr.1,
      roundDigCoord hx hy hr.2]
  | lt a b =>
    simp only [RuleReads] at hr
    simp [evalRule, evalRoundBool, roundMaskBit, ht, roundDigCoord hx hy hr.1,
      roundDigCoord hx hy hr.2]
  | and i k =>
    simp only [RuleReads] at hr
    simp only [evalRule, evalRoundBool, Nat.testBit_and, hc i hr.1 x y hx hy, hc k hr.2 x y hx hy]
  | or i k =>
    simp only [RuleReads] at hr
    simp only [evalRule, evalRoundBool, Nat.testBit_or, hc i hr.1 x y hx hy, hc k hr.2 x y hx hy]
  | not i =>
    simp [evalRule, evalRoundBool, ht, hc i hr x y hx hy]
  | ex d i =>
    simp only [RuleReads] at hr
    have hvar : d = 1 ∨ d = 2 := hr.1
    have hb := hc i hr.2
    rcases hvar with rfl | rfl
    · simp only [evalRule, evalRoundBool, roundMaskBit, ht, decide_true, Bool.true_and]
      apply roundAnyCongr
      intro v hv
      rw [roundSetOne y v hx]
      exact hb v y hv hy
    · simp only [evalRule, evalRoundBool, roundMaskBit, ht, decide_true, Bool.true_and,
        ite_eq_right (show (2 : ℕ) ≠ 1 by decide)]
      apply roundAnyCongr
      intro v hv
      rw [roundSetTwo v hx hy]
      exact hb x v hx hv
  | prev i => rfl

private theorem foldRoundBits (n m : ℕ) (prv : List ℕ) (q : RoundRegisters)
    (rules : List Rule) (cur : List ℕ)
    (hc : ∀ i, InPrefix cur.length i → RoundBits n (getRel cur i) (q i))
    (hs : ∀ j rl, rules[j]? = some rl → RuleReads (cur.length + j) rl ∧
      ∀ x y, x < n → y < n → evalRoundBool n m (storedBits n prv) q rl x y =
        q (cur.length + j + 1) x y) :
    ∀ i, InPrefix (cur.length + rules.length) i →
      RoundBits n (getRel (rules.foldl (fun acc rl => acc ++ [evalRule n 2 m prv acc rl]) cur) i)
        (q i) := by
  induction rules generalizing cur with
  | nil => simpa using hc
  | cons rl rules ih =>
    obtain ⟨hr, hq⟩ := hs 0 rl rfl
    have hr' : RuleReads cur.length rl := by simpa only [Nat.add_zero] using hr
    have he := evalRoundBit n m prv cur q rl hr' hc
    let z := evalRule n 2 m prv cur rl
    let cur' := cur ++ [z]
    have hlen : cur'.length = cur.length + 1 := by simp [cur']
    have hc' : ∀ i, InPrefix cur'.length i → RoundBits n (getRel cur' i) (q i) := by
      intro i hi
      have hp : 0 < i := hi.1
      have hbound : i ≤ cur'.length := hi.2
      by_cases hle : i ≤ cur.length
      · change RoundBits n (getRel (cur ++ [z]) i) (q i)
        rw [roundRelEarly cur z i hp hle]
        exact hc i ⟨hp, hle⟩
      · have hi' : i = cur.length + 1 := by omega
        subst i
        change RoundBits n (getRel (cur ++ [z]) (cur.length + 1)) (q (cur.length + 1))
        rw [roundRelLast]
        intro x y hx hy
        exact (he x y hx hy).trans (hq x y hx hy)
    have hs' : ∀ j rl', rules[j]? = some rl' → RuleReads (cur'.length + j) rl' ∧
        ∀ x y, x < n → y < n → evalRoundBool n m (storedBits n prv) q rl' x y =
          q (cur'.length + j + 1) x y := by
      intro j rl' hj
      have hj' : (rl :: rules)[j + 1]? = some rl' := hj
      have hidx : cur.length + (j + 1) = cur'.length + j := by omega
      simpa only [hidx] using hs (j + 1) rl' hj'
    intro i hi
    have htotal : cur'.length + rules.length = cur.length + (rl :: rules).length := by
      simp only [hlen, List.length_cons]
      omega
    exact ih cur' hc' hs' i (htotal.symm ▸ hi)

private theorem roundEqGate {n y : ℕ} (hy : y < n) (p : ℕ → Bool) :
    (List.range n).any (fun v => (v == y) && p v) = p y := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨v, _, rfl, hp⟩
    exact hp
  · intro hp
    exact ⟨y, hy, rfl, hp⟩

private theorem roundNearGate (n m x : ℕ) (p : ℕ → Bool) :
    (List.range n).any (fun v => adj m x v && p v) = near n m p x := by
  unfold near
  apply roundAnyCongr
  intro v _
  simp only [adj, pairIdx, bne_comm, min_comm, max_comm]

private def g1 (_n _m : ℕ) (a _b _c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => a x

private def g2 (_n _m : ℕ) (_a b _c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => b x

private def g3 (_n _m : ℕ) (_a _b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => c x

private def g4 (_n _m : ℕ) (_a _b _c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun _ _ => f

private def g5 (_n _m : ℕ) (_a _b _c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x y => x == y

private def g6 (_n _m : ℕ) (_a _b _c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x y => decide (y < x)

private def g7 (_n m : ℕ) (_a _b _c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x y => adj m x y

private def g8 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g1 n m a b c f) x y || (g2 n m a b c f) x y

private def g9 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g8 n m a b c f) x y || (g3 n m a b c f) x y

private def g10 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g5 n m a b c f) x y && (g9 n m a b c f) x y

private def g11 (_n _m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun _ y => a y || b y || c y

private def g12 (_n _m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => free a b c x

private def g13 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => !(g11 n m a b c f) x y

private def g14 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g6 n m a b c f) x y && (g13 n m a b c f) x y

private def g15 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x _ => (List.range n).any (fun v => (g14 n m a b c f) x v)

private def g16 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => !(g15 n m a b c f) x y

private def g17 (n _m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => pick n a b c x

private def g18 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g5 n m a b c f) x y && (g17 n m a b c f) x y

private def g19 (n _m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun _ y => pick n a b c y

private def g20 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g7 n m a b c f) x y && (g19 n m a b c f) x y

private def g21 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => near n m (pick n a b c) x

private def g22 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g5 n m a b c f) x y && (g1 n m a b c f) x y

private def g23 (_n _m : ℕ) (a _b _c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun _ y => a y

private def g24 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g7 n m a b c f) x y && (g23 n m a b c f) x y

private def g25 (n m : ℕ) (a _b _c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => near n m a x

private def g26 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g5 n m a b c f) x y && (g2 n m a b c f) x y

private def g27 (_n _m : ℕ) (_a b _c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun _ y => b y

private def g28 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g7 n m a b c f) x y && (g27 n m a b c f) x y

private def g29 (n m : ℕ) (_a b _c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => near n m b x

private def g30 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g5 n m a b c f) x y && (g3 n m a b c f) x y

private def g31 (_n _m : ℕ) (_a _b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun _ y => c y

private def g32 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g7 n m a b c f) x y && (g31 n m a b c f) x y

private def g33 (n m : ℕ) (_a _b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => near n m c x

private def g34 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => !(g25 n m a b c f) x y

private def g35 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => !(g29 n m a b c f) x y

private def g36 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => !(g33 n m a b c f) x y

private def g37 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => take0 n m a b c x

private def g38 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g25 n m a b c f) x y && (g35 n m a b c f) x y

private def g39 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => take1 n m a b c x

private def g40 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g25 n m a b c f) x y && (g29 n m a b c f) x y

private def g41 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g40 n m a b c f) x y && (g36 n m a b c f) x y

private def g42 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => take2 n m a b c x

private def g43 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g40 n m a b c f) x y && (g33 n m a b c f) x y

private def g44 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => takeF n m a b c x

private def g45 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun _ _ => need n m a b c

private def g46 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => affected n m a b c a x

private def g47 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => affected n m a b c b x

private def g48 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => affected n m a b c c x

private def g49 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g29 n m a b c f) x y && (g33 n m a b c f) x y

private def g50 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g46 n m a b c f) x y && (g49 n m a b c f) x y

private def g51 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun _ _ => blocked n m (affected n m a b c a) b c

private def g52 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => !(g51 n m a b c f) x y

private def g53 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun _ _ => fix0 n m a b c

private def g54 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g46 n m a b c f) x y && (g35 n m a b c f) x y

private def g55 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g29 n m a b c f) x y && (g36 n m a b c f) x y

private def g56 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g46 n m a b c f) x y && (g55 n m a b c f) x y

private def g57 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g25 n m a b c f) x y && (g33 n m a b c f) x y

private def g58 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g47 n m a b c f) x y && (g57 n m a b c f) x y

private def g59 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun _ _ => blocked n m (affected n m a b c b) a c

private def g60 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g45 n m a b c f) x y && (g51 n m a b c f) x y

private def g61 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => !(g59 n m a b c f) x y

private def g62 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun _ _ => fix1 n m a b c

private def g63 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g47 n m a b c f) x y && (g34 n m a b c f) x y

private def g64 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g25 n m a b c f) x y && (g36 n m a b c f) x y

private def g65 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g47 n m a b c f) x y && (g64 n m a b c f) x y

private def g66 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g48 n m a b c f) x y && (g40 n m a b c f) x y

private def g67 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun _ _ => blocked n m (affected n m a b c c) a b

private def g68 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g60 n m a b c f) x y && (g59 n m a b c f) x y

private def g69 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => !(g67 n m a b c f) x y

private def g70 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun _ _ => fix2 n m a b c

private def g71 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g48 n m a b c f) x y && (g34 n m a b c f) x y

private def g72 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g25 n m a b c f) x y && (g35 n m a b c f) x y

private def g73 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g48 n m a b c f) x y && (g72 n m a b c f) x y

private def g74 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun _ _ => stuck n m a b c

private def g75 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g53 n m a b c f) x y && (g46 n m a b c f) x y

private def g76 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => !(g75 n m a b c f) x y

private def g77 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g1 n m a b c f) x y && (g76 n m a b c f) x y

private def g78 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g53 n m a b c f) x y && (g17 n m a b c f) x y

private def g79 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g37 n m a b c f) x y || (g78 n m a b c f) x y

private def g80 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g62 n m a b c f) x y && (g63 n m a b c f) x y

private def g81 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g70 n m a b c f) x y && (g71 n m a b c f) x y

private def g82 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g80 n m a b c f) x y || (g81 n m a b c f) x y

private def g83 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g79 n m a b c f) x y || (g82 n m a b c f) x y

private def g84 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => out0 n m a b c x

private def g85 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g62 n m a b c f) x y && (g47 n m a b c f) x y

private def g86 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => !(g85 n m a b c f) x y

private def g87 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g2 n m a b c f) x y && (g86 n m a b c f) x y

private def g88 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g62 n m a b c f) x y && (g17 n m a b c f) x y

private def g89 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g39 n m a b c f) x y || (g88 n m a b c f) x y

private def g90 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g53 n m a b c f) x y && (g54 n m a b c f) x y

private def g91 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g70 n m a b c f) x y && (g73 n m a b c f) x y

private def g92 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g90 n m a b c f) x y || (g91 n m a b c f) x y

private def g93 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g89 n m a b c f) x y || (g92 n m a b c f) x y

private def g94 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => out1 n m a b c x

private def g95 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g70 n m a b c f) x y && (g48 n m a b c f) x y

private def g96 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => !(g95 n m a b c f) x y

private def g97 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g3 n m a b c f) x y && (g96 n m a b c f) x y

private def g98 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g70 n m a b c f) x y && (g17 n m a b c f) x y

private def g99 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g42 n m a b c f) x y || (g98 n m a b c f) x y

private def g100 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g53 n m a b c f) x y && (g56 n m a b c f) x y

private def g101 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g62 n m a b c f) x y && (g65 n m a b c f) x y

private def g102 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g100 n m a b c f) x y || (g101 n m a b c f) x y

private def g103 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun x y => (g99 n m a b c f) x y || (g102 n m a b c f) x y

private def g104 (n m : ℕ) (a b c : ℕ → Bool) (_f : Bool) : RoundRelation :=
  fun x _ => out2 n m a b c x

private def g105 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun _ _ => nextF n m a b c f

private def g106 (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRelation :=
  fun _ _ => !nextF n m a b c f

private def roundModel (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRegisters :=
  fun i => match i with
  | 1 => g1 n m a b c f
  | 2 => g2 n m a b c f
  | 3 => g3 n m a b c f
  | 4 => g4 n m a b c f
  | 5 => g5 n m a b c f
  | 6 => g6 n m a b c f
  | 7 => g7 n m a b c f
  | 8 => g8 n m a b c f
  | 9 => g9 n m a b c f
  | 10 => g10 n m a b c f
  | 11 => g11 n m a b c f
  | 12 => g12 n m a b c f
  | 13 => g13 n m a b c f
  | 14 => g14 n m a b c f
  | 15 => g15 n m a b c f
  | 16 => g16 n m a b c f
  | 17 => g17 n m a b c f
  | 18 => g18 n m a b c f
  | 19 => g19 n m a b c f
  | 20 => g20 n m a b c f
  | 21 => g21 n m a b c f
  | 22 => g22 n m a b c f
  | 23 => g23 n m a b c f
  | 24 => g24 n m a b c f
  | 25 => g25 n m a b c f
  | 26 => g26 n m a b c f
  | 27 => g27 n m a b c f
  | 28 => g28 n m a b c f
  | 29 => g29 n m a b c f
  | 30 => g30 n m a b c f
  | 31 => g31 n m a b c f
  | 32 => g32 n m a b c f
  | 33 => g33 n m a b c f
  | 34 => g34 n m a b c f
  | 35 => g35 n m a b c f
  | 36 => g36 n m a b c f
  | 37 => g37 n m a b c f
  | 38 => g38 n m a b c f
  | 39 => g39 n m a b c f
  | 40 => g40 n m a b c f
  | 41 => g41 n m a b c f
  | 42 => g42 n m a b c f
  | 43 => g43 n m a b c f
  | 44 => g44 n m a b c f
  | 45 => g45 n m a b c f
  | 46 => g46 n m a b c f
  | 47 => g47 n m a b c f
  | 48 => g48 n m a b c f
  | 49 => g49 n m a b c f
  | 50 => g50 n m a b c f
  | 51 => g51 n m a b c f
  | 52 => g52 n m a b c f
  | 53 => g53 n m a b c f
  | 54 => g54 n m a b c f
  | 55 => g55 n m a b c f
  | 56 => g56 n m a b c f
  | 57 => g57 n m a b c f
  | 58 => g58 n m a b c f
  | 59 => g59 n m a b c f
  | 60 => g60 n m a b c f
  | 61 => g61 n m a b c f
  | 62 => g62 n m a b c f
  | 63 => g63 n m a b c f
  | 64 => g64 n m a b c f
  | 65 => g65 n m a b c f
  | 66 => g66 n m a b c f
  | 67 => g67 n m a b c f
  | 68 => g68 n m a b c f
  | 69 => g69 n m a b c f
  | 70 => g70 n m a b c f
  | 71 => g71 n m a b c f
  | 72 => g72 n m a b c f
  | 73 => g73 n m a b c f
  | 74 => g74 n m a b c f
  | 75 => g75 n m a b c f
  | 76 => g76 n m a b c f
  | 77 => g77 n m a b c f
  | 78 => g78 n m a b c f
  | 79 => g79 n m a b c f
  | 80 => g80 n m a b c f
  | 81 => g81 n m a b c f
  | 82 => g82 n m a b c f
  | 83 => g83 n m a b c f
  | 84 => g84 n m a b c f
  | 85 => g85 n m a b c f
  | 86 => g86 n m a b c f
  | 87 => g87 n m a b c f
  | 88 => g88 n m a b c f
  | 89 => g89 n m a b c f
  | 90 => g90 n m a b c f
  | 91 => g91 n m a b c f
  | 92 => g92 n m a b c f
  | 93 => g93 n m a b c f
  | 94 => g94 n m a b c f
  | 95 => g95 n m a b c f
  | 96 => g96 n m a b c f
  | 97 => g97 n m a b c f
  | 98 => g98 n m a b c f
  | 99 => g99 n m a b c f
  | 100 => g100 n m a b c f
  | 101 => g101 n m a b c f
  | 102 => g102 n m a b c f
  | 103 => g103 n m a b c f
  | 104 => g104 n m a b c f
  | 105 => g105 n m a b c f
  | 106 => g106 n m a b c f
  | _ => fun _ _ => false

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4000 in
private theorem roundModelStep {n m : ℕ} {s : List ℕ} {a b c : ℕ → Bool} {f : Bool}
    (h : Rep n s a b c f) (j : ℕ) (rl : Rule) (hj : template[j]? = some rl) :
    RuleReads j rl ∧ ∀ x y, x < n → y < n →
      evalRoundBool n m (storedBits n s) (roundModel n m a b c f) rl x y =
        roundModel n m a b c f (j + 1) x y := by
  have hjlt : j < 106 := by simpa only [template_length] using (List.getElem?_eq_some_iff.mp hj).1
  interval_cases j <;> change some _ = some rl at hj <;> replace hj := Option.some.inj hj <;> subst rl
  all_goals
    refine ⟨by simp [RuleReads, InPrefix], ?_⟩
    intro x y hx hy
    first
    | rfl
    | exact h.1 x y hx hy
    | exact h.2.1 x y hx hy
    | exact h.2.2.1 x y hx hy
    | exact h.2.2.2.1 x y hx hy
    | exact roundEqGate hy _
    | exact roundNearGate n m x _

private theorem templateRoundBits {n m : ℕ} {s : List ℕ} {a b c : ℕ → Bool} {f : Bool}
    (h : Rep n s a b c f) (i : ℕ) (hi : 0 < i) (hb : i ≤ 106) :
    RoundBits n (getRel (round n 2 m template s) i) (roundModel n m a b c f i) := by
  unfold PEqualNP.UniformTemplate.round
  apply foldRoundBits
  · intro j hj
    have hpos : 0 < j := hj.1
    have hzero : j ≤ 0 := hj.2
    omega
  · intro j rl hj
    simpa only [List.length_nil, Nat.zero_add] using roundModelStep (m := m) h j rl hj
  · exact ⟨hi, by simpa only [List.length_nil, Nat.zero_add, template_length] using hb⟩

theorem rep_zero (n : ℕ) :
    Rep n (template.map fun _ => 0) (fun _ => false) (fun _ => false) (fun _ => false) false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y _ _; exact Nat.zero_testBit (x + n * y)
  · intro x y _ _; exact Nat.zero_testBit (x + n * y)
  · intro x y _ _; exact Nat.zero_testBit (x + n * y)
  · intro x y _ _; exact Nat.zero_testBit (x + n * y)
  · intro _ _; rfl

theorem rep_round {n m : ℕ} {s : List ℕ} {a b c : ℕ → Bool} {f : Bool}
    (h : Rep n s a b c f) : Rep n (round n 2 m template s)
      (out0 n m a b c) (out1 n m a b c)
      (out2 n m a b c) (nextF n m a b c f) := by
  refine ⟨templateRoundBits h 84 (by decide) (by decide),
    templateRoundBits h 94 (by decide) (by decide),
    templateRoundBits h 104 (by decide) (by decide),
    templateRoundBits h 105 (by decide) (by decide), ?_⟩
  intro hn hfull
  have hbit := templateRoundBits (m := m) h 106 (by decide) (by decide) 0 0 hn hn
  change (getRel (round n 2 m template s) 106).testBit (0 + n * 0) =
    Bool.not (nextF n m a b c f) at hbit
  rw [hfull, Nat.testBit_two_pow_sub_one] at hbit
  have ht : 0 < n ^ 2 := by simpa using roundTupleLt hn hn
  simpa [ht] using hbit.symm

theorem rep_answer {n : ℕ} {s : List ℕ} {a b c : ℕ → Bool} {f : Bool}
    (h : Rep n s a b c f) (hn : 0 < n) (hfull : getRel s 106 = 2 ^ (n ^ 2) - 1) : f = false :=
  h.2.2.2.2 hn hfull

-- The iteration identity is adapted from L_meta_119917.lean at
-- 0b115906dd6e0fe272b42515b56f61d1b5e0cc15.
lemma iter_snoc (n m k : ℕ) (s : List ℕ) :
    iter n 2 m template (k + 1) s = round n 2 m template (iter n 2 m template k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (round n 2 m template s)

lemma progress_state {n m k : ℕ} {a b c : ℕ → Bool} {f : Bool}
    (hg : good n m a b c) (h : f = false → (remSet n a b c).card ≤ n - k)
    (hf : nextF n m a b c f = false) :
    (remSet n (out0 n m a b c) (out1 n m a b c)
      (out2 n m a b c)).card ≤ n - (k + 1) := by
  have h0 : f = false := (Bool.or_eq_false_iff.mp hf).1
  have h1 := h h0
  have h2 := rem_progress hg hf
  omega

lemma iteration_rep {n m : ℕ} (k : ℕ) :
    ∃ (a b c : ℕ → Bool) (f : Bool),
      Rep n (iter n 2 m template k (template.map fun _ => 0)) a b c f ∧
      good n m a b c ∧ (f = false → (remSet n a b c).card ≤ n - k) := by
  induction k with
  | zero =>
      refine ⟨fun _ => false, fun _ => false, fun _ => false, false, rep_zero n, ?_, ?_⟩
      · simp [good, proper, separate]
      · simp [remSet, free]
  | succ k ih =>
      obtain ⟨a, b, c, f, hr, hg, hp⟩ := ih
      rw [iter_snoc]
      exact ⟨_, _, _, _, rep_round hr, good_step hg, progress_state hg hp⟩

lemma answer_sound {n m : ℕ} (hn : 1 ≤ n) (ha : answer n 2 m template = true) :
    threeCol n m = true := by
  have hclock : n ≤ template.length * n ^ 2 := by
    have hsq : n ≤ n ^ 2 := by
      rw [pow_two]
      simpa using Nat.mul_le_mul_left n hn
    rw [template_length]
    omega
  obtain ⟨a, b, c, f, hr, hg, hp⟩ := iteration_rep (m := m) (template.length * n ^ 2)
  have ha' : getRel (iter n 2 m template (template.length * n ^ 2) (template.map fun _ => 0)) 106 =
      2 ^ (n ^ 2) - 1 := beq_iff_eq.mp ha
  have hz := hp (rep_answer hr hn ha')
  have he : n - template.length * n ^ 2 = 0 := Nat.sub_eq_zero_of_le hclock
  rw [he, Nat.le_zero, Finset.card_eq_zero] at hz
  have ht : ∀ x < n, free a b c x = false := by
    intro x hx
    apply Bool.eq_false_iff.2
    intro hfree
    have hx' : x ∈ remSet n a b c := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hfree⟩
    rw [hz] at hx'
    exact Finset.notMem_empty _ hx'
  obtain ⟨col, hc, hproper⟩ := color_of_total hg ht
  exact encode_col col hc hproper


end PEqualNP.Outside.L_lib_7455

theorem PEqualNP.Outside.L_lib_7455 :
    (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 84, PEqualNP.UniformTemplate.Rule.prev 94, PEqualNP.UniformTemplate.Rule.prev 104, PEqualNP.UniformTemplate.Rule.prev 105, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 6 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 7 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 26, PEqualNP.UniformTemplate.Rule.and 7 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 30, PEqualNP.UniformTemplate.Rule.and 7 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 17 34, PEqualNP.UniformTemplate.Rule.and 25 35, PEqualNP.UniformTemplate.Rule.and 17 38, PEqualNP.UniformTemplate.Rule.and 25 29, PEqualNP.UniformTemplate.Rule.and 40 36, PEqualNP.UniformTemplate.Rule.and 17 41, PEqualNP.UniformTemplate.Rule.and 40 33, PEqualNP.UniformTemplate.Rule.and 17 43, PEqualNP.UniformTemplate.Rule.ex 1 44, PEqualNP.UniformTemplate.Rule.and 21 1, PEqualNP.UniformTemplate.Rule.and 21 2, PEqualNP.UniformTemplate.Rule.and 21 3, PEqualNP.UniformTemplate.Rule.and 29 33, PEqualNP.UniformTemplate.Rule.and 46 49, PEqualNP.UniformTemplate.Rule.ex 1 50, PEqualNP.UniformTemplate.Rule.not 51, PEqualNP.UniformTemplate.Rule.and 45 52, PEqualNP.UniformTemplate.Rule.and 46 35, PEqualNP.UniformTemplate.Rule.and 29 36, PEqualNP.UniformTemplate.Rule.and 46 55, PEqualNP.UniformTemplate.Rule.and 25 33, PEqualNP.UniformTemplate.Rule.and 47 57, PEqualNP.UniformTemplate.Rule.ex 1 58, PEqualNP.UniformTemplate.Rule.and 45 51, PEqualNP.UniformTemplate.Rule.not 59, PEqualNP.UniformTemplate.Rule.and 60 61, PEqualNP.UniformTemplate.Rule.and 47 34, PEqualNP.UniformTemplate.Rule.and 25 36, PEqualNP.UniformTemplate.Rule.and 47 64, PEqualNP.UniformTemplate.Rule.and 48 40, PEqualNP.UniformTemplate.Rule.ex 1 66, PEqualNP.UniformTemplate.Rule.and 60 59, PEqualNP.UniformTemplate.Rule.not 67, PEqualNP.UniformTemplate.Rule.and 68 69, PEqualNP.UniformTemplate.Rule.and 48 34, PEqualNP.UniformTemplate.Rule.and 25 35, PEqualNP.UniformTemplate.Rule.and 48 72, PEqualNP.UniformTemplate.Rule.and 68 67, PEqualNP.UniformTemplate.Rule.and 53 46, PEqualNP.UniformTemplate.Rule.not 75, PEqualNP.UniformTemplate.Rule.and 1 76, PEqualNP.UniformTemplate.Rule.and 53 17, PEqualNP.UniformTemplate.Rule.or 37 78, PEqualNP.UniformTemplate.Rule.and 62 63, PEqualNP.UniformTemplate.Rule.and 70 71, PEqualNP.UniformTemplate.Rule.or 80 81, PEqualNP.UniformTemplate.Rule.or 79 82, PEqualNP.UniformTemplate.Rule.or 77 83, PEqualNP.UniformTemplate.Rule.and 62 47, PEqualNP.UniformTemplate.Rule.not 85, PEqualNP.UniformTemplate.Rule.and 2 86, PEqualNP.UniformTemplate.Rule.and 62 17, PEqualNP.UniformTemplate.Rule.or 39 88, PEqualNP.UniformTemplate.Rule.and 53 54, PEqualNP.UniformTemplate.Rule.and 70 73, PEqualNP.UniformTemplate.Rule.or 90 91, PEqualNP.UniformTemplate.Rule.or 89 92, PEqualNP.UniformTemplate.Rule.or 87 93, PEqualNP.UniformTemplate.Rule.and 70 48, PEqualNP.UniformTemplate.Rule.not 95, PEqualNP.UniformTemplate.Rule.and 3 96, PEqualNP.UniformTemplate.Rule.and 70 17, PEqualNP.UniformTemplate.Rule.or 42 98, PEqualNP.UniformTemplate.Rule.and 53 56, PEqualNP.UniformTemplate.Rule.and 62 65, PEqualNP.UniformTemplate.Rule.or 100 101, PEqualNP.UniformTemplate.Rule.or 99 102, PEqualNP.UniformTemplate.Rule.or 97 103, PEqualNP.UniformTemplate.Rule.or 4 74, PEqualNP.UniformTemplate.Rule.not 105]
(PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  ∀ n m : ℕ, 1 ≤ n →
    PEqualNP.UniformTemplate.answer n 2 m T = true →
    PEqualNP.UniformTemplate.threeCol n m = true)) := by
  exact ⟨by decide, fun _ _ hn ha => PEqualNP.Outside.L_lib_7455.answer_sound hn ha⟩
