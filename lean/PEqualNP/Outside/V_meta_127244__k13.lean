import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127244__k13
open PEqualNP.CircuitLowerBounds

abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d

theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))

theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [bin, flipOp, BitVec.and_comm, BitVec.or_comm]

theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  all_goals simp_all [flipOp, allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)

theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩

theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩

theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit, zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit, neg, i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm, h, bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm, h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm, h, bit_neg, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by simp [neg, zero, one])
  · rintro rfl; exact h.1 (by simp [neg, zero, one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h

def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime, bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_or,
        Bool.or_false, Bool.true_or, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx, hy, bit_neg, bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin, bit_zero, bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg, zero, one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this

theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)

theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl

private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))

theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime, bit_zero, bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, by simp, Live.stop hp, by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by cases k <;> simp [kept, mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, if_pos h, if_pos (this.mpr h)]
  · simp only [cost, if_neg h, if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost, ca, cb, both_constant op ca cb]
    · simp [cost, ca, cb]
    · simp [cost, ca, cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (by simp), fun _ h => available_cons _ h, by simp [cost, ca, cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (by simp), by simp [mass, cost, nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept, hn, ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv; simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid, kept, h, hab, ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j = a <;> by_cases bj : j = b <;> simp_all [ka, kb]
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab, ar, br, hr]) hv
      ext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map, Function.comp_def, table_observe]
  rw [e, nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, by simp, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, by simp, ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, by simp, aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) : observe (rename f a) = restrictRows f (observe a) := by
  funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, by simp, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left (by simp)) hv

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [ka, kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept, ar, hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = Nat.testBit r 0 := by
  rw [Nat.testBit_zero]
  show (r % 2 == 1) = decide (r % 2 = 1)
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2, if_neg h0, if_neg h1, if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin, h0, h1, h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; simpa using h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp [plainWord, this]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi); simp [plainWord, this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h

theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)

def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && ((T.testBit q ^^ flip) == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfu, hv⟩, hr⟩, hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, (hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1.2
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j, hj, h⟩
    · exact Or.inr (Or.inl ⟨false, funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true, funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r; exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, hv⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        exact (by simpa using (hr r.val r.isLt).2 : T.testBit (rowOf vs w r.val) = G.testBit r.val)
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := by simpa using hfu
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2
        cases ht : T.testBit (rowOf vs w r.val) <;> cases hg : G.testBit r.val <;> simp_all
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        exact (by simpa using (hr r.val r.isLt).2 : T.testBit (rowOf vs w r.val) = G.testBit r.val)
      rw [obs]; exact hL
    · have hu : u = true := by simpa using hfu
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2
        cases ht : T.testBit (rowOf vs w r.val) <;> cases hg : G.testBit r.val <;> simp_all
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩

def bl (b : Bool) : Nat := bif b then 1 else 0
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC, kept]
  · simp only [kept, ite_true, mass_cons]; exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW, kept, List.map_map, Function.comp_def, RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; simp at h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka with | false => rfl | true => simp [hka rfl], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; simp at h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb with | false => rfl | true => simp [hkb rfl], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega

theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          simp only [Nat.testBit_zero]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
            simp [h1, h2, Nat.add_mod] at h0 ⊢
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        simp at hb ⊢
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
          simp [Nat.testBit_zero, h1, h2] at h0 <;> omega
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega

theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega

theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha

theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega

theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp [hi]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hv0]

theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp [hi]

theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne

def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))

theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp [mkRep]
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _

theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp [hj]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj

def packU (blkM N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => Nat.lor (bif tbF w p then blkM else 0) (Nat.mul (packU blkM N w ps) (Nat.pow 2 N))

theorem packU_lt (N w : Nat) : ∀ P : List Nat, packU (Nat.sub (Nat.pow 2 N) 1) N w P < 2 ^ (P.length * N)
  | [] => by simp [packU]
  | p :: ps => by
    have ih := packU_lt N w ps
    unfold packU
    rw [List.length_cons, Nat.succ_mul, tbF_eq]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)

theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) N w P).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp at hi
  | p :: ps, i, j, hi, hj => by
    unfold packU
    rw [tb_lor, tbF_eq]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) N w ps) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N = packU (Nat.sub (Nat.pow 2 N) 1) N w ps <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp [show ¬(j ≥ N) by omega]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp [Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp [hj]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N = packU (Nat.sub (Nat.pow 2 N) 1) N w ps <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp at hi; exact hi) hj

def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => Nat.lor (bif tbF w q then 1 else 0) (Nat.mul (packVraw w qs) 2)

theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w Q < 2 ^ Q.length
  | [] => by simp [packVraw]
  | q :: qs => by
    have ih := packVraw_lt w qs
    unfold packVraw; rw [List.length_cons, Nat.pow_succ, tbF_eq]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w qs * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w Q).testBit j = w.testBit Q[j]
  | [], _, hj => by simp at hj
  | q :: qs, j, hj => by
    unfold packVraw; rw [tb_lor, tbF_eq]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w qs) 2).testBit 0 = false := by
        change (packVraw w qs * 2).testBit 0 = false
        rw [show packVraw w qs * 2 = packVraw w qs <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]; simp
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w qs * 2).testBit (j' + 1) = _
      rw [show packVraw w qs * 2 = packVraw w qs <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp at hj; exact hj)

theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp [hvp, hvq] at hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; simp)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · rw [if_pos h] at e2 ⊢; exact e2
      · rw [if_neg h] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H

def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))

theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv

theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp [Ne.symm h]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)

theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; simp
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; simp
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e

theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx

theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl

theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest

def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd, Bool.true_and] at h3; rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]; simp
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd, Bool.true_and] at h3; rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (by simp)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (by simp [hj])
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; simpa [show (permN [] : Nat → Nat) = id from rfl] using hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (by simp)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (by simp [hj])
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z

def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp [kidRaw, kidW, kept]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp [kidRaw, kidW, kept]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp [kidRaw] at hx <;> tauto
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]

def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)

def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)

def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0

def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws

def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)

def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse

def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []

def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2

def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false

def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs

def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx rest a b z ka kb h then some hs' else none
    | [] => none

def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a b z kaM kbM kRest kz : Nat) (rest hs : List Nat) : Option (List Nat) :=
  if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
  else
    let m0 := Nat.lor kRest kz
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
    | none => none
    | some hs1 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z true false (Nat.lor m0 kaM) hs1 with
    | none => none
    | some hs2 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z false true (Nat.lor m0 kbM) hs2 with
    | none => none
    | some hs3 =>
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z false false m0 hs3

def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (rest hs : List Nat) : Option (List Nat) :=
  bif u then
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) rest hs with
    | none => none
    | some hs1 =>
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) rest hs1 with
    | none => none
    | some hs2 =>
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) rest hs2 with
    | none => none
    | some hs3 =>
    chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor b (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) rest hs3
  else
    match chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) rest hs with
    | none => none
    | some hs1 =>
    chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) rest hs1

def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest (prefWs ++ bsWs) hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs

def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs

def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; simpa using h
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩

def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM _M N repM allM : Nat) (P Q : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map fun w =>
      let uw := packU blkM N w P
      let vw := Nat.mul (packVraw w Q) repM
      let vw' := bif u then vw else Nat.sub allM vw
      (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
    let sfs := suffOr winfo
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s sfs 0 hs

def levelLoop (u : Bool) (T k n0 n1 nl blkM M N repM allM : Nat) (P Q : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM M N repM allM P Q cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM M N repM allM P Q cuts kwms perms nx ss hs'

abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  refine ⟨f, roots, bank, dom, nc, ?_, b2, lo⟩
  simpa [mkCut] using b1

theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => simp at hel
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; simp
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · rw [if_pos hkwu] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]; simp only [kidW, kept, List.length_cons]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp [bl] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · rw [if_neg hkwu] at hi; exact Bool.noConfusion hi
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi

def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))

def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true

theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩

theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2

theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp [hu] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;> simp_all
  · exact htb

theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w Q) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P,
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) N w P
  set vw := Nat.mul (packVraw w Q) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w Q) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w Q) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]

theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      simpa [List.map_cons] using kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa [List.map_cons] using kmCov_lor hx ih

theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp [h1, h2] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp [h1, h2] at eb ⊢

theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp_all
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp_all

theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp [kidW, kept, or_left_comm]

theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {rest hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = rest.length) (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m (rest ++ extra))
    (hefin : ((rest ++ extra).map W).toFinset = (kidW rest a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      rest a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2

theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {rest hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: rest).Perm s)
    (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hkR : KMaskCov u t.mts t.xts kRest rest)
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a b (nb o a b) kaM kbM kRest kz rest hs = some hs') :
    Impossible u (W T0) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: rest).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW rest a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) (rest.map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: rest).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; simp
      · rcases mem_kept h with h | h
        · rw [h]; simp
        · simp [h]
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw rest a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  cases hskip : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hchk
    have rlen_eq : s.length - 2 = rest.length := by
      have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
    set allM := 2 ^ (t.mts.length * t.xts.length) - 1
    set n0 := t.cuts.length
    set n1 := t.cuts.length + t.kws.length
    set nl := next.length
    set cuts := toC16 t.cuts
    set kwms := toC16 (t.kws.map mkKwM)
    set nx := toC16 next
    set m0 := Nat.lor kRest kz
    cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
    | none => rw [h1] at hchk; cases hchk
    | some hs1 =>
      rw [h1] at hchk; dsimp only at hchk
      cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z true false (Nat.lor m0 kaM) hs1 with
      | none => rw [h2] at hchk; cases hchk
      | some hs2 =>
        rw [h2] at hchk; dsimp only at hchk
        cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z false true (Nat.lor m0 kbM) hs2 with
        | none => rw [h3] at hchk; cases hchk
        | some hs3 =>
          rw [h3] at hchk; dsimp only at hchk
          cases ja <;> cases jb
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin rest a b z false false) hchk
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin rest a b z false true) h3
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin rest a b z true false) h2
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin rest a b z true true) h1
  · simp only [Bool.or_eq_true] at hskip
    rcases hskip with (hz0 | hzf) | hzs
    · exfalso; apply hnot0; rw [Nat.eq_of_beq_eq_true hz0]; rfl
    · exfalso; apply hnot1; rw [Nat.eq_of_beq_eq_true hzf]; exact W_full
    · exfalso; obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs; apply hfresh; rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy

theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {rest hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: rest).Perm s) (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest rest)
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest rest hs = some hs_out) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hnot0 hnot1 hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) rest hs with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) rest hs with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) rest hs1 with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) rest hs2 with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk

theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest rest ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest rest hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          (cases l <;> simp [suffOr]; cases suffOr _ <;> simp)
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simpa [hst] using hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) (prefWs ++ tlWs) hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs ++ tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨rest, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm

theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest rest ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest rest hs' = some hs_r) ∨
      (∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest rest ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest rest hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          (cases l <;> simp [suffOr]; cases suffOr _ <;> simp)
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨rest, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨rest, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨rest, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨rest, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩

theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    let mkInfo : Nat → Nat × Nat × Nat × Nat := fun w =>
      let uw := packU (Nat.sub (Nat.pow 2 t.xts.length) 1) t.xts.length w t.mts
      let vw := Nat.mul (packVraw w t.xts) (mkRep t.xts.length t.mts.length)
      let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) vw
      (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
    let winfo := s.map mkInfo
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hfst : winfo.map Prod.fst = s := by simp [winfo, List.map_map, Function.comp_def, mkInfo]
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' (mkInfo a) (List.mem_map_of_mem ham) (mkInfo c) (List.mem_map_of_mem hcm) hac
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 rest kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: rest).Perm s →
        KMaskCov u t.mts t.xts kRest rest →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest rest hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        (rest.length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW rest p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 rest kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨rest, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨rest, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append] at hperm
      dsimp only [mkInfo] at hperm hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm (rest.map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = rest.length := by rw [rp.length_eq, List.length_map]
      have fits : rest.length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp [kept, lenr] at h <;> simp [bl] <;> omega
      have r := runPair (hwinfo _ (List.mem_map_of_mem ham)) (hwinfo _ (List.mem_map_of_mem hcm)) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW rest a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp [kept, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append] at hperm
      dsimp only [mkInfo] at hperm hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm (rest.map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = rest.length := by rw [rp.length_eq, List.length_map]
      have fits : rest.length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp [kept, lenr] at h <;> simp [bl] <;> omega
      have hfl := flip_flip hd
      have r := runPair (hwinfo _ (List.mem_map_of_mem hcm)) (hwinfo _ (List.mem_map_of_mem ham)) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW rest c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp [kept, rp.mem_iff, or_left_comm]
      rw [e]; exact r

theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
        (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
        t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst

def cfgChk (t : Tabs) (n0 n1 blkM M N repM allM : Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)

def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N repM allM : Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)

theorem mkDagCfg {u R T E t n0 n1 blkM M N repM allM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N repM allM = true) :
    DagCfg u R T E t n0 n1 blkM M N repM allM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true] at hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true hc.1.1.1.1.1.1, Nat.eq_of_beq_eq_true hc.1.1.1.1.1.2,
    Nat.eq_of_beq_eq_true hc.1.1.1.1.2, Nat.eq_of_beq_eq_true hc.1.1.1.2,
    Nat.eq_of_beq_eq_true hc.1.1.2, Nat.eq_of_beq_eq_true hc.1.2,
    Nat.eq_of_beq_eq_true hc.2, rfl, rfl⟩

theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N repM allM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N repM allM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM M N repM allM t.mts t.xts cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, eM, eN, eblk, erep, eall, ecuts, ekwms⟩ := hC
  subst e0 e1 eM eN eblk erep eall ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h

theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this

def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
set_option maxHeartbeats 0 in
theorem sample_ti : ∀ r : Row, PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by decide +kernel
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl

theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp [Tp, hb0]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by simp [hb0])
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp [Tp, hb0]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩

theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem tooSmall_mono {T V : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true)
    (hm : LowN false [0, 1, 2, 3, 4, 5] T V) (hf : LowN true [0, 1, 2, 3, 4, 5] T (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hbt0 : T.testBit 0 = false := by
    have := (baseOK_ok hB).2.1
    unfold plainWord at this; rw [bit_W] at this; simpa using this
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := by simpa [hbt0] using hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k, hk, run⟩ := physical hB' false C legal (fun _ => mono) (Or.inl hbt0) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    have run' : Live false (W T) k theInputs.toFinset := by simpa [hbt0] using run
    exact excludes hB hm k (by omega) run'
  · push Not at mono
    obtain ⟨g, hg, hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
    obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
    have run' : Live true (W T) k theInputs.toFinset := by simpa [hbt0] using run
    exact excludes hB hf k (by omega) run'

theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩

theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp [hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj

set_option maxHeartbeats 0 in
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by decide +kernel

def nmOK (T p q : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && Nat.beq (Nat.land p q) p && T.testBit p && !(T.testBit q)

theorem tooSmall_nonmono {T Tp V p q : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nmOK T p q = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nmOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp, hq⟩, hle'⟩, htp⟩, htq⟩ := hnm
  have hle : p &&& q = p := Nat.eq_of_beq_eq_true hle'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hasNot : ∃ g ∈ C.gates, isNot g = true := by
    by_contra hm
    push Not at hm
    have hgs : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
      intro g hg
      have h1 := (legal g hg).1
      rcases h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · simp only [Set.mem_singleton_iff] at h; have := hm g hg; simp [isNot, h] at this
    have hp0 : C.eval (List.ofFn fun i : Fin 6 => p.testBit i) = true := by
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only [Fin.val_mk] at this; rw [this, htp]
    have hq0 : C.eval (List.ofFn fun i : Fin 6 => q.testBit i) = false := by
      rw [correct]; unfold fOf; have := ti_row ⟨q, hq⟩; simp only [Fin.val_mk] at this; rw [this, htq]
    have hw : (C.wires (List.ofFn fun i : Fin 6 => q.testBit i)).getD C.output false = true :=
      wires_mono C.gates hgs _ _ (by simp) (fun i hi => by
        have hi6 : i < 6 := by by_contra hge; rw [List.getD_eq_default _ _ (by simp; omega)] at hi; exact Bool.false_ne_true hi
        rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn] at hi
        rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn]
        have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
        rw [Nat.testBit_and, hi, Bool.true_and] at he; exact he) C.output hp0
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  obtain ⟨g, hg, hop⟩ := hasNot
  have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp [isNot, h] at this

private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by simp [eq], hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)

private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega

private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he

private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
      exact Bool.noConfusion hi

private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp [GateOp.eval]
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false <;> simp_all
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv

private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp <;> omega

def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)

theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => by
        by_contra hnt
        have := List.countP_eq_zero.mp h0 g hg
        exact hnt (by cases hq : isNot g <;> simp_all)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp_all [isNot]
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp [x]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp [x]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2 <;> simp_all
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3 <;> simp_all
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp [l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp [l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

theorem table2_mono {T V : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] T (V - 1))
    (wit : Circuit) (hmono : PEqualNP.MetaComplexity.Monotone2 wit) (hsz : wit.size ≤ V)
    (hwit : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T x)
    (s : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) s) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ s at hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · refine ⟨C, ?_, hs, correct⟩
    intro g hg
    refine ⟨?_, (legal g hg).2⟩
    rcases (legal g hg).1 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · simp only [Set.mem_singleton_iff] at h1
      have hnt := mono g hg
      simp [isNot, h1] at hnt
  · push Not at mono
    obtain ⟨g, hg, hop⟩ := mono
    have hbt0 : T.testBit 0 = false := by
      have := (baseOK_ok hB).2.1
      unfold plainWord at this; rw [bit_W] at this; simpa using this
    have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := by simpa [hbt0] using hB
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with hlt | hge
      · exact hlt
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length hge) g hg
        simp [hop] at eq
    obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
    have run' : Live true (W T) k theInputs.toFinset := by simpa [hbt0] using run
    have hge : V - 1 ≤ k := by
      by_contra hlt
      exact excludes hB hf k (by omega) run'
    exact ⟨wit, hmono, by omega, hwit⟩

def fOf5 (T : Nat) (x : Fin 5 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs5 : List Sig := rootsW [0, 1, 2, 3, 4]
def sample5 (r : Row) (i : Fin 5) : Bool := bit r (theInputs5.getD i.val zero)
theorem theList5 : List.ofFn (fun i : Fin 5 => theInputs5.getD i.val zero) = theInputs5 := rfl
theorem sampled5 (r : Row) : List.ofFn (sample5 r) = theInputs5.map (bit r) := by rw [← theList5, List.map_ofFn]; rfl
set_option maxHeartbeats 0 in
theorem sample5_ti : ∀ r : Row, PEqualNP.MetaComplexity.tableIndex (sample5 r) = r.val % 32 := by decide +kernel
theorem theTable5 {T64 T32 : Nat} (hExt : ∀ r : Row, T64.testBit r.val = T32.testBit (r.val % 32)) :
    ∀ r : Row, bit r (W T64) = fOf5 T32 (sample5 r) := by
  intro r; rw [bit_W, hExt]; simp only [fOf5, sample5_ti]
theorem theEval5 (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs5).getD i zero) = (C.wires (List.ofFn (sample5 r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled5]; rfl

theorem physical5 {T32 T64 : Nat} {E}
    (hExt : ∀ r : Row, T64.testBit r.val = T32.testBit (r.val % 32))
    (hB : baseOK T64 [0, 1, 2, 3, 4] E = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = fOf5 T32 x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true (W T64) k theInputs5.toFinset := by
  have b := baseOK_ok hB
  have hbw : bit 0 (W T64) = false := by simpa [plainWord] using b.2.1
  have goalEq : (execute C.gates theInputs5).getD C.output zero = W T64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval5 C legal C.output r).trans ((computes (sample5 r)).trans (theTable5 hExt r).symm)
  have out := get_rep (u := true) (execute C.gates theInputs5) C.output
  unfold Repr at out
  rw [goalEq, nrm_id hbw] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := true) C.gates theInputs5 legal (by simp) b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs5 at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs5.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs5 a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩

theorem excludes5 {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4] E = true) (low : LowN u [0, 1, 2, 3, 4] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs5.toFinset := by
  intro k small run
  have nd : theInputs5.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs5 nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs5.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem twonot5_mono {T32 T64 V : Nat} {E}
    (hB : baseOK T64 [0, 1, 2, 3, 4] E = true)
    (hExt : ∀ r : Row, T64.testBit r.val = T32.testBit (r.val % 32))
    (hf : LowN true [0, 1, 2, 3, 4] T64 (V - 1))
    (wit : Circuit)
    (hmono : ∀ g ∈ wit.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hsz : wit.gates.length ≤ V)
    (hwit : ∀ x : Fin 5 → Bool, wit.eval (List.ofFn x) = fOf5 T32 x) :
    ∀ (gates : List Gate) (o : Nat),
      (∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ i j k : Fin gates.length, (gates.get i).op = GateOp.not → (gates.get j).op = GateOp.not → (gates.get k).op = GateOp.not → i = j ∨ i = k ∨ j = k) →
      (∀ x : Fin 5 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = fOf5 T32 x) →
      ∃ (gates' : List Gate) (o' : Nat),
        (∀ g ∈ gates', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
        gates'.length ≤ gates.length ∧
        ∀ x : Fin 5 → Bool, Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = fOf5 T32 x := by
  classical
  intro gates o legal _ correct
  by_cases mono : ∀ g ∈ gates, isNot g = false
  · exact ⟨gates, o, fun g hg => ⟨mono_ops gates legal mono g hg, (legal g hg).2⟩, Nat.le_refl _, correct⟩
  · push Not at mono
    obtain ⟨g, hg, hop⟩ := mono
    have lt : gates.countP (fun q => !isNot q) < gates.length := by
      rcases Nat.lt_or_ge (gates.countP (fun q => !isNot q)) gates.length with hlt | hge
      · exact hlt
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length hge) g hg
        simp [hop] at eq
    obtain ⟨k, hk, run⟩ := physical5 hExt hB ⟨gates, o⟩ legal correct
    dsimp only at hk
    have hge : V - 1 ≤ k := by
      by_contra hlt
      exact excludes5 hB hf k (by omega) run
    exact ⟨wit.gates, wit.output, hmono, by omega, hwit⟩

def tabG (t : List (List Nat)) (i : Nat) : Nat :=
  match nth t (Nat.div i 64) with
  | some c => (match nth c (Nat.mod i 64) with | some v => v | none => 0)
  | none => 0
def rdSt (t : List (List Nat)) (b : Nat) : Nat → Nat → List Nat × Nat
  | 0, x => ([], x)
  | n + 1, x =>
    let s := bif Nat.beq (Nat.mod x 2) 0 then 4 else b
    let y := Nat.div x 2
    let r := rdSt t b n (Nat.div y (Nat.pow 2 s))
    (tabG t (Nat.mod y (Nat.pow 2 s)) :: r.1, r.2)
def rdLv (t : List (List Nat)) (b : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => []
  | n + 1, x =>
    let r := rdSt t b (Nat.mod x 16) (Nat.div x 16)
    r.1 :: rdLv t b n r.2
def rdH (n1 cb rb : Nat) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | f + 1, c, lc, x =>
    bif Nat.beq (Nat.mod x 2) 0 then lc :: rdH n1 cb rb f c lc (Nat.div x 2)
    else bif Nat.beq (Nat.mod x 4) 1 then Nat.add n1 c :: rdH n1 cb rb f (Nat.add c 1) lc (Nat.div x 4)
    else bif Nat.beq (Nat.mod x 8) 3 then
      Nat.mod (Nat.div x 8) (Nat.pow 2 cb) ::
        rdH n1 cb rb f c (Nat.mod (Nat.div x 8) (Nat.pow 2 cb)) (Nat.div (Nat.div x 8) (Nat.pow 2 cb))
    else Nat.add n1 (Nat.mod (Nat.div x 8) (Nat.pow 2 rb)) ::
      rdH n1 cb rb f c lc (Nat.div (Nat.div x 8) (Nat.pow 2 rb))

def WT : List (List Nat) := [[0xffff0000ffff0000,0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xffffffff00000000,0xffffffffaaaaaaaa,0xfffff0f0fffff0f0,0xcccc0000cccc,0xf0f00000f0f0,0xffff000000000000,0xff000000ff00,0xcc00cc00cc00cc00,0xf000f000f000f000,0xfffff000fffff000,0xc0c0c0c0c0c0c0c,0xff00f000ff00f000,0xff00ff0000000000,0xff000000ff000000,0xcccc0000cccc0000,0xcccc0c0ccccc0c0c,0xaaaaaaaa,0xcccccccc00000000,0xcccccccccccc,0xffff0c0cffff0c0c,0xffffccccffffcccc,0xffffcc00ffffcc00,0xfffff0f0aaaaa0a0,0xff003300ff003300,0xcc00cc0000000000,0xfffff000aaaaa000,0xffff00000000,0xff00000000000000,0xf0f0f0f0f0f0,0x3300330033003300,0xf0f00000f0f00000,0xcccccc00cccccc,0xffffff00ffffff00,0x33ff000033ff0000,0xff00ff00ff00,0xcc000000cc000000,0xff00f00000000000,0xcc000000cc00,0xfffff0f000000000,0xf0f0f000f0f0f0,0xfcfcf0f0fcfcf0f0,0xfffff0f0f0f0f0f0,0x3030f0f03030f0f0,0xc0c0c0c0c0c0c0c0,0xfffff00000000000,0xcccc0c0c00000000,0xcccc0c0c0c0c0c0c,0xcccc000000000000,0xcc00cccc0000cccc,0xffff00ff00000000,0x33ff0000ffff0000,0xfff00000fff0000,0xfff0f0f0fff0f0f0,0xffff333300000000,0xffffff00aaaaaa00,0xcccccccccccccc,0x3300ff003300ff00,0xffffc0c0ffffc0c0,0xff0000ffff0000],[0xaaaa8080aaaa8080,0xcc00cc0c00000c0c,0xcccc0c0c00000c0c,0xf0f0c0c0f0f0c0c0,0xf0f0fffff0f0,0xff00f0fffff0f0,0xcccc00cccccc00cc,0x33ff33ff00000000,0xffffaaaaffffaaaa,0xff000000ff0000,0xffff0f0f00000000,0xffffaaaaaaaa,0xc0ccccc0c0ccccc,0xf0f00000f0f0000,0xff00330033003300,0xccccfcfcccccfcfc,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xcc00cccccccc,0xffffff00000000,0x3333f0f0fffff0f0,0xa0a0a0a0a0a0a0a0,0xf300f300f300f300,0xffff3300ffff3300,0xffff0000,0xf0000000f000,0xcc00cccccccccc,0xf000f000f000f0,0xccc0ccc0ccc0ccc,0xf00ff000f00ff00,0x33330000ffff0000,0x3333ffff00000000,0xaaaa8888aaaa8888,0xcc000000ffff0000,0xcc00ff000000ff00,0xcccccccc0000cccc,0xff000000ff00ff00,0xff00f000f000f000,0x33ff30f0fffff0f0,0xf000f000f000f00,0x33003300ff00ff00,0xaaaaa000aaaaa000,0xcc00cccccc00cccc,0xcc00fc000000f000,0xcccc0000cccccccc,0xccccfcfc0000f0f0,0xf000ff00f000ff00,0xf0f0f0f000000000,0xc0c00000c0c,0xccc00000ccc,0xc0c00000c0c0,0xcc00cc00cc00,0xff00f000ff00f0,0x3030303030303030,0x5555000055550000,0xf000fcccf000fccc,0xfcccf000fcccf000,0xff00f0f00000f0f0,0xfffff00055555000,0xfffff300fffff300,0xcc00ff00ff00,0xcccc00000000,0xff0000000000,0xff00ff00aa00aa],[0xf0f0f0f00000000,0x2222222222222222,0x3333000033330000,0x3f003f003f003f00,0x8888888888888888,0xcccccccc88888888,0xf0f000f0f0f000f0,0xf0f03030f0f03030,0xf3f30000f3f30000,0xff000f00ff000f00,0xff00f0000000f000,0xffccccccffcccccc,0xfffff0f00000f0f0,0xfffffafaaaaaaaaa,0xffffffff0000cccc,0xfffff0f0,0xfcfcccccfcfc,0xff0fff00000000,0xf0ff0f00f0ff0f0,0x3333f3f300000000,0x5555500055555000,0x5555505055555050,0xc000ccccc000cccc,0xc0f0c0f0c0f0c0f0,0xcc00ff00cc00ff00,0xcccc0ccccccc0ccc,0xccccc000ccccc000,0xeeeeeeeeeeeeeeee,0xfcfcccccfcfccccc,0xff00ff00aa00aa00,0xff0c0c0cff0c0c0c,0xffccffccffccffcc,0xffff0c0c0c0c0c0c,0xffffcc00aaaa8800,0xfffffaaaaaaaaaaa,0xffffff00ffff0000,0xcc00cc00,0xffffcc00,0xfffff000,0xa0aaaaaaaaa,0xaaaaaaaaaaa,0xc0c0c0c0c0c,0xc0ccccc0c0c,0xc0c0c0c0c0c0,0xcc00cccccc00,0xcc00ffffcc00,0xcc0ccc0ccc0c,0xf000ff00f000,0xfcfc0000fcfc,0xfcfcfcfcfcfc,0xff00f000f000f0,0xff0fffaaaaaaaa,0xa0a0a0a0a0a0a0a,0xc0c0c0ccccccccc,0xf0f0c0c0f0f0c0c,0xf0fffff00000000,0xfff0fff00000000,0x30f0f0f030f0f0f0,0x3300ff00ff00ff00,0x3333f0f0aaaaa0a0,0x3333f3f3aaaaa2a2,0x33ff30f0aaaaa0a0,0x33ff33f3aaaaa2a2,0x33ffcc0033ffcc00],[0x33fff0f033fff0f0,0x3f3f00003f3f0000,0x4c4c4c4c4c4c4c4c,0x88aa88aa88aa88aa,0xb3a0b3a0b3a0b3a0,0xc000f0f0c000f0f0,0xc4c4c4c4c4c4c4c4,0xcc000000cccccccc,0xcc00fcf00000f0f0,0xcc0ccc0ccc0ccc0c,0xcccc00cc00cc00cc,0xcccc0ccc00cc0ccc,0xcccccc00cccccc00,0xccccfcfcfcfcfcfc,0xccff000000ff0000,0xf000f000ff00ff00,0xf000f0f0f000f0f0,0xf0f0ffff00000000,0xf3f3f3f300000000,0xf3fff0f0f3fff0f0,0xfafac8c8fafac8c8,0xfcccfcccfcccfccc,0xfcf0f0f0fcf0f0f0,0xfcfca8a8fcfca8a8,0xff00330000000000,0xff00cccc0000cccc,0xff00ff000000ff00,0xff00ffcc0000cccc,0xff33000033330000,0xffff0c0c00000000,0xffff0fff00000000,0xffff33ff00000000,0xffff33ffaaaa22aa,0xffff33ffffff0000,0xffff3f3f00000000,0xffffcc0000000000,0xffffcc00ffff0000,0xffffcccccccccccc,0xffffccccffff0000,0xfffff0f0fafaf0f0,0xfffff0f0ffff0000,0xfffff300aaaaa200,0xffffff0000000000,0xf0fffff0f0,0xaaa00000aaa,0xc0caaaaaeae,0xf0000000f00,0xf0f0a0a0a0a,0x330000003300,0x33ff000022aa,0x3f0000003f00,0xcccc88888888,0xccccaaaaaaaa,0xf0f000000000,0xf0f0aaaaa0a0,0xf3000000f300,0xcc000000cc0000,0xcccccc00888888,0xcccccc00cc00cc,0xcccccc88888888,0xff00ff00000000,0xffccff00aa88aa,0xffccff88aa88aa,0xa00aa000a00aa00],[0xa0aaa0a0a0aaa0a,0xaaaaaaa0aaaaaaa,0xc00ff000c00ff00,0xc0cff0c0c0cff0c,0xc0cffff0c0c0c0c,0xccc00000ccc0000,0xcff00000cff0000,0xf0000000f000000,0xf0f0000ffff0000,0xfff000000ff0000,0x3000300030003000,0x3030f0f0f0f0f0f0,0x30f030f030f030f0,0x3300000033000000,0x3300ff0033003300,0x3333333300000000,0x3333cccc3333cccc,0x3333f0f0f3f3f0f0,0x33f0f0f033f0f0f0,0x33f3f0f033f3f0f0,0x5050505050505050,0x5555440055554400,0x5555444455554444,0x5555555500000000,0x5f005f005f005f00,0x7700770077007700,0xa0a08080a0a08080,0xa8a8a8a8a8a8a8a8,0xaa00aa00aa00aa00,0xaa88aa88aa88aa88,0xaaaa0aaaaaaa0aaa,0xaaaa80a0aaaa80a0,0xaaaa80aaaaaa80aa,0xaaaa88aaaaaa88aa,0xc000ff00c000ff00,0xc0c00000c0c00000,0xc0c0f0f0c0c0f0f0,0xc0c0ffc0c0c0ffc0,0xcc000000cc00cc00,0xcc000000ff00ff00,0xcc00f0f0cc00f0f0,0xcc00ffffcc00cc00,0xcccc00cccccccccc,0xcccc0c0ccccccccc,0xcccccc00cccc0000,0xcccccc0c00000c0c,0xccff0000ccff0000,0xccffccccccffcccc,0xcf00cf00cf00cf00,0xd0d0d0d0d0d0d0d0,0xee00ee00ee00ee00,0xeeaaeeaaaaaaaaaa,0xeeeecccceeeecccc,0xf0000000f0000000,0xf000fffff000f000,0xf0f00000f0f0f0f0,0xf0f00000ffff0000,0xf0f0fff0f0f0fff0,0xf0f0fffff0f0f0f0,0xf3000000f3000000,0xf3330000f3330000,0xf3f03300f3f03300,0xf3f0f3f0f3f0f3f0,0xf3f3000033330000],[0xfc00f0f0fc00f0f0,0xfc30f0f0fc30f0f0,0xff000c00ff000c00,0xff003300ff00ff00,0xff003f00ff003f00,0xff00c000ff00c000,0xff00cc00ff000000,0xff00f000aa00a000,0xff00f0f0f000f0f0,0xff00f0f0ff00f0f0,0xff00f300ff00f300,0xff00ff0000003300,0xff00ff0033003300,0xff00ffccff00ffcc,0xff00ffff00000000,0xffc0c0c0ffc0c0c0,0xffccff00ffccff00,0xfff0f0f0f0f0f0f0,0xfff0fff0fff0fff0,0xffff00ccffffcccc,0xffff0c0cffffcccc,0xffff0cccffff0ccc,0xffff0f0fffff0000,0xffff3300ffffff00,0xffff33ff22aa22aa,0xffffaaaaaaaaaaaa,0xffffc0f0ffffc0f0,0xffffcc00cc00cc00,0xffffeeaaaaaaaaaa,0xfffff000f000f000,0xfffff000ffffff00,0xfffff0ff00000000,0xfffff333aaaaa222,0xfffff3f300000000,0xfffff3f3aaaaa2a2,0xffffff00ff00ff00]]

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 5 15 s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_d_2 : List (List Nat) := rdLv WT 9 1 0x882
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 4369 65535 s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_d_2 : List (List Nat) := rdLv WT 9 1 0x18883
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 4369 65535 s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_d_2 : List (List Nat) := rdLv WT 9 1 0x18883
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 7957419012188434030
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (240,3,[0,1],false) := mkSlice (w := 4) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(240,3,[0,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 7 5 3 4681 32767 s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_d_3 : List (List Nat) := rdLv WT 9 1 0x18883
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxHeartbeats 0 in
theorem s3_n_3 : 1 = s3_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 772379121664133816
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (255,3,[0,2,1],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (8738,3,[2,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(255,3,[0,2,1],false),(8738,3,[2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 1023 6 10 1127000493261825 1152921504606846975 s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_d_3 : List (List Nat) := rdLv WT 9 2 0x4fcc82dd13f11a3b4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 0 0 0 0x0) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxHeartbeats 0 in
theorem s4_n_3 : 2 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := rdLv WT 9 3 0x231105bad4a23110a9f88c84
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (rdH 2 1 1 9 0 0 0x7d9336) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxHeartbeats 0 in
theorem s4_n_4 : 3 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := rdLv WT 9 1 0x118884
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 3) (nx := s4_x_4) (rdH 2 1 2 26 0 0 0x14c20000b) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxHeartbeats 0 in
theorem s4_n_5 : 1 = s4_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 3377751260921868000
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (17476,3,[2,3],false) := mkSlice (w := 2) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(17476,3,[2,3],false),(61680,3,[0,1,3],false),(65280,3,[0,1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 3 3 511 7 9 18049651735527937 (ofL [1152921504606846975,7]) s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_d_4 : List (List Nat) := rdLv WT 9 1 0x2368885
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 3 2 1 1 0 0 0xb) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxHeartbeats 0 in
theorem s5_n_4 : 1 = s5_d_4.length := by decide +kernel
def s5_d_5 : List (List Nat) := rdLv WT 9 1 0x118884
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 1) (nx := s5_x_4) (rdH 3 2 1 26 0 0 0x2e6b400000) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxHeartbeats 0 in
theorem s5_n_5 : 1 = s5_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 3382254929269763824
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (17476,3,[2,3],false) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (34952,3,[2,3],false) := mkSlice (w := 3) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(17476,3,[2,3],false),(65280,3,[0,1,2],false),(34952,3,[2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 255 8 8 72340172838076673 (ofL [1152921504606846975,15]) s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_d_4 : List (List Nat) := rdLv WT 9 3 0x8c4419ea236888511b084
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 3 2 1 6 0 0 0x35873) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxHeartbeats 0 in
theorem s6_n_4 : 3 = s6_d_4.length := by decide +kernel
def s6_d_5 : List (List Nat) := rdLv WT 9 1 0x118884
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 3) (nx := s6_x_4) (rdH 3 2 2 30 0 0 0x9682098000) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxHeartbeats 0 in
theorem s6_n_5 : 1 = s6_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 4462009415677787628
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (13107,3,[2,3,0],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (20560,3,[1,3],false) := mkSlice (w := 4) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (43520,3,[1,2],false) := mkSlice (w := 9) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(13107,3,[2,3,0],false),(20560,3,[1,3],false),(43520,3,[1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,6,7,8,10,11,12,13],[0,1,4,9,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 63 10 6 18300341342965825 1152921504606846975 s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_d_4 : List (List Nat) := rdLv WT 9 10 0x4d59888536888115446225e851188886545a220eb511a612214462221551188841d446208a81a88c9b90eb5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 3 2 1 6 0 0 0x1735cd73) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxHeartbeats 0 in
theorem s7_n_4 : 10 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := rdLv WT 9 7 0x46d110a2311022a88c4c21446220eb5118830a1446220682326e44
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 10) (nx := s7_x_4) (rdH 3 2 4 168 0 0 0x1730b23cd7acf9180b262c498c7cc34b3e1358c4c6963131a6b18988b1ac3a9a181632c6a6358c2c30b98c0b5318001600002634b18b) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxHeartbeats 0 in
theorem s7_n_5 : 7 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := rdLv WT 9 1 0x118884
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 7) (nx := s7_x_5) (rdH 3 2 3 26 0 0 0xb15352d260b9ab66b) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxHeartbeats 0 in
theorem s7_n_6 : 1 = s7_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 11023291240018516218
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (13107,3,[2,0,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (61440,3,[0,1],true) := mkSlice (w := 12) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(13107,3,[2,0,3],false),(61440,3,[0,1],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,5,6,7,11,12,15],[0,2,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 127 9 7 72624976668147841 (ofL [1152921504606846975,7]) s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_d_3 : List (List Nat) := rdLv WT 9 2 0x53191086994884
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 0 0 0 0x0) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxHeartbeats 0 in
theorem s8_n_3 : 2 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := rdLv WT 9 3 0x22222941188840d4464dc885
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (rdH 2 1 1 8 0 0 0xad) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxHeartbeats 0 in
theorem s8_n_4 : 3 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := rdLv WT 9 1 0x118884
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (rdH 2 1 2 28 0 0 0x42ca) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxHeartbeats 0 in
theorem s8_n_5 : 1 = s8_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 12153156699018538912
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (168430090,3,[1,3,4],false) := mkSlice (w := 1) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(13107,3,[0,3,2],false),(168430090,3,[1,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[5,7,8,9,10,11,13,15,19,21,23,27,29,31],[0,1,2,3,4,6,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 262143 14 18 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_d_5 : List (List Nat) := rdLv WT 9 1 0x118885
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 12 0 0 0x18b196) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxHeartbeats 0 in
theorem s9_n_5 : 1 = s9_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 9475810855007344580
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (13369548,3,[4,0,2],true) := mkSlice (w := 2) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (84215045,3,[3,1,4],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (43520,3,[1,2],true) := mkSlice (w := 9) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (4026593280,3,[4,0,1],true) := mkSlice (w := 12) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (2852126720,3,[1,2],true) := mkSlice (w := 25) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (4278255360,6,[4,0,1,2],true) := mkSlice (w := 8) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (65535,6,[1,2,3,0],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
def s10_Z : List SliceD := [(13369548,3,[4,0,2],true),(84215045,3,[3,1,4],false),(43520,3,[1,2],true),(4026593280,3,[4,0,1],true),(2852126720,3,[1,2],true),(4278255360,6,[4,0,1,2],true),(65535,6,[1,2,3,0],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_6
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(5,[(0,1,3)]),(5,[(0,2,3)]),(6,[]),(6,[(1,0,1)]),(6,[(2,0,1)]),(6,[(2,2,0)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,6,7,8,9,10,12,14,15,23,24,25,31],[0,1,3,4,5,11,13,16,17,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 12 12 524287 13 19 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_d_3 : List (List Nat) := rdLv WT 9 2 0x244c462504d790ab4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 12 4 1 0 0 0 0x0) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxHeartbeats 0 in
theorem s10_n_3 : 2 = s10_d_3.length := by decide +kernel
def s10_d_4 : List (List Nat) := rdLv WT 9 10 0x2b4c441daa48988c388aa4895a622144d7988850198d408aa031189429226215622a922228c855a9222311855244c4424455
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (rdH 12 4 1 6 0 0 0x7f513) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxHeartbeats 0 in
theorem s10_n_4 : 10 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := rdLv WT 9 21 0xc44bd022b027d311022b00c4430e22b00c4408be6015a6221402312375018830a04560188841d491311022a92223111e62444519888601888115696008c46350c031105588ac0114644156c4888c42ad406222315008c4430ac031108488ac4888c4425406222335
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 10) (nx := s10_x_4) (rdH 12 4 4 103 0 0 0x11c9a3762fc0c2c18d85803e0e2498b1262cb9346bc1a6c187c9a3068b81262d2601e0b04181c9a308980b013) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxHeartbeats 0 in
theorem s10_n_5 : 21 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := rdLv WT 9 10 0xc4408aa0118883ad8023111e6008a33110c0118830a1891118885008c442d2c0118882ad802311081b0046221096
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 21) (nx := s10_x_5) (rdH 12 4 5 352 0 0 0x99193068c193478377b63384f1f930617264648308980c58300b26460626160616260c4d8b03174d7c99191b131b0182c4c59323068c4c0360062c1cb57260c9883166cdc5d82c193232683161316033600b00001026516000bc01e0498b36016262c462c0268182c4c598b44982c262c4c588c593418b009a060b0604c0c4c188c1826058326160d093160c164c18262c462c9a0c584c02c4c) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxHeartbeats 0 in
theorem s10_n_6 : 10 = s10_d_6.length := by decide +kernel
def s10_d_7 : List (List Nat) := rdLv WT 9 1 0x118885
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 10) (nx := s10_x_6) (rdH 12 4 4 44 0 0 0x991930ac99193415aac3100924d) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_x_7 := toC16 s10_d_7
set_option maxHeartbeats 0 in
theorem s10_n_7 : 1 = s10_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 791221521153194952
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (858980352,3,[0,2,3],false) := mkSlice (w := 16) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (538976288,3,[3,4],false) := mkSlice (w := 5) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (1431655765,6,[2,1,3,4],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(858980352,3,[0,2,3],false),(3422604288,3,[0,2,4],false),(3855,3,[0,3,1],false),(538976288,3,[3,4],false),(1431655765,6,[2,1,3,4],false),(858993459,6,[0,2,3,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(0,0,3),(1,1,3)]),(4,[(1,1,3)]),(4,[(1,2,3)]),(4,[(2,2,3)]),(4,[(2,2,3),(1,1,3)]),(5,[]),(5,[(0,2,3)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,6,7,8,9,11,12,13,14,15,17,19,20,21,22,23,25,27],[0,1,2,4,5,10,16,18,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 12 12 16383 18 14 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_d_3 : List (List Nat) := rdLv WT 9 2 0x33135223a0662284bb4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 12 4 1 1 0 0 0x1b) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxHeartbeats 0 in
theorem s11_n_3 : 2 = s11_d_3.length := by decide +kernel
def s11_d_4 : List (List Nat) := rdLv WT 9 6 0x3312266428662320bb5008a12176a1988a1359433009a9328662284474
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (rdH 12 4 1 14 0 0 0x3b89bc9b24cd93) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxHeartbeats 0 in
theorem s11_n_4 : 6 = s11_d_4.length := by decide +kernel
def s11_d_5 : List (List Nat) := rdLv WT 9 18 0x8d2fa1408b88c85009133110c0118882ed8024e4c85009ab3214331191650cc412990a1980485b5433008874286623224a1988c23a1433008d16a804509896612c02284c46008a111c8a01143a228660114265
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 6) (nx := s11_x_4) (rdH 12 4 3 179 0 0 0x58013be77c0601300c4c1a5ae3613060b26062c261626360580c03606160c26062601898322606364cd926066d5838d930d81606360c365c98d824cd81c99b0130d84c6c4cd926436126364cd93) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxHeartbeats 0 in
theorem s11_n_5 : 18 = s11_d_5.length := by decide +kernel
def s11_d_6 : List (List Nat) := rdLv WT 9 10 0x1188824d80231116612c023110c0104a6221802311126008c23910c0118882dd8023688860cc02321402284c45
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 18) (nx := s11_x_5) (rdH 12 4 5 354 0 0 0xc584c1613160c4c6c59b0859b46362c18b061317c0e1938184c6c03368c6c061603166c19b098019b066d1bb1f16060b06015c996c59b266d262c6d19b098d81f8303685898306d19b060360c1b42c06e4c036930170da3260d89858260b09818b36262c1b466c586c13361604cd81301b4980786d19300d8301681a4d3606889336164d0001981cd8a4c00102010001b) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxHeartbeats 0 in
theorem s11_n_6 : 10 = s11_d_6.length := by decide +kernel
def s11_d_7 : List (List Nat) := rdLv WT 9 1 0x118885
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 10) (nx := s11_x_6) (rdH 12 4 4 44 0 0 0x55249b4214c0d8011901b) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
set_option maxHeartbeats 0 in
theorem s11_n_7 : 1 = s11_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 8 := lowSearch s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 768624048936235904
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (43690,3,[2,3,1],false) := mkSlice (w := 1) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (50529027,3,[0,3,4],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (251662080,3,[1,4,0],true) := mkSlice (w := 8) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (61680,3,[0,3,1],false) := mkSlice (w := 4) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (538976288,3,[3,4],false) := mkSlice (w := 5) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (2281736192,3,[2,4],false) := mkSlice (w := 11) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (4278255360,6,[4,2,1,0],true) := mkSlice (w := 8) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SliceProp true s12_R s12_T (2863311530,7,[1,4,2,3],false) := mkSlice (w := 1) s12_B s7_B s7_L (by decide +kernel)
def s12_Z : List SliceD := [(43690,3,[2,3,1],false),(50529027,3,[0,3,4],false),(251662080,3,[1,4,0],true),(61680,3,[0,3,1],false),(538976288,3,[3,4],false),(2281736192,3,[2,4],false),(4042322160,6,[0,1,3,4],false),(4278255360,6,[4,2,1,0],true),(2863311530,7,[1,4,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_8
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(6,[(1,1,3)]),(6,[(1,1,3),(0,0,4)]),(6,[(1,2,3)]),(6,[(2,2,3)]),(6,[(2,2,3),(1,1,3)]),(7,[]),(7,[(1,0,1)]),(7,[(2,0,1)]),(7,[(2,2,0)]),(8,[]),(8,[(0,1,2)]),(8,[(0,1,3)]),(8,[(0,2,3)]),(8,[(0,2,3),(2,2,1)]),(8,[(1,0,1)]),(8,[(1,0,1),(2,2,1)]),(8,[(2,0,1)]),(8,[(2,0,1),(2,3,1)]),(8,[(2,2,1)]),(8,[(2,2,1),(0,2,3)]),(8,[(2,2,1),(1,0,1)]),(8,[(2,3,1)]),(8,[(2,3,1),(0,2,3)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[7,8,9,12,13,15,17,19,21,23,25,27],[0,1,2,3,4,5,6,10,11,14,16,18,20,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 30 30 1048575 12 20 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_d_3 : List (List Nat) := rdLv WT 9 4 0x1f4afd21344206c812988111501a204454
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 30 5 1 0 0 0 0x0) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxHeartbeats 0 in
theorem s12_n_3 : 4 = s12_d_3.length := by decide +kernel
def s12_d_4 : List (List Nat) := rdLv WT 9 23 0x4434cab50072690e0a19828921d0a1980443902a00e48742003931828011891fa8061408a38a95e0d0c2851f74445947d094c811547d069022a8fa5788c85118840d9441298840a804239081500b44205402310222a8044206355008d34902a0110e420547d108e4205402312415
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 4) (nx := s12_x_3) (rdH 30 5 2 26 0 0 0x219182c15fee782cff236ef27543) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxHeartbeats 0 in
theorem s12_n_4 : 23 = s12_d_4.length := by decide +kernel
def s12_d_5_0 : List (List Nat) := rdLv WT 9 48 0x663e80443a1833008874498330088711d0c1980464176c1980da45983300b48930660119059b7033008c860cc023183260cc02308e60b00443a20a198039321402310c193004611c860b00463060a0119110a802532045125801c84a6221808998881158029ecc44300c4408a38b0025320458315e00e4c44315e0094c44315e0368886ad4023110c0118925a1814f88c4430344185166008830a07160cc0211c6143002530c2811581a185022a95e0118614308c4430766008c49150c01516622187d11888b30fa2094c4430fa0110e4430fa211c8851f40211c8861f402d110c3e8046408ac0118840a8fa0118840b0025311083b0046221e56
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_0 : LevelN true s12_T 5 s12_d_5_0 := levelStep_fast (nl := 23) (nx := s12_x_4) (rdH 30 5 5 197 0 0 0x58ecad0ec8cb6032b43230584b95805919ec0958464795808c00959182b01195846fe56232b2303b9592315b79195bf9195919d9599c82d7c02b7702cac8d572b6f4f0672382cac172309858ec4c0b0784616767e82d7cdd09a5ea924686892354308cad23) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_1 : List (List Nat) := rdLv WT 9 24 0x8c44402c00e425320496018888e4bb6008c443fec011904cd98086e888b3034445a4c6d11038d980231111eb0046221d96008c441a6dc008882adb86d11166008c480d402320bb8300da45a0dc008c88300393220f0b15e00e4c8830039322d060072129910600726222cc1980464350c1980443a0e56
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_1 : LevelN true s12_T 5 s12_d_5_1 := levelStep_fast (nl := 23) (nx := s12_x_4) (rdH 30 5 5 48 20 0 0x162b00616b7232b2003016019195859237b158f615ad9586d2b) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5 : List (List Nat) := (s12_d_5_0 ++ s12_d_5_1)
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := (LevelN_append s12_l_5_0 s12_l_5_1)
def s12_x_5 := toC16 s12_d_5
set_option maxHeartbeats 0 in
theorem s12_n_5 : 72 = s12_d_5.length := by decide +kernel
def s12_d_6_0 : List (List Nat) := rdLv WT 9 48 0x41299106008c8941802308e8830046d220c00e4c8828041c99106053664414023111683804129888838046420b06007262214020e4c44306601191660cc02094c860cc0242daa1980443a1433008c43a1833008c89306601184743066011b4860cc023182a0110e442804621c8860cc023111270cc02308e44386623220a198046441802310c15008c409d1670cc02304e86008c440f6c0094c4408ac0118881164e01184722045701b44408ac0119022c180234ba44315e0118886008c44bd0c0118830a2ce0104a620c2870084720c28600b441850c1980461850c011861408ac01188860d87d008c4430046221076
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_0 : LevelN true s12_T 6 s12_d_6_0 := levelStep_fast (nl := 72) (nx := s12_x_5) (rdH 30 5 7 1552 0 0 0xc1ec0c8c2c8c000c56cfbd8560361636160d858d8580c230b1b0023018234560b0006016760b5ec2c8c1623030b40c8c0b0230b2b00237b567c0000049c46f6000232f68adec0c00001195918f656232b0230f6118583d80004656237b001195918ac8d970159aef6064656467b8ac23056061180ac2341c0c8c56679ee001270237b00000008c47b85606001195918f6560462b04600056f6056062b2d95f00015886d4f02b031580c56f6560615818ac06c0c56000c460000002b00ec0012f000ac1daade0000002b058acecac6cac2ee76b782b046760600002b0b101b55c9f8db1b2b118365653c1b15d98586d019d8184601a2b0d89b80030588569d8d8056506c0008780001594340000002b2308e1604bc002b3b00002b0b0230b230b0ac2c23030ac0582b3b002c5616004616361623e08c6c56463616230b1b23cac8cac068b80000000560008c0005611895808c10f004ac8c2b011802b246810000000015bd9588c4ac0c0ac0d818ac0006118005604616002b059ae4087000c70ac8d0ac2d2b0995858d8162646561636065682c8d016560fe05800acbf0b0118582b40460656f60604602b1185646130ac8c02b0588c030ac8c0c0000ac8d0959185918592b3d815bd803b800ac8c260b0ac0c2d03015801189f1bc570b232b007446164391958189e07958191184c164789800fc3702cac2c04644d0b2305958fe2600178580ac2c008c56118ac8d1586c0c8cec0c01580231348c20984e15918010560995a0608c0c02345606023030ac0c02300e56a8232b4288463b0233b200a04626846560462260600023) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_1 : List (List Nat) := rdLv WT 9 31 0x1190d221802321a4459c02311162cdc023108d459c0231116155c0129888b30046220596008c8125402094c8125802094c44092e045c46428117104a6430046222d27009133110c011847222ce0118882ed80211c889300464132a0118474132c012726428049c98474300da222cc016888930046220716008da220717008c44166dc008c4437002368887008d35910c0118924a1802322d06
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_1 : LevelN true s12_T 6 s12_d_6_1 := levelStep_fast (nl := 72) (nx := s12_x_5) (rdH 30 5 7 755 58 0 0x16a62616462b0988c18f0595919591a9859230b85cac0d4c2c8c2d4dac6c8cac8cac8c65cac1b0000c02b1b1303098586c16361606230988c2c06462b231b11859ecac0c0000008cac0001180c1ec0c8c2c8c00035ec2b3fdec56467b85646000ac1b0300000001580301591958195818ac1b000383c2c1b232b1b0b1b132b2313030b001b3bc4cac8cac4626461b1301c3e569603130e7acea61354c4c0c56460588c2c8c56462620613000c230160622606000000465600008c061181305800180b2b05856062300560d8180000005616006058184c56064605800707a9a0777c0c56e3abea64f83ac2688d4c0c235315a260604c55c17a616460b1585818ac05d18581b98061600cdf731b25c0188c0c56064656160623032b1181856003416064626164696165616a7a985a584c0b2315911816564656359195918165646566fd47246a5a464ac8c2c0c16006130580602cac8c0c8cac0cac10191803098586c04602b00230b031581bdb8e0c31580c2c46178623c315b4ef6567b23) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6 : List (List Nat) := (s12_d_6_0 ++ s12_d_6_1)
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := (LevelN_append s12_l_6_0 s12_l_6_1)
def s12_x_6 := toC16 s12_d_6
set_option maxHeartbeats 0 in
theorem s12_n_6 : 79 = s12_d_6.length := by decide +kernel
def s12_d_7 : List (List Nat) := rdLv WT 9 15 0x11888b30041298886008c4449802308e4430046d110c0118884158023220a0118888306601190a19804622180231027430046220456008c4c21802311075b004620c286
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 79) (nx := s12_x_6) (rdH 30 5 7 1181 0 0 0x127b1a175381c1cf6330ea3a3e27c0ad4cac4700007182b093d8d48d4c8d4daf48d05646b8c564671927802c60d81863232364636cb8197f4fd172b0321c630ac0d48d51591819586c3f0930305646930323009305644c6c0fb8cc1371c2c6d771ee63858fe1300b000cb008c6d132b0b2b136bc2ccdf70b230b2b0b2b0b230bcb1b08d96226063ee33231b04c2c46068995819589b2e06668581ade167797e063b84c2c6606e165606a4616a561646060011623458191a2c0c460616431919918591898564626a950b118982b59c2ce72b0b1bc63130b198178595859185958591858004d88c9b234d85805606c0c13700000002b011801591b08c2bab000acbda491bd91a0017647565b95ea5ec008c95a0085b95e033918f6000000008c562823632b00000460b7bb2bc095a9d959493b15a080005588c000acccac8c092b246801425c00159d8ac1391c180400000012b03000400465624615800477600000004609592341100000f8000004202561180000ac004600560118ac462b118ac008c00000000158008c0ac0000000231588c00560002311341020880021119130ac0000000023) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
set_option maxHeartbeats 0 in
theorem s12_n_7 : 15 = s12_d_7.length := by decide +kernel
def s12_d_8 : List (List Nat) := rdLv WT 9 1 0x118885
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8 : LevelN true s12_T 8 s12_d_8 := levelStep_fast (nl := 15) (nx := s12_x_7) (rdH 30 5 4 44 0 0 0xb1a4998aaaa63519a000083) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_x_8 := toC16 s12_d_8
set_option maxHeartbeats 0 in
theorem s12_n_8 : 1 = s12_d_8.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 9 := lowSearch s12_B s12_l_8 (by decide +kernel)

def stop_T : Nat := 3746990546328661004
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,2,6),(3,5,13),(4,1,17),(5,12,44)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (43690,3,[3,1,2],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (868068828377776128,3,[0,5,3],false) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (983055,3,[0,1,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (93823560581120,3,[3,1,2],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (19140590478557252,3,[2,4,5],true) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (13835269164735971328,3,[0,5,4],false) := mkSlice (w := 14) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4629771060558954496,3,[3,4],false) := mkSlice (w := 38) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (13369548,3,[2,4,0],true) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (17293822573129236480,3,[0,5,1],false) := mkSlice (w := 28) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (251662080,3,[0,1,4],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (360293467747778560,3,[1,4],false) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (65280,3,[0,1,2],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (723401728212336640,4,[1,4,3],false) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (11574427651397386240,4,[3,4,1],false) := mkSlice (w := 37) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4294967295,6,[0,3,4,1,2],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6124988953138320640,6,[5,2,1,4],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (13889313184910721216,6,[0,5,3,4],false) := mkSlice (w := 6) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1080880403494997760,6,[0,5,1,4],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (6148914689804861440,7,[2,4,3,1],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (12297829379609722880,7,[2,4,3,1],false) := mkSlice (w := 33) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (14757395258967641292,8,[5,4,3,2,0],true) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18374966859414961920,8,[0,2,5,1,4],false) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (6148914691236517205,9,[5,2,3,1,4],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
def stop_Z : List SliceD := [(43690,3,[3,1,2],false),(868068828377776128,3,[0,5,3],false),(983055,3,[0,1,4],false),(93823560581120,3,[3,1,2],false),(19140590478557252,3,[2,4,5],true),(13835269164735971328,3,[0,5,4],false),(4629771060558954496,3,[3,4],false),(13369548,3,[2,4,0],true),(17293822573129236480,3,[0,5,1],false),(251662080,3,[0,1,4],false),(360293467747778560,3,[1,4],false),(65280,3,[0,1,2],false),(723401728212336640,4,[1,4,3],false),(11574427651397386240,4,[3,4,1],false),(4294967295,6,[0,3,4,1,2],false),(6124988953138320640,6,[5,2,1,4],false),(13889313184910721216,6,[0,5,3,4],false),(1080880403494997760,6,[0,5,1,4],false),(6148914689804861440,7,[2,4,3,1],false),(12297829379609722880,7,[2,4,3,1],false),(14757395258967641292,8,[5,4,3,2,0],true),(18374966859414961920,8,[0,2,5,1,4],false),(6148914691236517205,9,[5,2,3,1,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(12,[(0,0,2)]),(12,[(0,1,2)]),(13,[]),(13,[(0,0,2)]),(13,[(0,1,2)]),(14,[]),(15,[]),(15,[(1,1,3)]),(15,[(1,2,3)]),(15,[(2,2,3)]),(15,[(2,2,3),(1,1,3)]),(16,[]),(16,[(0,2,3)]),(16,[(2,2,3)]),(17,[]),(17,[(0,1,3)]),(17,[(0,2,3)]),(17,[(1,2,3)]),(17,[(2,2,3)]),(17,[(2,3,0)]),(17,[(2,3,2)]),(18,[]),(18,[(0,1,2)]),(18,[(0,1,3)]),(18,[(0,2,3)]),(18,[(0,2,3),(2,2,1)]),(18,[(0,2,3),(2,3,1)]),(18,[(1,0,1)]),(18,[(1,0,1),(2,2,1)]),(18,[(2,0,1)]),(18,[(2,0,1),(2,3,1)]),(18,[(2,2,1)]),(18,[(2,2,1),(0,2,3)]),(18,[(2,2,1),(1,0,1)]),(18,[(2,3,1)]),(18,[(2,3,1),(0,2,3)]),(18,[(2,3,1),(2,0,1)]),(19,[]),(19,[(0,1,2)]),(19,[(0,1,3)]),(19,[(0,2,3)]),(19,[(0,2,3),(1,0,1)]),(19,[(0,2,3),(2,3,1)]),(19,[(1,0,1)]),(19,[(1,0,1),(0,2,3)]),(19,[(1,0,1),(2,3,1)]),(19,[(2,0,1)]),(19,[(2,0,1),(0,2,3)]),(19,[(2,0,1),(2,2,1)]),(19,[(2,0,1),(2,3,1)]),(19,[(2,2,1)]),(19,[(2,2,1),(0,2,3)]),(19,[(2,2,1),(1,0,1)]),(19,[(2,3,1)]),(19,[(2,3,1),(0,2,3)]),(19,[(2,3,1),(1,0,1)]),(19,[(2,3,1),(2,0,1)]),(20,[]),(20,[(0,0,1)]),(20,[(0,0,1),(1,0,4)]),(20,[(0,0,1),(2,3,1)]),(20,[(0,0,2)]),(20,[(0,0,2),(1,0,4)]),(20,[(0,1,2)]),(20,[(1,0,4)]),(20,[(1,0,4),(0,0,1)]),(20,[(1,0,4),(0,0,2)]),(20,[(1,0,4),(1,1,2)]),(20,[(1,0,4),(2,1,2)]),(20,[(1,0,4),(2,3,1)]),(20,[(1,1,2)]),(20,[(1,1,2),(0,0,2)]),(20,[(1,1,2),(1,0,4)]),(20,[(2,0,1)]),(20,[(2,0,2)]),(20,[(2,1,2)]),(20,[(2,1,2),(1,0,4)]),(20,[(2,2,1)]),(20,[(2,3,1)]),(20,[(2,3,1),(0,0,1)]),(20,[(2,3,1),(0,0,2)]),(20,[(2,3,1),(1,0,4)]),(20,[(2,3,1),(2,0,5)]),(20,[(2,3,1),(2,1,2)]),(20,[(2,3,1),(2,4,0)]),(20,[(2,4,0)]),(20,[(2,4,0),(1,1,2)]),(20,[(2,4,0),(2,1,2)]),(20,[(2,4,0),(2,3,1)]),(21,[]),(21,[(0,2,3)]),(21,[(0,2,3),(1,0,2)]),(21,[(0,2,4)]),(21,[(0,2,4),(1,0,2)]),(21,[(0,2,4),(1,1,4)]),(21,[(0,3,4)]),(21,[(0,3,4),(1,1,4)]),(21,[(1,0,2)]),(21,[(1,0,2),(0,2,4)]),(21,[(1,0,2),(1,1,4)]),(21,[(1,0,2),(2,3,4)]),(21,[(1,1,4)]),(21,[(1,1,4),(0,2,4)]),(21,[(1,1,4),(0,2,5)]),(21,[(1,1,4),(1,0,2)]),(21,[(1,1,4),(2,5,0)]),(21,[(1,1,4),(2,5,2)]),(21,[(1,3,4)]),(21,[(1,3,4),(1,0,2)]),(21,[(2,2,3)]),(21,[(2,2,4)]),(21,[(2,2,4),(1,1,4)]),(21,[(2,3,4)]),(21,[(2,3,4),(1,0,2)]),(21,[(2,3,4),(1,1,4)]),(21,[(2,4,3)]),(22,[]),(22,[(0,1,2)]),(22,[(0,1,2),(0,2,4)]),(22,[(0,1,2),(1,1,4)]),(22,[(0,1,3)]),(22,[(0,1,4)]),(22,[(0,1,4),(1,1,4)]),(22,[(0,2,3)]),(22,[(0,2,3),(0,1,2)]),(22,[(0,2,3),(1,1,4)]),(22,[(0,2,3),(1,4,5)]),(22,[(0,2,3),(2,4,5)]),(22,[(0,2,4)]),(22,[(0,2,4),(1,1,4)]),(22,[(0,2,4),(1,1,5)]),(22,[(0,2,4),(2,1,5)]),(22,[(0,3,4)]),(22,[(0,3,4),(0,1,2)]),(22,[(0,3,4),(1,1,4)]),(22,[(0,3,4),(1,1,5)]),(22,[(0,3,4),(2,1,5)]),(22,[(1,1,4)]),(22,[(1,1,4),(0,0,5)]),(22,[(1,1,4),(0,2,5)]),(22,[(1,1,4),(2,5,2)]),(22,[(2,1,4)]),(22,[(2,1,4),(0,2,3)]),(22,[(2,1,4),(0,2,4)]),(22,[(2,1,4),(0,3,4)]),(22,[(2,1,4),(1,1,4)]),(22,[(2,1,4),(1,3,5)]),(22,[(2,1,4),(2,2,4)]),(22,[(2,1,4),(2,3,1)]),(22,[(2,1,4),(2,3,5)]),(22,[(2,1,4),(2,4,1)]),(22,[(2,2,1)]),(22,[(2,2,4)]),(22,[(2,2,4),(0,2,3)]),(22,[(2,2,4),(0,2,4)]),(22,[(2,2,4),(1,1,4)]),(22,[(2,2,4),(2,3,1)]),(22,[(2,3,1)]),(22,[(2,3,1),(0,1,2)]),(22,[(2,3,1),(0,2,3)]),(22,[(2,3,1),(0,2,4)]),(22,[(2,3,1),(0,3,4)]),(22,[(2,3,4)]),(22,[(2,3,4),(0,1,2)]),(22,[(2,3,4),(0,1,4)]),(22,[(2,3,4),(0,1,5)]),(22,[(2,3,4),(0,2,3)]),(22,[(2,3,4),(0,2,4)]),(22,[(2,3,4),(0,2,5)]),(22,[(2,3,4),(0,3,4)]),(22,[(2,3,4),(1,1,4)]),(22,[(2,3,4),(2,1,4)]),(22,[(2,3,4),(2,1,5)]),(22,[(2,3,4),(2,2,4)]),(22,[(2,3,4),(2,2,5)]),(22,[(2,4,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,10,11,13,15,17,19,21,23,25,27,29,31,34,35,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,60,61],[0,1,4,5,6,7,8,9,12,14,16,18,20,22,24,26,28,30,32,33,36,37,38,39,40,41,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 189 189 1073741823 34 30 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_d_3 : List (List Nat) := rdLv WT 9 13 0x3bb89d220021215794004241afa81b8083b20eee20f28e0f4412200442aee83bbb017a00441af681e983b8207a1184fe40f401df919c0c43b4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 189 8 1 1 0 0 0x53) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3 : 13 = stop_d_3.length := by decide +kernel
def stop_d_4_0 : List (List Nat) := rdLv WT 9 48 0x18e0107651ddc209104b706e20915825b883caa8777104950dc1410cea1b82820a5437008291955c1ed044573c3d004645707a008c8a1e8053311781e882622a9c1e84a450f4020988ac7704122b00149ae8c008292a5477704648287a1198905600d794143d1182d82a8777072450f423310275008854aeeac008852a547701b017a8eeea130ac12dd80bd543bbb105507a6c41402219abdab00220ccd50f4062076ace183b82b0461bd6150f401193ca1e80416f9541e8827f2b381184fe5507a0c7959c0077e5603437f959c0c42322b3818882d562b818e158188341daba6008cc45
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 13) (nx := stop_x_3) (rdH 189 8 4 70 0 0 0x11f85300614d1c01bf0a68018333f1f9fbf7e853019804c00cf8333e2edd5ebc8033e9d0667c7a5c78f2e83d0261c29870e1d) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := rdLv WT 9 31 0xc600865b42a831d18685570310ed0aae06380ad58032c6741dc04e988a3b80c41e5580454294600414a42ac0082958d437008854700442af2a1b8282215477708817ab04b713a450dc0220d1c01106bea86e011e645706e010d6ac004242a0021212e44ab014084855638010b2ea00848b3916ac004229906ae0f6810915c1e8053228eeea042456002120d18e004235a86e0211765
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 13) (nx := stop_x_3) (rdH 189 8 4 66 10 0 0x730e0cc0279e383300980660a6dc5f6ebf3a019cf0a69c0cd5d38014d0199f9f8014d019cf) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 79 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := rdLv WT 9 48 0x609603602f6600c43fce76656201188cc12dd426198e013027b31c01602f66380221ceca0f4062619803604f8331425bb10662b86c419801119156004433559c01881db3006d07706600461ae0cc01b441bd9823106f83300228cc37b3002260cd6608d81be0cc008c638aacc0d414b988cc0d40da988cc0d402318ecc008c456d94a1813b31198e0d682233035053262330351183b83283d0089e667001193ccce00416f998008f413f998ae0827f3315c063ccc0683bf2b00230dfe66281a137ccc0c4011e88cc570311119818805a0b598188046195981880461a598a0c41ac33031008c1db29d3008c4661ee008cc46
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 79) (nx := stop_x_4) (rdH 189 8 7 119 0 0 0x24f81349f111e1f8ee48de00060098000c4419a1bc3702683305e14d06614c5f15c4f0fd0462386e13a03707c471420dc0982e0cc04d0660bc0980cc0f0260cc404c2701e83e14c1740f081e0cd01d) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := rdLv WT 9 48 0x6e3680462306e0108262306e0a08926506e01052ac702820a598a004214ab1c0105232b31c0107446507a0a3cc46539e1e804465383d0088c1e8c601188dc0f68231183d050462331dca088c1e8023311781e8023311941e802131199c00a66232b81e84a62333820988aa0f4012988cce004131198021af2560046d852a1e8046205acc008292f64cc008854c9980218b256004d9988cc70883fc1943bb84483304b7046483283d118906670233120cab040231198011b72833382305b06600460b4e36600463bc2d6600c62c158a12dc1c919801072631d941e88c409d99c08cc409d98008cf1311980110a956004417c2f6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 79) (nx := stop_x_4) (rdH 189 8 7 195 22 0 0x14f03329e0a606651d0a604c06604c1980130664098f706641d274dd3f4bd1749c8fa7e87a7e883849c87925e1ce6387717c49d1f493a11f45c85302614c04d07004621ea14c09a6f83302983fc198013019840980ccd715c7702614c199ee14d06600c0330098ef0b64b84b33d00339cd723d1bc09853446f0660030019a00cc713d11c0985300062833) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := rdLv WT 9 48 0x7775044512dc1bd0446706e01104f66384424c2f66096e1102f6638022748c25b8370046460dc022116ac700441ab83700883fb30023cc8ac7004799198e0086b56380220d6ce05021212ecc00424225580a042422598e0042457d9c00845322cecc004229908b663802990b36639bd004246629c00853365383d0042466386300424663b940848cc7700299198ea042424d9825ba8109198e0042413d980084845ab1c008483fb383700464b331c0211766638042d6cce0dc6d0088cc70da00848cc700442959425b8370948ce0dc021048cc700211048cc12dc209158e00883cb31425b8824b06e0118827b06e0a08821b31c0a086760dc01198966
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 79) (nx := stop_x_4) (rdH 189 8 7 196 42 0 0x27e14c2580a667c5dc83c258a74fc29ade0cd27e0752f0a6b78066c38531ff06614c1033014c1970665fc29a1fc0cc14def066f3800602600d09604c1990029b1e00ceb800a68330a6066a0b60cd6fd42983335ed3a2e441d1070a60cd05b0660029a0cc29819809961c19a822eb7ade41c29880309600d0268380304b00614cb39400caba14c09833) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := rdLv WT 9 48 0x6004622b2cc008cc985ecc008c4575980274c43fd9825809d3119801188feb300219c430bd980118670bd981980461ad98030d765600c41aeccc01887f94acc008c8594acc01887f8f2cc12c0620f2cc01885b8f2cc008c858f2cc008c47dd980118c7125980454925600444864cc0089f905ecc00892295980110799330020a64aab3119008295600432c8e16558a01053266062010cb26600414c82f660044f85232b300227d21933014113e14b300222c726600460a42f66028228c29660045185232b3837053a223283700a932329c1b8046ab3aae0dc022306e011089563802215437050442259c0110972259c0a088f6b31c0a08856706f4110936
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 79) (nx := stop_x_4) (rdH 189 8 7 120 66 0 0x9b0381d800600a6ace0660130660138fc1988dc098198138dc066101306614c0ce3702614c09c6e0cd0260ce2f404c02980660299138330a6081980a60ef833029a2dc06642e75c273c29833) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := rdLv WT 9 48 0x318021221d7670c600848a8b28ae18c010919dca0a64433863004240ad94e3d4010918140848822d9400848342a9c00846b4329c020d1665096e220796500210a42b55178014cc4651ea0084c46570f5094c4618c02998869b280149ae85500414a0a96500d744a0ca008854152ca12dd8405ecae1b100ad9401106833595c3076883284640deb0b2b81184e8f32b8209fc15b2b80c782b6503461a3ccae003b479940d206ff3281a137c15b2b828a3caae06211910cae06220b50cae063842a831069047b2831118c34328310683b432b81888815b283106b015b300219c4354d98032c821ab05d0086756004d0902f6600463542f61dc023102f6600466642f6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 79) (nx := stop_x_4) (rdH 189 8 7 132 74 0 0x530e68530e60a60cc0a61ec0a60ac0cb80cc41b1ebf85359c04c0cd270130a69381980987f87b9be2dc9f1fc198de33847004e5f057378130de670bc05804c05804c00b02602c29cce13cce0f80ae67002e5f05c05737a81e97d0260ec19804e5706604c0198404e0f2be4f) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := rdLv WT 9 10 0x500cb19d0aa022a14a15401053276d9425b89d2219400848542a814084854329c00859743002114c882259400845320d0ca700214cc2b6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 79) (nx := stop_x_4) (rdH 189 8 7 38 79 0 0x4ae047e40e0a602c0ef80cc39b9e0cc39b8e14c3d80b6dc19883) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1 ++ stop_d_5_2 ++ stop_d_5_3 ++ stop_d_5_4 ++ stop_d_5_5)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) stop_l_5_2) stop_l_5_3) stop_l_5_4) stop_l_5_5)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 250 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := rdLv WT 9 48 0xc538201188ec5004623c6ec528601188ec0d4023114b7606ae3804623b035008c42c5d81a8282311d8a0d409d988ec506a01124ec538350088ec506a23620ec0d402311497606a011881db8282313c4bbb002313c27bb014113c21bb1410504623b0011989eb3b06d008c4f3b1401188df3b002104c4f3b1404f44623b014113d2760023d13ccc57002279d80105be933002d05be660282304fe76004119827f3b140104fe93b14016827f3b00230d3e66004609c69f3b140104e2ff9d8a008c1484eec50358f330023077e662802309be76062dd804623b0310504623b03100823311d8a0c402d11d81880460b598a0c4023052ec5062011827762831008d87600232b4c46628f7008c47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 250) (nx := stop_x_5) (rdH 189 8 8 348 0 0 0x1980980181980315e14c1990b60cc09aa29c83300614c01833225c85b00604c01a06c0984b02606600c19804c1982302616c04c298230130960cc009819814c1183302310e0660ee05f02305306611c0460cc14d20761fc3786707e00cc0260cd798033004c01981306604c258130660268033017c0980370660260cc0ee009853066a02614c0660260cc04c19813066009809c0cc02603301305302614c0330260cc04d06602f813c0980cc0f8130660260cc04c25833013066204c0cc802601703302310260cc298330060cc0982f06600c1981381305300614c19847017506e14c0f800cd4980cd7982005e04e02e06614c0985311033502981306600700980833006833) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := rdLv WT 9 48 0xc6fc023120ec008c8785b07600460b6072bb1c5008c483b1401182983b140105213c9d8008cda204eec57046204eec5004609cb97628023c4c47600441a64cc700441a59801188bab3002304e17b300119883db30141105f6600441a45f6628020a42717dd80a085b23300208c5b23300216c834b300230d306600c4c09ecc008d80bd980118873b31c0a08987629c0262cec57006261d80a08d883b140362d0762802c4a0ec53802c41d8a01b5883b075008d883b1400e4d883b006207766600440ee4cc700440ed98036881db30023077066004620decc70044c076ec008d80ee0ec008c4c0deec500da209aec508d81360ec008c4154b17629c0110557
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 250) (nx := stop_x_5) (rdH 189 8 8 555 26 0 0x6006600c0cc018198030260660a604c1999f0ee14c0985306632ea1bc0130a68330060cc000301300656c00c02600cc00c0980300cc12c0cc00341980b600c1980309604c02d811813025813006011813000030260018330060cc000604601300060660260a6000c04c61c001833004c000602640060260cc04c29813066000185b0018530060066000030330a60066000603300603300602d8030a60cc018330000c05b001800cc0995f27e08c04cb581300604604c99801330622ae02660c09803001da14f409803008c098535429d00306684bc339170268030660200690f06614c000c04c0060046001804c018198098000301300614c00c0202606600604c018066006066001a0cc00180cc01813033102621e08c2f8130460130330ff00260a6001805b4000c19800c0330060a64003002da40ae80060cc0980030530030a68330a612e37c19829900985302781306614c09a2dc01833) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := rdLv WT 9 48 0xc008c4315980110d1933002333a4605046212f0760046209f076028220870760ba0a089076004620ff07601b711890760023312d0760da0118907600420989076280220b3076028224a0ec0082324a0ec2540224a0ec500414ca0ec254023120ec70282241d8e00823241d8a708849c1d8a12dc2241d8008cda241d8a118838c1d8ae08c483b140118871bb140118ef23b0020b6506600460b6507638020b60cc008da0b60ec008c5ec1980118d1833002310f9660ea01124cc70ea0111875008c47a60ec008c481f2ec1d40224a0ec70ea01120ec00839310b1762802311fb7629c01072476004d89890760041c982d83b11d00839311d801182d80aaec47402310557
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 250) (nx := stop_x_5) (rdH 189 8 8 363 53 0 0x3302605b01306600985b000cc09801803302616c03302600300cc00980181300180cc00c02600180cc0180664fc2d81309606600c1980320f06641c1190700306600c29803033200614c018198018530030a600c098532f300606662c018333fe8018530060cca16c9b84b0666dcf790f02614c1985300653ae4bc02614ce7a00606614ce38003005b00606600d0330060a600cad8335260cc018000cc0180660b603300060cc01806600c03300690f066a14c000610b6000cd398034e601985b019800c00cc2d84b0260b612c09803008c09800301300656c02600c0260660060cc00604c01801985b0060960330260b606600c298030660d781300620cc0183300614c1980335e04c1980346ba830060cc6b84b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := rdLv WT 9 48 0xc70046209eec702822086e1b80411988cc050213119800845331198008c21311941b8046259d8e00466259d8e1b402311d41b80412988ec700420988ea0dc02249982b80449331d41124cc70282249d8a004249331c4a80446629c01052cc008c23902f762802224acc050462132ec00826d1198e0505a23b1c008f446629c00974476504620e2cc50046225aea0f40231195c0f402311d9c18c02311d9ca08c46670141188ece002331198ae0021311d8ae04a623315c004a623b14011889abb002205a2cb3002305a24b30020b42993300220cb2660046d924cc008c16852cc008c16932cce0046205aec008c16972cc00885ec9980310c55
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 250) (nx := stop_x_5) (rdH 189 8 8 828 67 0 0x14d09604c085306612c099019b070298198535ee0198530660530033026033001306601300330134de0cc09853004c198098008c09814c0980a6004c1980a6008cc1d7f8853006010a609604c5ee14c1980342581305302616d6380660bbc05300330a601738330a606600030130060cc00c019809806604c14c0660130198130030660214c1984b0265be019813066004c19809819804d6b833026019814c19800c053000cc0530100cc200a620cc0a60cd526033316001b00606c0030a604c298b1c04c2984be93c013008c14c25ac7006a3c0cc002981985358e03305375600668537560cc0060076000615394b8a1c24ae4abc8dcfb9a714711e2a729f4fe4ee99d0a600d06626f02600c4298130a609604c2584be01351e000ec42981309604d27803224009bc4be93c0a6e0c0537560f799f11710e14c8331013066085302614c20260a6706003b214c09a14c09bab0660000602981980260006026003013006019803019823029917804c19af300a604c19811f8098330260001814c00c02600cc0980308131df000cc02600683302600cc04c1980980cc0260198130198298098000c04c01800cd01306604ce78eb87f06602645c1980980660e783b00cc0030260060cc00310f8130018530118f2004006fc00006604c0b600c0033) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := rdLv WT 9 48 0x303325402249d80a08299330020a46593314010532385d8a0c4020a64ec050440a64ec0088148cb276028227e4cc008c4905eec050451924ec050460a598011829195980a08c40a5d801188148caea706e01109375096e0dc0223b83705044670282212ecc7004422598e05044225d8ea08849b304b75044663802209ecc700440bd98e050440bddc1b804119198e008845b31c01107f663802216acc702843a598e050212331c00845323314e004242cdd8a77001091d8e05041091d8e0046109198e008532331c010422991d4e0dc02259d8e00464b3314e00424b3b1c3680446538370082523b14e00421291d8e0084123314e008824b86e0a08c4670282310977
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 250) (nx := stop_x_5) (rdH 189 8 8 795 100 0 0x14c00c298130a6096102614cb7c81313fc52fa3e14c8bc0980532cf143c8fc04d06685302614c098535e614c09a0334098330060ce7f85320cc298130a609604c412c0980cc409a7780cd04b01306739c2981300298b7c01306604d39c0a62cf0130660bc4df0a604c1980130a6409a0cc01905301b90e940cd0a655f1de27b4f0bbc96e94e92e04878ef1bda3806604c54e4f80b703c12d25c0030530819800532038330298066029800c029a0cc120a6ffc8833200614c00674e09646700181300303300601094785302580a61cf8cdc8be09659c9730b60262e672e016caf8a585b0a60cc00b653c01998b0500cc00c55c033129e00662c0180a6037f6238330a60330a643768e0081980a60e3c199bb853033014c003041982005370e00c29883c2800c0cc2800c0cc05300cdb7805300cc00c0cc00c03304b06616c0a60033005b00660265201982dba776eb3f000cc04c0cc16defbaf2e3cb8767e006685341985b4419a409a75614c2daacfca3c2980300cc04c28d06614c59f819814dd58001980181300601980060cc00603305b0a60665cdbfb67066400c09840800c2d814c0181982d8036be0cc2d8801853001813000642d80304b40181b419b470a6eac19b3f0a6400c09800c2da200c2580182980b64801814c18faf717798b80330a612c04c01853) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := rdLv WT 9 48 0xc0504419c4376028266c4366028230cecc0504620ceec1741422cacc1741432c8cc17402209ecc050cb311982e804410d98011884985eec12c023102f760046216e17bb002274c4660046205eabbb002208617b3002310430bdd82e80440bd9819804620feec008c35ab0023106b6601b91188cc01883fd9980310b5b33002310a566004620f2cc004a6209ecc00826259980a0882cb300210482cb30141cc4466007310824660046209258bb1401190b125d8a008c47cdd8008cc6e9181411097933002209f2660660a0892760044905ecc05044905eec72c141124ec46402249980a089f249d81980411924ec00464b499836804493300210492662802209327
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 250) (nx := stop_x_5) (rdH 189 8 8 755 168 0 0x5cf0260cc0183307614c0985304b003b0130660260ec14c098014c61e627004c1980983b06771c0983b009819804c01980026066c5e026033000980cc0982d84b00980303b02612c02600c03b0260cc0980cc004c19e2f0026006604c00c198404c06604c006013419813233a40cc1198be4bf8336ef81341981341da28130a6115c09804600ee3831600602662c19a0ec56c14c04c00c1983b40ccc5800cc04c00c04c00cc04c00685c19dbf0005b700107c00053107b7e00c002d7905c014c41d006000a600c02600003026000614c0230000c2800536f60b66de029800c014c2a9ed5c83b0460660260068d4765e811a006023414c04c000301180180130003011800604c198026000c03b00060cc01300030a6011800c04c198026000614c04c00600980301980006013003029813010230060cc00c1980018014c08c000c09943009604c00c25813014c09604c2d8004cad8030660c5801809819d17aae2b60a60260060ceaf80306656c0180198030661013006604c00c198013a6e0cc0980cc412c8130673fc298000614c0180a600c14c04c018014c0018402600c026000614c04c801885e009801853) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := rdLv WT 9 48 0x506a23076883a835008d3391d4011251432802221816570c41450ca008984302ea118885fd940118885fdd401188df056ea027a23102b7570011911e757025223ccae0044f056eae00416a3cea00827f482b750023d04e8f3ab8209d1e65005a09fc15ba80209c5ff056ea008c1484e15bab80c23cca06b1e0ad940d208ff3280231868f3a81a0ed1e65004640dfe750348137cca008c26f82b7503428a3cca0c4011e8887570311110ca0c402d05a87506201186543a831008c34a1d4188358432831008c823dd41880460ed0ea0c402d102b750620118290add418804609c2b75062011b015ba8f700466221d47b80462056e0a08c425ddf705046212ef3bb0023119566004413c4366028219c436
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 250) (nx := stop_x_5) (rdH 189 8 8 418 198 0 0x97000c0cc0130002d80b21610c0cfe01600980b00980b009805804c15814c1d823d6fa5c43e7701607608c0582301300b33f8076005823005811eafd4f91c027a5c3fe6f0a60cf5b8130ee14c05680580980179fc09b5786f0002c29805a04c0a60cc02c04c02da5c0ac33f80b027a9c338066701605602c9a1c0980cf1f81306601301181305601369f0cbe056e570a64d1e00be04c11809833c9e04c19809a15c19802f4384f01301602b00b01580b4198531016013016004c00b02602f3b853c9e11c0568337802c14c058cce0ad91c1f805b93c1b817819827004cbf93c0582b001610f1f81f283340bac7e14c080381980306600c14c0984b03309608c0b608c09604612c00c02609604c0181d81309604c01807604c16c00a604c298258409853187e2701301d813) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := rdLv WT 9 48 0xa0085b3550ca12c06c202f753804c204f753802c202f753802220e7753804c582b7570062602b7500d8409f07500d8b402b7500589402b753802c402b7570d844194036b100add400e4d88056ea01b4823e0ea01b4430d0ea008a3318687500446450ca0088833595c01881da1d403683b441d401186b441d40368881bdd42311037c1d401146640deea00898419aea11b081be0ea01b441342b7500898b16865004d39aa86508d8136015ba839361026c1d46c204db41d42c204d941d40118c740aaea700441542b75382011888755721a804623a835036a6221d41a804631d0ea008c442b6ea0d6b3008c4753835a08887506a0112415ba9c1a80440add4a18046221d41a813b3110ea0d446c402b7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 250) (nx := stop_x_5) (rdH 189 8 8 155 215 0 0x30a602b36f97f0af92ae00ca7819b6bea70264fc0060a62ec0183638015ed725e0005a0cc2980af4f8330a60018198026127000608f80cc00620cc018336c7d2e04c8ba43c1985320fa3c7f8330a63dd1de0cc298030e71bfa1c19853000b000c2980ac1ae00631c5f8b705385306600c19801833) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := rdLv WT 9 48 0x570413110cae188812595c00826221f83180462056eae00213102b7570253102b657001298815ba802311350add47a8046232b87a8046238c60118894b2b81298894b0c60118869b2b81298869b280435d12650046d85286500414a0bd93a802220a993a8043151265004d99888750044166015ba8020a6500add4e11103fc1d42310718056eae04662220eae08c48056ea008c438c2b7500463bc815ba80236d1283ab82305a883a802305a838dd40118ef0b50ea018c544195c0e4c44329c0107240add401072631d0ea008c14c02b750041484f20add5c08cc409d0eae08c409c2b75004609cb90add4008cf13110ea008f13102b7500444152ca0082909c5f0add4015024433aa010b64432802a0c886
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 250) (nx := stop_x_5) (rdH 189 8 8 344 220 0 0x14c0260a66b6008c25f039823013002c04c02c03b00b01305304602c04c298136b693c1980980302600c2983300983371705302602985180231c3c05302628c00018530060cd4018530000c02c1cc10c0160ac00b053023016056802c158002c14d5380b056016029805811802c0a602c047bbc19853091c37f8330026016202602c06614c23f03345e04c14c19ef744e053006419803087c0660130a685ccad07833d8e7bc6d70130a600c06600c29a77cd8e75ce783338e00c1bf0033016013002c04c01601300b17635e033d6e19fd5e04c14ccb833018f00d803106600c0cc00c0cc04c00c00b000c0cc04c) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := rdLv WT 9 48 0x14e00a644166ea70021216615ba9cde8021221d4e004299a19c31802122194e18c010910ea772810910ea770029910ea770010902b753801091027bb81408c21221d400848822d94e0042440feea7008822ecea700882d6cea700212582b75386d0042443a9c0111052ba9c0084252056ea700211048875380222079753802209215ba9c0a0867438ae01124a7b2362b8044930ae0112415b2801092415b29c0a082943a801085285538020a46543a9c0105215b2802224a15b381408f4443a9c01074443a9c0097440add40118896856fc18c02998887e0c601188a8ba8bc18c02311d5c324c443706300466221f9408cc443701408cc4438c60084c4432b8014cc443f0253110a6b7063094c4432b86220a76
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 250) (nx := stop_x_5) (rdH 189 8 8 426 227 0 0x29bdf0660b7e1cf5c1987b0043056179e016eec8058158016a14fafbbf0661ec19853ece12dcdbb7033414dcdbaf033404c28d066e5c2d833053e9e02dad83d833415814c71e03305601620cc05306670e04c833006ddd0a66de16cd7c1987b6ae28c29b5b0a6cfc1987b5978bb0a604d878330c600cc0260000c04c0183300300660260066013003013066013e4e0cc014c09adf06618c05833016004c0db01604c0583301604c00584301604dc9cb5c0e60160cc098218130e60160cc09b7b859e0cc318198298833029b2b00330029b5b0c614dad83358e14c518198130a6027c1f8f83301300604c018a9c29881300604c05804c00b013005804c0580a604c14c31814c0266b600ec18c29809814c09b5b03618c04c02c04c05804c19813137814c0160ac00160014c0581301601300b004c002c04c043076013043026086076013) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := rdLv WT 9 48 0x14010ce810c2f75004619d017ba833008c35a1d4030d68b3280620d68b3b002311052ba806231e82ddd42580c440f2ea018882dc79750044444eca0113140b2ca008c63a04975004642d024ba802222256501152224ca00888914aea008881e64ea008824c82b7500414a24aaba9190082943280219512385d40105323842b7b0c020a5126502950a51265062010ca893a831008299056ea008294482f7500460a5017bb85700a5743236e00853230ae0111044b29c0110a8653814110a8753844412617ba84b708880bdd4e0089d221c570088822d9c0a088822dd4e008834328023cc886538023cc887538021ad0ca700441ad0ea004244112ca05021220897538010910afbb81408453221d40084532208b7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 250) (nx := stop_x_5) (rdH 189 8 8 369 241 0 0x5cf03bb8e0cd6fc00cb6e00a76bc19f2fb1f61c003002c003002eb780018198026567019804fe383302654fa8f4fc198098535c60260058202600b14dca5e0cc2983302614c0985365614d01301602601601301602602ca3e00ce8b8535c73bc19805803002c0180b003300302600c033000c19800c06600c00530030c600330a603305306600c0660a67af066053016dce095e00cc31853f4f23c198638cfb7e2ffb7419c5700000c03a78530f602c018198299d1c19b9b853056d9e087e00cc4180181980990bc03609604c0ce1380301b006053e7e107c00606e0b80b3cb829901c06601602b41980a60cc05bff0661ec19a7ee16c19a7b3f4f0160f60adf38330f60cd) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := rdLv WT 9 14 0xa011314086ca0088888d94010ce810d537500548910ca174023550ca019644086ca1740219d0ca009a12202f750046355017ba802333280bdd4011888565d4011993405eea008c442baea12c04e98887
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 250) (nx := stop_x_5) (rdH 189 8 8 88 249 0 0x6005800600b63706602614c1d801819809806c01853015800602662f00cc04fe783300260162026005989cc3f85c29e075ff0677dc09853bde0cfdbddf) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1 ++ stop_d_6_2 ++ stop_d_6_3 ++ stop_d_6_4 ++ stop_d_6_5 ++ stop_d_6_6 ++ stop_d_6_7 ++ stop_d_6_8 ++ stop_d_6_9 ++ stop_d_6_10 ++ stop_d_6_11)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5) stop_l_6_6) stop_l_6_7) stop_l_6_8) stop_l_6_9) stop_l_6_10) stop_l_6_11)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 542 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := rdLv WT 9 48 0x60ea0118907628020e4c47628020e4c48431401189015618a008c879210c50046240e586028231027760041198813bb1401102793b140118813ca18a7004409dd8a008da204f0c008c41a59801188138d2ec5004620f6ec5004417d98a0088138beec50046204e2fc314010b6466280216c813bb1401182783b01411898762806262cec50044c49d8a70044c3b140368987628023620ec008c40ed980118980edd8a008c4135d8a008c4c09b0c5004620aaec506a01188ec506a01189886280231051760282313cec00823313cec5004627ad0c500412989e86280227a4ec5005a279d801182df3314011827f3b14011b1e762802444c4762831008c47628022b4c4760282310617
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 542) (nx := stop_x_6) (rdH 189 8 10 2024 0 0 0x808c9d417b12b8034e600c0cc01a430fb82f600cc09825809819813003046409bf3004df9a06604c0183301306624c04c29819820260cc29833001d83300650f783300604d7e604c29a409bf3419a830b614d02606614c19a04c14c88330000c2d800060cc52e00d39801829d218006019800c4980181304b0a1c0980309bc1980197b0000c005b167800c11a7b00609f4b6000628f02600c0a60030a600614c49801829803099c198030a65ec018001b00606c003066000c298157800604c14c0195b003036066a9300cc12ebcc298130a6066006037801981b00060cc01b0060660b601980180066054e006a4c1980b60a600c199006823d06614c0985302614c198530068530024604c0181309600c1980181300681341980130095c0008724306604c918930060cc400498130065ec4983b0000c03fa43000302609613f81300612f83300312ba4300183302d800d4e600c19801823016c098802d83b05b03b00985b03302624c04c0cc04c00c14c00614c0cc0ec0cc09800400005300600179833006000014c198000a60006c0181b000c1980030a61000c098298035e600606c00d52603303baf30a604c0cc00c06f0000800331016c018000cc29800000000660006c0181b00301981b001800198400b600c298330060cc0006c0030805b000c0d800cc95813095809b5340237009843e40ec00983301325600604c01829e2013126001303b02616b01311782170760265ac079c04c01807604c99804c29802606604c01819809814c09853004c29820f5e604c002980ef80980304fc02614c0260cc002980033404c0cceac0cd75602070330a60003ae0db80660c384dc0181982980cc04c0cc404c0ff80ce06600980cc073c0cf80980198098298118312bf341830e3835e0cb84bc01819a4ec0cd05371606600c0a6e2c009589a184b0060cc00c09803409a0cc019a18813020002f92d8230264ac40930060cc024c09814c1192b013686409900460264ac00c09803047c004c08c0992b204c19802614c1181306602600060016d03600600aeb2c003126006066000c198130060a600c1982980301980302980303300614c09a06c01804c198130a604c19853066a0c119026fcc01341d81340cc09893013033013006a0c02614c0cc0ec09855a200c4198932a0264f2c298330a601306614c1985352ab06614c198532ab06604c1985302614c19aa00c04c001809800301303600301300060cc00c1989300180980305300603301d80320837c0679066076014e0660870260cc04c00330060cc08e0060cd01304b019803dc01be014c0660c7046019827c04c0cc0be04c001980306603f00600f0260cc00530118809a0cc0ed03302616c0cd07614c19802614c0190661014c016e03304b80053003066bcc0180053033014c01985301983b040a60ec1981da002bc023c0cc0ce04c0330a601b81980ec0003302612c0984b026010040010e002f800002f000004222090330132001f006614d00cc09833004c29833013066204c0cc22004c0660170260a6033029813066001b0060006604c14c0060330a600c00000033126480334298130a604c06652600cd79820801985342200cc098205302600330032009800006604c0660130660260cc013001980181300604c1980013019813) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := rdLv WT 9 48 0x31c0a088cc7004119198a700874b314e004246629c0104247629c0112cec538020948ea0dc02311982b80462331c0a08c476380208cc47628010988cc500410988ec53802312d0c53802094c48629c224998a7004493b0141184723b14e0084723b14011884cbb014118867bb01411b447600233688cc500253688ec53802d11d8a008c41c5d8ae004623b14011885cbb0023102db3b002094c40b5d801102d9330023102d93b1c01102d66004611c816bb002368816bb002310bd66004621a2cc05046241d8010466241d8a008c4b4218a0082531210c50044941d8a008c494218a7004483b1401184724218a008da2421801182d833075008c46
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 542) (nx := stop_x_6) (rdH 189 8 10 2606 108 0 0x101430065972a658f286803254d002866970b60cc68f337a2105b30f803000fbc19803283315380306616c1988dc10143006053028614c0ccee0c6473ab0a600c28c85303332f9061f0060003e706600c3ab0068530661d70060000004198298000006607560066e0c1983ab000000010b0e0010667060cdd5a989c0000000019a026004199d58330a60cc18fdd5989c0019a00d014dd580300003309730b65cc0b60262e6205b4018298032e608bc2d81994b416c0cc05b0660a6016c0cc30e1036000c09800c0b6801bab00614c001833080182980b603600c83300600060f0017bc00662e78532db8000b4e00000000000cc126000cc12600604c2580300059f0000000019913080660260cd0298066d4c1984b0bce0cc09825a5af00cc0065972c781300620cc018330b62a780019829840cc002985d70662e3800a624c1982996bc00cc006014ceac151c05306600c0000080033102614c4f7026002c380337060000000033026006610298130a604c00198930130298026066eac002600001988530268530264014c0cc29903600c2981310a604c2d94fc1985306600c0000cc0005300000066000530033000014c20660a61033002400a620cc0530260006608298198014d06614c0198003013000c098000c001300654c0990062af83300601981b000614c01b0060020cc01833014c018033040298094e066006026000066000a60cc0980cc013066013000cc00c0980302612c004c00cc0985302614c12c0984b0557054f01300a600604ca6e00c287941c00098003b066000557002a3800009fe0005300cc3cf0462cf00e780c7000298130a610130a614fc0260a609de4e7009833009801d813003308080530330a6800330a600c29bab0060001980801800a601b0f1c0180000a600c06600c29a06600c02405306624c82404014c19a1405338300a6eac05324f876e0cd1df8b1c22705f85301983b00a6024b80cc57e026006601db83b006000a616c098016c0ec02608c16c079c0760b606604c25802606607606604c498098198098001813000602600308098330060cc00c40ec1980306601300180980306600306624c00c0d803002a604c0181309600c03a72f306600c0984b06604ca9b0b123c0062af11dc0261df00602980181301980268a4c199102600c000cc004c73e0cc0b70265e6006601300019801300341981301980989301300000332a60000cc0b600c000e5c000002a70075c033000c00660098032a604c006026401806600180980300198130960260cc04c01981300640098e3c02bc0cc204c003301cf026000003302d803020001c3800000198931400019913000006604c2581309604c080006fe00000200cc4980006610484e4171f7a8bd8030330032f62570069cd21887cbd80197b006604c12c04c0cc0980182f64377e6166909c0cc81e3e77e63cf17b00604600cfcc9ec38e00d3d97b0532f604604c14c09893006327029a00c2981985310b621741985b06604c298130a60cc29833026506600181b5160420c58e9c01af300606600d79883d316066a932b60a656c6de00c69e0532b600c0cc0982981300303352614c39f42df06604c14c0cc29800106662c2280e5c006600c20701b3868e00033197829861c00cc5801819aa38f0ff8130a604c2983314298002f605b0060541980306616c19a5ed8990660060cc2570068330060cc38e00c06600c17b0198c7c16c61e2f700cc5de25700606644c1982f624c001819824c05ec09904980181309600c1980180260068134198013017b04980197b06600c0ec19813019813) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := rdLv WT 9 48 0x500462220d750046221ef751ee011888750053b9888750045698815b828231097660046209ecc05046209eec0504410d980a08c410dd82e828223305d0504623b0023102f6602823102f76004620fecc008c42d5980a08c4b3b00119896660da01188cc1b402312cec50046211aec050412988ec00841311980104a20988ec50025312cec5004416598a0082520b2ec5007311198a00e620948ec500462092ec050462136ec008233109b76280231ba476028224998010464933140112d2762802094927612a01124cc500414c998a008814c9d8a0089f93301411892762802213727612a01188cc500460a598a008c40a5d4e0dc022331c2b80446
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 542) (nx := stop_x_6) (rdH 189 8 10 2744 224 0 0xb0000600b0530660a600c0cc00b00603300060cc04c005804c0181980580980b0a60660a6002c2983300306600c0cc0583312600c0160ad01614c1985306602c09802c0980001692f00386301600c1980306602c1980030130018330a600c2983300160cc000c0530260330032009800000cc0188989300302612c0130033f381337b981c018126004c23383b0060008b83b026022600612c01813200c0980307600d002c66a612c0984b41b8130298130b67df1b3cbfe004c163117c1185b353049e043c1181302c604c8984b02612c19813093004c808c47e04cb18130a609604c01802624c05b243c467809801d81309600604c01813096000981d81981302a624c00a981300604c2580320930060a988ae0ec01911e09300ec0980a98132865f700624d17e0099483b053026005300302600c5f708bf0088702608383b05300302600c098330028132430660260cc00c09800654c098143117e24c09802864204c0181309600c824c0180089e0cc0190fe09301d8330260cc00c04c0cc0183300980cc09b530401306600604c00604c19880026000cc098017b241d80f9e73f3638ade41983b02f6014b921812383b00cc05ec898bd80cd023f03b033424c1d97b07617b01f1cd7e4a0ec1983b17b00181989300760065ec0197b06600c01d809819813003000215c0006a700014c4474018000298930a600c898000a0000213c001a7c00029825b000040000a624c298232c602d8130105e02d803b02616c00c09814c002607606604c00309b214c00c29905e00c2980181300679f191cb8e009803058c43704600c81e701ee08c09816302605341780306604c898532c604c01853009853008c0996312600060cc1260058c12600604c258030a60060098019e5c6372df8013058c824c21783b006007783b02608c05b02620bc005b01d8130b600604c1980984b001300ec09823016c1d80b60ec16c039c0ec0cc2d8030660760cc4981d8330a60ec0181303300614c0cc0260000c837013000060cc00624c0260030209c40b809803b06600c008d882f35309623624c018298032c624c0985300302600cf1e04cc3e5af0066a6155c09812604c0182362138230060230264126037c11813000604c001905e04c00614c01902600c198006103e203c04c0023002000600ec00c026000020000005309ae107c1d80300000a60cc0005300060260030014c200614c003b009801809833004c0020003305300066075600604c298030000000198130018098006026001804c0018330801814c09800ec1980304641dbf300ec78730bbf31099e07600603b03344980304603304600606614c098198130a606614c0000c0b600604c0060660000602609600ca1803300001833003003300061fbc0980302980019430006604c198404c0180983300005300006604c08015302600c0984b10133c7803054c417401951578098258130a600604c5972c78a1a04c0eee7571d1d0003cf8003c7800a6207a00c003be014ca180000014c0982014c0185302614c09814c809829800b60660130b60014c001809800c0053080185301301b006419804c01804dc180300a600060a980000005325f84074018002bf800000400000029a04d79a8b5c0000aee0029a930200014c98e04c1ffaf316b80005325f80340cd798030005306605317983305306600080000a604c00005e60005306600a6a4c0a604c00a600604c018b2e58f001026067a0a600604c0660072f38f813243066026001b00606c0180005300cc00c0cc14c19959c01814c001819824c00000002bf8000a60930061fb8330060000100000000aee000029a04c0cc04e06f0053066a4c08014c19800a6095e05be0cc0de0530260335e60001989320330060053019814c50c0000037f85a70006b7000264f4c5e00000000000b3e0cc0182860000330cbe02d80300000033) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := rdLv WT 9 48 0x14a08046221d4a08282311100a08233111e8500233111eb4286d008c447a1401188d479d401188881dd4010826223d0a027a23110ea0504447a50a0047a223cea004ba223ceae0044479d40105a8f49d401682d479d40a08c13a3d0a00823304e8f4280209d1e93a802d04e8f3a802320bff3a80230d28f3a802304e34a3d0a008c81efcea008c138a28f4280209d02ff9d401182909d0ea01b08f59d40d611e650046411fe7500460ed1e750046409be7500461451e75004d291127500462220575004889112750048898815ba8316ec0231110a0c4141188885062010466222140150a6221d418805a221d41880460b50ea0c402305287506201182743a831008d843a831008c40add4008cad3110ea004a5698887
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 542) (nx := stop_x_6) (rdH 189 8 10 1428 295 0 0xcc01802c14c058530260cc29800581980b00330a60058098006600c0cc0180b06601307f8330f602c1d83d81309601604c1ee0cc118130b602c1980983bc1987b00b0060cc0583300b04602c04c02c04c1073805809801614c02c16c00b04600b02602c16c018198018298018298130a60cc00058330030230160cc04c1be0cc3d81309600c1980b00303300600b0060cc058530260160cc2980b0a601180b0130058330a60cc29805809805a0d70060cc018330130678330c601600c1980b00cc1d814c145e04602650389bf023053018e0cc0464cb819808c1982983b04602c118a27002c19823016026016267c00ec02c118000b03b00b05680b03301608c405823285c04ff80b09df056417e0098f01605600b019804c05b800335b6053019802600cc04b013401984df81300cc2980af009870660260cc0160cc0580a706622c1980b281c02609f06622c026016026825c002c2980b010c05833016021a0805833016026005a67c098104780005853000b00260160260002c14c0983301300b066004c010e06602612ee06602614c0980b01303301603f8331160cc09833016026005801300b01300000b02610c1580b0430260cc05809805809a07700b1d60002c29800b0c30000b05302600b05302614c02c30c005a06f0c601614c02c04c058004c00b026002c6d802c0cc09800583301604c036c80b273c26fc09a6bc15805a67c09818604c40670358058004604c030c96f00b1b630c0582982b13602c0980b05602c11804c158130562004c80259c02b05302612c098331040098017c0cc04c95f033023029813016010c20ac05a057004c1981580b06614c0ac043001580431004c158001304300b0230130a604c058000605300b006002980306300300005801808602c08c02600c0cc00c14c00614c0cc14c0cc09833003066000604c14c002c000c033002c00cc09829800c06614c01800198000181980301606604c97f0278330f600c0cc018330160cc0992ee0470661ec298098298030a600c298334cb853257c07e0cc3d80580303300600218058330a601306614c198530660130060cc01833021a02c29800805833130e02c14c002c4b7843016255c06e00cd6d80cd6d8204bf92ee4af800bc0330160a604c02c2980b0a604c05853016186002c61810c4002c10c02d29e0270c60160660002c61810c02d066005821805a51c03e22c00008630c1142182b010c02c7984349f805c00cc298130a604c199958033656080198534220000cc09814c004d26e03300983302981180078130460260cc02602c09800583302600b0098016013) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := rdLv WT 9 48 0x2802361026c214011888154b1850044448557538022205575004620aa15bb14011888156140118883b45585003931102aba802311a8155d4e0089840ab0a11888134557500462204d156141a80462214b8506ae38046222141a8046220b18506a0a08c44428350088893a9c1a804443a835008c4445f0a0d4023102b762835008c4442835008c444570a0d402311076c283531308b3a8350089844a141a88d8441d41a8046221498506a011881da2141a88c440aaea018828a2cea008828a24ea700441450ea01b441450ea008c28a20ea018828a07b7500441450b9ba8026b4828a1d40118514092ea008c41442b753802260514428023605144214231051409aea0d44620a287506a0118828a2140118d9479d4011888825d4011888f09f0a05044478438
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 542) (nx := stop_x_6) (rdH 189 8 10 823 328 0 0x902b00630c3ec2180304618f02610c05843405aafc04c00b0060a601602600b0a60060000b056573861c02c018198008600b0660060cc09a00c0cc018ab00985303302301304600c1980306610c08d03301600c0cc00c1980b0862ac02c04c02c19813000580980b01300583300b02b01632c2d803013005601181352782b02602c0982b046016086a470160cc2ce00d5182b0b600b06602c15857c55a15702682b0160ad2aaf0160ac29e2ad0060a600c02c2980b0a6013000b55384fc0185300614c0002c01819803020058005602a7c26e01600c198030330060cc01833006aac01819804c298330a601306614c19853506614c198c6d558ab0060cc018330ab01620cc01915600c1980306602c0181180b05601600980b02602c0260002c08600c04c0a7f02b00b425e010c15849c01aa30b600c0980340d80b05611f1568098330160260002c000c05800c00b06600c058000180b00610c00030202606c01813006196006dac0182b0430003465800c0580308600181b0018330404cf805800980b002602c0cc04c05804c00300b000c058003010c298030860016000602c00600583300602c000180460000c013066026001809801809800301300614c0981180000c04c0060260003013066046001809801809893003033000c04c01829803019808c000c1980ad01610c058030860ac058fb08600c15804c008c0001833006105600460130060260ac10d0160ac0581980b01300b01300b00cc00c00b0a600c29800b000cc01800b0530260001981308783301612c0cc02c02610706618c02c01833016033) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := rdLv WT 9 48 0x2802311073baab7008c443a80623708b3a804c22d275380226101fc29c0a08984429c0261167570062610ea05046c2210a01b08b41d401611283a9c0161107500dac220ea1d40236110850039361107500c4411f6750044411f27538022208f7500da2208f750046411f07500462186875386011888750046c208f842802313061a214e1804626110a01881da2cea00881da24ea700440ed0ea01b440ed0ea008c1da20ea008c440deea724023110ea70044c0768850046c0768842802313081be14e4804626110a01888136cea008881364ea70044409aea01b44409aea008c81360ea008c41342b75004462d026ba80269c88135d46261026d9d4031308136d0a00898409b28508d8409b07
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 542) (nx := stop_x_6) (rdH 189 8 10 1366 352 0 0xbdf047e04c1180303300300b0098530330230260cc00c1980303300602c1980b00004c158330a60cc02600c1980306600580026002c02601600302600b00980058030c30260001600c0581b00606c0183336614dada415803557905600c46e0ccd98001600601600c1580b00608688bc0002c0181982b005809800b0db005d380b09df02d9c0ac14be02c015a22700b43ec21801887c59a1b06600c02c00caff110b801600c186002c01826c001600657b843006016883c00043006053000860ac05bfb0160ac00c10c0181580300b440e0008600c36c1584304171eb5f0160ac01610ff830c000582982b0160030fb8b343600c058384301643de00867d60060ec006026000c0ec00300130030530000180053003063000c002982b00604c01805600c01580060560060330006000cc00c1ec00c1981305604c0b8f273c0ac00265c38015804c02005b001805600c0d8005b44e3a000602c01814c00c14c0180cc0185308600c0660000018530160cc01800160cc00030562cd0d80ac0582b0260ac2182301605600602c1980180b000c04c006004603ce000c02600c0cc04c000180980300ef8029863000c0029a00c14c1980302600c0cc00c0cc003419803019800180cc0181d7000cc3d8030330260cc8132d7c11a6fc098230169e026006602614c073c0982301300b680018330071c00193b00cc018299000b69136e81bf0000c198130060a600c198298030198030298030330000030a60cc2980301600c1985300614c19800058000640cc29836e0ccd980353facbc218331f610c35e2cd0d814c81a702602c0982b0a608c098030160cc02c04c15810c0180580301600c000b0000c4d80b0060016d8c0180b00604c006c0c0000c618130060a60060a600c02c0006042d4ce00c8581b00182b00605600c015803056000c0d80303329bc15800c1982b00301600c198db05600c0cc00183300135e0016b270cf802602c0cc00ac29815808600180580018c3086000c02b4c600c218016d006134ec8c000c198130060a600c198298030198030298030330000181300182b001802b00182984098030530030a60ac018058030a60cc15800182b00180ac01802b0000c19805600c19853105600c0cc00183302604601301582300b0130060560260ad5fe08c0580301634c4d80b006d8caf7009829843016a570432e020ac0182b023) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := rdLv WT 9 48 0x14011069449d4e008834a1d40118885d5d4011027442eea008c13a02f75002331103dba801298881edd4011103dc9d4e008881edd4011883d856ec500462207b85004409d0b9ba802304e8125d4011102f87eea0504440beea00882f856ca008882fc5f7500441a502fba8022207b17dd401105140beea0082909d02fba80216c880fdd40a085b221d4010b6443f2ea0082316c88750042d91049ba80216c88b3a84b0085b221d40104a2d910ea0085b2056ca0085b220bf750042d906943a80216c881edd4010b6443e2ea0542216c88750042d905143a802304e8265d40104e8941d4e00827441d4011905fc1d4011869441d4011903dc1d40104e817e0ea0085b09d10750046249a875004624a687500c4c204f750046c202f7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 542) (nx := stop_x_6) (rdH 189 8 10 1637 382 0 0x18098298032b6055e0030a600c29863000c0260cc04c0d80302600c0cc12c0cc00341980b605600c19803054e001987b0030016c08c029f02608c01819801829800c298198118198130660060cc00b000c0160a600c058001853002c0185300614c1980580003026014b800601980180cc0001811804c1478018009800c0cc04c14c00001800b003002c00c19803005801800b009803053003053003001614c00c00001600601600c15800160b601600c0cc0058330016006002c19801833002d811804c01819801829800c298198118198098230018330060cc2d808c2d81980b0060660060cc00b000c0160a600c058001853002c0185300614c19805800300b000c098000182303300306600c1180018016006014c00b00614c00c18c01800b00018014c00d7180b0060a1c0530060c600c14c05800c05306600c0000a600c0cac19803000298330000000029802c000305301305300b05300614c00c18c0180002c000c04c14c01ae3027f00185300614c318003013066026006002c02600c14c00c14c00c0058530030000b0a60000602c018fb000060c0701300160a604c0160a604c02d13b86300b0a60163ac05830c02c198002c000d80303600c001980183d80300005b05603600606614c0180004de006600c1ec0180cc15800614c056000060003300307b00030330560001819853000099c00cc0183d80060ac00c2980ac0006105600c0cc2ffc1580301980003056000582d803033005803000160cc00c198030330160cd00600b000c02c0182b00000b05b0f602c018330060cc0583300182b000c004306614c10c1980306600c1984306600060002d803006614c00000000000198000058001b00606c018003300307b000c06600c066016c0ac0185306600c1980304be00661ec0018000160b600c0cc00b003000160cc00c198018530158000c220ac000c0cc01802c00060000160b600c198030660030658086000602c0185319600c2180000c01600c298003000b00306601600600b001830c00b0a60001600c05801adb001600300b00660160001b000058016c0257000c0066002d80030001600600b00180058530002c00c01600c05800c019805803601603602600c0cc00c02c018058530330230000d80580d809803033003033002614c0cc14c0cc02600c198030135f7af1c11809800c08c093c0982300b00981981300606612f9c04c006013048e30610c01d80980305303b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := rdLv WT 9 48 0x538020b510750046d05a8842802320bd83a802320d183a80231107cba8750088893a9c3a8044438ea01046622210a008c4440f9850ea0111128429c3a8044442075008c16a20ea0088891f6ea7004441f6ea00a873110ea008c6ca20ea00839311058c2801c9888b3a8020e48893a9c01072443a801c9b4443a8020e4c40add8a0083931110a00839311076c28026c4c4442140107260b510847540107262221401182d440558475401188815614df804622210a008c46a20ea008c8785a8842802305a881cb0a71402311108500460a51075004409d021ba802204e8165d401182742d6ea0082909d12750023368813a21423102740e2eae08c409d0ea008c13a0b97500462220b75004789888750044417f2753802220bf750046249e87
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 542) (nx := stop_x_6) (rdH 189 8 10 1149 389 0 0xcc0181982d80cc0018330060e5c033001800cc01806600d5af8e3c19a8530070e006085b000668ec01a3b02d81bf8198016c00cc02d837702608c01819801805800c298198118198130660060cc0006004c298032b600656c2981b7800c298030a618c00c004c00c0260cc00603300181300600cc0181982d82b00609600367000cc3d80303301600c84c2980b0d5c0982d80b0a606602c00634f3168ac058030a60031a383344602c01833002d800d0980060066001801600301305300b00614c00c18c0180001600c058018058030010c0ac02c0183300307b000601600c0cc01800860160cc2983300460cc02600c19803066016006002c03600c00160060cc02c67e04c21813043013086c67046003026002c0260058330260002c01829803002181301610c29804c0185300614c00004305602dfd80b05600c0cc01808605606608600c02c32c1984306600d8de32f0430060cc01833013002c0261002c198130002c01316600c0cc018530330404c19853066008c198098230060cc0183308604c21819804600c198030130860cc2983301308600632706684c2983300631f63384302610c0cc018430668c5c61eaef0060cd4d803066aef18384b00b0018bfc19a1301600602c1980005b00b026000b06602c2f706617785300606600c0cc0062e706684c29803019808602c00c02c04300b45be04c14c01604c14c0161860058030a60cc01614c18c005800600b05300602c000c29801600c298030a60cc0016001802c14c0180b00030a60058030a600c2983300b000600b00614c0018005801853000582981300582981300b45ae18c02c2980b0eb0160c300b62781b50385302614c1985361b8b3c02c00c058030016000606600c298198030400ac04ff8016026005a97c0980b0a6022c7002c04c02c04c115f8001614c02c0003005829833053006066005800605680580303300600b0330a602c2983302601602b00b0a60cc000168adc018330060cc01600018298098298058298030a60060c600c000000b006002c00300b003019803003600c0d80300660060f60001b00b01b0130060660060160030a60660460660130060cc01833) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := rdLv WT 9 48 0xae00462056eae00462252eae004621a6ea008c42e42b750053c9888755560118887500440b502cba802305a8125d40105a14a24ea008832a24ea008db2224ea008c1685287500460b504cbab80118816a21401182d4172ea008882f64ea018862a1940118862a1d40151a6221d4e68044449d40111068c9d401199d221d5578046221d401188813e10a0088810e0ea0504440870850ba0a088884028208cc4442140118881fe10a036e2311108500233111684286d008c44421401082622210a008881660ea0504444a10a00823222508512a0111128428020a51283a895008c444214e0504444214e0082322210a00466d11108508c440e307570462220ea008c441c6ea008c77910ea0082d44a0ea008c16a2508
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 542) (nx := stop_x_6) (rdH 189 8 10 1418 403 0 0x14c198932000a60cd0a029851805314605332bc19acb76238535e7a87c28000c614c02d00602c018c0580300b0f6056202c15802c3d80b03180b005600016014c0582b0214c058002983301608c40580a60cc05814c05802b0000b03180b014c1980982361f8098033006657823006000a600198001813006053000c1985300614c198002c198000606600c02c2980b06604c002c0ec058330a60cc29800b007600c1980306600c14c0580006004d7014c018318030530330026000c04c006026099e000c0cc11806600c06608c67f80580130160a602c19adb00131c0530260c604c14c1980d070260a60cc09800018012fc0530060c6001804c0180a600601600c14c204c327c1980a6025b80033009801a0cc01306602603300b000986180980580330260330012bc0530260c604c14c000c0a6094e000c019814c019804c19813647992ea1706600c19804c15ad9c93e00c14c3181300cc02604970330191e0ec0a6033016013003066048f00182986778130060530030a6000984e4008018fe00066005b006000487000000cc00b60260cc0130b6000660060a600c0008fe00066000060cc00c0330a600c003300000185301614c0180b006002c000c298001605b03302611dc02980180580180019800260030033004c14c01829803019800c066006008de0003300602c0cc0030a6013000b000198630160066bc722f85b01604c258330a60cc05801802c0187d8c5801600c14c01604c14c05801853003002c29801915cc5a2b03301600644f06688c1980b213333c88e0cc058335ab80b0465ab90fc00c86e0cc0185300614c00c85e0cd098030160cc02c19801909c19a13400c02c043483e00580305300581305301600614c00c00b0a60064173168ac0cc00c81e62d158030a600c14c0064073168ac01829800c02c11ff810c01604c14c01604c14c02c01829802c298318016b6c00b0031fb83342601998b0031f78334460cdfda02c00c7ce0cd1180306600c14c01b2fc19ad7c79e04c298130a60cc29801815a3c700b0330098002c20192e02e9c158477e01604c0583301606663b813001614c0323c02c0ad1db89300602c06600583302602c14c000b0330160c600c00b00606600606614c1982980160cc29864380580ac00168ebc018330060cc00b6074e00181990060a656c0cc018298032b60cd6d8331cf8030033) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := rdLv WT 9 48 0x500213111675386d008c4440ae0104a6221d4e0084131110e05046f910e2b8044449942b8044449d4e11101fc9d4ea088893a9c0a088894280109112653895008887538020a50ca008c2391017c2802221256538022216f75028231104cc2802310990add40324da221d4011a6d221d55d8046221c1408cda221d403688829dd40104da221d401cc25d110ea00421298887500da22049753814168888538011e8887538012e888753802221717508c440e21fbaa82311038ba802310710add4e008881c5d40118896a1f8011888535c63008c4437063008c443ab831804622215c118880fdd5ca08c443ab80a08c4442b8008cc443ab80084c443ab812988865700129888750046226a87
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 542) (nx := stop_x_6) (rdH 189 8 10 1930 429 0 0x604c00b013005802606602c0036c02c0cc00118298030a606609604c0580306602c198030265bf00614c1987b0018130003016000c0e300602c1980306603b06600060cc0d82581305302616dbee0cc0583316bc0181b0661ec0a602c0181980580300b0001806600b0003386003019803004c00c02c0181980b006002c2180b02648000c19803006600c06604c018330071830c02c1980180b00183300060000a600c00cc058032167c029803063000c198026006019829833014c00b009805813016000a602c00cc0583183300581980b006013016003301605303301300b0a6013066004c02cb801981306302600cc058030009806c0180b05306612c09963c0181b06618c05803389c1980b06602c00981b602c0981980b026002c2180b026458703d80583302608600cc02602c1981b602dc9813016e1f18636c06180a603300300a606600300a60019803033005300afe006600c1ec018066030c1980b100298118636c2185308602c2982180b06602d5b60030c02c0db22bb81980c306618c02c14c10c1986300b06662cade033000301b00300b006000619159c000606c0181b00602c0181b00606c058030530160cc010c00580180d800c14c0cc00606c00c06600c00d80303600c01980183d8018330160cc00cabe0cc31806614c19800602600066000a6001980b009801601306600c371c02c1980306604c002c00980580014c00160cc02600c19803002c1989301300014c1980ac09805306600980015800a6037fc06dbb6bc001303b00986302614c04c0d81301b0e10c04c0ec00982981980ec0098531bee035fdade013066013008c155c0982301300b013056004dc984300260cc011804c1b602c0098021804c1b604c058330260cc008c0260230660d77002c04c02c03b01305306608c02c0cc04c29b7fc2582b6fb80b0036b600c0582b00654f06618c0cc8014c0cc29b7dc1580660a6e4c00151c066053033008685304302b002dc980160cc218129f80582b0060a601580181580180cc0018003300307b00006013002c0006002980ec14dc00180a606600180298cc7006000298030198030a6de70330000c1980b001800b00602c006016001853001600c0583301606600183300b000c0ac02c018198018198530660a602c29819853129780306600c00a60cc0ac6cb80b014c1980b02980b00560002c18c0585300b06602c1989301600053001802600601600c093038c05ba301600980ec0580300580302b01604c00b024c00060ac018130060ac0180b00602c0180a60098369c0568d8f01604c016e8c00b05638c05802b001a5e02c018d1f01614d4018530160cc013056dbf0260adb3e04c0180b05604dace5170060a618c1980b004c00b013005804c02c0980b06602c204c0005814c04c02c2986db812c35fc04c02cd6c0a6000ec143c0c614c04c0d80301614db5e04c25813056d6f00604dad80b0565070060a618c11201b3e35fdade053726029b930cbf6278535b3a8bc13fc0c600a602c0cc0583340980b01300b056800db00b06602c1b602c01580005b57c9ee1ec0587b00b06602c1980b42980b484098298430098058e4c0db016e4c0980ec05813002c823016a5f026513836c6ab89de349c39805b45c02302602c0ac011802c2980b026043429821815802c1b6016e4c02180353c9ce0161cc02c11800580303300600b033053026016066002da8e4df0060cc01853) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := rdLv WT 9 48 0x14e0088822dd4e008881fdd4a3b802221d4e008882d5d4e01107487eea7028441d2ea700212203f75381408488753801091091ba9c008453221d4e004244166ea770010910ea70282084888538011842443a9c0111091ba9c010a6443a9c01042299110e00888b23eee15c02222cea70023222cea70021222cea70da01110ea7004441faea700442350ee008252211f770ae0104a443a9c008425221d4e0088829dd4e00841221d4e004a4459d4e00888125d4e008895d9d4e008252256e2b8046229ec8d8ae01188c2b80462056ca700462204f853814111021c381410466222140084c4407eea050213110ea004262212375002114cc443a801098815b280118426221d40104262056e2b8046222cea70023311168
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 542) (nx := stop_x_6) (rdH 189 8 10 2022 457 0 0x2066414c1581d4e0cce970a606af00033015800c02c018041985300660f60a601981b006014dd3e00c298ccf06a700181b0500181980180b140180cc00018331b600c005833000185300300b00600b006002c000c19805819829819ba3c029869f0000cc0180580300cc00c0066002c00cc02181980b0000cc0583d833008602c0cc0581980b04b00b029801a5c001983d85b0660b6066002d8066002180b00066002181580b00330160f60cc0580cc0581980b01300b480cde1e35b7679056e67003478003303d8198158098330043056000cc010c02c15800660ac1ec1982b00cd0130560660ac16ddfeec702b7538335d3e016e67000d0e000cc0f6066010d0a608602c158099fc02d033016e4c021900b03300583307b002c0cc501636c0168db002c15a36c02b00b72602c1580099dc02c3d80b0f60160cc058330a60cdd5e39b20adcce06c019ad82982b00666f0661ec066809815a0cc298066805b99c1581982b029b930000667001981ec03305600c0980306600ac00302b000c066000c0003300307b003033001813003006600183300060065f000cc0183d80303302b0b605614c32b8330f6002c1580001606c00583307b00b00b980b06652c02c2d801600305600160b600580303300580300160cc00c199730018130810647001973002d814c0181982d819801600608600c158098fc02dcfe06602dc9800430060660ac002c1983d8332e60030a60660030260082d833006096419831b800cb980306600c1987b003066000580301600601600c02c0cc00606c02c0cc0183300307b006000582b00580b600c0cc018000b03300602c0b601600c1980306602181b016eec0582984300d8058330860cc0d843006c198030001b006021801ba30061c610c000602c018330860cc01821800306600860ac05b93021819b99c6d8218158058658330860cc65a6270430f60860cc0010c00df1821800c01b033006006c0cc0181b0330060cc00c1ec01b00604c16d0036b600c2580182980b600c833061f00181b0060cc018330f60060cc0160031b602c00602c00600b0db00b066002182b016fec0582b0030130b821803033000430560160060cc00c19801600601600c1580162e614600c0cc001600c0058030330021801bb30060ac00320610c00602c018330860cc01806c001800cc00c0984b00601c8e000000000000019824c0019824c00c0984b006001c7e0000000000cc00c0984b00601c6e00000000000660a60960265ff3f6014c1980b03301606c0185306612c0997dc0181b06618c05803106614c2581305300602c0985b6ff80b0030a60f60cc05804c01602602c0130160cc0130160006602c1ec19802c0cc0160cc000130331b604c0cc01300179c0330260f604c19800982b0260ac098006602608601604c000330260f60cc0981980d9f0130a60160098330260198db0260002ef801981307b02600cc009853357c0981c5e00cc518000000000019813029805809805300cc0130661b60026000bae01981307b0005302614c098014c0130331460013000000066003002600b009803033005803000160cc00c14c018530132e38030053) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := rdLv WT 9 48 0xa050444482f8523201111270504119112750023222d2750da01111275004441fb275004423512750044414f275004209112750025222d2750044409327254022203f93a8020a501fc9d40a0829449d401052849e4ea00829195127500414a2470ba83100829449d40a08814a250a0088849e4ea0088148ca894280227d01fc9d40a089f449d4011888905f0a009a32224ea008c14a03f750282305287500460a5093ba802305232a1d40118290ad940a08c40a510a008c40a465442802310290addc2b804443d6ee15c0214c88746dc2b8044670ae011101fba9c01192443a9c0110d943b8570504443b81411101fba9c0111044ba9c0a088822614e0088813dd4e008880bdd4e05044405f0e15c0208c8877028208c887
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 542) (nx := stop_x_6) (rdH 189 8 10 1871 492 0 0x19f1cc5a2b06602c05318602602c000530404c03db8000cc718030160060cc009bf9c198130006600060a6000614c0260033b6000676c00604ca1800260001853079f0006014c0180530098030029800c0014c01901600c3cb802986300300130030098001853013002c0185300306300600001602600c14c01800b05300602c0b600c298030a6000b0a600c04c0006005300606c02c018530030630060098030004c0018530130064058030f1e00a618c0030f47004c003016003029803005b93006000b000c04d3c380305300300b0a604c29805801853003000430a6000300a60260060c600301600c029803053016004c05805300160a602c18c29800b0130002c14c01614c0026101604c3bb80a604c18c098530e272009a4b02601614c005804c005800a602c18c29800b0130002c14cfdf7df8cff00b0260076f014c098318130a670b804d7d9a0e026402c13b3810c0583300b40980b0298016813016053002c14c05818c058535b600b05302601614c058530264002c10d3af86300b0a6061810c058c3080b02601606602c019d5c29863066b8c00c2980b00000c000530030630060000b003074f0a618d7d8330a6005802602c029800b0530160c614c00005829802c0029813016b8c058258130e8e0298130630260a601603301349604c73f7d38330a606614c06614c0030029801600c0530060c6001819800a6002c09802c02602c0298000b0530160c614c0160a600b000e27014c61801300b03301602692c39780a604c18c0982980160530001601300160002980b0630a61c2e02602c14c058334bf804d7d80583300b026014c04c30c04c0727014c0983181300000383c000a604c0cd29e9e70053066cac000002980b0664058135c600c06602c00ce3e0cc31afb00b00602c198531c5c198630a60cc14c0c5f0669e7029813019b2b00033006005301980002980b00602c01833001600c058019943016006021815901600c00cc00c1ec00c0cc01813001819803033056006f5f0660003001f2e006600c1ec01800001c7e0cc0183860000331016c018000001980b00602c01833001600c01600614301600c0cc003019804302b00600cc00c1ec01808603602600608606c05be304300606600c21819806c0cc06c0060cc2183300d84303600c19803066001606c05801802c0330060002c0d80b03600c03602c006c018130030f8f06600300cc016c158030033003386006600c1ec0181980b15301600300b00600b000c05803019806c00c70c00c14c206602c0014c79383302980661bbc0c60cc053000cc016003000a68330a600cc1ec14c03303600c2980b05378f9b9c0181b06618c0d803106600c0d9730b604c1d6e016d7de1b3c4165cc02d8330530660016c5ef83300300ccc58a01980197ce1b1c00003340ad7be00601998b00335f83344606600c09800c0cc0181982b0037af8330060660018198000c0033003386006600c1ec0181980a602dbabc00dad803096003056f5700018db00303600650c003386000670c) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := rdLv WT 9 48 0x50046231e875004622079750025311027ba81518825221d40311053d9d40104c4459d4011102c87eea0504440b2ea0088887c59750044420a2cba83300888165d40110590ad9401110538b2ea008412205975002522059b3a8022221b165d4045c4440b2ea00e622203f750283988887500731102b65007308425221d401cc44414eea00e621048875007309488b3a8023110249630a008c41242b762802311024c28023110768930a01888126cea0088816449750073111024ba80220a28165d401cc441450ea008256b488750025333e443a802311109baabd008c443ba20a08c443a8029fcc443aaa9008c443a801198dd221d40094c6e910ea008c6e902b7500464911275004436512705044407f2750044409f27500444482f7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 542) (nx := stop_x_6) (rdH 189 8 10 1591 514 0 0x3683b00302183b00606600601600c058298130a606614c01806c018330062fff72fa08c003041f83b04600c0cc00c0cc2981303302614c0cc298018330030660001808c20dc001813003066026016000c026001814c098030198011833000001b002600c0098001808c20bc00181306600980018016006014c00b00614c00c18c01800b00018530007602c018827014c01831803053016003014c1980300a602c00003002980183180300002c0000e05e04c01814c016001800b00614c402c00c14c0180585301614c09801801600c01d8030a600c298001600005300666f8230060005306600000000530060260003002980303601600c29801831803004c00c0026000c29802301600c40f802986300060260cc013000c058001802c0a600c0160000c81300b000c101700b0060a600c0160a602c29813000c00ec0185300614c000b0003004c003066000980300660060f60000c19809800c14c01819800098030040b806600c1ec0180019829800cc00c0985300600000000000cc10c04dc98430009836c098008c19804c0460cc01809800c0980060130006066002606600c0d8198030660060f60001804c00c0a604c011833080f0018330060cc3d80003016046001804c1988070461f610d04610c08c198233fddcae2cc11800602600c0cc00c0cc2981303302614c0cc2980ec11800c1980306610c08d00604606610c018198018330461f610c0181985300b000c0ec000c0002c00300ec0218230060a600601614c0985300b0030a600600021823000c04c03b00606600606600c098198098198130030660060cc000180460000c013066026000c026006026000c813008c0000c0980030130018098330a60260cc01833011833000000c19800c09801833013016046009800c00014c018198056066000606602c1989300602c005306602c0980580302600005818c058005300303301600c02c0187180580006006604c14c00c0cc298030000001985301614c09800b0019853002c0180ec00cc0006033006014c19805302307ef000001800b00306600c00b0003013066000a6000006600c06c0980180b005300b00600b08602c0980a600c04c06c0009801805803053006002c14c0980300d8030a600c298002c2980060530098018ed803005943006005800309604c3ef80029812c02c0980a616c002980060261f3c62c0cdf5e92c018298018058530260a604c00c2980180cd71853) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := rdLv WT 9 48 0xa008c443eaea008c4443ae0a08c93110ea008c46550ea0088841443750660111021ba8022204f10dd4e580444086ea050433a04375028220ce810e140a099b4086ea0504619d0ea0504620ce8850ba0111049ba84b17402221d42e828442caea1741432c88750ba0111027baac717402221d40a1966221d42e80444086ea008c4412617c284b008c4405f0a008c4416e17c2802274c443a802311017aaf0a0088810c2f750046220430be142e8044405eea0cc0231103fc280230d6865004620d68751c141188875004624b287501b9118887554e011888750ba011116705023311167500c440ff67500c4416b6750046220a571b40119888b3a8023125543a80649888b3d7e011888b3a8023108d0add8a008c423510a17402094887
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 542) (nx := stop_x_6) (rdH 189 8 10 1570 522 0 0x10c05803b00606600606614c098198030a60660130660060cc00580130060660060a6026001606600c1980180d81300b01300b01300601b0004c0180b608c09608c0181980306601600c098198030a606614c122e0ec1180306600c1980580001a04c01814c016001800b00614c402c00c14c0180585301614c09801801600c07606600c298030a60005800c0ec09890f000a601d805813014c16c00530060a600c0160a602c29813000301303300614c01853000160a600b0a60013080b026241c0530260c604c298393e17e02603b02683f80b02601606602c01a3fc298630660ec05829802c2980001d81311ee02981306302614c01303301307604c05829802c00393c14c85f801300b0330160260ec47780a604c18c0982980b06683b80b0260ec0180cc05801a39c1986303600c2980ac018130006066409803019800c20ac0180cc00060660ac1989300602b06604c19804c02c00c02b00604c01800ac12c3d82b0060cc018330560cc0260330260cc04c2980980237c0330260f604c1980000980cc09833218e0260cc00026008d700cc0983d81306602605b004c0181d813119e2e600098030260ac03b0330260cc00c0130930002605600c2982b0004c00c015804c0183300602603301306600009833431c09819802600463806604c1ec09819802c24c04c058002982026022fc0006600c0580180cc009a0cc09801eee8b748330a60cc1181983b7b783357ee8af42606630870a604d14e83302614c83b0134018198030a60160f6701306614c198023066113e04c1180306600c8970a683b833000c04c447862c19a0ec018298018058530260a604c00c2980180cc1d853443a0cc298198530033316033004c00c04c43f80001981302b02600601980343bb39c1980b41bc198020ce001e6e0005316af06f00600086f0000082f8f2f00a62d5d006002980303300303300600086700530060cc018330062c60060a602c0180b00602c000180058000600a600c06600c14c00000180a6003014c19803029802306600c42f8000530160cc09800580007600c1980306602601600980300ec000260ac03b0330260cc00c198000067ec003029800980215c001850029b4b05b0a6e8f042783b046000c053100773b8211c1da00c0cc00c02c1981305302614c0cc29801833003066000067ec00c013006004c00c02c00c02c04c02c01819803001606604c2981985300ec018330060cc02c00604c005804c01800b00306604c016003026002c02600c0cc01600c000583300306605b0a3f04600c0cc018330a608c0181303300614c0cc2980ec1180306600c16c1180b0330b60cc018230060cc01833026003013001813000c29813006033001803b066001b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1 ++ stop_d_7_2 ++ stop_d_7_3 ++ stop_d_7_4 ++ stop_d_7_5 ++ stop_d_7_6 ++ stop_d_7_7 ++ stop_d_7_8 ++ stop_d_7_9 ++ stop_d_7_10 ++ stop_d_7_11 ++ stop_d_7_12 ++ stop_d_7_13)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11) stop_l_7_12) stop_l_7_13)
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 672 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := rdLv WT 9 48 0x500da2610ea008d8441d401188823dd4011898411f0a008c40ed0ea008c4c07688500462204d750046261026c280231102aba80231308156141a8046221d41a804626110a008c41450ea008c4c0a28850046223c1fc281411888f4280208cc447a14011888f5a140104a6223d0a00888f49d4016888f3a802305a8f3a802304e8f3a8023611e75004d2988875004889888750620118887500456988875004620c280fe140a08c418510c0504623300208cc4662802312cec500412988ec500462136ec50044933140118927629c011198a7004623b1401184723b140118867bb14011b44760046205acc50046241d8a008c409dd8a008c4c3b1401189e762802310617
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 672) (nx := stop_x_7) (rdH 189 8 10 4875 0 0 0x583301604c036c30c00db20161360227c05270c30036c30c1980b21bc207c099f1c1580599fc098db0000c302605304689605b81ac02c1180b02b00008c0984330610d027d60431f610c7d920867d6210d0ce84f18340b9fdcf7e7873bf8d6e10ccee63f0618fb0431f6b36057886c10c0598fb04316686c59a1b16689d8430c3210c298430a6fac0860c304333b98fc2984309b3eb0862cc6ec218006013d3056009801a04d05600cf4c4098040051f2bb05604c093000182b006000cc2109300630c0985300603300614c0980cc0985300626c1583300605300626c1989300618c019930c624c01833004c158130200ac04c95804c498098030260ac01800ac02600c1580301324000ac08c0983301313608c0986ac04c0030267612c013003409a0cc0199d8813020028b9298230261084980303302636c298930260cc018c306624c0980a608c014e256000c04600c0980304600c01186300626c4983300664c498630060cc04d9d9026401180989301312b01300635380098118481306602636c04c30c04c14c11813066009f02602300602626c098d5811813000c0840300301b003485a0ac01a01882b02000a1e5860564097000181b00606c0181b00606c0181b00606c4980306600c1980312600d3198dc01861ac305614c018538060ac198031b614d0560cc018c306682b0a600c26e0182b06600c19ac305614c0183300618c018630060cca10a000ac0180d8033979c9c0acc6e00c0015c6304780303600c0d8130330098c302b09b02b02636c0ac30c0ac0989b02b0c3015a9b02b04635608c80b002610c02c0131202c01301d80b02600581180b02600b013411821d026805804604c05821802312604c1980b06604c4980b53669f01698d02614c058330160cc05853016b4d0160cc1186301618c11833005813402c2182300980b014099a7c058004c08c02602300260ac09a6300136c608c09a63004604c4980b20cc05893480b4d3eb4c05878614c1583301614c03c30860ac0582b0160cc058530160cc058531201602b01614d83301614c0583300a6c058056005a80fe8ab0c683301618c0583315680580ab01605602d4d8058ab0260cc15804c1583301604c4d815813405804158058230a605630c056843001056ac3015a02c62f3138002b8b607735605608e2d8158ab000c09b185b004c00d0268cb0066c6204c0800a0e4c608c098930060cc0183300624c01ac331b8035a68131b614d0260cc018c30668130a600d31a08c80de000303600c0980303600c0980303600c0d8630060cc018630060cc04db1902640118013200c5001302300260ac09ad30131b60261860137d608c09ad3004c004606600581980b01300b013003300606c0580300160cc058001980860560402c006602c1ec1980b03300b12620160cc01606600b01997bc82b2e385b70331b6806602c0ec161c019957c09833013000ce00cc0f606624c0180b11303602c00c19935c018930060a01981304b01980981b003102f380a602c5c702980ccb5e08c00332bf809803328b8130005f001983d802980183326780324781306605306604c49803016014c033023005308680b05600582301602600594bc09800ba9605701610c058010c05813001610c0582340cc04300b0660161b6201606600b0660f606611dc402c198010c19900430b4e06d8430160cc218330160260860260cc098330860cca0e04c658130230275ac09e1ec10c1980301b010c01921c0980b09b08602c09919c0180b066210c058330060cc08c04c0d80181b0162029808605970c30577016036c61a85808e06300b05304300664ff01605304ef0c3016b6c30c058db0160530c306602980b03180b02981980b0660036c030c0580a602c618db00b06602c1d820401b6402c0163c30c15bc0580a4e36c618230a60cc02c1980b0a602d56c03f0318058004602c0030c4bf0058530660a602c1986d8c30160a60019802581309604c08020055f0145c0000370000000012dc000198db000cc05833210c199010c080c306602c19a4058a0664058430165074830c05853016ae6017822c02c1988b043066022c02c1980129c0006180b1b68c301600cc0981981302001b6186011b630c8409a0ac0982b409819836c18604c29813563009c1060860cc098158098158098158130049f06181302980c305605305613630c15800cc12601980180580300cc24c0cc24c06614c0cc24c01000000000000000331360333260000cc00180d80180580312600c06600c49803033210c298030a610c8ce00c027786183301600c1980b06602c198031b68000000c30160cc058530016401f000181b00606c3180306600c3180306600606c0180b00602c0181b12602c06602c49a02c40cc10c0cd0a610c8ee02c299008600cc5b60c306602c2980b06602d6d800810c306602c2980b06602c6da01010186016401701ec1980b0c602c0cc3d8058330f6086000cc0583301604c10db05601681312604c06604c4992480b033006d80000000030c05814c0059003c0f60160118130c602c198230c608c00066002c09800b0098016009801601300606c0180980b00a60002c2980580660160a600c0cc05831833005819802c1980009833053026066004c003300980181306600c1980305302606604c14c004c0003806604c18c0981980303600c040044c3ff6a63d72b7b1e7893044c71e37719b8bfc56e2772a89312f9a9895c113075d21853ca9cc23e24d21b53035c067486007002260fdc37309b214c498531e789311300e1c6de17b8abc299b9824f00a6089839e96c28e1b9893414c14e24c05f4b614c0020009631b980a63bf026053004c16c6ce16b8a5c00980b1821f038e0ec2d9b980cf00ae0ec099630b60cc0983316302689340983302644c1996302624c09814c8d8efc098530260cc0983302614c83b06604c1983b043813000808d80077e6e60a646c018330060cc46c0189300644c1991b0060cc01a24d0060a600cb1a04c29801802600635f0262cf147803373048e04c1980350a604d4198130a600c046c10b81bf07600c07604c1990760cc06f009e0ec09800100066205b0a600c0065e00000000000019853106605301994300019800400a98885340041e54c1b704fd79829831c10a982994314389fc05352a4c0010000000020a1c4fe00000a6081c0d783309b8053011c19af30008053226014c19800140534d60cc053008100094314395313f8009435c1819a975680a181ff0034e09783375605f80332260401991302000419829800419b7306614c09066429a00000504de019bab023f000000000330004000000080000029833000532a60014c0fb819f06600c004298330001000000029819814c0000000cc00000298198298198298000660008002010004000000840000a607bc0cb833093802dc01f814c0cc83b066053001132d0d02a419b430668031e0001b93581991362641989306611f1268331260cc14e24c03311306600040025ecbf3400a9066fcc19a0012f6001be0057a6b00cc5ec066125ec0cc8983305ec066a14dc5853716087429a01985340df4d600040091880b600c00a8330060cc2d83340001be0001793581992300603312300624c0191306648c0cc01a24d00606642d85300614c2d81bc01a14d448330a600ca6b00080958026e614c0980033409a0cc099b9881300084d60cc098530009c9ac1981312b01989581312604c8983325606604d126952a04c0cc0985302603302602983b00080033110a68004010004020400000108419814c00cc00040000000298198014c00000000000660a6066000a60033) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := rdLv WT 9 48 0x280231116842802094c4442140118df22210a00888941d401188894214e0088883a802308e444214011b444421401182d441d43a8046221d43a804622210a008c441f6ea008c4440fb850041c9888750041c9888842802311101561401190f22210a008c4440e5850046204e80fe140a08c409d10a00823310274428023102745a140104a6204e885004637c813a214011027449d40118813a250a7004409d0ea008c239027442802368813a2140118882fdd40118813a0bf85004620d28750046204e34a2140118881edd40118813a07b850046204e28a214011102fb2802204e817dd40118813a05f850042d910ca0085b204e8750046204f23a214011827441d4011898407f0a0504626110a01898459d401130893a9c0113087
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 672) (nx := stop_x_7) (rdH 189 8 10 4183 281 0 0x208600582d805822dc2180bba61c740cc04302c3c02c30c0160cc84c05813053005addc0980b09b08600058231fb0160cc02c2980589b00b5a6004306640084301630c218330160030460218c300602c2180b33b8034c768c37e84c10c1980301b0043026b0c02181300d80181b00b019805819800b06602c1980b00198030fb002c17b01642606602c4980301600330260a602c0660a601601980585300b00306600601662c8433164043060780957022bd6dae1836e22b00b3168ac10cc5a2b00b231602c30c0430168b6c02cc591580b5ebaedc2980b0a656d73e02c30cb6f08614c0585308676f016b6d2ae02c2995b0c602c319f30a602c18602d6d80b0a608602c2180b06180218c0700b010c00bb861af01608602d03300430aef00b0c300583321301604c14c01604c14c0585300b030c02c29801614c18c2980000c306602c1980b461adb04303340618437f610c05bfb04305ff800253c08a7186b760d381980c306688c02c19a2304302f3d75e019ae5c058030c0581996ce10c6d80b1b610cece02c61a53c0581987b0161ece98330043033016010c05adb00b00300b010c00bb1619f01608602c01829802c09829801614c198058018530031000860664200b0660bf700b044f8430005d830cb80b04301604c14c016b5f02602c0a601618600b0a601614c4402c29801614c18c2980016c0181506600c1985b218641980183324fc01a0cc0183340b80301980300c780000bd9098ba70060332f60cc0180cd66e0b6b275838066aff49f8030332260ccbd8330060cc00c19812617b00301980318612617b0498030a640985309300302612c018bd824c0cc018530260cc09853003409a0cc0098bd824c0cc5ec1d8330930032f60cc0181d833026033026018717b0030c600c4d89306600cc98930c600c198001833006000cc00582f69086b3f00b06602c1980b517b401a3b05ec05a4fc01a3b00606600d1da25c0bf817b10985ec1980b06624c0180b006604c12c04c0cc09801833003066003004c00c02c0131202c01301606602c01802c0181d80b0260058126000306600c00198498030330068130a600c298498030a602c06602c2980324624c0589b06624c0186300664c318930060cc0160060160218bd89300602c5ec198021800b00302f602c198043020165ec1980b10980b033084302604fac2181312604c1981306604c498130a610c1981318610c4d8135a6747002648430267d6204c198130a604c198130a604c001318130664c608c199318098430460268230bba04d043008c098630260cc118630460cc04c10c011810c1990010c02c1980b06602d31a10c118223c21a6318610c05867708698eed85bd0982183302610d026046fac08674702602c29804302698c218235db046100b010ed5859c0990059d1c0980b3eb086000b046b5602d033016a6c0860402c1990980b0a6010c0cc058010c100b010c002ee5857c0582180b0260a600b0260a602c61802c29805833002c2983180862016021805d930ab81305300581305301614c02c30c00b0a60c640cc058330086100b06642606601600c00016001802c0180b006a1709d7002c00006c0181b0002c0183300324600634600c0000b600c058200c058c30060cc00306652f80347630c0180b161d1d89300311300180198018c300312600604c12ca0f02600c9cf0660065ec01814f01230063460006000002dab1c0180b06600182300694c058afe94c000d4ae04c01814c00c498018530030a600624c00c14c01937e0cc018532f600c0a380918031a3000300b600002c2980b02600b13610c02cd2e04c018db09af002c05b00b04600c06c01600c0005a9b00b03600602c05b000301600300b200c058c30060cc00304650f8034c630c0180b0060860006a4f02600c26c218018330030a600626c00d318018db02600c99f08600610c00000301600018330060cc00059006186016000c0160a600c14c0180cc01829801806600614c01600c1230063460000180d801805803012ae016daa5c0185300614ca7f00618652380b0a600c2980b3478035b69570169d609f8000c0d80303600c0580303618c0185300618c0185300301b00618602c7582d80b45b60160c301606c00c0580301b0060c300b00630c16c02bb80b2db002c14c09802c14c0985300b030c02c2980173ac26e00c0d80301618c02c2980301b00b0eb05b053700b0c300583300b03600602c0618003186b6c0580301b0060186dac0180b6d602c01800253c00c354780301994ee00d6d8c35b602c0cca3f01636c018db01668700630d29e02d26c12f003018606c00181b00606c0180b00606c3d80306600c3d80306600c00b000b600d6d800164af8030c300b000600b0530060a600c000c30030a600b000030a63ad00160b602c0180d90805803066002b78101618600582981300582980b0a667f02602c2980586180582988805853002e49849c0181b00602c3180585312304980260060160098901600980b0094700159cacc02c093000181b00604c0181b00602c0180b00606c24c018c3093006033204c298030a612600c2980b01980b0a600c9180b0198498031360cc498030c600cc986312600c1980000b24600312600c00b00602c01a7fc263c251c0580000d80303600058030661230031a30003004c00c0984b004c00d0268330026049f800abe4760cc098498030330068130a600c298498031b614c4981306600c6183312604c298032f624c1d8047c48c000606c0181300606c0181300606c0181b0c600c4d89306600cc98930c600c1980030aae8ec49801891800604c12c9f702600c98706600693f476003066016c01a02c0186183300351d80306601170048c018d1801816c0581304d8c2d805a0098901600980b024dc00153cb4c05809a08c21e82d805804604c05869802312604c1980b06604c4980b18602c4d80b0a602c1980b4c666f02614c058330160cc05853016b4c058330160ccb4c0583304618c058630460cc058018000160b602c09805b630b601666f0264f784bf849b80b016c02c1180301b002c00c000585300b03600602c00300b0030a8e98c000ccde04c019b185b0069e702600c9671960066774c6000d61801880b0061860cc00d4c600c29800006829a006d805b606d9041c0c614c3180530c614c3185300db0a630c0036c618053000603600601600c0497805b68030a600c29900618640585300614c05a00d6da4bc05a5581fe000303600c0d80301600c0d86300614c0186300614c00c06c0196d80b18602c3ac16c05a2db00b06180b03600602c0180d801600c6182d8053f0165b6005829813005829813030c02c2980172ac1ee00c0d80301618c02c2980301b002c3ac16c14dc02c30c0160cc02c0d8019145540198db000000c300cc81de07b0661ec1987b0661ec0019800301b00300b00303602c00d6d8000249c000c300b40180cc803033202d00680b4018db186b6c30d24e02d28c0e7000181b00606c0180b00606c0180b00606c3d80306600c3d80306600c000b000c0160a600c14c01861802c00183300b600d6d880b0060cc00000180d80180580180d8032402180b4200c30c80b00602ccee00d101600d6cc0df000181b00606c0181b00602c00180d8030c3010c02c1860160c301606c00c0589580980581346f805843076013016004c00c02c004c0ec02600c0d8030098330004c0ec08c809893101312604c0189b04604c356013095809833004da590131360235c098db013186009917e207630c09823004c19801300302670700624c4404c498004c0ec0980d712b02626c09835604c0181b00604c0596b01600988e7233c02c08b7014bcb4c05910e106e04cfbe79f3cb8d8e02cd2e00980b09b046a66067880c02c1180b0d30008c01301606d802c6d90160cc058335a602c6970260cc05861ad300460260a604c086d853026045785b630c09814c6185343f813029905e3eb9e3cede37f9afcd1e04c30c09814d36c0c70f18533c60298133c618614c318130530c678c29801318600000db026014c0980c3206686d8c30e4c0618872600114e06183305636c30c1990ee0ac0660ad04e7ff00618f9e3b39cdcdee0acd0e6470330561b60ad14c0bf03301860ccd983336614605600cc3d9cb0660ac3d82b033) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := rdLv WT 9 48 0x5380208c8875380441d2ca7002122194e00821221d4e00888b3a9c0104a443a9c01112b615c023110ca15c023110ea700462203f8538141188885380208cc4442801098886500410988875380231116853802094c44429c011be443a9c22224ca70044449d40118472203f850282308e44429c0108e443a8023110b7ba80231104cba80231106787f0a05046220cf850046d1101fc281411b4444280119b4443a80129b4443a9c01688875004622171750046220717570023110ea008c44172ea008c40b516850041298816a21401102d449d40118816a250a700440b50ea008c23902d442802368816a2140118882f5d4e68046221d4011888345d40118880fe10a0504622210a00823311108
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 672) (nx := stop_x_7) (rdH 189 8 10 4851 402 0 0x2143100606d803066010171fce72614c0186d90a6019c01c9f9e4f9f006000c3f06600c39306600d0a606682700602f703860000143070c3d8030033018640cd0db00018699617781980c307b0661ec019b930331b630c0726030c1983d833018640cd3abc61a0668726afaf00000c34c30b9c0cc06183d8330f60cc3d8330f60cc006183308606686d8437260ac1984e4c618db0560cc07ef9c99f5e10d056033056a01b610c72610c00000000c305698616f81980c307b0430660f60cc1587b0560660f60cc1587b056006602d2e602d00b61b602c1027260db3e5c2180b2e602c2d8001608cf72605ae3e1c54314616c02c051a0b00b14685b06602c1985b405b930160cc05836c058726f9708680b06602c198ece02c1985b0f602c3d85b06602c01a03680030db0860087cb8e4c6d8434018330060cc80306d8430e4d08600c06c01819600c10c0187260cc01a10c1984334380302cf1efe23981b000606c0181b0f600c198030f600c1980181b00606c06181c318676c61838601865d9a0000618330a18198a181987b0661ec1987b0661ec03312606612606624cf0f1c6eef06650c0ed70000030c033240f60cc3d8330f60cc3d80033024c03309300614c033024c03309305300cc24c00c0984b0060cc50c000660c301d9e0000000002057e0033136033326000000cc0191303601624c066002ded83d1c08602c0180d83b1c02c0181980b06602c000ccc980b00602c019130006602c6d805819803014c02181580b1b60160198058db01600c00cc0583d8330160cc0191303303624c0cc0581980b01300b02980cde9ed2c1984b1e7e0cc098259056ee714303602c0dbb7c0180b001bafdd6e04c01806636d00cc6d8030330b671380002b70333260cc0181b00644c006607b03300606c0181b00a624c0cc800531e3e0ccf070053033014c4983305300b7738033000c0299c9870f8530330061b614c0661b600c0000abc0ccc9833014c00660f614c045033436db3ee3703abc0c3066e4c0000061833215381ec1987b0661ec1987b0006604c0cc098db0260cc21dfe1b60adc6e04c4981301981312604c06d82b13604c0cc01b61860ac098333930006d8000000000c3026429f03d8218230f604c198230f608c198130c604c198230c608c19809815802301658c29805a04c04344d82004301610c00b1b6004300005d4314b9fb0167ec02c4d80b04602c10c05a06602c4d80583300b014c02180b1b60160cc02c198058db000b0660f60cc0191b03610c0da00c2180989b071b8430260ac058db021885304302b00b0060360018db08604c018133930e1708602c198030db08602c198430db006032c1984306632c6d8218db8e628f33610c0181b00626c2181b0f60860cc0181b00606c1991300066200c14c0006600c02c01800cc36c0cc0036c0000000033000050c19870c019800c30660298000061a79850e066030c05300cc0298c3006d830c1980a60cc6180b2a614c146183340580cc05a80db18614c08c3001b610c000000c34f309fc0cced8c30c60cc2980b0c602ca98c30a60cc18c1980b0c602c0a608606601642980cc0036c05a30c6d8018602c0cc0f614c198298002c001802600ca9800b00006000a60cc0058030a60060c60000c00a600c058006014c61803053126006226003019803014c61803053002600ca981300640580339fc19813b80a600c18c0006030c00182980b00603600c06184300601674380301986d8034618db0160cc006d8030000006180343b09bc00c06181b000606c0181b0f600c198030f600c1980180b00605304980000800530030860cc01800000000298498030198000014c06612600c4d8053326014c0583301680006d800347c30c257c0580db18614c0161099c0c60160a6086000cc4980b01980b12610c18602c06602c01b610c2980b01980b014c05833016063016019804c1981300cc004c00c02c0180b00cc02c0981b00300983300260006604c1ec19813033013014c04c19804c0660260cc0004c19829813033004c00097c0330260f604c0cc4980988980980181309600c298030330260a604c0cc026006604c02980b004c00b00099c0e1b7e02c0260001601300606c0180980b0a640980b0005300b126201614c002c14c05831853005829802c29872b812c098530723813071380a630c002600c89804c49803016dff00636ddb5e04c018930060a6204c14c0098000ec19812b80a604c18c0980080391c01c3e000006d380298c30005302661b8235638207c2d7800093c00000005301614c0590813001c2e02001b2ed8f00db01646181301613602c0ec05813002c82301667f0262d3836c005a0d848e07300b008c0980b04300046030c1980b06602d036c214c4d8c30a6030c36c210dc1e0ac0661b602c618def0db016e4c36c05800000006180b42308fc0cc0618330c60160a60560cc3d80b0660ac3d82b01980580000020014c00c2182b006000000000a61260a61260000053019849803136014cc9814c1990803000036c299bde02c2980301580b00606c0580330bc02d57e00c02b002c846e000303600c0d80303600c0580301600c0d8930060cc0183300624c0180006d80b06600c61833405853202c1980306602d54e00c1980303180306600c4980b2264298330168935405853016a010db0a60ac1980b0a602c61a014006d8531c98036c2980b72600db05601614c05b45c19983e02c199184e2adc058231c2cf836c422f05332683183301618c0589b414c31805805300c601614c058330160ec00036c001a1e186155e02c06d8230a600b0844e06300b004602c0ac01189301603301624c15a60f92a9c058c301614c1180cc1185301603301602980b06602c0c602c198230016c02602c2d81d804c0b601602626c20dc00980b010f8b181313604c1fb02600c0cc12c01303303b03302624c04c0cc0583301312600c05833003066003026000c04c006101306600c19800608c01881d8330060cc026000c0130060cc018331260060cc01833126004c0181b0217000189b006336000600980181309600c618030a6060796d83300604c25833026186683973e67380353f99be04c0a604d05e00c0083c0000153076c318030a600980301980268b6c19813401853204c29803066006000cc004c180e0cc5970265b6006601604c02980981860260040e0029813063000cc009801a0cc0980cc04c498098033014c00006654c0006605b0060002ffc00000b970a770198db0827000ff80330000050c19870c033001800cc01300654c0980182980b003013200c0330001814c01800cc4980300cc007dc00530060c60060258098330130066006400982fdc163c0cc204c003300b0260a6103e04c003312604c033001ef0014c0983180066002d803020005f780000079c0000000cc1262806626c29806636c0198c3006644c00000000cc09300cc01853006680180580300020000000000000000000cc12c0984b02604000be7000000ef800000021019893000000019800b00300b010c0bd80218170e0161860162f60cc05884c02c4980301622606c0086002c03600600cc02c61805893005819802c2f6ca7210d8fe016c6f623833501630d06602c00606600c618030165ec05a4fc0191da2fc0eb805ec21306600c06c01803302609602606604c03600606cbda10c198c8f7d6086805b1fc0cd8cec3f7d6c3706602c1980b0018118033eb18600c05a5301681700694c0e7805ec21306624c01af1c0a65ec0181181305302624c01acfc14c05829a24c0180b0a606614c00c29801853) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := rdLv WT 9 48 0x140104a209888850025311167500412988883e14011102cb280209488165d401cc4443280398825221d401cc41298888500462204975004129888126140104a620a2885004622101b42802094c442030a008d38910eaab4023110ea008ccf910e0a08c6f910ea008c44422ea744023110ea008c442d6ea008c441361fc28141188826e140104662209b8500462209bb42802094c441370a009a33110ea008c6e910ea008880fe4ea05044449d4010464449d401111693a8020948893a8950088893a8020a5126500440a512750044fa24ca008c4407f28502823111285004442032750044413727512a0118887500460a50ca008c40a50ee0088847d9c2b80444329c2b804443a9c011101fba9c0a08887
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 672) (nx := stop_x_7) (rdH 189 8 10 4596 530 0 0x18131260062360034d5c09800c29803204c01833000c4c5c9678098018db10130008c0f1c000626c018cd804200c26c01804c8db9f2e02c987a58e04c00c0d80b00600b00694f823016697006005a9d877e0000303600c0580301600c0d804c01801b600b1b6002c0d80180b001813000602600306d8098330060cc0460cc0000614c01a46e04c0185300372604c023000c829a006da0a6d4f58eeab7c0db21db818c2986300a618c298630a601b614c6180036c029800604c3c36c29843401814c803036d02600c06c00c218230060a52e411ca1c01a41875e000303600c0986300614c0186300614c00c0d80303601b604dc98036c099c9806d82302606c00c09a201986d8c3001c98000006190e9c0f60cc3d83300f60cc3d8033001802600c36c0980258e0e4c204d0060cc01833200c036c09b9340980301b00308608c0181308608c09808c098334a3c1183304727f0068f61cf8000c0d80302600c0d8030261ec018330061ec0183300303600c0d804c018010c0989b071b8009814c002600c0860033930e3f01306600c06d804c218230260cc2183301308608c02600c0d80301304306600c0d80302642183b04a7cfac2181d8fb0860ed1af3e3c10cfac10dc5e08c1a8e050fa6307d608c0cb076872e823410c0118fb043004624c118330760cc1189307626c118c30860cc1185308698c118530460cc11ad304614c118330860cc1185308698ccae08c198230c608c31823066021807608c402208608c0030134c60cae01d804600c06c08608c01808c09833010c1181300d80181b001813000634b81300184404c0cae00c98c08c04c00380600ca4f02600c198018db08130118000018026010c1d804c05821805800981d80581313608c098fd800530030a606607606604c1980181980980a602606602c00c00a6004c003005306600c1980ec1980000693781300613600a60cc0180a60cc02607604600c4d8018cd800000029861800014c19800298db053000000030c218330000000000005300606600000014c6d80014c0000061801600c000000000000100298618000210298000000018608c19800000014c0033006001c676f80b006024c1980130161257009300630c4981c604980322624c00b006007602c098002c001812600306600c06600c05824c193000198030000db000000000000000cc000db006630c000000033186000cd0060001b600601600c0006630c198036c00000000000000000330000db000019856b80b01b6000000000420331b602c0a600000066000c0160000600b00602c0194300160003600c0d803000660060f60060a600002d82b00602c00c0331b600c000e3c00cc0183d80303312600622600302980300cc6d80300cc0982580328600cc00030330560001833003000038700330060f600a6247e04c01814c00c49801805300cca180cc08c0003056000582d80b08602c02180b026e4c001610c0582300606600b0060002c198018298058018db0060ac000c05801813006036c0180b06600c1980306610c1980001891b81300613610c00c298018330060cc4d8018330060cdc9832c08c001819824c03300300b00601984980302980cc298198498044fc00000000000000331360333260000cc0583301604c10200db0c300b06604c0583302602c4981301981312602c6d80b13602c0a602c000000000c3016437f0660b601601181301605602c3180b06608c31823066008c54c14c01c85c01300300b00303602c01800b08602c098000054e42e00c14c01a04c0a604e3ae4058c300630c05ae7c01854c076c469c2a604c0194376380b009a33e455c02c0d80180b18600c090b804054c04e3de00604c258030a64098530271bf00301b006637ae300630c01a8c35c6a7f01304b026037700054c1db0c600c2980181b00604c0181b00606c018e30131c600cebf75b8a1a004e32f16f453d2580100479c011d711bf0029803319d75803029813186014d05e00c06de000054c29876c0000a650c00000014c0585301604c10db02980b8db81301614c05813002c36c2180b4738135030d9c2982d80585302608604cf5805853409814c09a02c0db8db8134058c301630c76f0160a618c058630b614c013016e4c000001b602c2980b000c08db86d853086803029900606da04c0180d80182180302608604c618034218c308668f0069c61af8000c0d80302618c0185300618c0185300303600c0d804c01b93006d813393006d80205300318600c0a980000029803186014da6e00cc5f5f600c0a604c06ae01530a61db0000000ea70000414d0036d05356daab3c0db5130d3c0c614c3180530c614c31853074f8036c29adb0db014c05853016801b6b6c058530d3f0c572db2b3c05801b680b02980b69ba0c30162db016006d82980b5130d1c0c6016014c18c2980b0c602c14c18c2980b0c602c02980b18600db01616d8c31b602c2980b0c30160829a006d8002db1b69f619f818c2986300a618c2986300a60c3014d6d86d8053016004c3b1c058013002c02600c0d803013016005300b18602c018c300b0a600160a602c18c2980b0a624c0180b11302600b004c44dc02cacc01606c00c0cc0180a630c05829802c14c01614c002600c71804c7180301600cebf75b81300630c0180a630c098298009901604c5b75c6066e0298130630260a600c0d80302600c89804c4980301603300897c43c0991d833000000a600610c198030000000530c30530c30053000c300654c14c1db000298330000029800301b00300b00600061a8d865e000303600c0d80301600c0da00c0a618600c0db016053000c300614c01818c0185300301b0060cc01b60c300b03600602dd1e30c6d80b024c0a60060cc05309300000014c036c003a9c014c019814c19849803313c19803000193802989b0299930000020a6800074f8036c829a1864af29b80db0a630d6d8c310c7c0c614c31805300c614c318530160cc05a0001b618600db0c301614c349c2bbc30c53701600db01865b618602c2980b12602c06602c49a00c3016000db018602c0431703180580a60cc0318330a602c3180b0a60cc18c1980b0c602c0cc6195300619feeeedf7e000030c1ec1987b0661ec1987b066030c000001431dae30d0338638061ba30664fef746fb7000018604bb207b0661ec1987b0661ec00cc50c0021be08638ecf06636c018143006e8c108f00198db00cd007016c0180000000664bb030700330050c19870c1980000214303342fc01bb1ca980b00603600e0be209e10df1803016f8c0580181b01600c00058430168df00e18000042fc50c0580cc058db00606640d8db00636c0dbf3c80b01980b5cb8030a180e18050bf028600dd7e54dd6e50d0064a9a050c843a0ae16c19a08f01f6b60b6d6c2d8031b642d8db0b6f9f006006238330062819a9dc018330b60cd1ae02ff0386000143070c00143) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := rdLv WT 9 38 0x14011926221d40119262203f8500469bc880fe14014ea62203f85004621b2875004621b280fe014118880fdd401188813dd40a08c4409f0a0088810d940a088810dd40a08c440870a17402221942e8282221d42e828231110a008c4405eea050462202f805041198887500462207f7528e011888750046220b57500462203fb4281411888b4280119888b3a86d008c443a86d008c445a140118883f5d4011888b1fb0a008c4459dd85005399888b428023108d43a8023108d45a14011888b0ab0a0082531101fc2814104a62221401188829dd40104a6220a7850042098887
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 672) (nx := stop_x_7) (rdH 189 8 10 3484 622 0 0x46c06e9de1260131264e9cf6c2181312604c1981306604c498130a606c1981322606c4d8130930026913a1ae10c099ed8e6f0260cc098530260cc0985301301b02606c218230360230260cc82306608d23e02610c11813046c00d804604c3181306606c3181b066026086011806c04c00c02c02600601600601b002603b016029de01b09300989302600c29800981b02606c0991b03604c66c0d813053005803005804c00b004c002c00d80301638c0980b00a612602c01814c01833000b0530160c606c0581980b0026005802602c018000b006c0180980b06600980b0a600b024c0580300330160f6006c05803b03601606c1980d921f433c02c1980b06602c4980b03602c498b8700187cacc02c4980b01980b12606c06602c8980b18640585303614c05a47c0d85301603301614c0584980b000346006601606c3181b06602c3180b066036002c00c00b01b01600c00581b01604c00b0060000d80b036005849802c4980b0060cc02c9181b01634606c02c8989300300b004c01a42e85f80b0060498013002c01801d80b0260058006049800044c498031361024c018e300093032624c01809829849804c499a584b02612e6de00982dc83d0a77af802603b04604ccc704616cd2c487860f04604c089e01fb0014c0118930260cc0983302624c0991309626c098530960cc098498130a604c1981306604c2990460cc098330468ff0260cc1186302618c1183302602d80985300989301300312601312601302da99e51dc04c00ec098447058c0983f604c0191301309301300604c0a6001303b03302606c00c09893053126006d893053126b2fd57381b60a9818c2986300a618c298630a601b614c6180036c02989302a6093015304980181309600c29902614c24c065b83b00650bc849807604c087e001531261db12618c0185300303600c0980303600c0d8031c60930a9813286f5700630c49d17c0132907604c0d8018130160a600b0a6001300638c0980b09300602c018137ab803126517c098298009a84e02c098c0e0ec10dc0530260c604c14c0181b00604c0191302602c24c0180b00604c06600a04c8ec1980981b003026030c24c0cc498db018624c0cc4980cf7d9c38000186000000a18093028600ca981314306600c24c018dba2f893026050c1264204c0181309600c48498030032bc19803066a0f83b06612603b06604c085e0001431261c31261ec0183300303600c0980303600c0d803226026126013019813033009853013066013696080098a1809849809800c098330060cc404c4980098000427000cc0983d81303300606c018130760660483b0481e28f09f3a5c83307624c06624c0a5f23b09070760198107c00426000cc4983b00cc4983b22617b00cd07614c1d85323fc1d853076019853424c1d81986342618c1d81983b0bd81d833001d97b47fe12e4a0ec1983b000c49803033126076026105c17b0761098330060360065ec06600ec04c0cc09806c00c0a600d3d734b09600c049853027fe012600c4d8930a600644c498130071ef0270877a7803024c0980334b1cae04c018e30498ca707600c0005ef07604c0030498c98930044c09824c193014c018130060ec018004f3c001077000298c9f401800103c00000014c12614c01913000531b6014c618140531860cc00000a626c005320930000000020de0014c0183302983320058030000000000013c70010670000a6094c00020380000002100000298930005302600b0018130016009805a74e04c0584d8130000b13608c0587ec02c4980301622604c00b0060002c0d80182980583300b13601624c009802c2989eb80980301300626c26ae02602c0b604c6d8809801d81307fe2c604c4d81307ec0980322601312600c05814c002607606604c0d8018131631006136429801853007357004c00e3ce7f3bc1c01301d823006647823006441b85e704604c07ee002c63f600304600c011cedc018330260ccb18130060539ab80306604c898532c604c01853009853008c098330460060cc0981261630030a600c198031361261630498298b181306612600604c258018e304980306600c2981306604c29801c77cfd777b802601d80306641d833093190e0ec0180bbe0ec0980fbc58c00c3180313624c1980332624c318030660018014c018130060ec01853002c14c058404c4d84d5c04c018002605b007604c1f38b181313604c7ec09858c02624c0180b06602612c004c03b02602c6093004c00c02c01323ae7e780b004c07602c01802c0181180b0260058126000c04600c0980304600c01184980305300646c498130a602c1980306602c2990160cc0183309300626c1989300618c019930c624c01833005800c09800b00989300602c58c09802c018016004600602602c2980b204c000589b04602c7ec11805833004c05813002c04c01600981980580980b1b60160660008c8130162c604c02c2980b3bfc098002c4d8230163f608c05829802602c004c00b004c01604c000b00980b04301303300b01301614c0160cc02c6d800583301616c198005b00b03b01634c8e79f8e01608c16c058161e5a602c0d8c2eb9698058930160cc1d83301624c1d83301614c0589b01630cb4c058530460cc05a6304614c058330160cc05853016b4ce7e0768231efa0b6016008c0586980230c608c1980b0c602c1982307608c058230002d1de04c02c07602c09800b13608c02cd2e04c005807601180ec02c08c005ad3073f00b066008c0580980b026002c004c02c04c073f00b2d3004600980b78602cb77026005801180b0660160003026000602c006269e4bdc04c07602c0000c01300614c00980303600c0d80313600633600006026001936f01313602600c49801889800c0a60060cc00c4d80189300260018db10268e4bbc04c00760cc0f5c00626c018cd8000c46c12600c04d7cf6c21802600d1c73e9c218033db1c9e04c0180d80184307600c07602610c1d813024c000606c0181300606c0181300606c0181b09300626c24c01814c0191b02614c0183309300614c098330060cc0985300681b06600c198498031360cc498030c600cc986312600c19801809800604c8d800c49800d35f026003131f25ae02601d800006009803066004c0181b00606c0189b00319b0003026ae69612c0184980305300658c4980260071bf026f9f77380334b1c8e04c198031b624c2981318624c198130a600603600cc7f04600c04604c1990460cc24c2e382302603cf11b000181b00604c3180313624c1980332624c3180306600606c0181300606c0181b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1 ++ stop_d_8_2 ++ stop_d_8_3 ++ stop_d_8_4)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 230 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := rdLv WT 9 22 0x140118880fdd40a08c443a80208cc443a80231116750041298887500462210175004637c887500462209b7500444499401188893a9c01110ca70046221d4011847221d401188833dd4011b4443a8023102d43a80231110750046204e87500462610ea008c4479d40118830a1d8a008c46
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 230) (nx := stop_x_8) (rdH 189 8 8 2343 0 0 0xdfe0898936877b789c22624eafd279bf23e1bbe777e7b6ebc22624cc5c9bd59bdb1a710f56627c000006ff044d44d893136f6f2f8931b68c312630d1b624d461893186acd5389308980c98dfe010044f5389367f69787c4d8935136d2f03893044ebf893aaf47e6bc8785ef7c6189351b6a8c346d89376e696e9c22624cc3d1da6718624d461a3b40e24d1db4b19f10747625c0478002260c98000089829a24c4d889833b8666136429e5f126853c0e24c44c153e8ba3fc270a666639f0a630c298db0a630c298db09305312660e94d2f866630c49a14c618532be24c3fd29853010e00002260001930a68b1a0817dd99da7163547a1e8bf03c06dad32c66ce5feb4d2b81976661eeb4c6da9583f87ec4d9fb013636c4d9fb1367ec4d9fb136a44cb19132c6a17dd9986d918686da8c35a630d6993f426cc99fb3267ec26d11b40bee666136a44c8d913236a0b33b3e236a7f41d15e038db3331cb8db186a86da8c3436d3191b35f2f74c693c33318698d46188fa1de98c6da3583b866c4d99b013664ccd84d99333613636c4d99b13666c4d99b13624c0cc49810a69130133c00000c300cc1130318330c6029800331b6210c30668531360cc4d8000c306644c4d8c3032630c089819a24c00db18608981b614dff83300a630c4200036c05de0cd2381b6030c8331861b60cc00000898db03260cc4d8103346d833246da131c0000030c0335e306f03d8330f60cc3d8330f60cc010c306644c30c198db118626c1989b0c30672cc0030c1989b0c306664c1989b0668a9a36ca99236d5b654cd5cb9c8fd6d86d98f4d30670ed9533b654ced86d9533b654ced91531b72cdfbbef036d4adb1b654c76c6da0a6801b68530a9847eefbc001b614c6185334f2df1868dc06d8738c35b61b614d34c17c0c614c3185301b614ca98533b61b60c614c31853436c299130db0a630c000a1b630c29a331860db0a626c36c299930a626c298c345450d7ef34df7b93286572630ca5c9a30ca19a3816b9178c372630cc380ae225994338650ce194338650ce194338618650c618331130518640cd036c0cd66630c4d81230c8db46183328610147ae0c3066e4c38f000000030c19a5982781999318664c0c306644c6189b07b0661ec1987b0661ec199c3030c199430066829a00008086d8532261b614c61800db0a734c36c298c30a667e59e30d138008db1861b614d0cc11c0c614c31853001b614c4d85332614c4d8318530c614d033400036c30c19853136000000c3066a4607e07b0661ec0530006636c30c36c30c36c30c36c30c36c000c306626c30c36c1989b20a68204010021b614c898421b614c30c2984d85318614ccdcb1c61a1f02fe0df011b630c36c29a0981b818c298630a60036c2989b0a664c2989b0630a618c2989303309303312659da054833676461889815f8006b9198186419aa712683340e24d06626c4989b06657c498db0660c306636c198005e00000089819306626c19a2f6beb2f64beb46197b2548c37d630d04035e02ee8cc0c357b02710997b4265ed0997b4265ed0986197b4261865ed48997b2265ed4186a26df589b7d64fd1b6818636d1af46626cbd99342664d0989b2f6891ad8c9192d8d18648c95230db18c34035e0019e466186a44c91913246a0c35136d8c4db6323ea36d448c31b6946691603e1a324668c919a324668c919a30c324668c30c9199334626c9199334626c91a256810ccc618db18636c61a36d18636cccc46d8108cc30c4d8063919861a91325644c95aaaaa830c36c0c30db04da2180b86ac4d9ab013636c30c4d9ab0c313664cd584d993356136819a36c199236d020081020401860cd54c03c0f60cc3d8330f60cc3d83300430c19913084230c4d83313600618331361860ccc983313640cd0000db0c3006d800000c30db0c30db0c30db0c3000db00c306685600e06306618c0530006636c0c306626c19800400244cb73401135554dcd00489929adb9929ad) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9 : 22 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := rdLv WT 9 1 0x140118886
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 22) (nx := stop_x_9) (rdH 189 8 5 64 0 0 0x11135999132599a889aaaa999a8cc8992519b332519a816432644cc991332644cc991332644cc991332644cc9913) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3746990546328661004
def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [9, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 6) (p2 := 15) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127244__k13

theorem PEqualNP.Outside.V_meta_127244__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746990546328661004 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746990546328661004 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127244__k13.upper, PEqualNP.Outside.V_meta_127244__k13.lower⟩
