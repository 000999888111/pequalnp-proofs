import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127344__k13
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

def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 723401728380766730
def w4 : Nat := 6412097810316679420
def w5 : Nat := 11719107999768421026
def w6 : Nat := 17317730714746417236
def w7 : Nat := 12109238270404896780
def w8 : Nat := 18085043209519168250
def w9 : Nat := 12176793295623334140
def w10 : Nat := 18017488184300730890
def w11 : Nat := 12252792698994076170
def w12 : Nat := 17941488780929988860
def w13 : Nat := 12253918616081050126
def w14 : Nat := 17940362863843014904
def w15 : Nat := 17896452097451030620
def w16 : Nat := 12320347724212513530
def w17 : Nat := 17873933755711551500
def w18 : Nat := 12541027473259408906
def w19 : Nat := 18229723555195321596
def w20 : Nat := 12586064156738367146
def w21 : Nat := 18184686871716363356
def w22 : Nat := 45036683478958240
def w23 : Nat := 47851476196393130
def w24 : Nat := 17365019232399323388
def w25 : Nat := 57421771435671756
def w26 : Nat := 67555025218437360
def w27 : Nat := 12316969972951591662
def w28 : Nat := 68680942305411316
def w29 : Nat := 70932776479359228
def w30 : Nat := 11721359833942368938
def w31 : Nat := 12153149036796881064
def w32 : Nat := 18082791375345220338
def w33 : Nat := 17938111029669066992
def w34 : Nat := 360293467831665920
def w35 : Nat := 579847299791587340
def w36 : Nat := 17316604797659443280
def w37 : Nat := 633891319966337228
def w38 : Nat := 5832250510525092080
def w39 : Nat := 642898656662128876
def w40 : Nat := 647402325010024700
def w41 : Nat := 5787213827046133840
def w42 : Nat := 5835628261786013948
def w43 : Nat := 11529390970613309440
def w44 : Nat := 11889684438444975360
def w45 : Nat := 17294086455919964160
def w46 : Nat := 12249977906276641280
def w47 : Nat := 12394095293409307648
def w48 : Nat := 12538212680541974016
def w49 : Nat := 12613086166825742090
def w50 : Nat := 792082670686178046
def w51 : Nat := 864704322795998208
def w52 : Nat := 868082074056920076
def w53 : Nat := 18226345803934399728
def w54 : Nat := 17319982548920365148
def w55 : Nat := 18181309120455441488
def w56 : Nat := 18158790778715962368
def w57 : Nat := 17364456273855836410
def w58 : Nat := 890600415796399196
def w59 : Nat := 1011636502646099466
def w60 : Nat := 12105860519143974912
def w61 : Nat := 1083695196212432650
def w62 : Nat := 12250540864820128258
def w63 : Nat := 2450558539798815234
def w64 : Nat := 2459565876494606882
def w65 : Nat := 18305722958566063626
def w66 : Nat := 14846905667382070794
def w67 : Nat := 17197820544983690922
def w68 : Nat := 18350759642045021866
def w69 : Nat := 6124988953138320640
def w70 : Nat := 18377781652132396810
def w71 : Nat := 18162168529976884236
def w72 : Nat := 6192543978356758000
def w73 : Nat := 6704836252929907980
def w74 : Nat := 18374966859414961920
def w75 : Nat := 8084084684473004080
def w76 : Nat := 9857404096456984780
def w77 : Nat := 9802234159195260936
def w78 : Nat := 9803360076282234892
def w79 : Nat := 9838263505978427528
def w80 : Nat := 9870915101500672252
def w81 : Nat := 17362767398225375476
def w82 : Nat := 14469160484702308556
def w83 : Nat := 12587190073825341102
def w84 : Nat := 3377751260921868
def w85 : Nat := 23644258826453076
def w86 : Nat := 48414434739880108
def w87 : Nat := 48977393283367086
def w88 : Nat := 578721382704613384
def w89 : Nat := 17365582190942810366
def w90 : Nat := 935637099275357436
def w91 : Nat := 17506321826814554866
def w92 : Nat := 17908837185407744136
def w93 : Nat := 18182435037542415444
def w94 : Nat := 66992066674950382
def w95 : Nat := 17298590124267859984
def w96 : Nat := 5497853135693827148
def w97 : Nat := 12658122850304700330
def w98 : Nat := 17651002172490708212
def w99 : Nat := 191968863329059498
def w100 : Nat := 2497847057451721386
def w101 : Nat := 6655295901103053916
def w102 : Nat := 9799982325021313024
def w103 : Nat := 12321473641299487486
def w104 : Nat := 10127624197330734220
def w105 : Nat := 12442509728149187756
def w106 : Nat := 14468034567615334600
def w107 : Nat := 17339123139398922400
def w108 : Nat := 18206079296368868520
def w109 : Nat := 18082228416801733360
def w110 : Nat := 434041037028460038
def w111 : Nat := 17654379923751630080
def w112 : Nat := 1080880403494997760
def w113 : Nat := 14699973487531969536
def w114 : Nat := 18422818335611355050
def w115 : Nat := 5835065303242526970
def w116 : Nat := 768438411859724970
def w117 : Nat := 6147507294877799760
def w118 : Nat := 787579002338282222
def w119 : Nat := 790956753599204090
def w120 : Nat := 912555798992391338
def w121 : Nat := 932259348014435568
def w122 : Nat := 1128731879691390890
def w123 : Nat := 6172840429334713770
def w124 : Nat := 11577242446809702570
def w125 : Nat := 12253355657537563148
def w126 : Nat := 17297464207180886028
def w127 : Nat := 17582321230185296896
def w128 : Nat := 17940925822386501882
def w129 : Nat := 940140767623253260
def w130 : Nat := 17721934948970067440
def w131 : Nat := 1012762419733073422
def w132 : Nat := 18378344610675883788
def w133 : Nat := 1083132237668945672
def w134 : Nat := 1084258154755919628
def w135 : Nat := 4899991162510656512
def w136 : Nat := 4919131752989213764
def w137 : Nat := 11574427654092267680
def w138 : Nat := 17149969068787297792
def w139 : Nat := 6076574518398440532
def w140 : Nat := 6123863036051346684
def w141 : Nat := 15982393049595305420
def w142 : Nat := 6126114870225294596
def w143 : Nat := 6144129543616877892
def w144 : Nat := 15995904054638992892
def w145 : Nat := 6510615555426900570
def w146 : Nat := 18400299993871875930
def w147 : Nat := 6722850926321491276
def w148 : Nat := 6727354594669387100
def w149 : Nat := 6848390681519087370
def w150 : Nat := 7378697629483820646
def w151 : Nat := 8102099357864587376
def w152 : Nat := 8574984534393648896
def w153 : Nat := 9839389423065401484
def w154 : Nat := 12154274953883855020
def w155 : Nat := 12172289627275438316
def w156 : Nat := 18442521884633399280
def w157 : Nat := 15924971278159633664
def w158 : Nat := 17152783861504732682
def w159 : Nat := 12541590431802895884
def w160 : Nat := 14323354221939181254
def w161 : Nat := 15046755950319947984
def w162 : Nat := 17657194716469064970
def w163 : Nat := 17676898265491109200
def w164 : Nat := 17799060269427783426
def w165 : Nat := 18161042612889910280
def w166 : Nat := 18233101306456243464
def w167 : Nat := 15914838024376868060
def w168 : Nat := 15928349029420555532
def w169 : Nat := 17072280789786094828
def w170 : Nat := 18234227223543217420
def w171 : Nat := 18301782248761654780
def w172 : Nat := 17795682518166861558
def w173 : Nat := 17870556004450629632
def w174 : Nat := 18288271243717967308
def w175 : Nat := 17555862178641408930
def w176 : Nat := 18154287110368066544
def w177 : Nat := 2814792717434890
def w178 : Nat := 45599642022445218
def w179 : Nat := 47288517652906152
def w180 : Nat := 13892690936171643084
def w181 : Nat := 70369817935872250
def w182 : Nat := 144680345676153346
def w183 : Nat := 14178673876263027908
def w184 : Nat := 146932179850101258
def w185 : Nat := 14902075604643794638
def w186 : Nat := 579284341248100362
def w187 : Nat := 624321024727058602
def w188 : Nat := 720586935663331840
def w189 : Nat := 721149894206818818
def w190 : Nat := 722838769837279752
def w191 : Nat := 12259548201515919906
def w192 : Nat := 12288259087233755784
def w193 : Nat := 12295014589755599520
def w194 : Nat := 17798497310884296448
def w195 : Nat := 18230849472282295552
def w196 : Nat := 18375529817958448898
def w197 : Nat := 18377218693588909832
def w198 : Nat := 724527645467740686
def w199 : Nat := 778571665642490574
def w200 : Nat := 795460421947099914
def w201 : Nat := 913681716079365294
def w202 : Nat := 17510262536618963712
def w203 : Nat := 5836754178872987904
def w204 : Nat := 6701458501668986112
def w205 : Nat := 9847833801217706154
def w206 : Nat := 11673508357745975808
def w207 : Nat := 12252229740450589192
def w208 : Nat := 13522827173100698538
def w209 : Nat := 17577817561837401072
def w210 : Nat := 18014673391583296000
def w211 : Nat := 18134583561346022314
def w212 : Nat := 18384537154654240546
def w213 : Nat := 18420566501437407138
def w214 : Nat := 18423944252698329006
def w215 : Nat := 18445336677350834170
def w216 : Nat := 1075813776603614958
def w217 : Nat := 3472328296227680304
def w218 : Nat := 12610271374108307200
def w219 : Nat := 18397485201154441040
def w220 : Nat := 18394107449893519172
def w221 : Nat := 2464069544842502706
def w222 : Nat := 2518113565017252594
def w223 : Nat := 3038287259199220266
def w224 : Nat := 3396328892856938274
def w225 : Nat := 3511172435728281786
def w226 : Nat := 3673304496252531450
def w227 : Nat := 4254277713131092746
def w228 : Nat := 4551519824092217130
def w229 : Nat := 4955161099772380356
def w230 : Nat := 4966983229185606894
def w231 : Nat := 4968672104816067828
def w232 : Nat := 5642533481369980494
def w233 : Nat := 5711777382218878788
def w234 : Nat := 5826620925090222300
def w235 : Nat := 6052930259571987456
def w236 : Nat := 9982943851654580874
def w237 : Nat := 6269106340270987008
def w238 : Nat := 6866968313454157644
def w239 : Nat := 8246779703540740722
def w240 : Nat := 8309268101867795280
def w241 : Nat := 8444378152304670000
def w242 : Nat := 8584554829632927522
def w243 : Nat := 8606510212828919664
def w244 : Nat := 17216961135462248174
def w245 : Nat := 9856278179370010824
def w246 : Nat := 9869789184413698296
def w247 : Nat := 10342674360942759816
def w248 : Nat := 11574990612635754658
def w249 : Nat := 11576679488266215592
def w250 : Nat := 11595820078744772844
def w251 : Nat := 11718545041224934048
def w252 : Nat := 18432388630850633676
def w253 : Nat := 12150897202622933152
def w254 : Nat := 14738254668489084040
def w255 : Nat := 14754017507706719424
def w256 : Nat := 13455272147882261178
def w257 : Nat := 16927600444109941482
def w258 : Nat := 17207953798766456526
def w259 : Nat := 12322036599842974464
def w260 : Nat := 12649678472152395660
def w261 : Nat := 12943542831852598176
def w262 : Nat := 13416428008381659696
def w263 : Nat := 13474975696904305408
def w264 : Nat := 13524516048731159472
def w265 : Nat := 13889313184910721216
def w266 : Nat := 13901135314323947754
def w267 : Nat := 14482108531202509050
def w268 : Nat := 14954993707731570570
def w269 : Nat := 15402545749803718080
def w270 : Nat := 15625477333024561368
def w271 : Nat := 15875430926332779600
def w272 : Nat := 15963252459116748168
def w273 : Nat := 15983518966682279376
def w274 : Nat := 16208139425533583598
def w275 : Nat := 16493559407081481444
def w276 : Nat := 16915778314696714944
def w277 : Nat := 17050888365133589664
def w278 : Nat := 17153909778591706638
def w279 : Nat := 17169109659265855044
def w280 : Nat := 17213020425657839328
def w281 : Nat := 17447774138291909154
def w282 : Nat := 17508573660988502778
def w283 : Nat := 17601461820663854148
def w284 : Nat := 17699416607230588320
def w285 : Nat := 17709549861013353924
def w286 : Nat := 17723060866057041396
def w287 : Nat := 18028747355170470450
def w288 : Nat := 18037191733322775120
def w289 : Nat := 18070969245931993800
def w290 : Nat := 18084480250975681272
def w291 : Nat := 18398611118241414996
def w292 : Nat := 18413248040372076424
def w293 : Nat := 18422255377067868072
def w294 : Nat := 3674993371882992384
def w295 : Nat := 922126094231669964
def w296 : Nat := 3617008641903833650
def w297 : Nat := 14703351238792891404
def w298 : Nat := 18062524867779689130
def w299 : Nat := 14770906264011328764
def w300 : Nat := 18216212550151634124
def w301 : Nat := 192337225494254
def w302 : Nat := 6537637565514275514
def w303 : Nat := 5769391490880044798
def w304 : Nat := 11836766335357199428
def w305 : Nat := 17452277806639804978
def w306 : Nat := 18446462603027742720
def w307 : Nat := 17293836643442101452
def w308 : Nat := 12605204747216924398
def w309 : Nat := 18220716218499529948
def w310 : Nat := 18446474328288463530
def w311 : Nat := 12609708415564820222
def w312 : Nat := 14070312864972
def w313 : Nat := 17293822573129236480
def w314 : Nat := 5769199153654550544
def w315 : Nat := 225176545447116
def w316 : Nat := 262705969688302
def w317 : Nat := 11683078652985254434
def w318 : Nat := 17913340853755639960
def w319 : Nat := 153877674545295086
def w320 : Nat := 307375364743889988
def w321 : Nat := 461063047115834982
def w322 : Nat := 12605012409991430144
def w323 : Nat := 18374403900871474942
def w324 : Nat := 6691325247886220508
def w325 : Nat := 768614333720210090
def w326 : Nat := 12297834072577322734
def w327 : Nat := 768619023824498414
def w328 : Nat := 768689392568692462
def w329 : Nat := 768706984754740974
def w330 : Nat := 5922886836026495538
def w331 : Nat := 17605696847397257216
def w332 : Nat := 17678035916428738560
def w333 : Nat := 11529402695874030250
def w334 : Nat := 12144141700101089416
def w335 : Nat := 18067028536127584954
def w336 : Nat := 17605789567151264852
def w337 : Nat := 17605965489011749972
def w338 : Nat := 1152640029898506240
def w339 : Nat := 18446476673340607692
def w340 : Nat := 1152651755159227050
def w341 : Nat := 12297641735351828480
def w342 : Nat := 12681866803912051370
def w343 : Nat := 6148825557780202564
def w344 : Nat := 6845012930258165502
def w345 : Nat := 12451517064844979404
def w346 : Nat := 18215943977256618120
def w347 : Nat := 17294100526232829132
def w348 : Nat := 17759653171383694966
def w349 : Nat := 18215948667360906444
def w350 : Nat := 187647121205930
def w351 : Nat := 189992173350092
def w352 : Nat := 791220636389931770
def w353 : Nat := 6076759957906455804
def w354 : Nat := 268641614492756
def w355 : Nat := 277953103592652
def w356 : Nat := 5787403544341576924
def w357 : Nat := 18084954973711018682
def w358 : Nat := 18062515487571112482
def w359 : Nat := 230530351031845410
def w360 : Nat := 624026707798064380
def w361 : Nat := 723618074473451214
def w362 : Nat := 5787390436101386480
def w363 : Nat := 6148895926524396612
def w364 : Nat := 17307597460963651632
def w365 : Nat := 12297904441321516782
def w366 : Nat := 922337200464252108
def w367 : Nat := 12605275115961118446
def w368 : Nat := 4394454390459350268
def w369 : Nat := 18374686483949813760
def w370 : Nat := 768443101964013294
def w371 : Nat := 768654208196595438
def w372 : Nat := 790947098512720434
def w373 : Nat := 5533882482476993740
def w374 : Nat := 1075989698464100078
def w375 : Nat := 1076060067208294126
def w376 : Nat := 1152827677019712170
def w377 : Nat := 1464818130153116756
def w378 : Nat := 4539134736135503614
def w379 : Nat := 5687570164848938734
def w380 : Nat := 6555652238905858810
def w381 : Nat := 11529407385978318574
def w382 : Nat := 18215934597048041472
def w383 : Nat := 12451519409897123566
def w384 : Nat := 12840521418394481202
def w385 : Nat := 13762647512626151166
def w386 : Nat := 14142644529479861316
def w387 : Nat := 14911082941339586286
def w388 : Nat := 16141163774223642350
def w389 : Nat := 16448522723602523204
def w390 : Nat := 18084822448200102450
def w391 : Nat := 18085033554432684594
def w392 : Nat := 17601193247768838144
def w393 : Nat := 17678040606533026884
def w394 : Nat := 17678251712765609028
def w395 : Nat := 17678304489323754564
def w396 : Nat := 17452066700407222834
def w397 : Nat := 17294098181180684970
def w398 : Nat := 935900982066085116
def w399 : Nat := 18446650250148948650
def w400 : Nat := 1075809086499326634
def w401 : Nat := 12297653460612549290
def w402 : Nat := 14757184152735059148
def w403 : Nat := 17361464872083148880
def w404 : Nat := 18229538115687306324
def w405 : Nat := 2459715994191571626
def w406 : Nat := 3074316605982386858
def w407 : Nat := 4919281870686178508
def w408 : Nat := 9838338564826909900
def w409 : Nat := 10145638870722317516
def w410 : Nat := 12681855078651330560
def w411 : Nat := 13835283235048836300
def w412 : Nat := 14757245141270676548
def w413 : Nat := 17293998494989721600
def w414 : Nat := 18446550563957985280
def w415 : Nat := 12297917343403276970
def w416 : Nat := 12682042725772536490
def w417 : Nat := 3617079285525934706
def w418 : Nat := 3617219748136415794
def w419 : Nat := 4231759371391613626
def w420 : Nat := 4249764389696713266
def w421 : Nat := 14757320200119158920
def w422 : Nat := 12297679264776069666
def w423 : Nat := 6076750440258925652
def w424 : Nat := 6700323066934482004
def w425 : Nat := 10416984888683040912
def w426 : Nat := 8228765030149157426
def w427 : Nat := 8246709059918639666
def w428 : Nat := 12297922033507565294
def w429 : Nat := 17361376773713952816
def w430 : Nat := 13455122030185296434
def w431 : Nat := 18446474397007940282
def w432 : Nat := 15300087294889088084
def w433 : Nat := 15914687906679903316
def w434 : Nat := 17216773488341042244
def w435 : Nat := 18216119899117103240
def w436 : Nat := 18216207860047345800
def w437 : Nat := 16415365009134
def w438 : Nat := 14757170082422194176
def w439 : Nat := 14901859258551110154
def w440 : Nat := 205308026731194
def w441 : Nat := 263882790727680
def w442 : Nat := 268572895016004
def w443 : Nat := 12297644080403972642
def w444 : Nat := 280375465148160
def w445 : Nat := 48038393173158570
def w446 : Nat := 6149008514797120170
def w447 : Nat := 15987084373654341768
def w448 : Nat := 67642986148679920
def w449 : Nat := 384218033403790404
def w450 : Nat := 1152654100211371212
def w451 : Nat := 5787368359969479900
def w452 : Nat := 723578337436019370
def w453 : Nat := 768436066807580808
def w454 : Nat := 18446687779573189836
def w455 : Nat := 6072070850050544708
def w456 : Nat := 13835269164735971328
def w457 : Nat := 772942080207620794
def w458 : Nat := 3381691970726276846
def w459 : Nat := 18446471983236319368
def w460 : Nat := 1075797361238605824
def w461 : Nat := 17370665241789136896
def w462 : Nat := 18446479018392751854
def w463 : Nat := 18446726485818470400
def w464 : Nat := 1081144286285725440
def w465 : Nat := 14987925609999486702
def w466 : Nat := 17361376567555522560
def w467 : Nat := 11529393315665453602
def w468 : Nat := 12682047415876824814
def w469 : Nat := 1229801702959424034
def w470 : Nat := 3458520569073312290
def w471 : Nat := 3472480621537835706
def w472 : Nat := 3472553472773127420
def w473 : Nat := 3616990980998308386
def w474 : Nat := 18014585430653053440
def w475 : Nat := 5764695485306654720
def w476 : Nat := 6148820867675914240
def w477 : Nat := 17361553176610775200
def w478 : Nat := 18374873400926579200
def w479 : Nat := 3617229403222899450
def w480 : Nat := 4249774044783196922
def w481 : Nat := 12731870419501494448
def w482 : Nat := 5642674768614182606
def w483 : Nat := 5764401108248118340
def w484 : Nat := 5787401474167339770
def w485 : Nat := 11578931322440163504
def w486 : Nat := 12369980804383309824
def w487 : Nat := 18446555322781750356
def w488 : Nat := 15987196961927065326
def w489 : Nat := 9548902814626120836
def w490 : Nat := 18446561945621322330
def w491 : Nat := 6533133897166379690
def w492 : Nat := 6700332584582012156
def w493 : Nat := 6944656592455360608
def w494 : Nat := 7378585041211097088
def w495 : Nat := 17216698429492559872
def w496 : Nat := 11067877561816645632
def w497 : Nat := 15986934255957377024
def w498 : Nat := 8246920990784942834
def w499 : Nat := 8391460049216894068
def w500 : Nat := 11574515958619894000
def w501 : Nat := 9983018910503063246
def w502 : Nat := 10376162186597730440
def w503 : Nat := 12297652773417781770
def w504 : Nat := 17216709467558513162
def w505 : Nat := 17216886076613765802
def w506 : Nat := 17216925951090151150
def w507 : Nat := 12465028069888666876
def w508 : Nat := 12682330067674640384
def w509 : Nat := 13310591802206107832
def w510 : Nat := 13455342791504362234
def w511 : Nat := 14467963923993233544
def w512 : Nat := 17216890766718054126
def w513 : Nat := 14901934317399592526
def w514 : Nat := 17153834994621131274
def w515 : Nat := 17216714844857569006
def w516 : Nat := 17298590399145766992
def w517 : Nat := 17601268306617320516
def w518 : Nat := 18216027248082572356
def w519 : Nat := 18216203169943057476
def w520 : Nat := 18084779326728440570
def w521 : Nat := 18084972565897067194
def w522 : Nat := 18229459672404593916
def w523 : Nat := 17294086799517347920
def w524 : Nat := 18084954904991541930
def w525 : Nat := 18017400223370488330
def w526 : Nat := 18229630835441313960
def w527 : Nat := 260498356497644
def w528 : Nat := 264913582878960
def w529 : Nat := 278159262022908
def w530 : Nat := 66991774617174186
def w531 : Nat := 9838301035402668714
def w532 : Nat := 12297791853048793224
def w533 : Nat := 12297917687000660730
def w534 : Nat := 13527593556008217258
def w535 : Nat := 67607801776582896
def w536 : Nat := 70369474338488490
def w537 : Nat := 345656545701004492
def w538 : Nat := 614750729487779976
def w539 : Nat := 17361429550272098352
def w540 : Nat := 723543015624968842
def w541 : Nat := 14178532589018825796
def w542 : Nat := 14902110926454845166
def w543 : Nat := 868294004923223244
def w544 : Nat := 1013009672410427118
def w545 : Nat := 1157442765409226768
def w546 : Nat := 1220494122279768304
def w547 : Nat := 14757183328101338124
def w548 : Nat := 2459583537400132146
def w549 : Nat := 2459707163738808994
def w550 : Nat := 17506330657267317498
def w551 : Nat := 2459791053040053998
def w552 : Nat := 2459795468266435314
def w553 : Nat := 3472540227093983472
def w554 : Nat := 3689517697150995660
def w555 : Nat := 4340410370284600380
def w556 : Nat := 17294102948594384640
def w557 : Nat := 17650732843681447936
def w558 : Nat := 17723071912712929280
def w559 : Nat := 18229445395933298688
def w560 : Nat := 15987159432502824140
def w561 : Nat := 4991470822020695108
def w562 : Nat := 5714861512335508548
def w563 : Nat := 5787249148857184368
def w564 : Nat := 5787355114290335952
def w565 : Nat := 6076556857492915268
def w566 : Nat := 18446473641093696010
def w567 : Nat := 6727546665606908940
def w568 : Nat := 6872222596056680970
def w569 : Nat := 6872295447291972684
def w570 : Nat := 12659524727630441130
def w571 : Nat := 14974412466062085324
def w572 : Nat := 17216923606038006988
def w573 : Nat := 9982802564410378762
def w574 : Nat := 9982941644041390216
def w575 : Nat := 18446614928337898122
def w576 : Nat := 9991951188350372522
def w577 : Nat := 10127619782104352904
def w578 : Nat := 10344636989198796936
def w579 : Nat := 11574511543393512684
def w580 : Nat := 11718966712524218914
def w581 : Nat := 12153113714985830536
def w582 : Nat := 12153241756550888700
def w583 : Nat := 17216925813651197646
def w584 : Nat := 18085034379066405618
def w585 : Nat := 12586998011477753856
def w586 : Nat := 12587011257156897804
def w587 : Nat := 12587260717447442158
def w588 : Nat := 12659491613432581260
def w589 : Nat := 13450768479534365354
def w590 : Nat := 14450019894223751304
def w591 : Nat := 18374910784321932288
def w592 : Nat := 14974339614826793610
def w593 : Nat := 16141147358858633216
def w594 : Nat := 16861734294521965056
def w595 : Nat := 16909585770718358186
def w596 : Nat := 17005851681654631424
def w597 : Nat := 17149894301996591616
def w598 : Nat := 17149931685391944704
def w599 : Nat := 17216713882784894478
def w600 : Nat := 17216735958916801058
def w601 : Nat := 17216890491840147118
def w602 : Nat := 17222027762353630976
def w603 : Nat := 17294033679361818624
def w604 : Nat := 18062436906849446570
def w605 : Nat := 17506092235042726434
def w606 : Nat := 17650807902529930308
def w607 : Nat := 17940239237504338056
def w608 : Nat := 18158738002157816832
def w609 : Nat := 14757448035525786828
def w610 : Nat := 15910334356028972236
def w611 : Nat := 17063273453090303180
def w612 : Nat := 18216159773593488588
def w613 : Nat := 3689292520605548544
def w614 : Nat := 1085086035472220160
def w615 : Nat := 2314885530818453536
def w616 : Nat := 18446500132451983906
def w617 : Nat := 3458817291183992832
def w618 : Nat := 3689330050029789730
def w619 : Nat := 3689345503322124336
def w620 : Nat := 4629771061636907072
def w621 : Nat := 6148909172203540560
def w622 : Nat := 9259542123273814144
def w623 : Nat := 11574438692158220970
def w624 : Nat := 12297818344407081120
def w625 : Nat := 13889326430589865164
def w626 : Nat := 13889366167627297008
def w627 : Nat := 14757382013288497344
def w628 : Nat := 14757432788391882478
def w629 : Nat := 14757448241684217084
def w630 : Nat := 16204198715729174752
def w631 : Nat := 17361588498421825728
def w632 : Nat := 18229670572478745804
def w633 : Nat := 18374950366740541440
def w634 : Nat := 18446727516610621680
def w635 : Nat := 18446744069414584320

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 5 15 s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_0 : List (List Nat) := []
theorem s0_l_0 : LevelN true s0_T 0 s0_d_0 := LevelN_nil true s0_T 0
def s0_d_1 : List (List Nat) := []
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := LevelN_nil true s0_T 1
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 0 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := s0_x_1) (decHints s0_P 0 []) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 7957419012188434030
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 4681 32767 s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_0 : List (List Nat) := []
theorem s1_l_0 : LevelN true s1_T 0 s1_d_0 := LevelN_nil true s1_T 0
def s1_d_1 : List (List Nat) := []
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := LevelN_nil true s1_T 1
def s1_d_2 : List (List Nat) := []
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := LevelN_nil true s1_T 2
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 0 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := s1_x_2) (decHints s1_P 2 [480]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12876550765177647794
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,4,5,7],[0,2,3,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 4369 65535 s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_0 : List (List Nat) := []
theorem s2_l_0 : LevelN true s2_T 0 s2_d_0 := LevelN_nil true s2_T 0
def s2_d_1 : List (List Nat) := []
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := LevelN_nil true s2_T 1
def s2_d_2 : List (List Nat) := []
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := LevelN_nil true s2_T 2
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 0 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := s2_x_2) (decHints s2_P 0 []) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 2748926567846913574
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,2,5],[0,3,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 31 3 5 1057 32767 s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_0 : List (List Nat) := []
theorem s3_l_0 : LevelN true s3_T 0 s3_d_0 := LevelN_nil true s3_T 0
def s3_d_1 : List (List Nat) := []
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := LevelN_nil true s3_T 1
def s3_d_2 : List (List Nat) := []
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := LevelN_nil true s3_T 2
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 0 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := s3_x_2) (decHints s3_P 2 [480]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 17795682518166861558
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,2,4,5,6,7],[0,3])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 3 6 2 1365 4095 s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_0 : List (List Nat) := []
theorem s4_l_0 : LevelN true s4_T 0 s4_d_0 := LevelN_nil true s4_T 0
def s4_d_1 : List (List Nat) := []
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := LevelN_nil true s4_T 1
def s4_d_2 : List (List Nat) := []
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := LevelN_nil true s4_T 2
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 0 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := s4_x_2) (decHints s4_P 2 [480]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 5931894172722287186
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,4,6],[0,2,3,5,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 3 5 1057 32767 s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_0 : List (List Nat) := []
theorem s5_l_0 : LevelN true s5_T 0 s5_d_0 := LevelN_nil true s5_T 0
def s5_d_1 : List (List Nat) := []
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := LevelN_nil true s5_T 1
def s5_d_2 : List (List Nat) := []
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := LevelN_nil true s5_T 2
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 0 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := s5_x_2) (decHints s5_P 2 [480]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 16348879061405328098
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 4369 65535 s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_0 : List (List Nat) := []
theorem s6_l_0 : LevelN true s6_T 0 s6_d_0 := LevelN_nil true s6_T 0
def s6_d_1 : List (List Nat) := []
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := LevelN_nil true s6_T 1
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 0 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := s6_x_1) (decHints s6_P 0 []) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 5978056773288219382
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3],true) := mkSlice (w := 2) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (12297829382473034410,3,[1,2,3],true) := mkSlice (w := 1) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],true),(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,3,[1,2,3],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,4,5,6,7,9,12,14],[0,3,8,10,11,13,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 6 6 127 9 7 72624976668147841 9223372036854775807 s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4,5,10,14,12,8,28,6,75,53,24,97],[9,13,20,51,78,172,195,196,7,15,22,25,29,31,35,39],[44,82,155,27,34,47,64,67,70,72,76,88,200,228,11,18],[21,23,36,37,52,54,57,77,83,85,91,94,111,131,139,190],[202,233,381,16,17,19,30,32,33,45,48,50,55,56,65,68],[73,80,90,92,93,101,106,147,149,151,156,169,175,194,199,222],[232,249,264,308,371,26,38,41,43,49,61,63,69,79,81,84],[86,89,96,105,110,117,124,125,134,153,163,171,173,188,193,205],[208,213,226,238,247,267,273,287,304,311,312,338,341,359,361,494],[40,42,46,59,60,66,71,74,95,100,109,120,121,123,130,135],[136,140,142,144,148,150,152,160,161,164,166,170,174,176,177,178],[183,184,192,201,204,209,211,212,214,215,217,219,220,223,224,227],[231,239,241,244,265,291,303,305,310,323,325,334,87,98,103,104],[113,115,116,122,126,127,128,129,133,137,138,143,145,146,154,159],[162,165,167,179,180,185,186,187,191,198,210,218,225,230,242,243],[251,257,259,260,268,276,280,296,307,315,326,333,339,344,347,348],[360,368,376,383,409,487,584,587,592,604,612]]
def s7_d_0 : List (List Nat) := []
theorem s7_l_0 : LevelN true s7_T 0 s7_d_0 := LevelN_nil true s7_T 0
def s7_x_0 := toC16 s7_d_0
theorem s7_n_0 : 0 = s7_d_0.length := rfl
def s7_d_1 : List (List Nat) := [[w3,w4],[w5,w6],[w7,w8],[w9,w10],[w11,w12],[w13,w14],[w0,w15],[w16,w17],[w18,w19],[w20,w21]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := s7_x_0) (decHints s7_P 0 []) s7_cfg s7_l_0 s7_n_0 rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 10 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w22,w0,w12],[w23,w5,w24],[w25,w11,w14],[w26,w9,w8],[w26,w11,w12],[w26,w0,w17],[w26,w0,w12],[w26,w27,w14],[w26,w16,w12],[w26,w20,w19],[w28,w5,w2],[w28,w0,w14],[w29,w30,w2],[w29,w31,w32],[w29,w0,w33],[w34,w11,w19],[w35,w11,w2],[w35,w0,w36],[w37,w3,w38],[w37,w11,w2],[w39,w0,w2],[w40,w3,w41],[w40,w0,w2],[w3,w42,w1],[w3,w42,w19],[w3,w43,w12],[w3,w44,w19],[w3,w9,w45],[w3,w46,w12],[w3,w47,w19],[w3,w48,w19],[w3,w49,w19],[w50,w31,w2],[w51,w11,w19],[w51,w0,w21],[w52,w11,w53],[w52,w0,w6],[w52,w0,w54],[w52,w0,w55],[w52,w16,w56],[w52,w48,w57],[w52,w18,w2],[w52,w20,w36],[w58,w0,w56],[w59,w60,w19],[w59,w46,w19],[w61,w62,w19],[w61,w11,w19],[w63,w11,w24],[w64,w11,w24],[w41,w19,w65],[w38,w9,w0],[w38,w0,w12],[w38,w1,w66],[w38,w67,w19],[w38,w19,w68],[w69,w11,w12],[w69,w12,w70],[w69,w10,w19],[w69,w8,w71],[w72,w0,w12],[w72,w8,w19],[w73,w2,w70],[w73,w57,w74],[w75,w76,w11],[w77,w11,w24],[w78,w11,w2],[w79,w11,w24],[w79,w13,w2],[w76,w11,w2],[w76,w11,w12],[w80,w11,w2],[w7,w0,w2],[w9,w11,w2],[w62,w81,w19],[w11,w0,w12],[w11,w82,w2],[w11,w1,w12],[w11,w2,w12],[w11,w24,w19],[w11,w12],[w11,w12,w74],[w0,w49,w19],[w0,w2,w17],[w0,w24,w71],[w0,w17,w12],[w0,w12,w70],[w18,w1,w2],[w83,w19,w70]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 10) (nx := s7_x_1) (decHints s7_P 49 [7738264341339102086,6560349792194233959,8506876074283175542,7594825022433745767,30478]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 16384 in
theorem s7_n_2 : 89 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w84,w23,w5,w2],[w84,w52,w0,w36],[w84,w0,w2,w56],[w85,w62,w2,w19],[w22,w76,w0,w2],[w23,w25,w5,w2],[w23,w35,w0,w2],[w23,w52,w0,w24],[w23,w52,w0,w53],[w23,w52,w48,w2],[w23,w52,w20,w2],[w23,w61,w0,w19],[w23,w73,w2,w74],[w23,w9,w0,w2],[w23,w0,w2,w12],[w86,w0,w2,w19],[w87,w88,w0,w2],[w87,w52,w0,w36],[w87,w52,w0,w2],[w87,w52,w0,w89],[w87,w52,w0,w19],[w87,w5,w0,w2],[w87,w0,w2,w19],[w25,w26,w0,w14],[w25,w3,w38,w1],[w25,w52,w0,w36],[w25,w90,w0,w2],[w25,w63,w11,w2],[w25,w64,w11,w2],[w25,w38,w0,w19],[w25,w77,w11,w2],[w25,w79,w11,w2],[w25,w11,w2,w19],[w25,w0,w45,w91],[w25,w0,w2,w92],[w25,w0,w2,w71],[w25,w0,w2,w93],[w94,w88,w0,w2],[w94,w52,w0,w95],[w94,w52,w0,w89],[w94,w96,w0,w2],[w94,w79,w46,w2],[w94,w5,w0,w2],[w94,w0,w2,w14],[w26,w34,w0,w19],[w26,w35,w0,w2],[w26,w51,w0,w19],[w26,w52,w0,w56],[w26,w52,w0,w53],[w26,w61,w0,w19],[w26,w64,w0,w24],[w26,w69,w8,w19],[w26,w75,w76,w0],[w26,w78,w0,w2],[w26,w79,w0,w24],[w26,w79,w27,w2],[w26,w76,w11,w2],[w26,w76,w0,w12],[w26,w76,w16,w2],[w26,w80,w0,w2],[w26,w9,w0,w2],[w26,w0,w97,w19],[w26,w0,w1,w12],[w26,w0,w2,w12],[w26,w0,w24,w19],[w26,w0,w12],[w26,w0,w12,w74],[w28,w88,w0,w2],[w28,w52,w0,w98],[w28,w64,w0,w2],[w28,w0,w2,w19],[w29,w99,w0,w2],[w29,w88,w0,w2],[w29,w3,w41,w1],[w29,w3,w41,w19],[w29,w3,w31,w2],[w29,w51,w0,w2],[w29,w52,w0,w45],[w29,w52,w0,w24],[w29,w90,w0,w2],[w29,w61,w0,w19],[w29,w100,w0,w2],[w29,w96,w0,w2],[w29,w38,w0,w19],[w29,w101,w0,w2],[w29,w102,w0,w2],[w29,w79,w62,w2],[w29,w79,w103,w2],[w29,w80,w0,w2],[w29,w104,w0,w2],[w29,w5,w0,w2],[w29,w60,w0,w2],[w29,w31,w62,w2],[w29,w31,w103,w2],[w29,w31,w2,w8],[w29,w9,w0,w2],[w29,w11,w2,w19],[w29,w0,w105,w2],[w29,w0,w106,w2],[w29,w0,w107,w19],[w29,w0,w2,w14],[w29,w0,w2,w12],[w29,w0,w2,w71],[w29,w0,w2,w93],[w29,w0,w2,w108],[w29,w0,w2,w53],[w29,w0,w81,w19],[w29,w0,w109,w19],[w29,w0,w32,w19],[w29,w16,w2,w19],[w34,w11,w1,w2],[w110,w0,w2,w74],[w35,w46,w0,w2],[w35,w0,w45,w2],[w35,w0,w2,w111],[w37,w3,w43,w2],[w37,w3,w46,w2],[w37,w0,w2,w70],[w40,w3,w0,w2],[w40,w0,w1,w2],[w40,w0,w2],[w40,w0,w2,w111],[w40,w0,w2,w19],[w40,w0,w2,w74],[w3,w52,w48,w2],[w3,w112,w46,w19],[w3,w41,w111,w19],[w3,w41,w56,w19],[w3,w41,w19,w70],[w3,w38,w113,w1],[w3,w38,w1,w111],[w3,w38,w1,w70],[w3,w38,w1,w114],[w3,w115,w1,w74],[w3,w69,w45,w19],[w3,w69,w12,w74],[w3,w72,w1,w2],[w3,w73,w2,w74],[w3,w76,w46,w2],[w3,w44,w1,w2],[w3,w9,w2,w74],[w3,w46,w1,w24],[w3,w0,w111,w12],[w3,w0,w12,w74],[w3,w48,w1,w2],[w3,w83,w19,w74],[w3,w49,w1,w2],[w3,w97,w19,w74],[w116,w117,w1,w2],[w118,w0,w1,w2],[w119,w69,w1,w2],[w50,w0,w1,w2],[w50,w0,w2,w19],[w51,w52,w0,w36],[w51,w11,w1,w2],[w52,w120,w0,w2],[w52,w121,w0,w2],[w52,w112,w46,w8],[w52,w122,w0,w2],[w52,w41,w0,w111],[w52,w41,w0,w56],[w52,w69,w11,w2],[w52,w69,w0,w36],[w52,w69,w45,w8],[w52,w69,w2,w70],[w52,w69,w57,w74],[w52,w123,w0,w2],[w52,w123,w2,w74],[w52,w72,w0,w2],[w52,w124,w8,w74],[w52,w5,w2,w70],[w52,w5,w57,w74],[w52,w31,w8,w74],[w52,w46,w0,w24],[w52,w46,w0,w53],[w52,w46,w20,w2],[w52,w46,w67,w2],[w52,w46,w57,w74],[w52,w11,w113,w2],[w52,w11,w2,w70],[w52,w11,w2,w114],[w52,w125,w0,w2],[w52,w0,w48,w2],[w52,w0,w48,w19],[w52,w0,w113,w36],[w52,w0,w45,w24],[w52,w0,w126,w2],[w52,w0,w36,w114],[w52,w0,w2,w111],[w52,w0,w2,w70],[w52,w0,w57,w74],[w52,w0,w89,w74],[w52,w0,w127,w98],[w52,w0,w111,w8],[w52,w0,w111,w19],[w52,w0,w128,w74],[w52,w0,w8,w56],[w52,w0,w56,w53],[w52,w0,w93,w74],[w52,w0,w19,w70],[w52,w48,w20,w2],[w52,w48,w2,w8],[w52,w83,w2,w70],[w52,w83,w57,w74],[w90,w69,w0,w2],[w90,w0,w113,w2],[w90,w0,w2,w56],[w90,w0,w2,w114],[w129,w0,w130,w74],[w59,w46,w1,w2],[w59,w0,w56,w19],[w59,w0,w19,w74],[w131,w0,w14,w74],[w112,w0,w19,w70],[w112,w0,w19,w132],[w133,w0,w19,w74],[w61,w38,w0,w1],[w61,w69,w19,w74],[w61,w46,w0,w19],[w61,w46,w19,w74],[w61,w0,w45,w19],[w61,w0,w56,w19],[w61,w0,w19,w74],[w61,w0,w19,w70],[w134,w0,w14,w74],[w122,w0,w2,w19],[w135,w11,w1,w2],[w136,w137,w91,w74],[w96,w0,w138,w2],[w96,w0,w2,w111],[w96,w0,w2,w56],[w96,w0,w2,w70],[w96,w0,w57,w74],[w41,w0,w19,w70],[w38,w69,w0,w19],[w38,w0,w113,w19],[w38,w0,w1,w24],[w38,w0,w56,w19],[w38,w0,w19,w114],[w42,w0,w1,w2],[w42,w0,w2,w19],[w139,w5,w2,w74],[w140,w0,w113,w2],[w140,w0,w2,w56],[w69,w76,w11,w2],[w69,w76,w2,w70],[w69,w11,w141,w2],[w69,w11,w2,w19],[w69,w0,w2,w71],[w69,w1,w2,w10],[w69,w141,w2,w70],[w69,w2,w19,w70],[w142,w5,w2,w74],[w143,w5,w2,w74],[w123,w0,w2,w19],[w123,w2,w19,w74],[w72,w78,w0,w2],[w72,w0,w144,w2],[w72,w0,w2,w19],[w72,w1,w2,w8],[w145,w44,w0,w1],[w145,w0,w1,w111],[w145,w0,w1,w70],[w145,w0,w1,w146],[w145,w1,w2,w111],[w145,w1,w2,w70],[w101,w0,w2,w56],[w73,w0,w2,w74],[w73,w2,w8,w74],[w73,w2,w74,w114],[w147,w0,w2,w74],[w148,w0,w2,w74],[w149,w1,w2,w111],[w149,w141,w2,w74],[w150,w46,w2,w74],[w151,w0,w1,w70],[w152,w11,w1,w2],[w79,w27,w45,w2],[w153,w0,w45,w2],[w76,w11,w0,w2],[w76,w11,w1,w2],[w76,w11,w2],[w76,w0,w36,w2],[w76,w0,w2,w70],[w80,w0,w2,w74],[w104,w0,w2,w111],[w104,w0,w2,w56],[w104,w0,w2,w70],[w137,w0,w12,w74],[w124,w1,w91,w74],[w5,w1,w2,w70],[w5,w2,w132,w114],[w30,w2,w56,w19],[w60,w9,w0,w2],[w60,w2,w19,w68],[w31,w27,w2,w74],[w31,w103,w2,w74],[w154,w0,w2,w74],[w155,w0,w2,w74],[w9,w46,w0,w2],[w9,w0,w45,w2],[w9,w0,w2,w56],[w9,w0,w2,w74],[w9,w2,w8,w74],[w46,w0,w2,w12],[w46,w1,w66,w2],[w46,w1,w8,w53],[w46,w67,w2,w19],[w46,w2,w19,w68],[w46,w8,w19,w156],[w62,w2,w19,w114],[w11,w97,w1,w2],[w11,w113,w2,w19],[w11,w1,w157,w2],[w11,w1,w138,w2],[w11,w1,w158,w2],[w11,w1,w67,w2],[w11,w1,w2,w111],[w11,w1,w2,w130],[w11,w1,w2,w53],[w11,w1,w14,w74],[w11,w2,w56,w19],[w11,w2,w19,w70],[w11,w2,w19,w114],[w0,w47,w2,w19],[w0,w105,w2,w56],[w0,w48,w2,w19],[w0,w159,w19,w74],[w0,w49,w1,w2],[w0,w160,w2,w74],[w0,w113,w2,w71],[w0,w1,w161,w111],[w0,w1,w158,w2],[w0,w1,w36,w130],[w0,w1,w2,w162],[w0,w1,w2,w163],[w0,w1,w2,w164],[w0,w1,w2,w165],[w0,w1,w2,w55],[w0,w1,w2,w166],[w0,w1,w2,w65],[w0,w1,w91,w111],[w0,w1,w14,w70],[w0,w167,w2,w111],[w0,w167,w2,w70],[w0,w168,w2,w74],[w0,w141,w2,w70],[w0,w169,w2,w111],[w0,w169,w2,w70],[w0,w169,w109,w74],[w0,w45,w2,w12],[w0,w45,w19,w70],[w0,w107,w56,w19],[w0,w2,w24,w56],[w0,w2,w127,w19],[w0,w2,w111,w19],[w0,w2,w111,w170],[w0,w2,w111,w171],[w0,w2,w172,w74],[w0,w2,w173,w12],[w0,w2,w56,w71],[w0,w2,w165,w19],[w0,w2,w71,w114],[w0,w2,w55,w19],[w0,w2,w19,w65],[w0,w2,w19,w70],[w0,w2,w170,w74],[w0,w2,w174,w70],[w0,w24,w91,w74],[w0,w91,w98,w74],[w0,w175,w19,w74],[w0,w130,w12,w74],[w0,w33,w56,w19],[w0,w12,w74,w156],[w0,w109,w56,w19],[w0,w109,w19,w74],[w0,w32,w19,w74],[w0,w8,w19,w70],[w0,w176,w19,w74],[w16,w2,w56,w19],[w20,w2,w56,w19],[w83,w1,w2,w70]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 89) (nx := s7_x_2) (decHints s7_P 250 [7915932982269784027,1440887405091337823,12763110207319137291,8214241716341421553,3450037366985304157,14245764942041051836,14802142270601096333,2592306253044631276,18362934091903456696,18247833569380993905,12750194744048460191,17122958151731436335,7817018564004508152,12738928184943591261,1090572239814558195,14103127293314595020,11248657035216015611,2246313189540166671,2943049646459713992,14492396640130806522,1437808480493745604,12394170123650714671,15171221937497024351,17506782560268694192,4547477897946799117,14682613961341653424,15221915831955596798,17788602480540778445,143886203187043201,17999252596615871165,11370617034874904453,3110664201333050444,18053294130281151804,17905047814749088482,4179618784]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
theorem s7_n_3 : 382 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w177,w52,w0,w2,w74],[w177,w0,w1,w2,w111],[w177,w0,w2,w19,w74],[w84,w23,w52,w0,w2],[w84,w29,w0,w2,w19],[w84,w52,w46,w0,w2],[w85,w29,w0,w2,w19],[w85,w0,w2,w19,w74],[w178,w52,w0,w2,w74],[w179,w29,w0,w2,w19],[w179,w0,w2,w19,w74],[w23,w25,w52,w0,w2],[w23,w25,w64,w0,w2],[w23,w25,w79,w0,w2],[w23,w25,w0,w2,w19],[w23,w29,w0,w2,w19],[w23,w3,w41,w1,w74],[w23,w51,w52,w0,w2],[w23,w52,w112,w0,w2],[w23,w52,w69,w0,w2],[w23,w52,w69,w2,w74],[w23,w52,w5,w2,w74],[w23,w52,w46,w2,w74],[w23,w52,w0,w113,w2],[w23,w52,w0,w36,w74],[w23,w52,w0,w2,w74],[w23,w52,w0,w2,w114],[w23,w52,w0,w2,w156],[w23,w52,w0,w57,w74],[w23,w52,w0,w19,w74],[w23,w52,w83,w2,w74],[w23,w112,w0,w2,w19],[w23,w96,w0,w2,w74],[w23,w69,w0,w2,w19],[w23,w69,w2,w19,w74],[w23,w76,w0,w1,w2],[w23,w76,w0,w2],[w23,w104,w0,w2,w74],[w23,w5,w1,w2,w74],[w23,w46,w2,w19,w74],[w23,w0,w180,w1,w2],[w23,w0,w113,w2,w19],[w23,w0,w1,w2,w130],[w23,w0,w1,w2,w53],[w23,w0,w167,w2,w74],[w23,w0,w169,w2,w74],[w23,w0,w2,w56,w19],[w23,w0,w2,w19,w74],[w23,w0,w2,w19,w114],[w23,w0,w2,w19,w156],[w23,w83,w1,w2,w74],[w87,w52,w0,w83,w2],[w87,w52,w0,w2],[w87,w52,w0,w2,w74],[w25,w26,w64,w0,w2],[w25,w26,w79,w0,w2],[w25,w26,w0,w2,w19],[w25,w3,w46,w1,w2],[w25,w116,w0,w1,w2],[w25,w52,w46,w0,w2],[w25,w52,w0,w45,w2],[w25,w64,w46,w0,w2],[w25,w64,w0,w45,w2],[w25,w38,w0,w1,w2],[w25,w79,w46,w0,w2],[w25,w79,w0,w45,w2],[w25,w31,w0,w2,w74],[w25,w46,w0,w2,w19],[w25,w46,w1,w2,w8],[w25,w0,w45,w2,w19],[w25,w0,w2,w91,w74],[w94,w3,w0,w1,w2],[w94,w52,w0,w2],[w94,w52,w0,w2,w74],[w94,w79,w0,w2],[w94,w79,w0,w2,w74],[w94,w137,w0,w1,w2],[w26,w29,w0,w2,w19],[w26,w3,w69,w1,w2],[w26,w52,w69,w0,w2],[w26,w52,w0,w113,w2],[w26,w52,w0,w2,w114],[w26,w69,w0,w2,w19],[w26,w69,w1,w2,w8],[w26,w76,w0,w1,w2],[w26,w76,w0,w2],[w26,w0,w97,w1,w2],[w26,w0,w113,w2,w19],[w26,w0,w1,w67,w2],[w26,w0,w1,w2,w130],[w26,w0,w1,w2,w53],[w26,w0,w1,w14,w74],[w26,w0,w2,w56,w19],[w26,w0,w2,w19,w114],[w28,w0,w1,w2,w98],[w181,w52,w0,w2,w74],[w181,w0,w2,w19,w74],[w29,w3,w0,w1,w2],[w29,w3,w0,w2,w19],[w29,w52,w0,w2],[w29,w52,w0,w2,w74],[w29,w112,w0,w2,w19],[w29,w41,w0,w1,w2],[w29,w41,w0,w2,w19],[w29,w69,w0,w2,w19],[w29,w79,w0,w2],[w29,w79,w0,w2,w74],[w29,w137,w0,w1,w2],[w29,w137,w0,w2,w19],[w29,w31,w0,w2],[w29,w31,w0,w2,w74],[w29,w46,w0,w2,w19],[w29,w62,w0,w2,w19],[w29,w0,w103,w2,w19],[w29,w0,w1,w2,w8],[w29,w0,w45,w2,w19],[w29,w0,w2,w24,w19],[w29,w0,w2,w8,w19],[w29,w0,w2,w56],[w29,w0,w2,w56,w74],[w29,w0,w2,w19,w114],[w29,w0,w2,w19,w156],[w182,w0,w183,w2,w74],[w182,w0,w1,w2,w111],[w182,w0,w1,w2,w70],[w184,w0,w1,w2,w74],[w99,w0,w2,w56,w19],[w99,w0,w2,w19,w74],[w34,w52,w0,w2,w74],[w34,w0,w2,w19,w74],[w88,w0,w1,w2,w111],[w88,w0,w1,w2,w70],[w88,w0,w185,w2,w74],[w186,w0,w1,w2,w74],[w35,w69,w0,w2,w74],[w35,w0,w2,w130,w74],[w187,w52,w0,w2,w74],[w37,w3,w0,w2,w111],[w37,w3,w0,w2,w74],[w188,w52,w0,w2,w74],[w188,w0,w1,w2,w70],[w188,w0,w2,w19,w74],[w189,w0,w1,w2,w74],[w190,w0,w1,w2,w74],[w3,w52,w69,w2,w74],[w3,w52,w5,w2,w74],[w3,w52,w46,w2,w74],[w3,w52,w0,w2,w111],[w3,w52,w0,w2,w70],[w3,w52,w0,w8,w74],[w3,w52,w0,w19,w74],[w3,w52,w83,w2,w74],[w3,w112,w46,w1,w2],[w3,w112,w0,w19,w74],[w3,w64,w41,w1,w74],[w3,w41,w0,w1,w111],[w3,w41,w0,w1,w70],[w3,w41,w1,w2,w111],[w3,w41,w1,w2,w70],[w3,w38,w46,w1,w74],[w3,w139,w1,w2,w74],[w3,w139,w2,w19,w74],[w3,w69,w76,w2,w74],[w3,w69,w46,w1,w2],[w3,w69,w1,w45,w2],[w3,w69,w1,w2,w111],[w3,w69,w1,w2,w74],[w3,w69,w1,w2,w70],[w3,w69,w141,w2,w74],[w3,w69,w2,w19,w74],[w3,w143,w1,w2,w74],[w3,w117,w1,w2,w74],[w3,w145,w0,w1,w74],[w3,w149,w1,w2,w74],[w3,w76,w0,w2,w74],[w3,w43,w1,w2,w111],[w3,w137,w1,w2,w111],[w3,w137,w1,w2,w70],[w3,w124,w1,w2,w74],[w3,w5,w1,w2,w74],[w3,w31,w1,w2,w74],[w3,w31,w2,w19,w74],[w3,w46,w113,w1,w2],[w3,w46,w1,w2,w111],[w3,w46,w1,w2,w74],[w3,w46,w1,w2,w70],[w3,w46,w1,w2,w114],[w3,w46,w1,w2,w156],[w3,w46,w1,w109,w74],[w3,w46,w1,w8,w74],[w3,w46,w2,w19,w74],[w3,w11,w1,w2,w70],[w3,w191,w1,w2,w74],[w3,w192,w1,w2,w74],[w3,w193,w1,w2,w74],[w3,w0,w1,w138,w2],[w3,w0,w1,w2,w111],[w3,w0,w1,w2,w194],[w3,w0,w1,w2,w56],[w3,w0,w1,w2,w195],[w3,w0,w1,w2,w196],[w3,w0,w1,w2,w197],[w3,w0,w1,w2,w70],[w3,w0,w1,w57,w74],[w3,w0,w1,w24,w74],[w3,w0,w1,w91,w74],[w3,w0,w1,w111,w8],[w3,w0,w1,w14,w74],[w3,w0,w1,w109,w74],[w3,w0,w1,w8,w70],[w3,w0,w141,w2,w74],[w3,w0,w2,w111,w19],[w3,w0,w2,w111,w174],[w3,w0,w2,w56,w19],[w3,w0,w2,w19,w70],[w3,w0,w2,w174,w74],[w3,w0,w8,w19,w74],[w3,w27,w1,w2,w74],[w3,w83,w1,w2,w74],[w3,w97,w1,w2,w74],[w198,w0,w1,w2,w74],[w116,w0,w1,w2,w114],[w199,w0,w1,w2,w74],[w200,w0,w1,w2,w74],[w51,w52,w46,w0,w2],[w51,w0,w2,w56,w19],[w52,w201,w0,w2,w74],[w52,w131,w0,w2,w74],[w52,w112,w46,w0,w2],[w52,w112,w0,w2,w202],[w52,w112,w0,w2,w132],[w52,w112,w0,w8,w74],[w52,w112,w0,w19,w74],[w52,w112,w0,w74,w156],[w52,w61,w0,w2,w74],[w52,w134,w0,w2,w74],[w52,w203,w0,w2,w74],[w52,w139,w0,w2,w74],[w52,w69,w46,w0,w2],[w52,w69,w0,w45,w2],[w52,w69,w0,w2,w202],[w52,w69,w0,w2,w74],[w52,w69,w0,w2,w132],[w52,w69,w0,w19,w74],[w52,w69,w2,w8,w74],[w52,w69,w2,w74,w114],[w52,w142,w0,w2,w74],[w52,w143,w0,w2,w74],[w52,w117,w0,w2,w74],[w52,w204,w0,w2,w74],[w52,w73,w0,w2,w74],[w52,w205,w0,w2,w74],[w52,w124,w0,w2,w74],[w52,w206,w0,w2,w74],[w52,w5,w2,w8,w74],[w52,w5,w2,w74,w114],[w52,w31,w0,w2,w74],[w52,w46,w0,w113,w2],[w52,w46,w0,w2,w74],[w52,w46,w0,w2,w114],[w52,w46,w0,w2,w156],[w52,w46,w0,w19,w74],[w52,w46,w2,w8,w74],[w52,w46,w2,w74,w114],[w52,w207,w0,w2,w74],[w52,w192,w0,w2,w74],[w52,w193,w0,w2,w74],[w52,w0,w48,w83,w2],[w52,w0,w48,w2],[w52,w0,w48,w2,w74],[w52,w0,w159,w2,w74],[w52,w0,w97,w2,w74],[w52,w0,w208,w2,w74],[w52,w0,w1,w2,w111],[w52,w0,w1,w2,w70],[w52,w0,w1,w57,w74],[w52,w0,w157,w2,w74],[w52,w0,w138,w2],[w52,w0,w138,w2,w74],[w52,w0,w45,w2,w114],[w52,w0,w2,w57,w74],[w52,w0,w2,w91,w74],[w52,w0,w2,w202,w114],[w52,w0,w2,w202,w156],[w52,w0,w2,w175,w74],[w52,w0,w2,w209,w74],[w52,w0,w2,w111],[w52,w0,w2,w111,w74],[w52,w0,w2,w130,w74],[w52,w0,w2,w210,w74],[w52,w0,w2,w109,w74],[w52,w0,w2,w211,w74],[w52,w0,w2,w56],[w52,w0,w2,w56,w74],[w52,w0,w2,w74,w70],[w52,w0,w2,w74,w212],[w52,w0,w2,w74,w213],[w52,w0,w2,w74,w114],[w52,w0,w2,w74,w214],[w52,w0,w2,w74,w215],[w52,w0,w2,w70],[w52,w0,w2,w132,w114],[w52,w0,w2,w132,w156],[w52,w0,w57,w74],[w52,w0,w8,w19,w74],[w52,w0,w19,w74,w114],[w52,w0,w19,w74,w156],[w52,w83,w2,w8,w74],[w52,w83,w2,w74,w114],[w201,w0,w1,w2,w74],[w129,w0,w2,w74],[w59,w0,w1,w2,w74],[w131,w79,w0,w2,w74],[w216,w0,w1,w2,w74],[w112,w46,w0,w2,w19],[w112,w46,w1,w2,w8],[w112,w0,w1,w91,w74],[w112,w0,w1,w98,w74],[w112,w0,w2,w56,w19],[w112,w0,w19,w74,w156],[w61,w217,w0,w1,w74],[w61,w46,w0,w1,w2],[w61,w0,w1,w45,w2],[w61,w0,w1,w19,w74],[w61,w0,w2,w19,w74],[w61,w0,w19,w74],[w61,w0,w19,w74,w114],[w134,w41,w0,w1,w74],[w134,w79,w0,w2,w74],[w134,w0,w1,w8,w74],[w122,w0,w1,w2],[w63,w11,w1,w2,w74],[w64,w136,w137,w2,w74],[w64,w136,w46,w2,w74],[w64,w124,w1,w2,w74],[w64,w46,w1,w2,w114],[w64,w11,w1,w2,w74],[w64,w0,w218,w1,w2],[w64,w0,w1,w2,w111],[w64,w0,w1,w2,w70],[w64,w0,w1,w2,w219],[w64,w0,w2,w24,w74],[w64,w0,w2,w98,w74],[w64,w0,w2,w74,w132],[w64,w0,w2,w74,w220],[w64,w16,w1,w2,w74],[w64,w97,w1,w2,w74],[w221,w16,w1,w2,w74],[w100,w41,w1,w2,w74],[w100,w137,w1,w2,w74],[w100,w0,w2,w19,w74],[w222,w0,w1,w2,w74],[w223,w69,w1,w2,w74],[w223,w46,w1,w2,w74],[w224,w0,w1,w2,w74],[w217,w0,w1,w2,w111],[w217,w0,w1,w2,w70],[w217,w0,w1,w109,w74],[w225,w0,w1,w2,w74],[w226,w0,w1,w2,w74],[w227,w0,w1,w2,w74],[w228,w0,w1,w2,w74],[w136,w31,w0,w2,w74],[w136,w11,w1,w2,w74],[w136,w0,w1,w2,w111],[w136,w0,w1,w2,w70],[w136,w0,w2,w91,w74],[w229,w11,w1,w2,w74],[w230,w0,w1,w2,w74],[w231,w0,w1,w2,w74],[w96,w69,w0,w2,w74],[w96,w46,w0,w2,w74],[w96,w0,w2,w74,w114],[w232,w0,w1,w2,w74],[w233,w0,w1,w2,w74],[w41,w0,w1,w2,w111],[w41,w0,w1,w2,w56],[w41,w0,w1,w2,w70],[w41,w0,w1,w53,w74],[w41,w0,w2,w56,w19],[w234,w0,w1,w2,w74],[w38,w46,w0,w19,w74],[w38,w0,w1,w2,w114],[w115,w46,w1,w2,w74],[w115,w0,w1,w2,w74],[w115,w1,w2,w8,w74],[w235,w0,w2,w56,w19],[w235,w0,w2,w19,w74],[w139,w31,w0,w2,w74],[w139,w2,w8,w19,w74],[w140,w0,w1,w2,w74],[w140,w0,w2,w19,w74],[w69,w73,w0,w2,w74],[w69,w149,w1,w2,w74],[w69,w236,w1,w2,w74],[w69,w9,w0,w2,w74],[w69,w46,w0,w2,w19],[w69,w11,w0,w1,w2],[w69,w11,w1,w2],[w69,w0,w1,w36,w2],[w69,w0,w169,w2,w74],[w69,w0,w45,w2,w19],[w69,w0,w2,w56,w19],[w69,w0,w2,w19,w74],[w69,w0,w2,w171,w74],[w69,w1,w45,w2,w8],[w69,w2,w8,w19,w74],[w69,w2,w19,w74,w114],[w117,w0,w1,w45,w2],[w117,w0,w2,w19,w74],[w123,w0,w1,w2],[w72,w0,w1,w2],[w237,w0,w2,w19,w74],[w145,w0,w1,w74],[w73,w0,w1,w2,w74],[w73,w0,w2,w74],[w149,w0,w1,w2,w74],[w238,w0,w1,w2,w74],[w150,w0,w2,w74],[w239,w0,w1,w2,w74],[w240,w0,w1,w2,w74],[w241,w0,w1,w2,w74],[w152,w0,w2,w19,w74],[w242,w0,w1,w2,w74],[w243,w0,w1,w2,w74],[w77,w11,w1,w2,w74],[w79,w137,w1,w8,w74],[w79,w46,w244,w2,w74],[w79,w11,w1,w2,w74],[w79,w0,w218,w1,w2],[w79,w0,w1,w2,w111],[w79,w0,w1,w2,w70],[w79,w0,w1,w2,w219],[w79,w16,w1,w2,w74],[w245,w16,w1,w2,w74],[w76,w137,w0,w2,w74],[w246,w0,w1,w2,w74],[w236,w46,w1,w2,w74],[w104,w46,w0,w2,w74],[w247,w0,w1,w2,w74],[w137,w0,w1,w138,w2],[w137,w0,w1,w2,w111],[w137,w0,w1,w2,w56],[w137,w0,w1,w2,w70],[w137,w0,w1,w57,w74],[w137,w0,w1,w24,w74],[w137,w0,w1,w91,w74],[w137,w0,w1,w14,w74],[w137,w0,w1,w109,w74],[w137,w0,w141,w2,w74],[w137,w0,w2,w56,w19],[w137,w1,w67,w2,w74],[w248,w0,w1,w2,w74],[w249,w0,w1,w2,w74],[w124,w0,w2,w19,w74],[w124,w1,w244,w2,w74],[w124,w1,w2,w8,w74],[w250,w0,w1,w2,w74],[w251,w0,w1,w2,w74],[w5,w0,w83,w2,w74],[w5,w0,w244,w2,w74],[w5,w0,w2,w19,w74],[w5,w0,w2,w74,w132],[w5,w0,w2,w74,w252],[w5,w1,w2,w8,w74],[w5,w1,w2,w74,w114],[w60,w0,w2,w56,w19],[w60,w0,w2,w19,w74],[w253,w0,w1,w2,w74],[w31,w1,w2,w8,w74],[w31,w2,w8,w19,w74],[w9,w0,w1,w2,w74],[w9,w0,w2,w19,w74],[w9,w0,w2,w74],[w46,w0,w113,w2,w19],[w46,w0,w254,w1,w2],[w46,w0,w255,w1,w2],[w46,w0,w1,w2,w24],[w46,w0,w167,w2,w74],[w46,w0,w169,w2,w74],[w46,w0,w2,w56,w19],[w46,w0,w2,w19,w74],[w46,w0,w2,w19,w114],[w46,w0,w2,w19,w156],[w46,w0,w109,w19,w74],[w46,w256,w1,w2,w74],[w46,w113,w1,w2,w8],[w46,w1,w257,w2,w74],[w46,w1,w2,w8,w74],[w46,w1,w2,w8,w156],[w46,w2,w8,w19,w74],[w46,w2,w19,w74,w114],[w62,w0,w2,w19,w74],[w11,w0,w113,w1,w2],[w11,w113,w1,w2],[w11,w1,w258,w2,w74],[w11,w1,w244,w2,w74],[w191,w0,w2,w19,w74],[w191,w1,w2,w8,w74],[w192,w1,w2,w8,w74],[w193,w0,w2,w19,w74],[w193,w1,w2,w8,w74],[w0,w27,w1,w45,w2],[w0,w27,w2,w19,w74],[w0,w103,w2,w19,w74],[w0,w259,w2,w19,w74],[w0,w159,w1,w2,w74],[w0,w83,w2,w19,w74],[w0,w260,w1,w2,w74],[w0,w97,w2,w19,w74],[w0,w261,w1,w2,w74],[w0,w262,w1,w2,w74],[w0,w263,w2,w19,w74],[w0,w264,w1,w2,w74],[w0,w265,w1,w2,w111],[w0,w265,w1,w2,w70],[w0,w265,w1,w57,w74],[w0,w266,w1,w2,w74],[w0,w183,w1,w2,w111],[w0,w183,w1,w2,w70],[w0,w267,w1,w2,w74],[w0,w113,w1,w36,w2],[w0,w113,w45,w2,w19],[w0,w254,w1,w45,w2],[w0,w1,w66,w2,w74],[w0,w1,w185,w2,w111],[w0,w1,w185,w2,w70],[w0,w1,w268,w2,w74],[w0,w1,w269,w2,w74],[w0,w1,w270,w2,w74],[w0,w1,w271,w2,w74],[w0,w1,w272,w2,w74],[w0,w1,w273,w2,w74],[w0,w1,w274,w2,w74],[w0,w1,w275,w2,w74],[w0,w1,w276,w2,w74],[w0,w1,w277,w2,w74],[w0,w1,w278,w2,w74],[w0,w1,w279,w2,w74],[w0,w1,w280,w2,w74],[w0,w1,w244,w2,w111],[w0,w1,w244,w2,w70],[w0,w1,w45,w2,w24],[w0,w1,w45,w91,w74],[w0,w1,w45,w98,w74],[w0,w1,w2,w281,w74],[w0,w1,w2,w282,w74],[w0,w1,w2,w175,w74],[w0,w1,w2,w127,w98],[w0,w1,w2,w283,w74],[w0,w1,w2,w111,w8],[w0,w1,w2,w111,w19],[w0,w1,w2,w111,w70],[w0,w1,w2,w284,w74],[w0,w1,w2,w285,w74],[w0,w1,w2,w286,w74],[w0,w1,w2,w92,w74],[w0,w1,w2,w128,w74],[w0,w1,w2,w287,w74],[w0,w1,w2,w288,w74],[w0,w1,w2,w289,w74],[w0,w1,w2,w32,w74],[w0,w1,w2,w290,w74],[w0,w1,w2,w8,w56],[w0,w1,w2,w8,w70],[w0,w1,w2,w93,w74],[w0,w1,w2,w108,w74],[w0,w1,w2,w19,w70],[w0,w1,w14,w74,w156],[w0,w1,w109,w19,w74],[w0,w1,w8,w53,w74],[w0,w169,w2,w74,w114],[w0,w67,w2,w19,w74],[w0,w244,w2,w14,w74],[w0,w45,w2,w56,w19],[w0,w45,w2,w19,w114],[w0,w107,w19,w74,w114],[w0,w2,w57,w19,w74],[w0,w2,w24,w19,w74],[w0,w2,w202,w19,w74],[w0,w2,w202,w74,w132],[w0,w2,w98,w19,w74],[w0,w2,w111,w19],[w0,w2,w111,w19,w74],[w0,w2,w130,w19,w74],[w0,w2,w130,w171,w74],[w0,w2,w14,w19,w74],[w0,w2,w14,w74,w252],[w0,w2,w12,w74],[w0,w2,w210,w19,w74],[w0,w2,w109,w19,w74],[w0,w2,w8,w56,w19],[w0,w2,w56,w53,w19],[w0,w2,w56,w19,w68],[w0,w2,w56,w19,w114],[w0,w2,w56,w19,w156],[w0,w2,w93,w19,w74],[w0,w2,w108,w19,w74],[w0,w2,w53,w19,w74],[w0,w2,w19,w68,w74],[w0,w2,w19,w74,w70],[w0,w2,w19,w74,w132],[w0,w2,w19,w74,w220],[w0,w2,w19,w74,w291],[w0,w2,w19,w74,w292],[w0,w2,w19,w74,w293],[w0,w2,w19,w74,w114],[w0,w2,w19,w74,w215],[w0,w2,w19,w70],[w0,w109,w19,w74],[w0,w8,w19,w74,w156]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 382) (nx := s7_x_3) (decHints s7_P 1324 [7726931163727510475,16107964848227159003,17443010599952052336,7345706428494168565,9292245268907947505,1511109467628037879,6336577010588241999,238458453923427343,18355123521864433442,2160056065021243992,14990366608725521232,1082883679437573891,10158833285122552617,11250538488600177199,18284927356533419825,17400977625525792690,17356675145258610570,2158160166572538869,4340662861089300401,3406907999722127603,1292811472918869277,15203641145001623775,17753435377309260480,18424075438719288845,18074774582626594583,18298370970948972388,17982800357509558029,2252360641383628557,1287997667649422835,13501532130453472509,14702560849174924792,4746685177575387615,2274189393405085170,2157648491735662509,10672953572051771252,18432212039508358863,17409594069145662033,17734922169203351331,8356919302857485619,6849401925099323921,17714611025480605460,2304999658546929465,2458395553689600505,16090132176461176789,16571482045992792928,6482014816386085695,13132257979345974847,11464510118447718164,7801345473077177620,15326058657677966943,9507594821710909692,17590480766332302655,15080674847142835151,10745008301927419164,17590486551078173887,1833492157025701636,2808397899304054895,2519939030487003503,17510861076784501215,12911576211620146951,2109074490699948795,1090494524852338207,18036671308993458898,17618327049297059739,6625377603969609757,17356739875064117359,8150939482395207423,1616558011930640863,2158932723613941572,17685610415432790802,3743055116217893654,9940974798814307572,2841528346845246498,4677549578687488783,4202385342869139489,17348415580628333620,17511717134966653756,17686163175654875026,3889086813273270045,4623172630749248831,16425259096639504863,17703895484986491696,15159013120258727834,1797204472358901449,112342874557970303,10732681523759919824,17356722390660746736,12610277899525628670,3539248967409802748,17852176503821808880,18210444779821486365,1476901441047044114,932666972858396895,15784540206595522336,13898086374168084959,2099327293539235583,2157528029443883487,12670580575939006965,18041947005006216437,73308698330738438,1125444567587418671,3101048008211429109,17604333402964303999,17296393085688393618,9155905281569554343,1004338003533172484,17869860284596805884,4549215212570147391,15132699410664922623,526713964297390578,16203670061465965296,2952407643442869493,17589106488210879631,18388724281498988843,8222992771491885264,16086002023503098885,2157543034367897937,17662539057678376823,17536750876191895573,8583285101910495122,1302757384589697503,6893037757766085620,17522648676505661233,717288529433059318,18032939673347884687,17802485196719633437,3425268575147134733,589931913186316068,7129482498541674753,10309099164112330224,1287822849901104908,12614016242803733581,8787721202245177823,1580800712931930335,17536969607872377295,17427789243218862877,3593642837905256322,17392832620295818197,16088172386435264826,3420195361222686465,135055340980869111,2157416778281574666,13809158379731701041,13763037973221343323,1930847411553301551,17640473988565315519,2753425464068378909,16075068883297309201,16079572491514616800,2157330810796309984,1225823600341938486,17361386187999220467,10528847822528794401,2157232741315379679,341184915094945703,1217648101778527410,18095989971562118926,11600304154864639905,17356724468175745503,17356657413764357624,2157846673818108405,1126777274961805255,17811494150709219111,13776158973855331051,1362090336436887038,5976912081607995871,14339337262183039455,16086930296745636319,1287872256585711681,2157739880147287099,14929468506898968546,4548825022560592368,12839489987343557342,16499921383932624059,1162232383301292052,13912985890461303566,5030497627405288452,18342963641605893937,1454998237154858781,17658586779752068447,17604304957662134156,2157493546528306461,18316038463933087635,915030410104557511,18430364649546707420,18059353270573276450,9166496622301519801,16081223005210009357,2157232732253582881,18113455796874501958,17658456888907388445,2160639165326146573,10704887118197481318,17368482776677816703,2791984925022215952,17442880255369241055,17497279349151423757,18137895123440537484,7052458955529903940,17002671645756755919,1807]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
theorem s7_n_4 : 611 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w177,w3,w0,w1,w2,w74],[w23,w3,w0,w1,w2,w74],[w23,w52,w0,w1,w2,w74],[w23,w52,w0,w2,w74],[w23,w112,w0,w1,w2],[w23,w64,w0,w1,w2,w74],[w23,w217,w0,w1,w2,w74],[w23,w136,w0,w1,w2,w74],[w23,w41,w0,w1,w2,w74],[w23,w69,w0,w1,w2],[w23,w79,w0,w1,w2,w74],[w23,w137,w0,w1,w2,w74],[w23,w0,w265,w1,w2,w74],[w23,w0,w113,w1,w2],[w23,w0,w1,w244,w2,w74],[w23,w0,w1,w2,w8,w74],[w23,w0,w1,w2,w19,w74],[w23,w0,w2,w19,w74],[w25,w3,w0,w1,w2,w74],[w25,w64,w0,w2,w74],[w25,w41,w0,w1,w2,w74],[w25,w137,w0,w1,w2,w74],[w25,w46,w0,w1,w2],[w25,w0,w1,w45,w2],[w25,w0,w1,w2,w8,w74],[w25,w0,w2,w19,w74],[w94,w0,w1,w2],[w26,w64,w0,w1,w2,w74],[w26,w136,w0,w1,w2,w74],[w26,w69,w0,w1,w2],[w26,w79,w0,w1,w2,w74],[w26,w0,w113,w1,w2],[w26,w0,w1,w244,w2,w74],[w181,w0,w1,w2,w8,w74],[w29,w0,w1,w2],[w29,w0,w2,w19],[w29,w0,w2,w19,w74],[w182,w3,w0,w1,w2,w74],[w88,w3,w0,w1,w2,w74],[w188,w3,w0,w1,w2,w74],[w3,w52,w0,w1,w2,w74],[w3,w52,w0,w2,w74],[w3,w112,w0,w1,w2,w74],[w3,w64,w0,w1,w2,w74],[w3,w294,w0,w1,w2,w74],[w3,w136,w0,w1,w2,w74],[w3,w41,w0,w1,w74],[w3,w69,w0,w1,w2,w74],[w3,w69,w1,w2,w74],[w3,w79,w0,w1,w2,w74],[w3,w46,w0,w1,w2,w74],[w3,w46,w1,w2,w74],[w3,w0,w183,w1,w2,w74],[w3,w0,w113,w1,w2,w74],[w3,w0,w1,w185,w2,w74],[w3,w0,w1,w244,w2,w74],[w3,w0,w1,w2,w111],[w3,w0,w1,w2,w111,w74],[w3,w0,w1,w2,w8,w74],[w3,w0,w1,w2,w19,w74],[w3,w0,w1,w2,w74],[w3,w0,w1,w2,w74,w70],[w3,w0,w1,w2,w74,w114],[w3,w0,w1,w2,w74,w252],[w3,w0,w1,w2,w74,w156],[w3,w0,w1,w2,w70],[w3,w0,w1,w8,w74],[w3,w0,w2,w19,w74],[w116,w0,w1,w2,w74],[w52,w112,w0,w1,w2,w74],[w52,w112,w0,w2,w74],[w52,w64,w0,w2,w74],[w52,w294,w0,w2,w74],[w52,w69,w0,w1,w2,w74],[w52,w69,w0,w2,w74],[w52,w5,w0,w2,w74],[w52,w46,w0,w1,w2,w74],[w52,w46,w0,w2,w74],[w52,w0,w83,w2,w74],[w52,w0,w1,w2,w8,w74],[w52,w0,w1,w2,w74,w114],[w52,w0,w1,w2,w74,w156],[w52,w0,w244,w2,w74],[w52,w0,w2,w202,w74],[w52,w0,w2,w8,w74],[w52,w0,w2,w19,w74],[w52,w0,w2,w74],[w52,w0,w2,w74,w132],[w52,w0,w2,w74,w114],[w52,w0,w2,w74,w252],[w52,w0,w2,w74,w156],[w52,w0,w19,w74],[w295,w0,w2,w74],[w131,w0,w1,w2,w74],[w112,w64,w0,w1,w2,w74],[w112,w136,w0,w1,w2,w74],[w112,w79,w0,w1,w2,w74],[w112,w0,w1,w244,w2,w74],[w112,w0,w1,w2,w8,w74],[w112,w0,w1,w2,w19,w74],[w112,w0,w2,w19,w74],[w61,w0,w1,w2,w74],[w134,w0,w1,w2,w74],[w64,w136,w0,w2,w74],[w64,w41,w0,w1,w2,w74],[w64,w69,w0,w1,w2,w74],[w64,w137,w0,w1,w2,w74],[w64,w46,w0,w1,w2,w74],[w64,w0,w1,w45,w2,w74],[w64,w0,w1,w2,w8,w74],[w64,w0,w1,w2,w74,w114],[w64,w0,w1,w2,w74,w156],[w100,w0,w1,w2,w74],[w223,w0,w1,w2,w74],[w217,w69,w0,w1,w2,w74],[w217,w46,w0,w1,w2,w74],[w217,w0,w1,w2,w74,w114],[w296,w0,w1,w2,w8,w74],[w294,w41,w0,w1,w2,w74],[w294,w137,w0,w1,w2,w74],[w294,w0,w1,w2,w8,w74],[w136,w137,w0,w1,w2,w74],[w136,w46,w0,w1,w2,w74],[w136,w0,w1,w45,w2,w74],[w136,w0,w1,w2,w74,w156],[w136,w0,w2,w19,w74],[w96,w0,w2,w74],[w41,w79,w0,w1,w2,w74],[w41,w46,w0,w1,w2,w74],[w41,w0,w113,w1,w2,w74],[w41,w0,w1,w2,w74,w252],[w139,w0,w1,w2,w74],[w139,w0,w2,w19,w74],[w69,w79,w0,w1,w2,w74],[w69,w137,w0,w1,w2,w74],[w69,w0,w265,w1,w2,w74],[w69,w0,w1,w2,w19,w74],[w69,w0,w2,w19,w74],[w69,w1,w2,w8,w74],[w143,w0,w1,w2,w74],[w117,w0,w1,w2,w74],[w79,w137,w0,w1,w2,w74],[w79,w46,w0,w1,w2,w74],[w79,w0,w1,w45,w2,w74],[w79,w0,w1,w2,w8,w74],[w79,w0,w1,w2,w74,w114],[w79,w0,w1,w2,w74,w156],[w79,w0,w244,w2,w74],[w79,w0,w2,w19,w74],[w79,w0,w2,w74,w252],[w205,w0,w1,w2,w74],[w76,w0,w2,w74],[w236,w0,w1,w2,w74],[w104,w0,w2,w74],[w137,w46,w0,w1,w2,w74],[w137,w0,w113,w1,w2,w74],[w137,w0,w1,w244,w2,w74],[w137,w0,w1,w2,w74,w114],[w137,w0,w1,w2,w74,w252],[w137,w0,w1,w8,w74],[w124,w0,w1,w2,w74],[w5,w0,w1,w2,w74],[w31,w0,w1,w2,w74],[w31,w0,w2,w19,w74],[w46,w0,w265,w1,w2,w74],[w46,w0,w1,w244,w2,w74],[w46,w0,w1,w2,w8,w74],[w46,w0,w1,w2,w19,w74],[w46,w0,w1,w2,w114],[w46,w0,w1,w2,w156],[w46,w0,w2,w19,w74],[w46,w1,w2,w8,w74],[w11,w0,w1,w2,w74],[w11,w1,w2,w74],[w191,w0,w1,w2,w74],[w192,w0,w1,w2,w74],[w193,w0,w1,w2,w74],[w0,w27,w1,w2,w74],[w0,w16,w1,w2,w74],[w0,w83,w1,w2,w74],[w0,w218,w1,w2],[w0,w97,w1,w2,w74],[w0,w256,w1,w2,w74],[w0,w208,w1,w2,w74],[w0,w265,w1,w2,w74,w114],[w0,w106,w1,w2,w8,w74],[w0,w113,w1,w2,w8,w74],[w0,w113,w2,w19,w74],[w0,w297,w2,w74],[w0,w1,w257,w2,w74],[w0,w1,w138,w2],[w0,w1,w67,w2,w74],[w0,w1,w244,w45,w2,w74],[w0,w1,w244,w2,w74,w156],[w0,w1,w45,w2,w114],[w0,w1,w2,w57,w74],[w0,w1,w2,w24,w74],[w0,w1,w2,w91,w74],[w0,w1,w2,w209,w74],[w0,w1,w2,w98,w74],[w0,w1,w2,w111],[w0,w1,w2,w130,w74],[w0,w1,w2,w14,w74],[w0,w1,w2,w210,w8,w74],[w0,w1,w2,w298,w74],[w0,w1,w2,w109,w74],[w0,w1,w2,w8,w19,w74],[w0,w1,w2,w8,w74],[w0,w1,w2,w8,w74,w252],[w0,w1,w2,w8,w74,w156],[w0,w1,w2,w56],[w0,w1,w2,w53,w74],[w0,w1,w2,w19,w74,w114],[w0,w1,w2,w19,w74,w156],[w0,w1,w2,w70],[w0,w1,w2,w219],[w0,w299,w2,w74],[w0,w167,w2,w74],[w0,w141,w2,w74],[w0,w169,w2,w74],[w0,w2,w8,w19,w74],[w0,w2,w56,w19],[w0,w2,w56,w19,w74],[w0,w2,w300,w74],[w0,w2,w19,w74],[w0,w2,w19,w74,w114],[w0,w2,w19,w74,w156],[w16,w1,w2,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 611) (nx := s7_x_4) (decHints s7_P 3366 [3613253891793613267,5674271318101980175,6638854030807273728,11562199334298336323,5989222432192079663,14401262292306693899,17351260668762960840,3676377601468600226,88819938545055010,1496916848366846224,7502421068944978987,11664099813440548895,3390704974141801264,76574715280319996,3178963282275808257,337820481752332466,1239631414675768031,12411409588793912820,3665725536784801564,14642010603717198661,16080893984556694211,15731881714629384002,3194728662835395834,17306495376258309948,3751550922207170454,13835339791988752447,675330989060464159,13969888142841512415,5999973458440483343,3544671780702384948,5904289231065170239,3311064045139653407,3544821313773630530,5804891383943000497,16070023299572379120,147439045849320945,17415428233534292225,4747108747068957453,1571007235732140318,2157546798771706654,17336029797210513397,4828165692949952285,17551054475163197236,8210311988526729501,17081383686588162045,2159390117728034288,17358265990395920683,4675091851582062365,17951127384571776819,3310446998462526803,1289248109967328241,17698898119205512238,9507628529109671686,15953735565783727793,8133249409743808671,16242779569761756914,17779914321148609522,1016757025720381213,17960176754886645663,13118420405013901745,9203932731862402033,3961935206791515643,18428975299995573407,17606539752366914573,76616922224754535,17550370646477701392,2864887592075075498,2530455788061389231,17591587163269381899,2484899517147633933,17419699282770328431,76562615275413351,2048904180692242911,13194969944585822687,16079116375602835216,2172192351566570401,16083596846323582709,2159668448569522384,1724965579926754808,1365733092327203039,17298344878665103983,4769985957457779485,2319204256040088386,16088224511987229732,12695403717305773488,17532236213630991546,16127440824341489933,17528045973796752386,1359877278047117092,3311028495461511427,2159107546643166498,3313698459411116027,3311640796414640064,4600141693592663266,18320634420662046207,12888143445633314571,8060614233846124026,17357649416566267688,3665649789951835202,17437779130930310653,17520411094160111999,1090524440131855444,17573659222668880564,6855287000113696730,16073859387760490367,2541212450438705202,2026045334134838095,15000913593001442975,16297952074034708095,1008365803185068019,17302306053348740956,2607340486497435623,5971519102060917008,18249394896192810494,12667201756509422637,10325332216662654135,10318276715476044272,14060857375013875252,9579175113090204203,18221809456559192304,18248393404179267085,3305887378359394333,5837270463247212767,2039867714056352000,74891993769172754,10310638498421346369,235036698831880730,9358198679286247441,3403578268318309886,13794259546503355638,10316972012017465589,17910717839788962552,17360636652219731035,2157752112148127005,2433335840711237437,13834791938607151039,206893750115361272,135007864828998400,18036771306249138679,12667484650450632620,10355738994418421537,18014925763875184121,2157256235942981133,17956378380667318301,6985408315121457421,5701871533041890546,17670992650733747165,1157663638397414685,10533339262038646261,17649889528128802383,4521385589215248,1287960352794218258,667340892795040027,8930649343401804511,152545966060806623,1305464632099926239,17924206798748508383,16319934733150651096,1005002190728698864,15274556034180571102,3310212924908252656,3395671180440367349,17506884059477180895,17373235757184840068,2171262871337975729,17302312238433498927,3310393069759647005,10308174121655988388,3444987598043218399,16068976451550842360,13834211771975334449,2458385768964562429,5718441296723310991,14479664326666836985,15122819333036641778,16073892556450234629,17506881566751665648,2160196205754310530,17346897099685171104,2479498127399382797,16499587175392744416,2657145633983835964,27287680352117534,2175765510553141473,17381026010454090069,2602500129753597469,235006249080577794,4450083441781617119,4522141053718028049,305647598450897972,13975851090182209553,17941428180249412319,2158542596816703746,17357709634335575300,1225598310000051229,17677336751529796672,4746675388588258333,16139758606948244986,12402338729150007361,17437974110017685391,10308195082437521673,17296252348087407639,16509616022261679901,115437679041381872,16124845399209562591,2648643251280551329,2085187793340882689,3310734114610266463,1662636686746796626,16074490636795981296,2375687145229654546,7052415043694048018,2455834194763182898,7052397263334884401,10511211433450999846,16082723902563917040,2158150902498589665,17460787744509588150,4616781850542936315,16074772114800041747,16091465929735405058,2355996064369356834,17311894147638371039,17298362233303101485,6420461482149421,8205310189819387921,17429630926155357689,4259832066373415213,2158598470484964063,3747279118793716939,3747312107115650549,1157720813272428818,2167696258553218334,2363530060565182197,1598207778975547871,17847686287280168811,3310393442414209053,17852796629119467921,4863032804036549405,7358306750893731312,18289644826642155855,3310986842074989410,12186170502924234724,2161395627313721569,18199573503077900285,6867102254480088850,16072635814746494197,2612691769381615761,13470512540349128530,1244477167762530138,226608444306955792,1004659130287134000,2536089887540528351,17358090670116495939,353847026525403421,801060270387360001,991268964354232336,16120054406745043679,2135232893924800929,2207290500709559792,234995914877501696,16276886400542039822,148001966077719536,368347248727351041,16073365694957162000,2798605256622418,2526294188404838417,3522215067268481840,11177359093737059296,18243578922681080565,1388287507725091091,148779177806262817,17711282884285694270,16275798991368496594,17304731782621896181,17996911064821981485,16941973839728948765,16087886040941125484,2677286482932143777,2472671767737267470,16078750225950380083,7493639994672545217,17356908277052596019,235368129711058205,12319264586661548511,2157291420397326815,9126985372602461,13627319416647795762,17442982411047476143,18001414490517610716,15122852381937579565,135011360393251580,15072967865795550742,17530031914782678787,9358272568854800157,17522925681028455350,16275908982757855538,4848157929507082736,17525616462403772895,16088016882964074013,16076194754502866753,18005918323723010017,13695221354207354909,7124489199308365602,11321471272595997175,18000651444407099153,2242221838506331933,16115277148563832335,11814879020416104929,16092900913546649378,1136592528030298353,4922788297989553076,16077361516425314853,16100120121076298641,16081863758692873809,4548057437594141585,2158897540670288420,2158037989592260373,16293536307496608329,1380757301248540163,16088242123804966961,9452477279298979825,18010421649744276767,1172081526015345714,15848693970124354049,3314668978158040129,23045825008039173,2158087618202914642,8871513080897335519,1225511391758458357,5787653433658121760,1233991924342281103,3463318636294583122,16309594595169263390,5792156144288013875,3622055257755038143,5845095085055890210,413801141552382451,2166815554304868369,3469426337716965427,16069982080802353411,301174797143187297,4818574787991241986,17342251786844904946,17299134310045982956,2180272313172287889,16078446613106655488,4913746121121095137,9796995078259154451,2162259001518022165,16077291365705826783,3536219824639312450,17518423245551776053,10318099767618712625,16127704679816568372,16086947888315449618,4769939273214195777,10456785776415878644,16433652989446459871,12627000388227318817,4476003633392786943,4746824583893208836,2603888855658716928,5484808691118117185,1160889725805005695,2512746891411476225,5823681208724495861,17298609468814217999,17294420922759975080,17501213483429156172,16134416294688457164,12817020575730055714,16079853923244060148,16388868492032343985,14136233131606289905,9093716810166374879,18321452460062949973,1004337088974316061,6855010615860334808,5718478544358470445,2147986184121487894,16370005065780293856,16300010448855778123,17429808109953622833,17522928091750427677,2160812435529028319,15122861199153172662,3310164422127619931,2685817607627501459,11465587700629831938,1252895695684182277,7124514229926632949,17348392559873111096,1289128034284049197,17429796071581802270,17702838629071520813,14928886097238766880,3707574309501329438,2378197811003126289,17384390638765162975,12816980726550368500,16110212947089960437,16468807659775979969,7362819360761589235,6794350598836583359,4747456264887775711,16293480164741079582,16221443456652877377,16235511106097847841,8943570384203211009,2157753216350883317,16077324970517258691,1626326728889464289,17357509529080565790,16073098561161514269,9668662766263544977,7124471606940916978,8022368839094636021,16071365006558240242,1006364161839329665,17600875614070497096,11681758372798883117,15361208583817215761,3312082926423637407,17306998191184387461,17965667347455914525,14119877488469466921,3319684118637321023,12461989163478097440,16221439056913022927,2160269808045530611,16499939822475530201,7218692091721106143,4746692980798533106,16112182176718790140,9668659757860985682,16118134512837074418,1022122706165798242,18059317055572619151,2158784557126582764,2442145213223675158,30]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
theorem s7_n_5 : 228 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w23,w0,w1,w2,w74],[w25,w0,w1,w2,w74],[w26,w0,w1,w2,w74],[w3,w0,w1,w2,w74],[w52,w0,w1,w2,w74],[w52,w0,w2,w74],[w112,w0,w1,w2,w74],[w64,w0,w1,w2,w74],[w217,w0,w1,w2,w74],[w294,w0,w1,w2,w74],[w136,w0,w1,w2,w74],[w41,w0,w1,w2,w74],[w69,w0,w1,w2,w74],[w79,w0,w1,w2,w74],[w137,w0,w1,w2,w74],[w46,w0,w1,w2,w74],[w0,w265,w1,w2,w74],[w0,w113,w1,w2,w74],[w0,w1,w244,w2,w74],[w0,w1,w45,w2,w74],[w0,w1,w2,w8,w74],[w0,w1,w2,w19,w74],[w0,w1,w2,w74,w114],[w0,w1,w2,w74,w252],[w0,w1,w2,w74,w156],[w0,w2,w19,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 228) (nx := s7_x_5) (decHints s7_P 1098 [9169962440291533027,12959028827585121864,16948245204884623606,5336546049481749715,396050711984747278,148061400773275406,17562648265843925008,3954208852163208098,6986911639325786563,3391808828474913250,17857949146783293732,14055245283899281330,2539505784141856291,1004816126924839950,14717217558739271843,1004372263993035615,3455088983553209315,2446190371928156350,17518768160108715965,4257019160418541393,12317592306329591839,16159161834685526240,18361739511224918064,15123127102472634997,12745422175987565759,3742565988871282473,2755931525768760317,7058741573154686751,1025887290867741682,16303928063848103791,3035397508385082864,9507721266664109215,2536126799805528863,1016618205953712178,6845770513887006226,10664013099711913743,14992765799460631967,4550621277420851228,1013959788169515258,16216902327806628063,1653351032416166208,1161929872100001951,1017163562915848720,2162306273763008287,4269133143409422353,3459063587878801438,148060576138985518,11461484227905586190,1080959249077865306,3035316433851469314,2455069762993153266,2174623852441783024,15195806221390035699,8018364340033634089,3473457417277121269,4436290837763297043,1084859597023403826,15184008560705081171,8574150961901265754,14259248499339292847,148061675650613299,2246748927901434894,16283168909578708732,8948093559789123599,7353806288411816160,2387399362053037858,17513975850209435394,12622075758307028929,7419979401656217126,16340177438553600994,17519850355859604273,17316225053609747383,2446439398346825561,17329620681267953597,11665192739305324308,17346473786720055523,4679379780265604877,1155207449637085005,16311477100225773792,464115977422835201,16377050183898066750,148072876925493489,16365521592069849104,12623027977621354705,1014852875901153109,1013891562122051856,17590528750185046239,4177984975384023488,16341859289497533727,3590270377021078256,17438604121120834062,3324531865974608425,2695955949329461795,4033733103967807151,17110578507356788181,1328286003079620383,6898558032806410111,6028055590775762634,1081393028800005316,1774663522425012002,8574766550274187054,3814599551035113984,17440455698953715729,6864015303030018435,17722778862798106901,4680052844819068225,4079980840750739647,16437348367014576964,16480375228583912496,4600425297091853312,16238588211029563121,216205075990715122,1005113199584030224,8044540745672089798,3522961644165431075,644624919370075636,302940910782117167,16298019227977384980,18010194179503650033,9367435201826321023,1481453044726166091,29554271]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 26 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[w0,w1,w2,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 26) (nx := s7_x_6) (decHints s7_P 26 [13416077608785000975,14469982936337584373,17352014985547955554,35248]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 12442509728149187756
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 4369 65535 s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_0 : List (List Nat) := []
theorem s8_l_0 : LevelN true s8_T 0 s8_d_0 := LevelN_nil true s8_T 0
def s8_d_1 : List (List Nat) := []
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := LevelN_nil true s8_T 1
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 0 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := s8_x_1) (decHints s8_P 0 []) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 12396347127583255560
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(12297829382473034410,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,10,11,13,15],[0,1,2,4,5,6,7,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 2047 5 11 17600780175361 36028797018963967 s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,3,4,2,5,6,7,8,9,10]]
def s9_d_0 : List (List Nat) := []
theorem s9_l_0 : LevelN true s9_T 0 s9_d_0 := LevelN_nil true s9_T 0
def s9_d_1 : List (List Nat) := []
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := LevelN_nil true s9_T 1
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 0 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w52,w124,w74],[w52,w0,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := s9_x_1) (decHints s9_P 0 []) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w3,w52,w0,w74],[w52,w112,w0,w74],[w52,w137,w0,w74],[w52,w0,w45,w74],[w295,w0,w2,w74],[w96,w0,w2,w74],[w124,w1,w2,w74],[w0,w1,w2,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [12835]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 8 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w3,w0,w1,w2,w74],[w52,w0,w2,w74],[w112,w0,w1,w2,w74],[w137,w0,w1,w2,w74],[w46,w0,w1,w2,w74],[w0,w1,w45,w2,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 8) (nx := s9_x_3) (decHints s9_P 19 [1549301027232023204,1648]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 6 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w0,w1,w2,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 6) (nx := s9_x_4) (decHints s9_P 19 [224618411997618656,5523502]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 8536140394893047414
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 7 5 3 4681 32767 s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_0 : List (List Nat) := []
theorem s10_l_0 : LevelN true s10_T 0 s10_d_0 := LevelN_nil true s10_T 0
def s10_d_1 : List (List Nat) := []
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := LevelN_nil true s10_T 1
def s10_d_2 : List (List Nat) := []
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := LevelN_nil true s10_T 2
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 0 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := s10_x_2) (decHints s10_P 2 [480]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 17759653171383694966
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (4222189076152335,3,[0,1],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[0,1,2],false),(4222189076152335,3,[0,1],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,4,5,6,9,10,12,13,14,15],[0,3,7,8,11])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 31 11 5 1162219258676257 36028797018963967 s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,1,3,4,5,6]]
def s11_d_0 : List (List Nat) := []
theorem s11_l_0 : LevelN true s11_T 0 s11_d_0 := LevelN_nil true s11_T 0
def s11_d_1 : List (List Nat) := []
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := LevelN_nil true s11_T 1
def s11_d_2 : List (List Nat) := []
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := LevelN_nil true s11_T 2
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 0 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w79,w244,w2,w74],[w0,w1,w91,w74],[w0,w1,w98,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := s11_x_2) (decHints s11_P 0 []) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 3 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w64,w0,w1,w2,w74],[w136,w0,w1,w2,w74],[w79,w0,w1,w2,w74],[w0,w1,w244,w2,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 3) (nx := s11_x_3) (decHints s11_P 14 [9063411821642260]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 4 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w0,w1,w2,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 4) (nx := s11_x_4) (decHints s11_P 19 [135391791701640037,36569630]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 5922886836026495538
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s12_B s8_B s8_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,4,5,9,12,14],[0,2,3,6,7,8,10,11,13,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 3 3 1023 6 10 1127000493261825 1152921504606846975 s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s12_d_0 : List (List Nat) := []
theorem s12_l_0 : LevelN true s12_T 0 s12_d_0 := LevelN_nil true s12_T 0
def s12_d_1 : List (List Nat) := []
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := LevelN_nil true s12_T 1
def s12_d_2 : List (List Nat) := []
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := LevelN_nil true s12_T 2
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 0 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w295,w0,w45,w2],[w217,w0,w1,w45],[w41,w0,w1,w45],[w0,w45,w2,w300]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := s12_x_2) (decHints s12_P 0 []) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 4 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w41,w0,w1,w2,w74],[w137,w0,w1,w2,w74],[w0,w1,w45,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 4) (nx := s12_x_3) (decHints s12_P 9 [4649673507]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w1,w2,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 14 [1375251681022988768,30]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 7993448358971600622
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 11 5 1162219258676257 36028797018963967 s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_0 : List (List Nat) := []
theorem s13_l_0 : LevelN true s13_T 0 s13_d_0 := LevelN_nil true s13_T 0
def s13_d_1 : List (List Nat) := []
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := LevelN_nil true s13_T 1
def s13_d_2 : List (List Nat) := []
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := LevelN_nil true s13_T 2
def s13_d_3 : List (List Nat) := []
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := LevelN_nil true s13_T 3
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 0 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w1,w2,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := s13_x_3) (decHints s13_P 2 [2784]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 13775032600582864682
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,3,5,8,9,10,11,12,13,15],[0,2,4,6,7,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 10 6 18300341342965825 1152921504606846975 s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_0 : List (List Nat) := []
theorem s14_l_0 : LevelN true s14_T 0 s14_d_0 := LevelN_nil true s14_T 0
def s14_d_1 : List (List Nat) := []
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := LevelN_nil true s14_T 1
def s14_d_2 : List (List Nat) := []
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := LevelN_nil true s14_T 2
def s14_d_3 : List (List Nat) := []
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := LevelN_nil true s14_T 3
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 0 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w0,w1,w2,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := s14_x_3) (decHints s14_P 2 [736]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 3636149232382390902
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,2,4,5,6,9,12,13],[0,3,7,8,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 255 8 8 72340172838076673 18446744073709551615 s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_0 : List (List Nat) := []
theorem s15_l_0 : LevelN true s15_T 0 s15_d_0 := LevelN_nil true s15_T 0
def s15_d_1 : List (List Nat) := []
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := LevelN_nil true s15_T 1
def s15_d_2 : List (List Nat) := []
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := LevelN_nil true s15_T 2
def s15_d_3 : List (List Nat) := []
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := LevelN_nil true s15_T 3
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 0 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w0,w1,w2,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := s15_x_3) (decHints s15_P 2 [1504]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 14190496005676254446
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,2,3,5,6,7,10,14,15],[0,4,8,9,11,12,13])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 127 9 7 72624976668147841 9223372036854775807 s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_0 : List (List Nat) := []
theorem s16_l_0 : LevelN true s16_T 0 s16_d_0 := LevelN_nil true s16_T 0
def s16_d_1 : List (List Nat) := []
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := LevelN_nil true s16_T 1
def s16_d_2 : List (List Nat) := []
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := LevelN_nil true s16_T 2
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 0 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w0,w1,w2,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := s16_x_2) (decHints s16_P 0 []) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 16873556423935191594
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,3,5,9,11,13,14,15],[0,2,4,6,7,8,10,12])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 8 8 72340172838076673 18446744073709551615 s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_0 : List (List Nat) := []
theorem s17_l_0 : LevelN true s17_T 0 s17_d_0 := LevelN_nil true s17_T 0
def s17_d_1 : List (List Nat) := []
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := LevelN_nil true s17_T 1
def s17_d_2 : List (List Nat) := []
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := LevelN_nil true s17_T 2
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 0 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w1,w2,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := s17_x_2) (decHints s17_P 1 [0]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 5642533481369980494
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 15 4 4 4369 65535 s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_0 : List (List Nat) := []
theorem s18_l_0 : LevelN true s18_T 0 s18_d_0 := LevelN_nil true s18_T 0
def s18_d_1 : List (List Nat) := []
theorem s18_l_1 : LevelN true s18_T 1 s18_d_1 := LevelN_nil true s18_T 1
def s18_x_1 := toC16 s18_d_1
theorem s18_n_1 : 0 = s18_d_1.length := rfl
def s18_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := s18_x_1) (decHints s18_P 0 []) s18_cfg s18_l_1 s18_n_1 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 3 := lowSearch s18_B s18_l_2 (by decide +kernel)

def s19_T : Nat := 5923067447991268982
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (18374966859414961920,8,[0,1,2,4],false) := mkSlice (w := 8) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (17361641481138401520,6,[0,1,3,4],true) := mkSlice (w := 4) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (14757395258967641292,5,[0,2,3,4],true) := mkSlice (w := 2) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3,4],true) := mkSlice (w := 1) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SliceProp true s19_R s19_T (13889313184910721216,4,[0,3,4],true) := mkSlice (w := 6) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SliceProp true s19_R s19_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_12 : SliceProp true s19_R s19_T (14699973487531969536,4,[0,2,4],true) := mkSlice (w := 10) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_13 : SliceProp true s19_R s19_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_14 : SliceProp true s19_R s19_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_15 : SliceProp true s19_R s19_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_16 : SliceProp true s19_R s19_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_17 : SliceProp true s19_R s19_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_18 : SliceProp true s19_R s19_T (11574427654092267680,3,[1,3,4],true) := mkSlice (w := 5) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_19 : SliceProp true s19_R s19_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_20 : SliceProp true s19_R s19_T (12249977906276641280,3,[1,2,4],true) := mkSlice (w := 9) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_21 : SliceProp true s19_R s19_T (17361376567555522560,3,[0,1,3],true) := mkSlice (w := 20) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_22 : SliceProp true s19_R s19_T (64424509455,3,[0,1],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(18374966859414961920,8,[0,1,2,4],false),(17361641481138401520,6,[0,1,3,4],true),(281470681808895,6,[0,1,2,3],false),(18446462603027742720,6,[0,1,2,3],false),(3689348814741910323,5,[0,2,3,4],false),(14757395258967641292,5,[0,2,3,4],true),(71777214294589695,5,[0,1,2,4],false),(6148914691236517205,4,[1,2,3,4],false),(12297829382473034410,4,[1,2,3,4],true),(4222189076152335,4,[0,1,4],false),(13889313184910721216,4,[0,3,4],true),(3674993371882992384,4,[0,2,4],false),(14699973487531969536,4,[0,2,4],true),(3689292520605548544,4,[0,2,3],false),(1080880403494997760,4,[0,1,4],false),(1095216660735,4,[0,1,2],false),(280375465148160,4,[0,1,2],false),(18374686483949813760,4,[0,1,2],false),(11574427654092267680,3,[1,3,4],true),(23925738098196565,3,[1,2,4],false),(12249977906276641280,3,[1,2,4],true),(17361376567555522560,3,[0,1,3],true),(64424509455,3,[0,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_22
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,1)]),(0,[(0,0,1),(1,0,1)]),(0,[(2,0,1),(3,0,1)]),(0,[(0,0,1),(3,0,2)]),(13,[(0,1,2)]),(13,[(0,0,2)]),(2,[(0,0,1)]),(2,[(0,0,1),(1,0,1)]),(13,[(2,0,2)]),(17,[(0,0,1)]),(11,[(2,0,2)]),(3,[(0,0,2)]),(0,[(0,0,2),(0,0,1)]),(0,[(1,0,2),(0,0,1)]),(3,[(3,0,2)]),(3,[(0,2,3),(3,0,2)]),(1,[(0,0,3)]),(0,[(0,0,3),(0,0,1)]),(0,[(3,0,3),(2,0,1)]),(0,[(0,0,1),(3,0,3)]),(3,[(0,2,3)]),(3,[(0,2,3),(1,1,4)]),(1,[(2,1,2)]),(1,[(3,2,3)]),(0,[(0,2,3),(0,0,1)]),(2,[(2,0,1)]),(0,[(1,0,1)]),(2,[(3,0,1)]),(0,[(1,0,1),(0,0,2)]),(2,[(1,0,1)]),(1,[(2,1,2),(0,0,2)]),(1,[(0,0,2)]),(0,[(1,0,1),(0,0,3)]),(0,[(1,0,1),(2,0,3)]),(17,[(2,1,2)]),(1,[(2,0,2)]),(1,[(2,1,2),(2,0,2)]),(0,[(1,0,1),(2,1,2)]),(1,[(0,2,3),(2,1,2)]),(1,[(3,2,3),(2,1,2)]),(1,[(0,2,3)]),(0,[(1,0,1),(2,2,3)]),(0,[(1,0,1),(0,2,3)]),(0,[(0,0,3),(2,0,1)]),(0,[(2,0,1),(1,0,3)]),(0,[(2,0,1),(2,0,3)]),(0,[(2,0,1),(2,1,2)]),(0,[(3,0,1),(0,0,2)]),(0,[(3,0,1),(2,0,2)]),(0,[(3,0,1),(0,0,3)]),(0,[(3,0,1),(2,2,3)]),(0,[(3,0,1),(0,2,3)]),(0,[(3,0,1),(3,2,3)]),(0,[(3,0,2)]),(0,[(0,0,2)]),(0,[(1,0,2),(0,0,2)]),(0,[(1,0,2)]),(0,[(1,0,3),(2,0,2)]),(0,[(1,0,2),(3,1,4)]),(0,[(1,0,2),(2,1,3)]),(0,[(2,1,3),(2,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2),(2,0,2)]),(0,[(1,1,2),(2,0,2)]),(0,[(2,1,2),(2,0,2)]),(0,[(2,0,2),(0,1,4)]),(0,[(0,0,3)]),(0,[(1,0,3),(0,0,3)]),(11,[(0,0,2)]),(0,[(2,1,3),(0,0,3)]),(0,[(1,0,3)]),(0,[(1,1,2),(1,0,3)]),(11,[(2,1,2)]),(0,[(1,0,3),(2,1,2)]),(11,[(0,1,2)]),(0,[(1,0,3),(0,2,3)]),(13,[(2,1,2)]),(0,[(2,0,3)]),(0,[(3,0,3),(2,0,3)]),(0,[(1,1,2),(2,0,3)]),(0,[(2,0,3),(2,1,2)]),(0,[(0,1,3),(2,0,3)]),(0,[(3,0,3)]),(0,[(3,1,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(1,1,2),(3,0,4)]),(0,[(2,1,2)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,0,2),(2,1,2)]),(0,[(2,0,2),(1,3,4)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(2,1,3),(0,2,3)]),(0,[(3,1,3)]),(0,[(1,1,2),(2,1,2)]),(0,[(2,1,2),(1,0,4)]),(0,[(2,1,2),(2,0,4)]),(0,[(2,2,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(3,2,3)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,4,5,6,9,10,12,13,14,15,17,20,21,25,28,30],[0,3,7,8,11,16,18,19,22,23,24,26,27,29,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 128 128 32767 17 15 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[9,10,1,15,5,4,2,6,11,3,18,22,8,19,13,7],[12,0,21,17,29,16,14,45,20,47,41,46,60,61,31,54],[39,52,73,132,165,55,129,38,40,50,130,133,141,146,89,131],[138,139,145,180,186,148,149,152,155,164,173,182,56,81,128,136],[137,140,143,144,150,159,162,171,333,24,25,48,88,110,112,135],[147,151,158,172,174,177,187,196,207,233,254,51,86,134,142,156],[161,163,167,169,175,176,181,184,194,248,250,304,305,310,314,328],[346,423,578,23,35,36,65,78,108,154,157,160,166,179,199,204],[216,217,218,220,232,240,244,246,251,252,259,296,298,306,307,339],[358,359,415,28,30,64,153,168,170,178,183,185,222,231,238,239],[243,245,249,257,260,261,262,264,268,277,279,289,297,303,325,326],[329,330,336,337,340,348,349,351,356,357,400,407,414,421,422,436],[62,95,189,197,201,203,205,210,226,234,235,237,241,242,258,267],[271,275,278,282,284,285,288,290,302,315,319,331,332,335,338,343],[344,345,350,352,353,363,371,374,377,379,403,408,409,411,427,444],[43,63,97,102,118,193,200,202,206,209,211,213,219,221,225,227],[228,236,247,253,255,256,263,265,266,270,272]]
def s19_d_0 : List (List Nat) := []
theorem s19_l_0 : LevelN true s19_T 0 s19_d_0 := LevelN_nil true s19_T 0
def s19_d_1 : List (List Nat) := []
theorem s19_l_1 : LevelN true s19_T 1 s19_d_1 := LevelN_nil true s19_T 1
def s19_x_1 := toC16 s19_d_1
theorem s19_n_1 : 0 = s19_d_1.length := rfl
def s19_d_2 : List (List Nat) := [[w301,w295,w302],[w116,w295,w303],[w304,w305,w306],[w0,w307,w305],[w308,w309,w310],[w311,w300,w310]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := s19_x_1) (decHints s19_P 1 [11]) s19_cfg s19_l_1 s19_n_1 rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 6 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w312,w0,w313,w305],[w301,w116,w295,w314],[w301,w116,w295,w41],[w301,w0,w45,w305],[w315,w0,w313,w305],[w316,w116,w295,w41],[w316,w317,w0,w95],[w316,w0,w95,w318],[w319,w295,w0,w2],[w320,w43,w305,w306],[w321,w0,w95,w306],[w116,w295,w322,w323],[w116,w324,w308,w306],[w116,w308,w305,w306],[w116,w308,w309,w306],[w325,w295,w139,w306],[w325,w295,w326,w2],[w327,w295,w0,w2],[w328,w295,w0,w2],[w328,w0,w1,w95],[w329,w295,w0,w2],[w295,w303,w0,w45],[w295,w330,w0,w306],[w295,w139,w0,w331],[w295,w139,w0,w332],[w295,w302,w308,w306],[w295,w333,w305,w306],[w295,w333,w323,w306],[w295,w304,w8,w306],[w295,w304,w323,w306],[w295,w334,w335,w306],[w295,w0,w307,w8],[w295,w0,w305,w332],[w295,w0,w336,w306],[w295,w0,w337,w332],[w295,w0,w337,w310],[w295,w0,w98,w332],[w295,w0,w332,w323],[w295,w0,w309,w310],[w295,w308,w36,w310],[w90,w0,w300,w310],[w216,w324,w0,w306],[w216,w0,w318,w306],[w338,w0,w305,w339],[w340,w296,w341,w1],[w340,w342,w1,w8],[w136,w43,w305,w306],[w343,w45,w305,w306],[w344,w1,w45,w310],[w150,w341,w95,w306],[w333,w1,w305,w306],[w0,w345,w305,w306],[w0,w1,w305,w332],[w0,w45,w346,w19],[w0,w347,w305,w306],[w0,w95,w348,w306],[w0,w305,w283,w306],[w0,w305,w349,w306],[w308,w1,w36,w310],[w311,w1,w45,w310]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 6) (nx := s19_x_2) (decHints s19_P 21 [13317086716349103181,10127555411007568832,14895136181515]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 60 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w312,w325,w295,w0,w2],[w312,w295,w0,w313,w8],[w312,w0,w45,w305,w306],[w350,w216,w41,w1,w306],[w351,w295,w0,w345,w2],[w301,w116,w295,w0,w2],[w301,w116,w295,w308,w2],[w301,w295,w216,w0,w2],[w301,w295,w314,w0,w45],[w301,w295,w41,w0,w45],[w301,w295,w43,w0,w2],[w301,w295,w0,w45,w8],[w301,w295,w0,w45,w323],[w315,w325,w295,w0,w2],[w315,w352,w0,w1,w45],[w315,w295,w0,w313,w8],[w315,w296,w341,w0,w45],[w315,w296,w0,w313,w45],[w315,w353,w0,w1,w45],[w315,w0,w45,w305,w306],[w316,w116,w295,w0,w2],[w316,w116,w41,w1,w45],[w316,w116,w0,w1,w95],[w316,w295,w41,w0,w45],[w316,w295,w43,w0,w2],[w316,w295,w0,w95],[w316,w79,w0,w95],[w316,w43,w0,w1,w95],[w354,w139,w0,w1,w45],[w354,w0,w1,w45,w337],[w355,w116,w295,w0,w2],[w355,w356,w0,w45,w300],[w355,w0,w45,w357,w300],[w355,w0,w2,w358,w300],[w94,w150,w341,w2,w306],[w359,w340,w0,w19,w306],[w320,w295,w43,w8,w306],[w320,w295,w0,w2,w332],[w320,w324,w0,w45,w306],[w320,w0,w45,w305,w306],[w321,w216,w0,w2,w306],[w360,w0,w1,w45,w19],[w361,w362,w0,w1,w74],[w116,w295,w314,w308,w306],[w116,w295,w41,w308,w306],[w116,w295,w41,w244,w306],[w116,w295,w139,w0,w306],[w116,w295,w139,w45,w306],[w116,w295,w343,w2,w306],[w116,w295,w363,w2,w306],[w116,w295,w324,w0,w306],[w116,w295,w317,w364,w306],[w116,w295,w317,w19,w306],[w116,w295,w304,w2,w306],[w116,w295,w0,w167,w306],[w116,w295,w0,w364,w310],[w116,w295,w0,w305,w306],[w116,w295,w0,w337,w306],[w116,w295,w0,w332,w19],[w116,w295,w0,w19,w310],[w116,w295,w326,w2,w306],[w116,w295,w365,w2,w306],[w116,w295,w322,w308,w2],[w116,w295,w308,w364,w306],[w116,w295,w308,w36,w306],[w116,w295,w308,w2,w332],[w116,w295,w308,w2,w306],[w116,w295,w308,w2,w310],[w116,w295,w308,w8,w306],[w116,w295,w308,w19,w306],[w116,w295,w308,w323,w306],[w116,w366,w0,w19,w306],[w116,w366,w367,w2,w306],[w116,w217,w308,w1,w306],[w116,w368,w0,w1,w306],[w116,w139,w1,w45,w332],[w116,w139,w1,w45,w310],[w116,w139,w45,w300,w306],[w116,w344,w1,w45,w306],[w116,w317,w1,w364,w306],[w116,w304,w1,w2,w306],[w116,w0,w1,w305,w306],[w116,w365,w1,w313,w2],[w116,w365,w1,w2,w369],[w116,w308,w1,w364,w306],[w116,w308,w1,w36,w306],[w116,w308,w1,w2,w332],[w116,w308,w1,w2,w310],[w116,w308,w2,w300,w306],[w370,w295,w0,w2,w306],[w325,w295,w0,w19,w306],[w325,w295,w308,w2,w306],[w325,w139,w1,w45,w306],[w371,w295,w0,w2,w306],[w328,w0,w1,w45,w2],[w329,w0,w1,w45,w2],[w329,w0,w45,w2,w300],[w372,w0,w1,w45,w306],[w119,w366,w0,w8,w306],[w119,w373,w0,w8,w306],[w119,w333,w1,w8,w306],[w119,w0,w1,w347,w306],[w119,w0,w1,w332,w8],[w295,w216,w314,w0,w306],[w295,w216,w41,w0,w306],[w295,w216,w0,w322,w2],[w295,w216,w0,w95,w306],[w295,w216,w0,w364,w306],[w295,w216,w0,w36,w306],[w295,w216,w0,w2,w332],[w295,w216,w0,w2,w310],[w295,w374,w0,w2,w306],[w295,w375,w0,w2,w306],[w295,w338,w139,w0,w306],[w295,w338,w0,w305,w306],[w295,w338,w0,w8,w339],[w295,w340,w0,w8,w306],[w295,w376,w0,w2],[w295,w377,w0,w45,w306],[w295,w378,w0,w45,w306],[w295,w136,w43,w8,w306],[w295,w136,w0,w2,w332],[w295,w379,w0,w2,w306],[w295,w41,w0,w283,w306],[w295,w139,w43,w0,w306],[w295,w139,w317,w45,w306],[w295,w139,w0,w313,w306],[w295,w139,w0,w337,w306],[w295,w139,w308,w45,w306],[w295,w139,w45,w298,w306],[w295,w343,w45,w8,w306],[w295,w380,w0,w1,w306],[w295,w380,w0,w306],[w295,w324,w0,w300,w306],[w295,w324,w0,w309,w306],[w295,w43,w0,w305,w306],[w295,w333,w0,w19,w306],[w295,w333,w308,w2,w306],[w295,w333,w1,w8,w306],[w295,w333,w244,w2,w306],[w295,w333,w8,w306],[w295,w381,w0,w2,w306],[w295,w317,w0,w2,w382],[w295,w317,w256,w45,w306],[w295,w304,w0,w2,w306],[w295,w304,w308,w2,w306],[w295,w334,w0,w364,w306],[w295,w334,w308,w2,w306],[w295,w0,w326,w313,w2],[w295,w0,w365,w313,w2],[w295,w0,w345,w8,w306],[w295,w0,w345,w19,w306],[w295,w0,w383,w2,w306],[w295,w0,w322,w45,w323],[w295,w0,w308,w2,w332],[w295,w0,w308,w2,w382],[w295,w0,w384,w45,w306],[w295,w0,w385,w45,w306],[w295,w0,w386,w2,w332],[w295,w0,w1,w36,w310],[w295,w0,w1,w332,w8],[w295,w0,w1,w332,w19],[w295,w0,w387,w2,w332],[w295,w0,w388,w2,w306],[w295,w0,w389,w2,w306],[w295,w0,w244,w2,w332],[w295,w0,w313,w305,w306],[w295,w0,w307,w2],[w295,w0,w45,w390,w306],[w295,w0,w45,w391,w306],[w295,w0,w347,w8,w306],[w295,w0,w36,w310],[w295,w0,w2,w392,w283],[w295,w0,w2,w393,w306],[w295,w0,w2,w394,w306],[w295,w0,w2,w395,w306],[w295,w0,w283,w8,w306],[w295,w0,w332,w8],[w295,w0,w332,w19],[w295,w0,w8,w349,w306],[w295,w308,w256,w45,w306],[w295,w308,w45,w335,w306],[w366,w216,w0,w2,w306],[w366,w296,w0,w45,w306],[w366,w139,w0,w45,w306],[w366,w0,w45,w396,w306],[w366,w0,w45,w323,w306],[w90,w0,w1,w45,w310],[w90,w0,w1,w397,w306],[w90,w0,w1,w332,w19],[w398,w0,w1,w45,w399],[w400,w0,w1,w2,w310],[w216,w373,w0,w2,w306],[w216,w362,w0,w1,w306],[w216,w344,w0,w1,w306],[w216,w79,w0,w95,w306],[w216,w333,w1,w2,w306],[w216,w401,w1,w2,w306],[w216,w0,w402,w2,w306],[w216,w0,w1,w403,w306],[w216,w0,w1,w2,w332],[w216,w0,w1,w2,w310],[w338,w0,w1,w45,w404],[w338,w0,w1,w305,w306],[w338,w0,w1,w337,w306],[w340,w64,w41,w1,w306],[w340,w296,w0,w1,w306],[w340,w362,w0,w1],[w340,w341,w1,w8],[w340,w0,w342,w1,w2],[w340,w0,w1,w167,w306],[w340,w0,w1,w313,w19],[w340,w0,w8,w300,w306],[w340,w0,w300,w19,w306],[w376,w0,w1,w45,w19],[w405,w139,w1,w45,w306],[w406,w139,w1,w45,w306],[w296,w136,w43,w45,w306],[w296,w136,w341,w45,w306],[w296,w407,w0,w45,w306],[w296,w373,w0,w45,w306],[w296,w408,w0,w45,w306],[w296,w409,w0,w45,w306],[w296,w333,w1,w45,w306],[w296,w341,w1,w45,w399],[w296,w401,w1,w45,w306],[w296,w0,w410,w1,w45],[w296,w0,w411,w45,w306],[w296,w0,w386,w45,w306],[w296,w0,w402,w45,w306],[w296,w0,w412,w45,w306],[w296,w0,w1,w413,w306],[w296,w0,w1,w45,w332],[w296,w0,w1,w45,w310],[w296,w0,w1,w45,w414],[w296,w0,w45,w347,w306],[w296,w0,w45,w283,w306],[w296,w415,w1,w45,w306],[w296,w416,w1,w45,w306],[w417,w0,w1,w45,w306],[w418,w0,w402,w45,w306],[w418,w0,w1,w45,w306],[w419,w0,w1,w45,w310],[w420,w0,w1,w45,w306],[w136,w380,w1,w45,w306],[w136,w324,w0,w45,w306],[w136,w0,w45,w305,w306],[w373,w139,w0,w45,w306],[w373,w0,w384,w45,w306],[w373,w0,w45,w323,w306],[w41,w1,w387,w45,w310],[w41,w1,w244,w45,w310],[w362,w0,w421,w1,w45],[w139,w317,w1,w45,w306],[w139,w401,w1,w45,w306],[w139,w422,w1,w45,w306],[w139,w0,w402,w45,w306],[w139,w0,w1,w45,w331],[w139,w0,w1,w45,w332],[w139,w0,w1,w45,w310],[w139,w45,w298,w300,w306],[w423,w401,w1,w45,w306],[w423,w0,w1,w45,w306],[w380,w386,w1,w45,w306],[w380,w1,w45,w310],[w324,w0,w308,w45,w306],[w324,w0,w244,w45,w306],[w424,w0,w1,w45,w306],[w150,w425,w0,w45,w306],[w150,w0,w95,w306],[w426,w409,w0,w45,w306],[w426,w0,w1,w45,w306],[w427,w0,w1,w45,w306],[w79,w341,w244,w95,w306],[w43,w0,w1,w305,w306],[w333,w1,w45,w323,w306],[w317,w0,w364,w300,w306],[w317,w256,w1,w45,w306],[w317,w1,w45,w335,w306],[w341,w421,w1,w45,w8],[w341,w421,w185,w2,w74],[w422,w256,w1,w45,w306],[w0,w428,w45,w429,w300],[w0,w308,w45,w305,w306],[w0,w308,w364,w300,w306],[w0,w308,w2,w349,w306],[w0,w384,w1,w45,w306],[w0,w430,w1,w45,w306],[w0,w256,w1,w45,w310],[w0,w256,w1,w45,w431],[w0,w386,w167,w45,w306],[w0,w412,w167,w45,w306],[w0,w421,w167,w45,w306],[w0,w421,w313,w45,w19],[w0,w1,w432,w45,w306],[w0,w1,w433,w45,w306],[w0,w1,w167,w45,w310],[w0,w1,w434,w95,w306],[w0,w1,w313,w305,w306],[w0,w1,w313,w337,w306],[w0,w1,w45,w2,w346],[w0,w1,w45,w396,w306],[w0,w1,w45,w392,w98],[w0,w1,w45,w331,w337],[w0,w1,w45,w336,w306],[w0,w1,w45,w337,w332],[w0,w1,w45,w337,w310],[w0,w1,w45,w98,w332],[w0,w1,w45,w332,w323],[w0,w167,w45,w283,w306],[w0,w45,w2,w346,w300],[w0,w45,w305,w306,w339],[w0,w45,w337,w300,w306],[w0,w45,w435,w19,w306],[w0,w45,w436,w19,w306],[w0,w45,w300,w404,w306],[w0,w45,w300,w19,w310]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 60) (nx := s19_x_3) (decHints s19_P 422 [17514394431484596093,4596274700999659264,14501516668927819708,10092761047058396383,15048130373933304858,17353981356745118192,1310428723654144781,1819245278128037793,17368988876264962367,14046937060057821089,6988283749724443919,9438659440984592316,798109306436127660,17739429364280373434,823326826625473712,3398866603745670959,10321981518323658551,11743750702801382685,3112814973327824563,5977124912626258611,15767897727444651787,809179190149707450,1085379789702562049,11181078470301049852,17118736522901429035,17897858039335649464,12685235733461445778,4457948527171937520,12879802203784470111,1666067151530953488,10444169635650066447,836591723364790283,11379823246042576851,11257251642876186507,17346092471670993619,8282876243353471904,1025044671718575915,1011949841644829743,3101580429506629020,848360217539969201,963591841284405183,13439302449635240752,13822534594801614802,2282867241099309753,3393385357584762808,11748644565233938860,13271933222381213215,18059986320453501680,15716957002064256929,11184418892735859985,13383343062722353087,15433749015127526904,1122235439051934158,768738297884]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 16384 in
theorem s19_n_4 : 317 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w312,w116,w295,w0,w2,w306],[w312,w295,w0,w313,w2],[w312,w295,w0,w45,w8,w306],[w437,w216,w0,w1,w2,w306],[w350,w295,w338,w0,w2],[w350,w216,w0,w1,w2,w306],[w350,w338,w0,w1,w45,w19],[w350,w296,w0,w1,w45,w306],[w350,w41,w1,w244,w45,w306],[w350,w139,w0,w1,w45,w306],[w350,w0,w256,w1,w45,w306],[w350,w0,w438,w1,w45,w8],[w350,w0,w1,w439,w2,w74],[w350,w0,w1,w167,w45,w306],[w301,w295,w0,w308,w45,w2],[w301,w295,w0,w45,w2],[w440,w0,w256,w1,w45,w306],[w315,w3,w362,w0,w1,w74],[w315,w116,w295,w0,w2,w306],[w315,w116,w0,w1,w313,w2],[w315,w325,w0,w1,w45,w2],[w315,w295,w0,w313,w2],[w315,w295,w0,w45,w8,w306],[w315,w296,w341,w0,w2,w74],[w315,w296,w0,w45,w306],[w315,w362,w0,w1,w45],[w315,w362,w0,w1,w19,w74],[w315,w139,w0,w1,w45,w306],[w315,w353,w0,w1,w2,w74],[w315,w145,w0,w1,w74,w306],[w315,w341,w0,w1,w45,w8],[w315,w341,w0,w1,w45,w19],[w315,w0,w256,w1,w45,w306],[w315,w0,w1,w313,w45,w8],[w315,w0,w1,w313,w45,w19],[w316,w94,w79,w0,w2],[w316,w116,w0,w1,w45,w2],[w316,w116,w0,w1,w2,w74],[w316,w295,w0,w45,w2],[w316,w295,w0,w45,w2,w74],[w316,w41,w0,w1,w45],[w316,w150,w0,w2,w74],[w316,w43,w0,w1,w45,w2],[w316,w43,w0,w1,w2,w74],[w316,w46,w0,w1,w45,w2],[w316,w341,w0,w1,w138,w2],[w316,w0,w1,w95],[w441,w216,w0,w1,w2,w306],[w441,w296,w0,w1,w45,w306],[w441,w139,w0,w1,w45,w306],[w442,w0,w1,w45,w2,w283],[w355,w116,w0,w1,w45,w2],[w355,w116,w0,w45,w2,w300],[w355,w295,w0,w45,w2],[w355,w41,w0,w1,w45],[w355,w41,w0,w45,w300],[w355,w443,w0,w45,w2,w300],[w355,w0,w428,w45,w2,w300],[w355,w0,w1,w45,w2,w298],[w355,w0,w45,w347,w2,w300],[w355,w0,w45,w429,w300],[w355,w0,w45,w2,w298,w300],[w444,w139,w0,w1,w45,w306],[w445,w83,w1,w2,w74,w306],[w94,w150,w0,w2,w306],[w94,w79,w341,w244,w2,w306],[w94,w0,w1,w434,w2,w306],[w26,w64,w341,w1,w2,w399],[w26,w446,w0,w1,w2],[w26,w150,w0,w2,w306],[w26,w79,w341,w244,w2,w306],[w26,w0,w1,w447,w2,w306],[w26,w0,w1,w434,w2,w306],[w448,w64,w0,w1,w2,w306],[w359,w340,w0,w1,w2,w306],[w320,w116,w295,w0,w2,w306],[w320,w295,w41,w0,w45,w306],[w320,w295,w43,w0,w2,w306],[w320,w295,w0,w45,w8,w306],[w320,w0,w45,w2,w300,w306],[w449,w450,w0,w1,w2,w306],[w37,w136,w0,w2,w111,w306],[w3,w451,w0,w1,w74,w306],[w3,w341,w421,w1,w2,w74],[w452,w0,w421,w1,w2,w74],[w361,w341,w0,w1,w2,w74],[w361,w0,w1,w2,w369,w74],[w453,w450,w0,w1,w2,w306],[w116,w295,w216,w0,w2,w306],[w116,w295,w217,w0,w1,w306],[w116,w295,w136,w0,w2,w306],[w116,w295,w41,w0,w1,w306],[w116,w295,w41,w0,w306],[w116,w295,w317,w1,w2,w306],[w116,w295,w317,w2,w306],[w116,w295,w0,w308,w2,w306],[w116,w295,w0,w386,w2,w306],[w116,w295,w0,w1,w2,w332],[w116,w295,w0,w1,w2,w310],[w116,w295,w0,w1,w8,w306],[w116,w295,w0,w1,w19,w306],[w116,w295,w0,w387,w2,w306],[w116,w295,w0,w244,w2,w306],[w116,w295,w0,w45,w19,w306],[w116,w295,w0,w2,w332],[w116,w295,w0,w2,w300,w306],[w116,w295,w0,w2,w306,w310],[w116,w295,w0,w2,w306,w339],[w116,w295,w0,w2,w306,w399],[w116,w295,w0,w2,w306,w454],[w116,w295,w0,w2,w310],[w116,w295,w0,w8,w306],[w116,w295,w0,w19,w306],[w116,w295,w308,w1,w2,w306],[w116,w295,w308,w45,w2,w306],[w116,w295,w308,w2,w306],[w116,w366,w0,w1,w2,w306],[w116,w366,w0,w2,w306],[w116,w216,w0,w1,w2,w306],[w116,w338,w0,w1,w2,w310],[w116,w338,w0,w1,w8,w306],[w116,w338,w0,w1,w19,w306],[w116,w340,w0,w1,w2,w306],[w116,w340,w0,w1,w2,w310],[w116,w450,w0,w1,w2,w306],[w116,w217,w0,w1,w45,w310],[w116,w217,w0,w1,w298,w306],[w116,w296,w0,w1,w45,w306],[w116,w419,w0,w1,w45,w306],[w116,w136,w41,w1,w45,w306],[w116,w41,w386,w1,w45,w306],[w116,w41,w1,w387,w45,w306],[w116,w41,w1,w244,w45,w306],[w116,w41,w1,w45,w310],[w116,w41,w1,w298,w306],[w116,w455,w1,w45,w2,w306],[w116,w455,w45,w2,w300,w306],[w116,w139,w0,w1,w45,w306],[w116,w139,w1,w45,w74,w306],[w116,w139,w1,w45,w306],[w116,w363,w1,w45,w2,w306],[w116,w363,w1,w2,w74,w306],[w116,w380,w1,w45,w306],[w116,w409,w0,w1,w2,w306],[w116,w409,w0,w2,w306],[w116,w0,w410,w1,w2],[w116,w0,w256,w1,w45,w306],[w116,w0,w456,w1,w19,w306],[w116,w0,w411,w1,w2,w306],[w116,w0,w1,w167,w45,w306],[w116,w0,w1,w313,w19,w306],[w116,w0,w1,w45,w337,w306],[w116,w0,w1,w45,w332,w19],[w116,w0,w1,w45,w19,w310],[w116,w0,w1,w347,w2,w306],[w116,w365,w1,w45,w2,w306],[w116,w365,w1,w2,w74,w306],[w116,w308,w1,w45,w2,w306],[w116,w308,w1,w2,w306],[w370,w0,w1,w45,w2,w306],[w370,w0,w1,w2,w74,w306],[w325,w295,w0,w1,w2,w306],[w325,w295,w0,w2,w306],[w325,w0,w1,w45,w19,w306],[w371,w0,w1,w45,w2,w306],[w457,w0,w256,w1,w45,w306],[w352,w0,w1,w45,w306],[w295,w216,w0,w308,w2,w306],[w295,w216,w0,w45,w2,w306],[w295,w216,w0,w2,w306],[w295,w338,w64,w0,w2,w306],[w295,w338,w317,w0,w2,w306],[w295,w338,w0,w308,w2,w306],[w295,w338,w0,w1,w8,w306],[w295,w338,w0,w244,w2,w306],[w295,w338,w0,w2,w339],[w295,w338,w0,w8,w306],[w295,w338,w0,w19,w306],[w295,w340,w0,w2,w306],[w295,w450,w0,w2,w306],[w295,w458,w0,w45,w2,w306],[w295,w217,w317,w0,w45,w306],[w295,w217,w0,w308,w45,w306],[w295,w296,w0,w45,w306],[w295,w368,w0,w45,w306],[w295,w136,w41,w0,w45,w306],[w295,w136,w43,w0,w2,w306],[w295,w136,w0,w45,w8,w306],[w295,w314,w0,w308,w45,w306],[w295,w41,w0,w308,w45,w306],[w295,w41,w0,w244,w45,w306],[w295,w41,w0,w300,w306],[w295,w455,w0,w45,w2,w306],[w295,w139,w0,w1,w45,w306],[w295,w139,w0,w45,w74,w306],[w295,w139,w0,w45,w306],[w295,w343,w0,w45,w2,w306],[w295,w363,w0,w45,w2,w306],[w295,w324,w0,w1,w45,w306],[w295,w324,w0,w45,w306],[w295,w43,w0,w308,w2,w306],[w295,w43,w0,w1,w8,w306],[w295,w43,w0,w1,w19,w306],[w295,w43,w0,w244,w2,w306],[w295,w43,w0,w8,w306],[w295,w43,w0,w19,w306],[w295,w333,w0,w1,w2,w306],[w295,w333,w0,w2,w306],[w295,w317,w0,w45,w19,w306],[w295,w317,w0,w2,w300,w306],[w295,w334,w0,w2,w306],[w295,w0,w326,w45,w2,w306],[w295,w0,w365,w45,w2,w306],[w295,w0,w345,w1,w2,w306],[w295,w0,w345,w2,w306],[w295,w0,w322,w308,w45,w2],[w295,w0,w308,w313,w2,w306],[w295,w0,w308,w45,w8,w306],[w295,w0,w308,w45,w19,w306],[w295,w0,w308,w45,w323,w306],[w295,w0,w308,w2,w300,w306],[w295,w0,w256,w1,w45,w306],[w295,w0,w256,w45,w306],[w295,w0,w1,w313,w8,w306],[w295,w0,w1,w45,w305,w306],[w295,w0,w1,w2,w332],[w295,w0,w167,w45,w306],[w295,w0,w244,w313,w2,w306],[w295,w0,w313,w2,w399],[w295,w0,w313,w8,w306],[w295,w0,w313,w19,w306],[w295,w0,w45,w2,w283,w306],[w295,w0,w45,w2,w459],[w295,w0,w45,w2,w310],[w295,w0,w45,w305,w306],[w295,w0,w45,w298,w19,w306],[w295,w0,w45,w8,w306,w339],[w295,w0,w45,w8,w306,w399],[w295,w0,w397,w2,w306],[w295,w0,w347,w2,w306],[w295,w0,w2,w283,w306],[w295,w0,w2,w332],[w295,w0,w2,w92,w306],[w295,w0,w2,w298,w300,w306],[w295,w0,w2,w382],[w295,w0,w2,w349,w306],[w295,w308,w45,w2,w298,w306],[w366,w0,w367,w45,w2,w306],[w366,w0,w1,w45,w8,w306],[w366,w0,w244,w45,w2,w306],[w366,w0,w45,w8,w306],[w366,w0,w45,w19,w306],[w398,w0,w1,w45,w306],[w460,w216,w0,w1,w2,w306],[w400,w0,w1,w2,w306],[w216,w338,w0,w1,w2,w306],[w216,w41,w0,w1,w45,w306],[w216,w41,w0,w1,w306],[w216,w79,w0,w2,w306],[w216,w43,w0,w1,w2,w306],[w216,w341,w0,w1,w2,w306],[w216,w0,w1,w313,w2,w306],[w216,w0,w1,w45,w95,w306],[w216,w0,w1,w95,w306],[w216,w0,w1,w2,w461,w306],[w216,w0,w1,w2,w306,w462],[w216,w0,w1,w2,w306,w463],[w375,w0,w1,w45,w2,w306],[w464,w0,w365,w1,w2,w74],[w338,w296,w0,w1,w45,w306],[w338,w139,w0,w1,w45,w306],[w338,w317,w0,w1,w2,w306],[w338,w0,w1,w2,w281,w306],[w338,w0,w1,w2,w283,w306],[w340,w64,w0,w1,w2,w306],[w340,w217,w0,w1,w306],[w340,w41,w0,w1,w306],[w340,w341,w0,w1,w2],[w340,w0,w1,w465,w2,w306],[w340,w0,w1,w313,w2],[w340,w0,w1,w45,w8,w306],[w340,w0,w1,w45,w19,w306],[w340,w0,w1,w466,w2],[w340,w0,w1,w2,w300,w306],[w340,w0,w1,w8,w306],[w340,w0,w1,w19,w306],[w340,w0,w2,w300,w306],[w450,w41,w0,w1,w306],[w450,w467,w0,w1,w2,w306],[w450,w0,w468,w1,w2,w306],[w450,w0,w1,w2,w298,w306],[w376,w0,w1,w45,w2],[w469,w446,w0,w1,w2,w74],[w64,w136,w41,w45,w306],[w64,w41,w412,w2,w74,w306],[w64,w41,w1,w45,w306,w399],[w64,w362,w1,w2,w74,w399],[w64,w416,w1,w45,w2,w306],[w405,w139,w1,w2,w74,w306],[w405,w0,w1,w45,w19,w306],[w406,w0,w1,w45,w19,w306],[w470,w0,w1,w45,w2,w306],[w217,w317,w0,w1,w45,w306],[w217,w422,w0,w1,w45,w306],[w217,w0,w365,w1,w45,w306],[w217,w0,w308,w1,w45,w306],[w217,w0,w1,w45,w283,w306],[w217,w0,w1,w45,w92,w306],[w217,w0,w1,w45,w310],[w471,w0,w1,w45,w306],[w472,w0,w1,w45,w306],[w473,w0,w1,w2,w474,w306],[w296,w136,w341,w2,w74,w306],[w296,w136,w0,w45,w306],[w296,w407,w0,w2,w74,w306],[w296,w475,w0,w1,w45,w306],[w296,w476,w0,w1,w45,w306],[w296,w408,w0,w2,w74,w306],[w296,w43,w0,w1,w45,w306],[w296,w341,w0,w1,w45,w306],[w296,w341,w1,w2,w74,w399],[w296,w0,w412,w2,w74,w306],[w296,w0,w1,w313,w45,w306],[w296,w0,w1,w45,w306,w399],[w296,w0,w1,w45,w306,w463],[w296,w0,w1,w477,w74,w306],[w296,w0,w1,w2,w478,w306],[w417,w0,w1,w2,w74,w306],[w479,w0,w1,w45,w306],[w419,w0,w1,w45,w306],[w480,w0,w1,w45,w306],[w368,w0,w1,w45,w306],[w136,w41,w0,w45,w300,w306],[w136,w362,w0,w1,w45,w306],[w136,w43,w1,w45,w8,w306],[w136,w341,w1,w45,w8,w306],[w136,w0,w481,w45,w300,w306],[w136,w0,w1,w45,w2,w392],[w136,w0,w1,w45,w2,w332],[w136,w0,w167,w45,w306],[w407,w0,w1,w45,w8,w306],[w373,w0,w1,w45,w8,w306],[w373,w0,w244,w45,w2,w306],[w373,w0,w45,w8,w306],[w373,w0,w45,w19,w306],[w482,w0,w1,w2,w74,w306],[w379,w0,w1,w45,w2,w306],[w483,w0,w1,w45,w2,w306],[w41,w455,w0,w45,w300,w306],[w41,w239,w0,w1,w45,w306],[w41,w0,w386,w1,w45,w306],[w41,w0,w412,w1,w45,w306],[w41,w0,w421,w1,w45,w306],[w41,w0,w1,w45,w283,w306],[w41,w0,w1,w45,w310],[w451,w0,w1,w45,w306],[w362,w0,w421,w1,w2,w74],[w362,w0,w1,w185,w74,w306],[w362,w0,w1,w244,w45,w306],[w362,w0,w1,w45,w399],[w484,w0,w1,w45,w306],[w455,w485,w0,w45,w300,w306],[w455,w45,w2,w298,w300,w306],[w139,w79,w0,w1,w45,w306],[w139,w43,w0,w1,w45,w306],[w139,w341,w0,w1,w45,w306],[w139,w422,w1,w2,w74,w306],[w139,w0,w486,w1,w45,w306],[w139,w0,w456,w1,w45,w306],[w139,w0,w438,w1,w45,w306],[w139,w0,w1,w313,w45,w306],[w139,w0,w1,w45,w337,w306],[w139,w0,w1,w45,w369,w306],[w139,w0,w1,w45,w306,w487],[w139,w0,w1,w45,w306,w463],[w139,w1,w45,w298,w306],[w353,w0,w1,w45,w306],[w476,w79,w1,w45,w8,w306],[w476,w79,w185,w2,w74,w306],[w446,w0,w1,w488,w2,w74],[w446,w0,w1,w45,w2],[w145,w489,w0,w1,w74,w306],[w145,w104,w0,w1,w74,w306],[w145,w0,w1,w74,w306,w490],[w491,w0,w1,w2,w306],[w380,w0,w1,w45,w306],[w324,w0,w1,w45,w306],[w492,w0,w1,w45,w306],[w493,w150,w0,w2,w74,w306],[w494,w150,w0,w2,w74,w306],[w150,w151,w0,w2,w74,w306],[w150,w79,w0,w495,w2,w74],[w150,w425,w0,w2,w74,w306],[w150,w496,w0,w2,w74,w306],[w150,w341,w244,w2,w74,w306],[w150,w0,w497,w2,w74,w306],[w150,w0,w138,w2,w306],[w150,w0,w495,w2,w74],[w150,w0,w495,w2,w74,w306],[w150,w0,w45,w2,w306],[w150,w0,w466,w2,w74,w306],[w427,w0,w1,w2,w74,w306],[w239,w0,w1,w45,w306],[w498,w0,w1,w2,w74,w306],[w499,w0,w1,w45,w306],[w79,w500,w1,w8,w74,w306],[w79,w0,w256,w1,w45,w306],[w408,w0,w1,w45,w8,w306],[w408,w0,w185,w2,w74,w306],[w236,w0,w256,w1,w45,w306],[w236,w365,w1,w2,w74,w306],[w501,w0,w1,w2,w74,w306],[w409,w0,w1,w45,w8,w306],[w409,w0,w45,w8,w306],[w409,w0,w45,w19,w306],[w502,w0,w1,w45,w2,w306],[w333,w0,w1,w45,w19,w306],[w333,w1,w244,w45,w2,w306],[w333,w1,w45,w8,w306],[w137,w0,w1,w390,w74,w306],[w317,w0,w1,w45,w364,w306],[w317,w0,w1,w45,w19,w306],[w341,w0,w421,w1,w45,w2],[w341,w421,w1,w2,w8,w74],[w341,w421,w244,w2,w74],[w341,w1,w185,w2,w74,w399],[w341,w1,w45,w8,w399],[w503,w0,w1,w504,w2,w74],[w503,w1,w505,w2,w74],[w401,w0,w1,w45,w19,w306],[w401,w1,w506,w45,w2,w306],[w401,w1,w244,w45,w2,w306],[w401,w1,w45,w8,w306],[w401,w1,w45,w19,w306],[w422,w0,w1,w45,w19,w306],[w422,w256,w1,w2,w74,w306],[w0,w365,w1,w313,w45,w2],[w0,w365,w1,w45,w2,w369],[w0,w365,w45,w2,w300,w306],[w0,w365,w2,w300,w74,w306],[w0,w428,w45,w2,w300,w306],[w0,w507,w1,w45,w306],[w0,w308,w1,w45,w364,w306],[w0,w308,w45,w2,w300,w306],[w0,w410,w1,w45,w8],[w0,w410,w1,w45,w19],[w0,w508,w1,w45,w98,w306],[w0,w481,w1,w45,w283,w306],[w0,w509,w1,w45,w306],[w0,w430,w1,w2,w74,w306],[w0,w256,w1,w45,w306],[w0,w256,w45,w300,w306],[w0,w510,w1,w45,w306],[w0,w411,w1,w45,w8,w306],[w0,w386,w1,w45,w2,w332],[w0,w386,w1,w45,w8,w306],[w0,w386,w45,w2,w300,w306],[w0,w511,w1,w2,w474,w306],[w0,w402,w1,w45,w8,w306],[w0,w402,w512,w45,w2,w306],[w0,w402,w244,w45,w2,w306],[w0,w402,w45,w8,w306],[w0,w402,w45,w19,w306],[w0,w412,w1,w45,w8,w306],[w0,w412,w1,w2,w111,w306],[w0,w412,w1,w2,w210,w306],[w0,w412,w167,w2,w74,w306],[w0,w412,w45,w2,w300,w306],[w0,w421,w1,w313,w45,w2],[w0,w421,w1,w45,w466,w2],[w0,w421,w1,w45,w8,w306],[w0,w421,w1,w2,w111,w306],[w0,w421,w1,w2,w210,w306],[w0,w421,w185,w2,w74,w306],[w0,w421,w167,w2,w74,w306],[w0,w421,w45,w2,w300,w306],[w0,w421,w45,w19,w306],[w0,w1,w513,w2,w74,w306],[w0,w1,w185,w2,w478,w306],[w0,w1,w387,w45,w2,w332],[w0,w1,w387,w45,w2,w310],[w0,w1,w433,w2,w74,w306],[w0,w1,w167,w45,w298,w306],[w0,w1,w167,w45,w306,w399],[w0,w1,w447,w45,w2,w306],[w0,w1,w388,w45,w2,w306],[w0,w1,w389,w45,w2,w306],[w0,w1,w138,w434,w2,w306],[w0,w1,w514,w2,w306],[w0,w1,w495,w95],[w0,w1,w515,w45,w2,w306],[w0,w1,w434,w45,w2,w306],[w0,w1,w505,w516,w306],[w0,w1,w244,w45,w403,w306],[w0,w1,w244,w45,w2,w332],[w0,w1,w244,w45,w2,w310],[w0,w1,w313,w45,w19,w399],[w0,w1,w313,w2,w283,w306],[w0,w1,w413,w8,w306],[w0,w1,w413,w19,w306],[w0,w1,w45,w397,w19,w306],[w0,w1,w45,w347,w8,w306],[w0,w1,w45,w347,w19,w306],[w0,w1,w45,w2,w392,w283],[w0,w1,w45,w2,w517,w306],[w0,w1,w45,w2,w283,w306],[w0,w1,w45,w2,w394,w306],[w0,w1,w45,w2,w395,w306],[w0,w1,w45,w2,w518,w306],[w0,w1,w45,w2,w435,w306],[w0,w1,w45,w2,w519,w306],[w0,w1,w45,w2,w436,w306],[w0,w1,w45,w2,w300,w310],[w0,w1,w45,w305,w306],[w0,w1,w45,w283,w98,w306],[w0,w1,w45,w283,w8,w306],[w0,w1,w45,w283,w19,w306],[w0,w1,w45,w337,w306],[w0,w1,w45,w332,w8],[w0,w1,w45,w332,w19],[w0,w1,w45,w92,w19,w306],[w0,w1,w45,w520,w306],[w0,w1,w45,w390,w74,w306],[w0,w1,w45,w390,w306],[w0,w1,w45,w521,w306],[w0,w1,w45,w8,w310],[w0,w1,w45,w8,w414],[w0,w1,w45,w522,w306],[w0,w1,w45,w404,w74,w306],[w0,w1,w45,w404,w306],[w0,w1,w45,w19,w310],[w0,w1,w45,w19,w414],[w0,w1,w523,w524,w306],[w0,w1,w2,w127,w283,w306],[w0,w1,w2,w395,w74,w306],[w0,w1,w2,w525,w306],[w0,w1,w2,w526,w369,w74],[w0,w45,w2,w283,w300,w306],[w0,w45,w2,w518,w300,w306],[w0,w45,w2,w435,w300,w306],[w0,w45,w2,w300,w310],[w0,w45,w8,w300,w306,w399],[w415,w1,w45,w8,w306],[w415,w1,w45,w19,w306],[w416,w1,w45,w8,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 317) (nx := s19_x_4) (decHints s19_P 3569 [9235805086942410319,2158239737555317219,1094578890502544242,13942882071269653443,17522146722272975823,12878518135076959078,15760137847353553081,17370587956240522740,17374337585296276309,6711193624982403613,12736999655718581279,17960162859972680121,8264896128682602643,13587231654153467791,13722242789461923578,3511034863008037305,1159096409970380573,8899378632222437471,1014751450991622817,4224585115954034703,16116706520269525278,11732079407565823857,9038989506230854079,1004786225448530735,12785513612925669650,15786727807800662808,12523836623650134939,2169288455028957681,1419115602325953371,15785595758039505678,17374477373707696479,17429397917706346979,8205281989926822325,8928370434263605009,2157759812432462303,18234503934121718536,13898354130528088459,1412779472573389584,6560362704923582731,13093567071760989633,1013504229321150640,5976488971580037979,12757302578201430803,12186163739333167925,794024464156920588,12347481155242253147,16076637897681213457,11105297379659674001,15200039015501890356,5752487516898623532,1170915058831557297,13766255801673806576,1237130045209826800,14398837799056242383,3399260030062231810,11532345695290224527,679765030488494095,9363236447222555312,13320838056441458731,10172456119679021746,17941482403745432143,3471292332650474377,17488672714974427149,16072144196074417097,1287795675304605392,1954341296433848127,9187645394000781057,9521136470697816224,11205427781621326303,4162083203321098251,804784323058381491,3101745579268713227,5708796381816359694,2175439964643438597,3398877559468537911,15704812226633478330,1020966001228521259,12952597780532158219,3652613785717289458,2239398082241552401,1228122605659275964,15789351497444280320,14033226165094052025,18026831834400985586,3491784615531859213,18167258242301766443,3110769031030705165,1111278536708978831,721458793433587468,13777268686920840015,3112831952130208443,13308271331179977489,13310963859141102200,8312256414575211320,11688826685271208415,9664154574169567488,2160051233911475903,8205324840990785863,17344131619954223866,12732206911955372061,17325630526388568290,10518763988781752080,12174443284538654143,12684847914968873871,2157420691223748082,8620646841742732168,720754860977348768,11759145605714637616,12727699273316081707,2157568145089411232,17420126364043374890,16080723627958583040,17847887489773990577,16103638241528373064,13310541665110373041,13816934321819257648,13406387046823817993,15050885978523673266,11023187031355951782,13535154405324466,3100572987751741263,5704685173923852512,3653279127436325639,2832628859930795811,11532339986695376688,3389803329933676800,2244747029952770051,10309498970553008638,10732415466001729407,747363527129690801,11227506803987362483,15922389273688607327,11957938678143100401,16112487694284831155,1225026562518611745,12732433389830404703,3106932196269028016,12734402940150680363,799945694772774640,11172039359800740763,3511487692413077363,3112843922480771763,11094618853235687467,12731863012850227696,12684308846796176633,17357089544574402590,16105106398679619357,17956059481818145,1527247593086529281,2158366661989679352,1084123896006312344,13352908840591957493,4786303139799536,1159543936340660523,9803799830720281088,16761537864201326336,10590530663391159536,4177703773144743711,751838217491149439,12731859701929090544,1035579429154188048,2158863639548981424,17368921614903996713,14903168154901654770,795289593777798394,13847476005895867136,1926063714267302666,9303869962595775647,12696504723591450411,12879572603114029746,10511275055576580914,13159368495767580692,3675694864043990802,100477543193424353,100477190571941787,8587005454158194417,34323536908711664,16937461556469305199,2157427707932177307,3489151095948824537,7857375146362978203,13806641181837031567,2157253679876148722,101890170043109265,6421564282319254295,11476049195874457850,49736271473388021,1661559345766866416,13452446149335256594,13400301448116171450,1011944256958302987,16938232468770300387,11886981896242004208,13381209529444415167,3508553759715867056,2440788202499764123,17305973272823447734,17337463345412878443,7777729320876162932,16761043319868403888,13380960310865199792,3522574720987411129,3321175116128389902,1156351693119009247,1353453745079459313,1177396217558801912,1237253724069112587,12875847595153623963,12780981731696174850,808285576502483760,578568855462834664,9940204806729768440,3522011029880646556,3508500584058268446,576762786071308382,17992751329570784056,16360220781220442397,16074224557187870225,1024411550226169233,12698377104878072731,15200616800540766217,17481619378234424255,2591666683047303709,3593648133712839487,3815359056695012105,12293432254421398335,13704981104995475936,4908354048890023936,13164226680395085233,838690852953127414,1009104576742191523,5738221303755810225,2044400368274263577,8803307102917575135,4746541934280040208,10309320243558195889,1156879808996081694,11615942301573495473,12844014018898103834,1162334429154785272,7052386877132634703,12878244456522779379,11181260232217638674,13673132637226658315,9199394926293088930,3144268595405200952,10059804664454938538,10029714691125553971,3149416364026933946,5042260621064345643,3508843079676431227,12156236519826229387,8644572529559276043,9669118083261657322,11581753770023188408,3510977231881502734,14054380617460560563,798002110580789424,16335623684902925075,821095451330196272,12745516393629924019,4549954637042494370,17300848101467245302,766103450017618205,9921624633709863304,17331743117496321720,831911918641547805,2164977475568835374,9339070450284110506,17373221873315941137,12657290637816685002,17878722424793808806,2746626646034018561,17298765664054931882,12787397951285700893,9293370606312611600,16077184225374678811,11640388690519202465,6874172749659371103,1202656951274692502,795762753637167371,11579001061960102112,16148992379456717322,16073526357875757233,1531119104824636529,809273516292481503,840584464624064367,17406178715451650689,3520390224456351706,17357021526765797531,8583295393402499148,17505528558128246912,2157286868455063963,3114835010586325034,6565679416773378347,13673122897313576632,12649356860078289591,156993641887425214,14347899581224761472,11725926683929152002,18018403786031358763,12261942288779911722,8075283074227317547,5739681452996956417,12657546591446366142,2157588134532218549,9447973146729380363,9358371112866066207,17618608557233226481,18133884646392074630,795779297509509899,3098653200748262314,17438239031964994051,796585484652556816,2453064794636222507,2163260401433572320,16150504208191195915,12750456664674709682,2054168176458064187,1879608195118789002,1015704524363101739,16078426263914680856,1045362466943381377,13450001292936744458,5331259182651924264,12875987820731449823,13582850967571520754,2160918031109217522,18262623163723669353,12722417848763533085,11651291338497499571,11593022663981407003,13405237724100868651,7353880628026871458,13237910950048864563,8878836819079667191,39178327540861744,554146917500594987,8887886814391623803,12745322218417938443,10312116636333318375,13284488571624822524,11683428733319122968,12322429166867574794,14082775091499884427,16114689394655046560,11736414304156123745,1155649051617799809,4785581277610529,3108393963366923,12619614067503271953,16072004695022247419,1665753526928682513,8697303777197064059,16103497915305538687,584895894939959409,2692883338144809696,10348035590137191920,13812366193120487602,17431898689970511344,12284457456524372765,8205289454055668895,9412987485886830586,8296157432822145503,5238533489369772290,2209893142050089608,2209878415515892235,13405842255232639351,837811032292040938,12347651553047722672,16107980597386670091,1653677896138437921,11208105663223774895,5041306854917796495,16145018074018220216,11725170222575586978,17472662593447330143,4332989612751356220,9440241603235979743,3638688433258588967,12817133558091455371,17909433298943223673,814018698072795933,18207799016930904955,2444062684908300573,18059961246214598321,1908376281535748106,9777508495688400959,12817106184233334912,16076429823798414984,11469308203011145633,3136227126719804091,12732381892531642591,2157471278213826544,3106930141065841619,7710200473920274475,2162800373826711808,12745954464739887739,10817074226888422071,7052533526996679467,8866248464211700234,12259479038874812450,13296800590563357151,8878879615183710199,16857228151463657339,12817260632213171835,9996495861471775418,109976932738825015,115834701307556035,3653179245218869727,17344698124139170574,11664490092659763997,210030914087772639,11582802904745032352,11152171]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
set_option maxRecDepth 16384 in
theorem s19_n_5 : 545 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w312,w295,w0,w45,w2,w306],[w350,w3,w0,w438,w1,w2,w74],[w350,w295,w0,w45,w2,w306],[w350,w338,w0,w1,w45,w2],[w350,w64,w41,w1,w2,w74,w306],[w350,w217,w0,w1,w45,w306],[w350,w296,w0,w1,w2,w74,w306],[w350,w41,w0,w1,w45,w306],[w350,w41,w1,w244,w2,w74,w306],[w350,w139,w0,w1,w2,w74,w306],[w350,w476,w0,w1,w45,w2],[w350,w137,w1,w244,w2,w74,w306],[w350,w0,w256,w1,w2,w74,w306],[w350,w0,w438,w1,w45,w2],[w350,w0,w438,w1,w2,w8,w74],[w350,w0,w1,w185,w2,w74,w306],[w350,w0,w1,w167,w2,w74,w306],[w350,w0,w1,w169,w2,w74,w306],[w350,w0,w1,w138,w244,w2,w306],[w350,w0,w1,w138,w2,w306],[w350,w0,w1,w495,w244,w2,w74],[w350,w0,w1,w505,w2,w74],[w350,w0,w1,w244,w45,w2,w306],[w350,w0,w1,w45,w2,w300,w306],[w350,w0,w1,w45,w8,w306],[w350,w0,w1,w45,w19,w306],[w350,w0,w1,w2,w111,w306],[w350,w0,w1,w2,w210,w306],[w350,w0,w1,w2,w56,w306],[w350,w0,w45,w2,w300,w306],[w440,w0,w256,w1,w2,w74,w306],[w315,w3,w41,w0,w1,w74,w306],[w315,w3,w341,w0,w1,w2,w74],[w315,w452,w0,w1,w2,w74],[w315,w116,w0,w1,w45,w2,w306],[w315,w295,w0,w45,w2,w306],[w315,w64,w341,w0,w1,w2,w74],[w315,w217,w0,w1,w45,w306],[w315,w296,w0,w2,w74,w306],[w315,w41,w0,w1,w45,w306],[w315,w362,w0,w1,w2,w74],[w315,w139,w0,w1,w2,w74,w306],[w315,w236,w0,w1,w2,w74,w306],[w315,w137,w0,w1,w8,w74,w306],[w315,w31,w0,w1,w2,w74,w306],[w315,w341,w0,w1,w244,w2,w74],[w315,w341,w0,w1,w45,w2],[w315,w341,w0,w1,w2,w8,w74],[w315,w341,w0,w1,w2,w19,w74],[w315,w0,w256,w1,w2,w74,w306],[w315,w0,w1,w138,w2,w306],[w315,w0,w1,w313,w45,w2],[w315,w0,w1,w45,w466,w2],[w315,w0,w1,w45,w2,w298,w306],[w315,w0,w1,w45,w8,w306],[w315,w0,w1,w45,w19,w306],[w315,w0,w1,w2,w111,w306],[w315,w0,w1,w2,w210,w306],[w315,w0,w1,w2,w56,w306],[w315,w0,w45,w2,w300,w306],[w527,w137,w0,w1,w2,w74],[w316,w94,w0,w1,w2],[w316,w26,w0,w1,w2],[w316,w41,w0,w1,w2,w74],[w316,w69,w0,w1,w2,w74],[w316,w79,w0,w244,w2,w74],[w316,w137,w0,w1,w2,w74],[w316,w46,w0,w1,w2,w74],[w316,w341,w0,w1,w244,w2,w74],[w316,w0,w1,w138,w2],[w316,w0,w1,w138,w2,w306],[w316,w0,w1,w495,w2,w74],[w316,w0,w1,w45,w2],[w316,w0,w1,w45,w2,w74],[w441,w0,w1,w244,w45,w2,w306],[w441,w0,w1,w45,w8,w306],[w441,w0,w1,w45,w19,w306],[w528,w64,w476,w0,w1,w2,w74],[w528,w0,w1,w505,w2,w74],[w355,w0,w1,w45,w2],[w355,w0,w45,w2,w300],[w355,w0,w45,w2,w300,w306],[w529,w69,w0,w1,w2,w74],[w529,w46,w0,w1,w2,w74],[w444,w139,w0,w1,w2,w74,w306],[w444,w0,w1,w505,w2,w74],[w530,w0,w1,w505,w2,w306],[w94,w0,w1,w495,w2],[w26,w452,w0,w1,w2,w306],[w26,w405,w0,w1,w2,w306],[w26,w363,w0,w1,w2,w306],[w26,w531,w0,w1,w2,w306],[w26,w236,w0,w1,w2,w306],[w26,w503,w0,w1,w2,w306],[w26,w422,w0,w1,w2,w306],[w26,w532,w0,w1,w2,w306],[w26,w0,w365,w1,w2,w306],[w26,w0,w533,w1,w2,w306],[w26,w0,w256,w1,w2,w306],[w26,w0,w534,w1,w2,w306],[w26,w0,w1,w495,w2],[w26,w0,w1,w505,w2,w306],[w26,w0,w1,w2,w524,w306],[w535,w0,w1,w2,w306],[w448,w0,w1,w2,w306],[w536,w0,w1,w2,w524,w306],[w320,w295,w0,w45,w2,w306],[w320,w0,w1,w45,w2,w306],[w537,w0,w1,w2,w210,w306],[w538,w295,w0,w45,w2,w306],[w538,w0,w1,w45,w2,w306],[w37,w0,w1,w2,w111,w306],[w3,w136,w341,w1,w2,w74,w306],[w3,w407,w0,w1,w2,w74,w306],[w3,w41,w104,w0,w1,w74,w306],[w3,w362,w0,w1,w74,w306],[w3,w476,w79,w1,w2,w74,w306],[w3,w151,w0,w1,w74,w306],[w3,w408,w0,w1,w2,w74,w306],[w3,w341,w1,w2,w74,w399],[w3,w0,w412,w1,w2,w74,w306],[w3,w0,w421,w1,w2,w74,w306],[w3,w0,w1,w539,w74,w306],[w3,w0,w1,w403,w74,w306],[w3,w0,w1,w2,w478,w306],[w540,w0,w1,w2,w74,w306],[w452,w136,w0,w1,w2,w74,w306],[w452,w0,w541,w1,w2,w74,w306],[w452,w0,w1,w542,w2,w74,w306],[w452,w0,w1,w244,w2,w74,w306],[w452,w0,w1,w45,w2,w306],[w452,w0,w1,w2,w74,w399],[w361,w0,w1,w2,w74,w306],[w116,w295,w0,w1,w45,w2,w306],[w116,w295,w0,w1,w2,w306],[w116,w295,w0,w45,w2,w306],[w116,w295,w0,w2,w306],[w116,w338,w0,w1,w2,w306],[w116,w217,w0,w1,w45,w306],[w116,w136,w0,w1,w45,w2,w306],[w116,w475,w0,w1,w2,w306],[w116,w41,w0,w1,w45,w306],[w116,w41,w1,w45,w306],[w116,w0,w456,w1,w2,w306],[w116,w0,w386,w1,w45,w2,w306],[w116,w0,w1,w387,w45,w2,w306],[w116,w0,w1,w244,w45,w2,w306],[w116,w0,w1,w313,w2,w306],[w116,w0,w1,w45,w2,w332],[w116,w0,w1,w45,w2,w300,w306],[w116,w0,w1,w45,w2,w306,w310],[w116,w0,w1,w45,w2,w306,w399],[w116,w0,w1,w45,w2,w306,w454],[w116,w0,w1,w45,w2,w310],[w116,w0,w1,w45,w8,w306],[w116,w0,w1,w45,w19,w306],[w116,w0,w1,w2,w298,w306],[w116,w0,w45,w2,w300,w306],[w325,w0,w1,w45,w2,w306],[w543,w0,w1,w45,w2,w306],[w295,w338,w0,w1,w2,w306],[w295,w338,w0,w2,w306],[w295,w64,w0,w45,w2,w306],[w295,w217,w0,w1,w45,w306],[w295,w217,w0,w45,w306],[w295,w136,w0,w45,w2,w306],[w295,w41,w0,w1,w45,w306],[w295,w41,w0,w45,w306],[w295,w79,w0,w45,w2,w306],[w295,w43,w0,w1,w2,w306],[w295,w43,w0,w2,w306],[w295,w317,w0,w1,w45,w2,w306],[w295,w317,w0,w45,w2,w306],[w295,w0,w308,w1,w45,w2,w306],[w295,w0,w308,w45,w2,w306],[w295,w0,w1,w313,w2,w306],[w295,w0,w1,w45,w2,w298,w306],[w295,w0,w1,w45,w8,w306],[w295,w0,w1,w45,w19,w306],[w295,w0,w244,w45,w2,w306],[w295,w0,w313,w2,w306],[w295,w0,w45,w2,w298,w306],[w295,w0,w45,w2,w300,w306],[w295,w0,w45,w2,w306,w339],[w295,w0,w45,w2,w306,w399],[w295,w0,w45,w2,w306,w454],[w295,w0,w45,w8,w306],[w295,w0,w45,w19,w306],[w295,w0,w2,w300,w306],[w366,w0,w1,w45,w2,w306],[w366,w0,w45,w2,w306],[w544,w0,w1,w2,w74,w306],[w216,w0,w1,w45,w2,w306],[w216,w0,w1,w2,w306],[w112,w0,w256,w1,w74,w306],[w338,w64,w0,w1,w45,w2,w306],[w338,w136,w0,w1,w45,w2,w306],[w338,w79,w0,w1,w45,w2,w306],[w338,w0,w1,w244,w45,w2,w306],[w338,w0,w1,w45,w8,w306],[w338,w0,w1,w45,w19,w306],[w340,w0,w1,w45,w2,w306],[w340,w0,w1,w2,w306],[w450,w0,w1,w45,w2,w306],[w450,w0,w1,w2,w306],[w545,w0,w1,w45,w306],[w546,w0,w1,w2,w306],[w64,w136,w41,w2,w74,w306],[w64,w136,w150,w0,w2,w74,w306],[w64,w136,w137,w2,w74,w306],[w64,w136,w0,w497,w2,w74,w306],[w64,w136,w0,w45,w2,w306],[w64,w136,w0,w466,w2,w74,w306],[w64,w407,w0,w2,w74,w306],[w64,w96,w0,w2,w74,w306],[w64,w41,w0,w1,w45,w306],[w64,w41,w1,w2,w74,w306,w399],[w64,w362,w0,w1,w2,w74,w306],[w64,w476,w0,w1,w45,w2,w306],[w64,w150,w0,w2,w74,w306],[w64,w137,w1,w2,w74,w306,w399],[w64,w500,w0,w1,w2,w74,w306],[w64,w341,w1,w2,w74,w399],[w64,w0,w365,w1,w2,w74,w306],[w64,w0,w533,w1,w2,w74,w306],[w64,w0,w547,w2,w74,w306],[w64,w0,w412,w2,w74,w306],[w64,w0,w1,w447,w2,w74,w306],[w64,w0,w1,w505,w2,w74,w306],[w64,w0,w1,w45,w2,w306,w399],[w64,w0,w1,w45,w2,w306,w463],[w64,w0,w1,w466,w2,w74,w399],[w64,w0,w1,w403,w2,w74,w306],[w64,w0,w1,w477,w2,w74,w306],[w64,w0,w1,w2,w524,w74,w306],[w64,w0,w1,w2,w478,w306],[w548,w0,w533,w1,w2,w74,w306],[w549,w0,w1,w2,w74,w306],[w405,w0,w1,w244,w2,w74,w306],[w405,w0,w1,w45,w2,w306],[w405,w0,w1,w2,w550,w74,w306],[w405,w0,w1,w2,w8,w74,w306],[w405,w0,w1,w2,w19,w74,w306],[w551,w0,w1,w2,w74,w306],[w552,w0,w1,w2,w74,w306],[w406,w0,w1,w45,w2,w306],[w217,w136,w0,w1,w45,w306],[w217,w79,w0,w1,w45,w306],[w217,w236,w0,w1,w45,w306],[w217,w422,w0,w1,w2,w74,w306],[w217,w0,w365,w1,w2,w74,w306],[w217,w0,w256,w1,w45,w306],[w217,w0,w1,w45,w298,w306],[w217,w0,w1,w45,w306,w399],[w217,w0,w1,w202,w306],[w217,w0,w45,w300,w306],[w471,w0,w1,w2,w74,w306],[w553,w0,w1,w45,w306],[w553,w0,w1,w8,w74,w306],[w472,w0,w1,w2,w74,w306],[w473,w0,w1,w2,w524,w74,w306],[w296,w136,w0,w2,w74,w306],[w296,w476,w0,w1,w2,w74,w306],[w296,w341,w0,w1,w2,w74,w306],[w296,w0,w1,w45,w306],[w296,w0,w1,w2,w74,w306,w399],[w479,w0,w1,w2,w74,w306],[w554,w0,w1,w2,w74],[w555,w0,w1,w74,w306],[w136,w41,w0,w1,w45,w306],[w136,w362,w0,w1,w2,w74,w306],[w136,w150,w0,w2,w74,w306],[w136,w79,w0,w45,w2,w306],[w136,w236,w0,w1,w2,w74,w306],[w136,w43,w0,w1,w45,w2,w306],[w136,w137,w1,w8,w74,w306],[w136,w341,w0,w1,w45,w2,w306],[w136,w341,w1,w2,w8,w74,w306],[w136,w0,w508,w1,w45,w2,w306],[w136,w0,w481,w1,w45,w306],[w136,w0,w1,w138,w2,w306],[w136,w0,w1,w495,w2,w74],[w136,w0,w1,w313,w45,w2,w306],[w136,w0,w1,w45,w466,w2,w306],[w136,w0,w1,w45,w2,w283,w306],[w136,w0,w1,w45,w98,w306],[w136,w0,w1,w45,w8,w306],[w136,w0,w1,w45,w19,w306],[w136,w0,w1,w556,w2,w306],[w136,w0,w1,w2,w127,w306],[w136,w0,w1,w2,w557,w74],[w136,w0,w1,w2,w111,w306],[w136,w0,w1,w2,w558,w74],[w136,w0,w1,w2,w210,w306],[w136,w0,w1,w2,w56,w306],[w136,w0,w1,w2,w559,w74],[w136,w0,w167,w2,w74,w306],[w136,w0,w560,w2,w74,w306],[w136,w0,w45,w2,w300,w306],[w407,w0,w1,w45,w2,w306],[w407,w0,w1,w2,w8,w74,w306],[w561,w0,w1,w2,w74,w306],[w96,w0,w1,w45,w2,w306],[w373,w0,w1,w45,w2,w306],[w373,w0,w45,w2,w306],[w232,w0,w1,w2,w74,w306],[w562,w0,w1,w2,w74,w306],[w475,w0,w1,w45,w8,w306],[w475,w0,w1,w45,w19,w306],[w41,w145,w0,w1,w74,w306],[w41,w239,w0,w1,w2,w74,w306],[w41,w79,w0,w1,w45,w2,w306],[w41,w79,w0,w1,w45,w306],[w41,w104,w0,w1,w45,w306],[w41,w422,w0,w1,w2,w74,w306],[w41,w532,w0,w1,w2,w74,w306],[w41,w0,w412,w1,w2,w74,w306],[w41,w0,w421,w1,w2,w74,w306],[w41,w0,w1,w167,w45,w306],[w41,w0,w1,w244,w45,w306],[w41,w0,w1,w45,w298,w306],[w41,w0,w1,w45,w300,w306],[w41,w0,w1,w45,w306,w399],[w41,w0,w1,w45,w306,w454],[w41,w0,w1,w111,w306],[w41,w0,w45,w300,w306],[w41,w1,w45,w298,w306],[w563,w532,w0,w1,w2,w74,w306],[w564,w422,w0,w1,w2,w74,w306],[w451,w0,w1,w2,w74,w306],[w362,w79,w0,w1,w2,w74,w306],[w362,w0,w1,w244,w2,w74,w306],[w362,w0,w1,w45,w306],[w362,w0,w1,w2,w74,w399],[w362,w0,w1,w19,w74,w306],[w484,w0,w1,w2,w74,w306],[w455,w0,w1,w45,w2,w306],[w455,w0,w45,w2,w300,w306],[w565,w0,w1,w2,w74,w306],[w139,w79,w0,w1,w2,w74,w306],[w139,w341,w0,w1,w2,w74,w306],[w139,w0,w486,w1,w2,w74,w306],[w139,w0,w438,w1,w2,w74,w306],[w139,w0,w1,w45,w74,w306],[w139,w0,w1,w45,w306],[w139,w0,w1,w2,w369,w74,w306],[w139,w0,w1,w2,w74,w306,w487],[w353,w0,w1,w2,w74,w306],[w69,w0,w1,w2,w74,w566],[w476,w79,w0,w1,w45,w2,w306],[w476,w79,w1,w2,w8,w74,w306],[w476,w79,w244,w2,w74,w306],[w476,w503,w0,w1,w2,w74],[w476,w0,w1,w185,w2,w74,w306],[w476,w0,w1,w45,w8,w306],[w476,w0,w1,w45,w19,w306],[w363,w0,w1,w45,w2,w74,w306],[w363,w0,w1,w45,w2,w306],[w446,w0,w1,w2,w74],[w145,w137,w0,w1,w74,w306],[w145,w0,w1,w74,w306],[w567,w0,w1,w2,w74,w306],[w568,w0,w1,w2,w74,w306],[w569,w0,w1,w2,w74,w306],[w150,w79,w0,w244,w2,w74,w306],[w150,w79,w0,w2,w74,w306],[w150,w0,w1,w2,w74,w306],[w150,w0,w244,w2,w74,w306],[w150,w0,w2,w74,w306],[w150,w1,w2,w74,w306],[w151,w79,w0,w1,w45,w2,w306],[w151,w79,w0,w1,w45,w306],[w151,w79,w0,w244,w2,w74,w306],[w151,w0,w1,w45,w306],[w239,w79,w0,w1,w2,w74,w306],[w239,w0,w1,w2,w74,w306],[w499,w0,w1,w2,w74,w306],[w79,w137,w1,w8,w74,w306],[w79,w500,w0,w1,w2,w74,w306],[w79,w341,w1,w2,w8,w74,w306],[w79,w341,w244,w2,w74,w306],[w79,w0,w570,w1,w2,w74,w306],[w79,w0,w256,w1,w2,w74,w306],[w79,w0,w1,w138,w2,w306],[w79,w0,w1,w495,w2,w74],[w79,w0,w1,w45,w466,w2,w306],[w79,w0,w1,w45,w14,w306],[w79,w0,w1,w45,w8,w306],[w79,w0,w1,w45,w19,w306],[w79,w0,w1,w556,w2,w306],[w79,w0,w1,w2,w111,w306],[w79,w0,w1,w2,w558,w74],[w79,w0,w1,w2,w173,w306],[w79,w0,w1,w2,w210,w306],[w79,w0,w1,w2,w524,w74,w306],[w79,w0,w1,w2,w56,w306],[w79,w0,w1,w2,w559,w74],[w79,w0,w185,w2,w74,w306],[w79,w0,w571,w2,w74,w306],[w79,w0,w169,w2,w74,w306],[w79,w0,w138,w244,w2,w306],[w79,w0,w495,w244,w2,w74],[w79,w0,w495,w244,w2,w74,w306],[w79,w0,w572,w2,w74,w306],[w79,w0,w244,w45,w2,w306],[w79,w0,w244,w466,w2,w74,w306],[w79,w0,w45,w2,w300,w306],[w531,w0,w1,w45,w2,w306],[w408,w0,w1,w45,w2,w306],[w408,w0,w1,w2,w8,w74,w306],[w408,w0,w244,w2,w74,w306],[w573,w0,w1,w2,w74,w306],[w574,w0,w1,w2,w74,w306],[w236,w0,w256,w1,w2,w74,w306],[w236,w0,w1,w45,w2,w306],[w236,w0,w1,w2,w74,w306],[w236,w0,w1,w2,w74,w306,w575],[w236,w0,w1,w2,w74,w306,w399],[w576,w0,w1,w45,w2,w306],[w577,w0,w570,w1,w2,w74,w306],[w104,w0,w1,w45,w2,w306],[w104,w0,w244,w2,w74,w306],[w409,w0,w1,w45,w2,w306],[w409,w0,w45,w2,w306],[w578,w0,w1,w2,w74,w306],[w43,w0,w1,w244,w45,w2,w306],[w43,w0,w1,w45,w8,w306],[w43,w0,w1,w45,w19,w306],[w43,w0,w1,w2,w298,w306],[w333,w0,w1,w45,w2,w306],[w137,w0,w412,w1,w2,w74,w306],[w137,w0,w421,w1,w2,w74,w306],[w579,w0,w1,w2,w74,w306],[w500,w0,w1,w8,w74,w306],[w317,w0,w1,w45,w2,w306],[w580,w0,w1,w2,w74,w306],[w334,w0,w1,w45,w2,w306],[w334,w0,w45,w2,w300,w306],[w581,w0,w1,w2,w74,w306],[w31,w0,w438,w1,w2,w74,w306],[w582,w0,w1,w2,w74,w306],[w46,w0,w1,w2,w74,w566],[w341,w0,w365,w1,w2,w74],[w341,w0,w83,w1,w2,w74,w306],[w341,w0,w421,w1,w2,w74],[w341,w0,w1,w185,w2,w74,w306],[w341,w0,w1,w138,w244,w2,w306],[w341,w0,w1,w244,w45,w2,w306],[w341,w0,w1,w45,w2,w399],[w341,w0,w1,w45,w8,w306],[w341,w0,w1,w45,w19,w306],[w341,w1,w244,w2,w74,w399],[w341,w1,w2,w8,w74,w399],[w503,w0,w438,w1,w2,w74],[w503,w0,w1,w583,w2,w74,w306],[w503,w0,w1,w244,w2,w74,w306],[w503,w0,w1,w45,w2,w306],[w401,w0,w1,w45,w2,w306],[w401,w1,w45,w2,w306],[w422,w0,w1,w244,w2,w74,w306],[w422,w0,w1,w45,w2,w306],[w422,w0,w1,w2,w584,w74,w306],[w422,w0,w1,w2,w8,w74,w306],[w422,w0,w1,w2,w19,w74,w306],[w532,w0,w438,w1,w2,w74],[w532,w0,w1,w45,w2,w306],[w0,w365,w1,w45,w2,w74,w306],[w0,w365,w1,w45,w2,w306],[w0,w365,w1,w466,w2,w74],[w0,w365,w1,w2,w369,w74],[w0,w415,w1,w45,w2,w306],[w0,w533,w1,w45,w2,w306],[w0,w585,w83,w1,w2,w74,w306],[w0,w586,w1,w2,w74,w306],[w0,w83,w1,w2,w369,w74,w306],[w0,w587,w1,w2,w74,w306],[w0,w308,w1,w45,w2,w306],[w0,w588,w1,w2,w74,w306],[w0,w410,w1,w45,w2],[w0,w416,w1,w45,w2,w306],[w0,w481,w1,w45,w306],[w0,w481,w1,w8,w74,w306],[w0,w509,w1,w2,w74,w306],[w0,w589,w1,w45,w2,w306],[w0,w256,w1,w45,w2,w306],[w0,w256,w1,w45,w74,w306],[w0,w256,w1,w45,w306],[w0,w256,w1,w2,w74,w306],[w0,w510,w1,w2,w74,w306],[w0,w534,w1,w45,w2,w306],[w0,w456,w1,w45,w8,w306],[w0,w456,w1,w45,w19,w306],[w0,w411,w1,w45,w2,w306],[w0,w386,w1,w45,w2,w306],[w0,w590,w1,w45,w2,w306],[w0,w511,w1,w2,w524,w74,w306],[w0,w438,w1,w45,w8,w306],[w0,w438,w1,w45,w19,w306],[w0,w438,w1,w2,w591],[w0,w547,w1,w45,w2,w306],[w0,w402,w1,w45,w2,w306],[w0,w402,w45,w2,w306],[w0,w412,w1,w45,w2,w306],[w0,w412,w1,w2,w8,w74,w306],[w0,w421,w1,w45,w2,w306],[w0,w421,w1,w466,w2,w74],[w0,w421,w1,w2,w8,w74,w306],[w0,w421,w244,w2,w74,w306],[w0,w421,w2,w19,w74,w306],[w0,w1,w439,w2,w74,w306],[w0,w1,w185,w2,w74,w306,w399],[w0,w1,w592,w2,w74,w306],[w0,w1,w161,w45,w306],[w0,w1,w167,w45,w306],[w0,w1,w167,w2,w74,w306,w399],[w0,w1,w447,w2,w74,w306],[w0,w1,w593,w2,w306],[w0,w1,w594,w2,w306],[w0,w1,w595,w45,w2,w306],[w0,w1,w596,w2,w306],[w0,w1,w597,w505,w2,w306],[w0,w1,w597,w2,w306],[w0,w1,w598,w2,w306],[w0,w1,w138,w495,w2],[w0,w1,w138,w2,w306,w399],[w0,w1,w495,w45,w2],[w0,w1,w599,w2,w74,w306],[w0,w1,w600,w2,w74,w306],[w0,w1,w434,w244,w2,w74,w306],[w0,w1,w434,w2,w74,w306],[w0,w1,w505,w45,w2,w306],[w0,w1,w601,w2,w74,w306],[w0,w1,w244,w313,w45,w2,w306],[w0,w1,w244,w45,w2,w306,w463],[w0,w1,w244,w403,w2,w74,w306],[w0,w1,w244,w2,w478,w306],[w0,w1,w602,w2,w306],[w0,w1,w313,w45,w2,w399],[w0,w1,w313,w45,w8,w306],[w0,w1,w313,w45,w19,w306],[w0,w1,w413,w2,w306],[w0,w1,w603,w2,w306],[w0,w1,w45,w397,w2,w306],[w0,w1,w45,w347,w2,w306],[w0,w1,w45,w466,w2,w399],[w0,w1,w45,w539,w306],[w0,w1,w45,w403,w306],[w0,w1,w45,w2,w281,w306],[w0,w1,w45,w2,w283,w306],[w0,w1,w45,w2,w332],[w0,w1,w45,w2,w92,w306],[w0,w1,w45,w2,w604,w306],[w0,w1,w45,w2,w298,w300,w306],[w0,w1,w45,w2,w298,w306,w454],[w0,w1,w45,w2,w524,w306],[w0,w1,w45,w2,w382],[w0,w1,w45,w2,w300,w306,w399],[w0,w1,w45,w2,w310],[w0,w1,w45,w2,w414],[w0,w1,w45,w298,w19,w306],[w0,w1,w45,w8,w306,w399],[w0,w1,w45,w8,w306,w463],[w0,w1,w45,w19,w306,w399],[w0,w1,w45,w19,w306,w463],[w0,w1,w477,w8,w74,w306],[w0,w1,w477,w19,w74,w306],[w0,w1,w2,w605,w74,w306],[w0,w1,w2,w606,w74,w306],[w0,w1,w2,w111,w306,w399],[w0,w1,w2,w607,w74,w306],[w0,w1,w2,w474,w524,w306],[w0,w1,w2,w474,w306],[w0,w1,w2,w210,w306,w399],[w0,w1,w2,w390,w74,w306],[w0,w1,w2,w521,w74,w306],[w0,w1,w2,w8,w478,w306],[w0,w1,w2,w608,w306],[w0,w1,w2,w56,w306,w399],[w0,w1,w2,w404,w74,w306],[w0,w1,w2,w526,w74,w306],[w0,w1,w2,w19,w478,w306],[w0,w609,w45,w2,w306],[w0,w610,w45,w2,w306],[w0,w611,w45,w2,w306],[w0,w45,w2,w298,w300,w306],[w0,w45,w2,w382,w300],[w0,w45,w2,w612,w306],[w0,w45,w2,w300,w306,w399],[w0,w45,w8,w300,w306],[w415,w1,w45,w2,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 545) (nx := s19_x_5) (decHints s19_P 13757 [17734598650417770728,3351667133609062784,3713388526444941107,13141768391648928700,16083118651157887034,3107115591298924129,836325595589847808,796629928709405107,1023339520343982563,11183458233139361975,3426176858304196835,11169687452789715122,12731676905538969355,15040245992056689024,12745392247977521333,5263459678216708281,12876951849463979508,15122824826291363312,12813505902001466127,840517451580618928,809288025418443563,2158116273222824975,4085622080498951119,12802379942019609499,3679785812403589344,12901525653644090123,3949862151360560696,10543735183977826731,2635126266304585620,17558257512064136044,1227096446726583189,4134079174462779824,11796025472087452683,10498765557748446011,3310627509688709561,13308993946940346326,16073781382365442322,12737036841521888370,4818588878867479223,13447950465415981839,12876556296827416802,3110715394314027511,8883119300992830331,10583313417792632752,16103652339209452193,1006477240335710304,16480843337314302870,1019138085090183952,3335817910843539531,3310447762087312179,3580845193445908501,5196655562572634907,11761842800151371908,12714566868052456163,10583196525728042514,796629929195942586,4666586309273532851,2002122778136917515,15252400737807810367,2190924973141490455,8897762094241519940,3148330542819319288,15207310929942050975,9907653652041454066,9257018149729175339,15218481306653957809,4310851432389251314,17402951942422661902,18022834010437741341,9286709340025171992,12745618064355197153,6981742822148255920,12817751805596671844,12732768919599449525,792827816099098624,854608656358838283,7397737827909964046,9010351993815370588,13344371713411956287,11373452601918692240,10716899013536977631,13378492393668419766,13453162397146958756,1264157707404028476,3510308741514834659,17561155329613078771,3417738486570491745,13345060637071614196,9245773764610940817,1227096445718043419,13092264165486048320,16414270214980366613,17662900941680752816,13635126370700954450,12300328436633746191,8878759675329458490,13408079083260285105,10031789108663845026,13074757865664391723,1982392078841286919,2168781290086535345,5976651698861603789,17300616648896024955,18289365524515677997,1087634806545677216,2378240054459963323,3508551994681883406,1953202362748449147,12903221087489233707,2326157081443623223,5225436932125079298,7146635045958181134,3129280745122572,1383028950607535635,16216073272869073710,1016225112511878208,5238163248425316634,2181344971346534686,2181483060608218081,16767435439876018609,12544129017057074705,1950535019749152201,6907133205797346139,1949569225946009884,1971199643179760475,1027862715810077454,17704182385182176315,16259104766308192610,11940656760108028992,6596533999837581595,12762092328719375243,17705252904072438205,17924274718389263233,1289632465368587157,1950539888490308638,4835488534550692273,13822743598191720222,1289631558711088625,16232209210399634974,1986572381563512241,12155516547479193929,2069611530221112203,16262175916902435630,1564403925654816242,13093574595041794233,9366837532141797624,4879420484562344795,16114261389150106593,7124537914035216162,10029652241296920058,3665695904614971904,4818750643516805120,34631879835192845,554147467256408875,1122205135585468539,76562511680384496,9430391445036130176,2161929831157824271,4255473998100462347,7357211889621662238,2995802663443215163,3666435372932079266,15212628145912462515,3395168826467493113,3390092250609049115,14631617813396791100,17722475117907226929,17488851411651637985,2166358101547844397,3513022161865605131,1014212482567319899,6602527872761174201,13406753908087466555,4676346878721887125,13411257486097298868,17969848134786921909,6574036832243938829,7388268074322602843,9469810747409750795,14280344933764925467,13453126317363015912,1991078909677633969,12329636537768303387,2187375328701298106,12330373518785360865,1577415532286290715,2342180004608109342,12367729147964531202,16731409639177435827,9807356407960338704,2187460084403211019,10024471296217318625,351595623903619979,12759596151299866658,3468335908919470854,482079430107433867,10029553788203098219,387555128648114402,9707627241736890544,1238527315568132792,16552617276834625667,12817588149800685073,4506564372540233912,1414167701043079354,482002810215534987,1768660113563901774,12712254588519063681,11578755810322222598,6573206735121551905,3666312019857599323,6596289903709920787,3666311704082506014,9707627232382659499,12267387056801425515,12691708355654890411,12817432219562455322,16175010088555145990,12370018193513743155,2162256815094980098,8782087519869647027,763635384347385870,10055185432128828190,3310352137952370179,3522290703930601545,13482399620733712411,9975718428024680883,585100165038077535,10168990179947748224,13295839806124701944,9707916774121048505,16898500552481800418,8264582210920174066,3106981338550247687,1045802745815107697,2211689797510150187,3713365356068765704,9808324902297436856,2912468925347830571,4074834865537071118,13380954152611054259,1009054876879797156,5827499720197661553,11795895488630321162,2158978184460967410,13106001905098993903,12691819173456642532,4300689088875376868,12682388018136657995,1359821163302466484,172178596749505835,5425590902174312779,3119764071118687003,3265918020861295179,17663313917894647685,13780055342040061229,1049635585613189135,5405643025083904433,13020509814928375822,13467220785374933172,11778883947586498995,5408262065195557097,8554226380623193419,12703252337095447730,7803423851638949812,13475170837238926246,3100447384157554614,1009405428532904162,8876730106343784491,11867660344712651232,10714884080135463755,7740413574021014713,4474239158492696871,1734316940387078367,17800197988071455152,8620137922746054625,16203688861050658603,4394826282128690944,14964918263985707763,3112968123357005682,14937578449160036575,17494882754430513921,9297109902908403812,12906769731889343351,17488215255193607986,12715679413915023329,5704714062478380546,13835312768068818933,17525070771522324210,8205340058408153064,3146034201054016177,17527168392730771823,194902918656364536,793533720089004111,11212686761605934896,11665304875956953840,16352701089958457571,16144128076011155467,1262099281715703024,13010630548458107384,8935172447584252384,5692562070884708576,11205264479685226502,8428608756106056159,12745363378423068459,8106425839490934578,3461582261761995534,1346577400426836131,16071987159068646897,8010497121120858849,11567199571195670030,3143551709918960,12748828575353733583,3101694829720761586,71495402997313291,12687047757494492683,193788985375657474,477160589756298032,4818741131554532225,3102432518228883958,18398012645395771777,3098982660259766260,16138136847995252209,14192933756979883618,516677193261985820,8621916959445934123,13040015367059014320,3965228101169800951,7218692681287805710,3127800453022790443,3687107460151839531,17527149807264271915,3112844071317659540,8277353881990782737,2286969550455451129,8873484354732429822,16785886889142432651,3714215902229024555,6566018951469282059,3101756584134620043,16081003952946675055,12878239615155351650,8133231732101492215,17343611424155049523,8010734899100330918,3967093722353573363,8371612344916987691,9430391570079350954,765726483174044349,17488831037299174174,16353328646834822214,8002370733621712896,13335685211437789647,17345633616359140855,14758045410679355437,14920978203400686065,8787019646270121717,14700516674826782575,8894339472115329911,3720149913059697463,1347104123606477687,4364796397729951217,3102420148484749086,17542609200150166639,137220255743029265,8587857284057588267,574054139102626480,8105022489813305847,16289643027569019527,9223686502030118400,9187870571945463809,16414276740862155527,8071313860199718384,15140532062502123959,12732026940631397131,12768608687124243200,795767003435638265,6787627445605413183,17343378039256384175,3459763000044423939,16072813400049971968,1226964897025759040,1347336161462325739,13555254891893168171,72315008475405816,16207065325585006776,9223654638438846849,4575801386012967297,828864645957803906,9358513062262845184,1765713079929702279,538321382038435953,3743487138650516248,13382597140034484047,3106923004287024905,4536632237632426,16080947460857798129,130323546079673905,49572628510928912,15212581957821275632,8456411021489231,37430538397671659,9764000667469024043,9732709878612916359,2211690147088555819,3136790311445692424,7489617754313580443,137097517487829216,396092409671265079,17806723718805743600,196908530718434589,8592154635645538544,2175485026320461424,4768737110583189984,9796120322525065495,9419965675073304447,1006412866681747499,509235698552506551,3655149385892671787,9419756576172875307,3313008341988274872,3463680505229052067,13270843935480774555,16092482089444176098,18234508295982844528,11228351241305649823,429849531492089755,16077483111208743295,12911709301297384497,13556361935171318009,3678888599169233586,17841901860189025179,1040737730235760391,4157353580398840240,1736148838893253565,1428064946477575943,17357468967953408688,827390244133138826,1010160193278775595,3593606552644288993,16125122235539067063,76566841002724641,7491757224679409328,2162256691630904783,1020929100549199896,7930259153687736801,9152986900697652721,1239351919452950641,15705003936380440475,8462790858640830251,16662124427324251904,17523753436867709425,12618527015699538903,3134928287415595708,3708448222875922663,1059102391260067591,13627808007373054750,18135839444719173890,505561979410192353,3679969670729003896,4038492162964517649,11172241132766567992,16395429338859287219,243083565816293361,11172193935004565761,15428759268328250243,15560834678073799435,806812403503675187,1216828479391338512,1745128443205454323,1157484414361868083,12745516644171721496,16072122342959082270,17488235668223020129,804972382529904710,17343375255811079659,8644751809869581059,15055546240425918689,2211807321525779119,9275649076119068651,798246197869801486,9797765673453728235,8151244230946251008,2278540902899759118,1225042568381600687,5124519192742072576,1020069607002243809,17835026035856474336,12612332848241827764,8583289174729694734,4039182060584071864,12042044893241141048,7052670484845834464,7740413574023243349,9976565720513876503,2408037602276345335,10055190751408676622,17414381422812009139,1013731054661470237,10590920269971190107,1405650483258814943,8655340009344078207,5591251911754869611,16099826066899108319,856142263550341505,2495187712173621054,11664063387439033195,17876458187162907321,8850595612179741,11202773423376413643,17371248176385425439,143958917798385197,13405577792774196016,4818588865825469104,792635673859831733,2157418503059017263,13655440744582679506,12690874897991205360,8897847428916312736,141704006320910888,11172035545318457823,553944887423221515,13263531032576985979,3732143474680687416,3112843913408477751,3629683259458371379,1022474566954430911,16112528919349638091,13441955760175838865,11171446657433417392,12306400377324510714,10055189493666058719,17346415637543203787,10063607772801971194,16246509957937351563,17543833281700237680,17522961553585809949,1004833874186920245,11664055913452527485,3940897524399955728,10055191476042959755,1154961100254694931,2167885545927520480,135457676663501280,11753834143866218398,1274833162943202059,17487841614005748763,13021413177211293992,1946363253542832916,11723680356978667002,84989511038800289,16522443373020243275,15122821558243427504,84162197829266941,1878429518621515201,14029042022509359759,13019980271067741982,840399311540807108,4878624662239658469,4255361466947535583,5447477626245170362,2157475681992489499,16080962542283475850,4268080209425839040,1520977627531251284,12938643081180525905,3120648836819065730,12877549755163523656,13416657667815448050,833301190243824576,9418091332938933291,13310118906482604859,4259027813825854330,4734756113967954731,7741725467473433883,6166697505130637163,518890396731029123,4071591681977279019,12952104247812481715,9451660770046949504,17448273384192389707,9456427415737407021,8080027645319406518,5500418606800268139,4942024771524187451,1594950929104642665,12690712816658758430,12715781736154271266,507958839135636994,16249235550360273207,13302367223187177856,3310219253835293056,12816964717570482529,1736153121330790531,10461281890342199048,801079029558939872,3311271673453351198,16069489103597777940,16087337948297674657,16086295682969066258,805582521828837650,2454656066895478960,16185948056389885441,16209001380541680801,13771727841232203952,792827785237144032,795756251291818766,863276815857942704,16149439734595313819,3759929408904881073,148057091344561376,1288047093678727518,13209661966720976446,795762999684396726,4912846654286442975,16171026243748111072,1746835780439380354,6133340862248247320,7255775864382558432,2758291406075356706,17875320437765136932,2157703988716333853,12836461001670155131,13308663682442138039,7222473190405004049,16097201094490190875,18064465074528338242,12817070751192419101,16073644079983096095,16941971915593879938,2160516020223299807,2167567610655399931,3178962775537299935,11046628258521334239,17564565329865203516,12805523110391602205,8554226174418626913,13969896765506282022,2198285613741093144,2873681743118733797,612522886338514974,1020637096104500795,729053107041931265,1428167859901279690,16106836171096696970,1130455963373796545,5860401776777182118,13411248778205747290,1229063445420251297,3311364159125383211,2160280318392641382,1953237649186832364,13502599953216549306,18166955480995999935,16139808118562298635,1218242267118598514,11205113321550807582,2159617727889776824,1977561510078334989,16436785937253073329,14285897683743506864,1971199024704479670,1013788966893394779,4571561400883162615,12732817412670141195,2895243375822250119,2098105783798411999,3312441703831966107,11664755935305275619,4048155635309089153,12086100031625629706,16076353967546571275,11177355802798305217,9260670628095123836,2168495898114665969,12370105745885173786,12000838876660637959,9625001026344027361,2168511937136589703,12949603179647078715,2451282786162258874,12775369068856966256,1492012960450715924,5420850381242196258,2427916348270974129,8870808950669318926,2326184034740319003,2182056122666825474,13237788088781259032,12988681372743654243,1535922849748884289,1964049104108642139,3312149127946679729,59073590351175577,14708177149756641968,9811955466983538987,3537578060855408695,9448133152831566520,18064465120467034712,5886453500103314717,1975275348194447909,504526312445120740,78875165292760609,9240949590350233886,7862713444801052898,17329884834069084203,9471197025017040157,2157228512913052127,16068876951934263437,3667908607238604753,8440402257544290784,12805058336871902059,8440402257543176465,11542184569975827307,15072980685859852544,1045643782884401376,16185948243844001968,16114085204154395552,1359946354541594448,16103465524724895246,720808134644335506,1950535698094416042,12732151251592999391,16076483654638772401,11608175240997248465,11579526235799890698,16145422329355352593,766140474792747697,12847381240450059038,13052889626390486866,5886609135130261744,2157701082222580447,50348905495269390,75221997397451019,149193068060412702,10879036497743688193,1153452697318408442,12731959278857362929,2751129832916893968,13164024605847634144,1012024630250711970,13403171172097636907,1251438914704124834,57453816486849280,12745461754915066155,797430751179115280,12361153247303045135,837874469251850410,12799527137718612458,5268642064413360818,1011903676674873899,1161384106489680171,63631724496597008,5405639291683556254,4467864471659914426,15122824953034006017,16211252219485401788,3017446243406229681,2164872055755768320,1342840333260254976,2966547565630252217,7740408692962772626,16077300677419112807,1131728424723854305,12752798019456513628,16149943477682003051,17488287053311565840,3692403870814400029,6853972720308707807,11760703547251089467,11991480128671702798,12097195517061226251,11868304499457466019,12734787825670233610,2761908759338923616,5425538093437859682,16275774906129128219,16100827057328664760,10029527425954056562,1881972272858768267,3312131537282023903,712095536319897497,18077975779727315632,12745516580405895622,6225457024541515541,5087210965153358363,13538347439413399988,16275757719852284263,17417271756210757487,9799870306200103453,12762557814886806970,2158836497939946749,13038447733700123428,63508763825081845,6354002869454889439,16115552784595672970,16275905569269612513,16115181069320445868,16073613012934569441,16074263921386454880,17428700888605463025,13122235246015652342,2159073322520778358,13214166468781025631,840592237454325430,795887117915960367,5449964932252273547,10037269351106186059,17428825804848887994,12806532956479892985,1054653424705254739,4268021094662482747,10062365056136079001,3311912096613313099,16073644628555980721,17490470361337890578,12733843189701189405,9361342241822785440,11581747693177473041,13405985602813487627,13218547123239952560,12949006722472310454,153257314499378709,13411189105636903091,12818957239637186744,11579797674236255731,13020386681477083322,13020386673038570673,3691732589640131505,6783478746369028575,13423828269537734987,16077271339260070820,12734771400557706160,12805055030154801588,17368989242750185908,7373123952886612467,13124165975173112421,4982778521006612707,16331871625838470740,12820142075212948656,153603313384366770,1270262938530657975,6069568265551303765,6365932643624768574,5180690654702056763,7452168137765610821,16725824642996328089,6076574518398280625,1277336602159628564,16106081742604682260,5549243844810522816,3311645739494601652,17489872879727087936,13022442955313205293,13020386673038570673,10340810299555296433,4288184662440992536,16509698286200888920,3103576147848887833,11205099567606499345,6930468267325829304,1009371525670895659,12817386480347820139,16147683118515663026,2473921308924163361,13157661497401614933,1302348618387468721,7743132883376939585,1359947579791075179,1029939693257629972,4877574500051498161,17632791797783670261,3106159085017079853,13897874507526175423,4927269998722105622,10806388476125869083,4690570585417245752,16551257923897409972,4878543242441461313,9300912904112636129,11207128514362354561,11592688856221188321,12831563559689988865,1216739418915911602,16225080959348891435,3310568524893585792,2157647400536619073,13193908739353182654,16242435147970935482,1019138088234586528,5439023939566633035,12758217331281958067,5452534669813092900,2450382476897096883,1733344380220615536,12877763996406193688,12761812777597121403,153201846419112210,9547882141267232183,4286126269369369617,5423478796600862134,4904894012377616932,5423478660103545915,4688779742057006260,1957730738780455604,3311394968658252104,4916595649624989648,1005793518002705473,4996291111044193026,12880016616417517854,3102445967993482002,11534526890326000095,12136479991183121,1774747089487278379,193903344257306136,16226807192405205888,9257210091728344497,1359957555949895906,4038333716552691895,5841977005128606600,6032153273035502047,9358966126238047060,13295675628435431864,7371022922336588980,16306240626706789559,2473673426389918896,5087210965153686101,2454471773576642836,10029762721442365553,50296064430904203,8440402257576517648,5405643668065839979,811974582557783216,16246554239351961008,1288889315313589873,103995327568217969,5103184338227719,9851639581828476935,4972000377195993107,4259147535492665781,281220580984429323,9419986171424935464,576996266322385399,12107707936882430687,1012767715196039864,3310154509088929848,16149468970707116241,7743132883376939585,2157570903059818347,2159206631224762221,1153678887511723832,1011007398638120961,3101581221141803279,17294579801376342495,17360002109807456343,17870302013573607440,216980995920923933,16275746205087084667,1220722687008567308,12033872909063729328,12065390382254392031,8651839171123520176,3706465452057888563,16071987193967685111,4486112024630309410,12784227352107152047,12194721210609388372,13194176943624460586,810268161875801782,1968405020981338635,1041089157822703150,10029519328886064913,13380725248520586123,13298744730200174818,2471180242026765810,12949351520438807408,3130330557039346356,10055183381150437496,1014068446275243539,12877777145817181995,878530682037342322,12745515828597928747,6071381415942624690,10842054050072278374,7258220489140683881,2478743835180841622,16889107898098740086,1029929082170683569,13309457077953082545,12877115939958077844,15842443231182238392,1962227665693522841,16275793803451514009,13131198775438472132,2512757059497096113,16096478543006530551,5430811126871125328,1957823361465900875,11724807028231623595,10033090933916442099,14924359858095366883,16405102911012680378,1025329391311195041,15122824826287889914,10240622270635256580,11579003955188804522,18098607505426014075,3169174531155669471,49733664409090859,10312679856095234827,8912027589741841322,863296539469068923,5538261690429995790,13268412760238803739,13449467462325870817,12735543892145512881,12805742406827635121,16265500070951756980,16263111754302731873,2512792689274274736,13373642162494890940,266760535075500208,12698808767940725691,12713669999101776059,12943594004194266658,13598823584730319282,8583311892837761192,1009054990874411288,17450870972680450739,229103223571979051,16102372238739321312,17488337654301003042,3310147820369732141,281209155601096707,8343795929900592624,9418529036649686791,516554376946289132,13295489422829085227,2534949014696669666,9417783442546860511,12732279435536575324,17042379871498411508,13093566201369702633,12877865123390440371,4074403076002418802,1781370129681689361,1979788449882956075,3310557728220543903,16774592693980677491,9852340029942259617,1020636997724305425,17740487284149690378,12984686451057621655,7384512110261803692,14419950728487442970,7555648793690544554,9709116163773283766,11062303995401635947,16071660314604219255,2195524067901968018,8117582073365062304,13308383880448422112,3986859234955656,1962208371155153443,7375222987029045689,13124165975173112421,4322063599094772195,4259031230402048438,13216775667512796502,9982807511659559265,11173059117342912746,11561050407326848890,14667002099187884258,12817150466285841907,2645132854540015745,1202858670442329858,16081925647218369310,3522029510671692049,3310150017293084446,11105307353240625363,11761889998229092915,2452151973021487491,12335564109513979696,9302200454618325219,16149943491267441120,2162151720995194544,123092533002312482,1032489941691642288,11053921919675028770,1258493330522117462,137111381431292023,504815604794920481,1876609067504374030,149218081787375906,1288048245314652976,1010413471282561040,13093852737905548043,12707783783351191222,11532062875990298117,13429066344616301023,18215382780263607792,1200226483524358685,17368984839171293919,121630453119254788,13209661691771161371,12684176146516309686,13214166390910157233,307052917354297014,2338273233846545936,13403094095434408706,17369836966421639170,1228920895204011037,11457379682127753232,17369836966202433302,89510189479279645,17587083452202094859,541408913024308269,3596184850488888872,16081089218678416264,10893635241144874818,17548478260350976120,12040120414159537197,16321177177691382456,12983458483360235648,838437176793554769,1225173369003364529,796601405041324258,9300127504961876449,12732223561927244794,1635333434019348873,1228087521500338190,1049872740302864872,3145832603460731361,1018102689237569928,580965511590973664,17882602447126575744,1009055356962251821,1027628890478549041,12983306216007022622,1012539016775366699,1012820491754172899,1737830004201830456,10363310457392117779,580445414897147768,10020090612899416848,2026044835555713256,12111050302174479071,7074575442575175160,16321178052614129819,9850830275346497664,3310401412110036474,4298239121872100165,12836305370629594940,17537262400342565815,2698269650073900333,16097322973857062386,1990843121310402642,1953297997268890040,12218750734277128629,1032373365186771880,9855333905444735568,7257702067075589050,10562646516243174987,2407010635140456722,10533339745178706190,16514124346794005215,2965917476357170267,11053921919675028410,8465898951205046,50296827389419522,482002808377630736,2382986107025547630,7124425292145634800,2746616197427540435,2166373124652731152,10537378947929931952,5886685955740806644,8080027925265823318,5712303714524949355,137111383609422787,16145408955302076432,1950586534968630800,3581235822753378737,8083523592861640475,16186071332058947614,8799594586394690352,16431134960750832135,16461188931352796785,12906051956743614070,13266227033662005473,12696671454905938353,3581235932325157793,12689738467151387530,9476101512325438257,16653820902901821043,16646121977049980417,3581964472574811649,6601786332690887451,1965854339494306078,1971294293158214196,2166709784318878555,3810386000403633635,10439690375574774046,7072359271297693077,2167956719353116343,1033107979897497941,10706855625154298400,8515731183806979606,13070964220784725295,8080024751853441457,16098428675795938155,801257218471885666,8289898972127142115,11593004855741856311,6489186240765694720,2313541073865953717,8554219940556681650,18279856516208616987,2159330344071280157,17808374205516562264,111204104335501341,3312691898823493554,12689801375538420694,8686066111090465697,16477012531094960923,1959544241456684657,3112515238825458148,16129628438539592371,12746254868372566130,16405262837964552376,12103611367095472,16071220473132755755,12969943668521568881,12966109974029844959,554140597725045215,12968008475226274318,1157437229697790431,24189921766846216,14347900236109385483,4542725177602932912,8277334771028959931,8277334908328939010,2162263315276041731,8206418343458927073,16647401958038110270,3653183695452577281,16075626246523034398,13164928479519618162,17542425908043517474,3509837789438552969,9743413969358960843,16365662341153611635,3942540894828674225,16361193764847471383,4229130349300353953,10027889864581446158,901528332943852171,10660914328701710,6775296232194670978,161577299918118699,16144009984282929952,13598822143863349269,16334975890637631488,16225077576747133712,3102441045182845296,3633098040080252799,4048167216765701003,9913231476842947039,2158494015826032223,16749652796438968363,16079734759644147185,3995501176826831490,3310906362877573299,804770162034027494,12641094739546243807,9430268287439200057,16336213547978645687,2818675814621976339,9740010814420058847,2500178578174281515,8824584360786573419,9331642541204889760,3606823246550167665,12688625849774288926,4040057662696398610,13263841833758952349,11530115411351740690,8980301285194563968,2166850584089471520,17527466466615366115,2175620224523519773,16071946352295227873,12946620496925694802,7124460520586292728,17848525271212864191,12876602632687048749,14496507220455209148,10583312937481527195,11208205596701538226,8920446931481857675,137257234135223179,281226697014521328,8103979249745604080,16077464606387331102,1777498470041565169,2371751094748184600,11579012458667870734,10583211365422299934,5971557730376621565,11541366446208522774,14492014105136886495,11593021948524765418,814058582305716779,827263411112581041,12083415086621924987,16116307985933852446,16114548928016817234,13765875881619206258,12083898934113722273,8908322032550272891,554137923922997434,11296278054416507,7606154600258338,12806427207752905439,3976097944731406417,7374179930875867360,2840482123374302308,4279938774666076825,8554226283211991355,5419161459059401339,11793574618725216483,8981158108742230048,4268116558014073675,8609540239309613353,1946286383562455915,12806340541406044592,12682613398890552817,12876269285912819377,1959544256220633857,16172459736378012128,9596592332671229553,3610515413591464731,1962075971938360179,2748914935245513439,1982392699414718761,1946032884861856625,1986740896551514142,12685658144686942505,2995587229192468337,2157701081828798491,1945598117277708396,4735978642601614199,5142620268227846174,11759434218193676110,2315030164184269539,7653228043765757747,4272026240290108002,3310307214658971963,2484710146559408921,5280817622859027385,13432961858494146857,10583222985176020662,4468608776745493432,11562725976271945787,1421329581058193584,16653802210962040606,2193384126984228867,3521832508962247136,8583316494342154014,1153457095918493296,72188517108560096,8583300031588851982,2157988866889025323,521203089123259310,1346601637243785904,3319684508959363569,3539320624844497675,8157673904400702961,8583352782487093278,16234914806739586672,12818136462668672499,10307674357433080624,3531104351819271665,12694293902745853708,15649431134572249778,793173467941899051,137257234141679792,281226697014586864,8103979249758186992,122910]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
set_option maxRecDepth 16384 in
theorem s19_n_6 : 590 = s19_d_6.length := rfl
def s19_d_7 : List (List Nat) := [[w350,w3,w0,w1,w2,w74,w306],[w350,w64,w0,w1,w2,w74,w306],[w350,w217,w0,w1,w2,w74,w306],[w350,w41,w0,w1,w2,w74,w306],[w350,w476,w0,w1,w2,w74],[w350,w137,w0,w1,w2,w74,w306],[w350,w0,w438,w1,w2,w74],[w350,w0,w1,w244,w2,w74,w306],[w350,w0,w1,w45,w2,w306],[w350,w0,w1,w2,w8,w74,w306],[w350,w0,w1,w2,w19,w74,w306],[w315,w3,w0,w1,w2,w74,w306],[w315,w64,w0,w1,w2,w74,w306],[w315,w217,w0,w1,w2,w74,w306],[w315,w613,w0,w1,w2,w74],[w315,w41,w0,w1,w2,w74,w306],[w315,w137,w0,w1,w2,w74,w306],[w315,w341,w0,w1,w2,w74],[w315,w0,w1,w244,w2,w74,w306],[w315,w0,w1,w45,w2,w306],[w315,w0,w1,w466,w2,w74],[w315,w0,w1,w2,w8,w74,w306],[w315,w0,w1,w2,w19,w74,w306],[w316,w0,w1,w244,w2,w74],[w316,w0,w1,w244,w2,w74,w306],[w316,w0,w1,w2,w74],[w441,w0,w1,w45,w2,w306],[w528,w64,w0,w1,w2,w74,w306],[w528,w476,w0,w1,w2,w74],[w528,w0,w438,w1,w2,w74],[w528,w0,w1,w244,w2,w74,w306],[w528,w0,w1,w45,w2,w306],[w529,w0,w1,w2,w74],[w3,w136,w0,w1,w2,w74,w306],[w3,w41,w0,w1,w74,w306],[w3,w476,w0,w1,w2,w74,w306],[w3,w79,w0,w1,w2,w74,w306],[w3,w341,w0,w1,w2,w74,w306],[w3,w0,w438,w1,w2,w74,w306],[w3,w0,w1,w2,w74,w306,w399],[w452,w0,w1,w2,w74,w306],[w116,w0,w1,w45,w2,w306],[w52,w217,w0,w1,w74,w306],[w52,w476,w0,w1,w2,w74,w306],[w52,w341,w0,w1,w2,w74,w306],[w543,w0,w1,w2,w74,w306],[w295,w0,w1,w45,w2,w306],[w295,w0,w45,w2,w306],[w614,w136,w0,w1,w2,w74,w306],[w614,w79,w0,w1,w2,w74,w306],[w338,w0,w1,w45,w2,w306],[w545,w0,w1,w2,w74,w306],[w615,w0,w1,w2,w74,w306],[w64,w136,w0,w1,w2,w74,w306],[w64,w136,w0,w2,w74,w306],[w64,w136,w1,w2,w74,w306],[w64,w41,w0,w1,w2,w74,w306],[w64,w476,w0,w1,w2,w74,w306],[w64,w79,w0,w1,w2,w74,w306],[w64,w79,w1,w2,w74,w306],[w64,w137,w0,w1,w2,w74,w306],[w64,w341,w0,w1,w2,w74,w306],[w64,w0,w438,w1,w2,w74,w306],[w64,w0,w1,w497,w2,w74,w306],[w64,w0,w1,w45,w2,w306],[w64,w0,w1,w466,w2,w74,w306],[w64,w0,w1,w2,w74,w306,w616],[w64,w0,w1,w2,w74,w306,w399],[w64,w0,w244,w2,w74,w306],[w405,w0,w1,w2,w74,w306],[w223,w0,w1,w2,w74,w306],[w617,w0,w1,w45,w2,w306],[w217,w136,w0,w1,w2,w74,w306],[w217,w79,w0,w1,w2,w74,w306],[w217,w236,w0,w1,w2,w74,w306],[w217,w0,w256,w1,w2,w74,w306],[w217,w0,w265,w1,w74,w306],[w217,w0,w1,w45,w2,w306],[w217,w0,w1,w45,w306],[w217,w0,w1,w2,w74,w306,w399],[w553,w0,w1,w2,w74,w306],[w296,w0,w1,w2,w74,w306],[w613,w0,w1,w45,w2,w306],[w618,w0,w1,w2,w74,w306],[w619,w0,w1,w2,w74,w306],[w620,w0,w1,w2,w74,w306],[w136,w41,w0,w1,w2,w74,w306],[w136,w476,w0,w1,w2,w74,w306],[w136,w79,w0,w2,w74,w306],[w136,w137,w0,w1,w2,w74,w306],[w136,w341,w0,w1,w2,w74,w306],[w136,w0,w481,w1,w2,w74,w306],[w136,w0,w1,w244,w2,w74,w306],[w136,w0,w1,w45,w2,w306],[w136,w0,w1,w466,w2,w74,w306],[w136,w0,w1,w2,w98,w74,w306],[w136,w0,w1,w2,w8,w74,w306],[w136,w0,w1,w2,w19,w74,w306],[w136,w1,w244,w2,w74,w306],[w407,w0,w1,w2,w74,w306],[w96,w137,w0,w1,w2,w74,w306],[w96,w0,w1,w2,w74,w306],[w475,w0,w1,w45,w2,w306],[w41,w79,w0,w1,w2,w74,w306],[w41,w104,w0,w1,w2,w74,w306],[w41,w137,w0,w1,w74,w306],[w41,w0,w1,w167,w2,w74,w306],[w41,w0,w1,w244,w2,w74,w306],[w41,w0,w1,w45,w2,w306],[w41,w0,w1,w45,w306],[w41,w0,w1,w2,w74,w306,w399],[w41,w0,w1,w2,w74,w306,w454],[w362,w0,w1,w2,w74,w306],[w139,w0,w1,w2,w74,w306],[w476,w79,w0,w1,w2,w74,w306],[w476,w0,w1,w244,w2,w74,w306],[w476,w0,w1,w45,w2,w306],[w476,w0,w1,w2,w8,w74,w306],[w476,w0,w1,w2,w19,w74,w306],[w363,w0,w1,w2,w74,w306],[w621,w0,w1,w2,w74,w306],[w151,w79,w0,w1,w2,w74,w306],[w151,w0,w1,w2,w74,w306],[w622,w0,w1,w2,w74,w306],[w79,w137,w0,w1,w2,w74,w306],[w79,w341,w0,w1,w2,w74,w306],[w79,w0,w1,w244,w2,w74,w306],[w79,w0,w1,w45,w2,w306],[w79,w0,w1,w466,w2,w74,w306],[w79,w0,w1,w2,w14,w74,w306],[w79,w0,w1,w2,w8,w74,w306],[w79,w0,w1,w2,w19,w74,w306],[w79,w0,w244,w2,w74,w306],[w79,w1,w244,w2,w74,w306],[w531,w0,w1,w2,w74,w306],[w408,w0,w1,w2,w74,w306],[w236,w0,w1,w2,w74,w306],[w104,w0,w1,w2,w74,w306],[w43,w0,w1,w45,w2,w306],[w137,w0,w1,w169,w2,w74,w306],[w137,w0,w1,w244,w2,w74,w306],[w137,w0,w1,w45,w2,w306],[w137,w0,w1,w2,w74,w306,w399],[w137,w0,w1,w2,w74,w306,w454],[w137,w0,w1,w8,w74,w306],[w623,w0,w1,w2,w74,w306],[w500,w0,w1,w2,w74,w306],[w5,w0,w1,w2,w74,w306],[w31,w0,w1,w2,w74,w306],[w341,w0,w1,w244,w2,w74,w306],[w341,w0,w1,w45,w2,w306],[w341,w0,w1,w2,w8,w74,w306],[w341,w0,w1,w2,w19,w74,w306],[w341,w0,w1,w2,w74,w399],[w503,w0,w1,w2,w74,w306],[w422,w0,w1,w2,w74,w306],[w532,w0,w1,w2,w74,w306],[w624,w0,w1,w2,w74,w306],[w0,w365,w1,w2,w74,w306],[w0,w533,w1,w2,w74,w306],[w0,w83,w1,w2,w74,w306],[w0,w570,w1,w2,w74,w306],[w0,w481,w1,w2,w74,w306],[w0,w256,w1,w2,w74,w306],[w0,w534,w1,w2,w74,w306],[w0,w456,w1,w45,w2,w306],[w0,w265,w1,w45,w2,w306],[w0,w265,w1,w19,w74,w306],[w0,w625,w1,w2,w74,w306],[w0,w626,w1,w2,w74,w306],[w0,w183,w1,w2,w74,w306],[w0,w106,w1,w2,w74,w306],[w0,w438,w1,w244,w2,w74,w306],[w0,w438,w1,w45,w2,w306],[w0,w438,w1,w2,w8,w74,w306],[w0,w438,w1,w2,w19,w74,w306],[w0,w438,w1,w2,w74,w454],[w0,w547,w1,w2,w74,w306],[w0,w412,w1,w2,w74,w306],[w0,w421,w1,w2,w74,w306],[w0,w627,w1,w2,w74,w306],[w0,w1,w628,w2,w74,w306],[w0,w1,w629,w2,w74,w306],[w0,w1,w185,w2,w74,w306],[w0,w1,w571,w2,w74,w306],[w0,w1,w161,w2,w74,w306],[w0,w1,w167,w2,w74,w306],[w0,w1,w560,w2,w74,w306],[w0,w1,w630,w2,w74,w306],[w0,w1,w257,w2,w74,w306],[w0,w1,w169,w2,w74,w306],[w0,w1,w138,w244,w2,w306],[w0,w1,w138,w2,w306],[w0,w1,w495,w244,w2,w74],[w0,w1,w495,w244,w2,w74,w306],[w0,w1,w495,w2,w74],[w0,w1,w505,w2,w74,w306],[w0,w1,w572,w2,w74,w306],[w0,w1,w244,w45,w2,w306],[w0,w1,w244,w466,w2,w74,w306],[w0,w1,w244,w2,w74,w306,w399],[w0,w1,w313,w45,w2,w306],[w0,w1,w45,w466,w2,w306],[w0,w1,w45,w2,w298,w306],[w0,w1,w45,w2,w300,w306],[w0,w1,w45,w2,w306,w399],[w0,w1,w45,w2,w306,w454],[w0,w1,w45,w2,w306,w463],[w0,w1,w45,w8,w306],[w0,w1,w45,w19,w306],[w0,w1,w556,w2,w306],[w0,w1,w466,w2,w74,w399],[w0,w1,w539,w2,w74,w306],[w0,w1,w403,w2,w74,w306],[w0,w1,w477,w2,w74,w306],[w0,w1,w631,w2,w74,w306],[w0,w1,w2,w202,w306],[w0,w1,w2,w111,w306],[w0,w1,w2,w558,w74],[w0,w1,w2,w210,w306],[w0,w1,w2,w524,w74,w306],[w0,w1,w2,w8,w74,w306,w399],[w0,w1,w2,w56,w306],[w0,w1,w2,w559,w74],[w0,w1,w2,w632,w74,w306],[w0,w1,w2,w19,w74,w306,w399],[w0,w1,w2,w478,w306],[w0,w1,w2,w591,w306],[w0,w1,w2,w633,w306],[w0,w1,w2,w74,w566],[w0,w45,w2,w300,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 590) (nx := s19_x_6) (decHints s19_P 12586 [5414005475417743913,12745832684714242318,13423828318545596164,5439023693020852452,13178644439331744587,5438956691981536916,8875323540112296747,13021672980873963849,12853800366330104660,3119733094335073044,5439023691994970955,12747803110092262155,13022374598587758180,7209685420038218930,10644548118952261961,153215042848506939,12733381812227344512,4279452822680090548,12948046513130483945,12731905603893704627,6632408053695165888,12734977980565339921,4254636057229242801,1110583962108119883,12803935727418390724,811196248680870065,7967121101441898027,16589904682570410251,13020386673038570677,809420541679219889,16117164108255308603,13124212958512625504,5467983426546977636,341064864882549323,13020949649234901579,5408423712808154288,805664376262192486,11054400161021837067,16626557768165973652,12901612484505494448,15230676266494868154,6107923045425003185,12795534721831646532,3521683222376083731,15052073063526019514,4297293837654507766,809305752613886747,16117065796350081915,10644652088434014768,13308387188333416297,8315665787411700156,628037437210418987,16072423147644832635,3139275832711230114,3156314339320968091,3701181232746602251,17847963220798862879,13310584218708573109,12920039853823789884,8277353860301535416,13527406694798205447,12733845172516925872,12950014630376288439,13021234402852795319,12384115791065043639,5815192313781791611,10530464019194709316,12720420183504272162,4268094083847992243,9659649127032677306,8914304132399705659,12937622902194500366,17400539615487301223,8884381929589774742,13524576795664195841,9808300421615247627,1253708139564561169,16090824596345788943,13098708224542487888,4995715023005355604,11045472021738766661,4748276508606682198,2158693297698669025,397726482410698151,9515636340589458501,4254570592748332164,7530548114239972677,6814199255343947625,9432247251148976870,10655901899214950885,10428538064559524123,12330277100371057419,16216261247901895435,820649299816039505,799968448265367785,16192462722595621724,12178628371856051091,795812953936146617,13527421301867848688,4072110631359421968,12762092390135195147,10830606321710264496,16793466617092503958,3345153482245445221,17344416458473361631,17560568123792314258,2248206245604047778,17661802606910683833,5863549135237788717,13821799342330632273,16571069681936258131,2168088811152902212,13598677546475237608,3313725200058822140,2387694024308603129,1261255398219893627,1157161993211948856,4375450143222607627,2260541026412994328,2662487761014196673,11032896259868576563,2996743019334750943,3395260781274786089,7366405418665446245,10836007134204857956,16117002987990020838,13709765523187373936,12837829703985405975,17370590174831107863,5861357051840618944,5827444714320630868,1765710598686966004,6319765097586726497,12992922370086985562,17883587970251905104,6061374804905507746,9532387863781832725,1962312049695810632,2167994277983690523,12773250762871676507,1865646223753157393,12818521028236153060,5499374205155965173,13296229056488625221,2000148244008776773,16094532546362350395,3815591533692077760,16037852308780763540,18090380385865909307,4687136661152448735,12807104359103224641,17749494403273788917,4818733051362663469,3310681584187809402,15496305975181369159,137248926065668983,16649311612752144624,8343795929903853571,17382650541019227911,13307938179754051357,4295014828642227379,2310693015447438257,1612586159120822274,16229598785875678129,7055185813044816224,7366532645715634446,16878287413375296098,4254559847261645617,10595751299434888107,1050633291033665326,12747117646591201510,12370034338550755603,12817577014565705315,4256106917424872211,10490366048604199707,4316750756944581697,16229584528710599601,72655857652536240,7607026589158322448,527729357593066257,16072785279911649038,2316827888085042034,3471749611307244318,207796705545669515,2585101515631562931,4877936187113287200,14480680012029502388,16114229267579384290,9300410097590735281,4268024013172228376,339090574132866065,12734626826618077218,5739768572269382420,10240611272011944362,13178179151113101346,12803763434720008977,13020386673038504368,12754674295023711409,12371593792056265483,11664849957225897466,7150043488742742843,886946406234459802,13039245492301266978,13022803785965837226,17632914507043643047,6103702770366476589,1492191987106706507,206931710272097099,17565363130558887094,1019138088234610733,13019989790524108875,13020238897709364407,2996215786381833394,13633204274491444009,13455265524874523572,13142824128612611252,1019138090667282660,11867068285916213323,13020663746479673163,12704385491852392372,8277346813712470194,9808300421710684461,13423935337123951377,2312523369956446628,3321318830331637762,4300500997289675531,16085357635475544859,11581752366178396338,13244940593869232923,144654060835770020,12371594768508170930,5390620397740444540,2644311809852240971,7423819732693240720,13289923635573641058,337775159036080628,137066154169486267,3395257528496454523,8495483583945371749,1346876583896361742,2376105289040396239,3387317297079240368,13335685686485235377,4692174440729554428,17488059953235766771,35306940240983881,14919583197883309852,8023716010290246462,14338282223456725502,4453780528182533127,17833264979776115167,4765653590040867689,2157310143374328287,16527719022410719975,9259504539679098881,12842904812473528930,13406718706385663587,4279320917957063603,379520299930202345,11809487413154676770,2748234483439909643,7183869404279409467,1025496059938206902,3691609928058485515,153215043653822870,796639750587549824,3310397561710197515,6435896975000921525,7446338505310556754,612490718062194274,4494844788854378982,8036082032162446832,18415091688911543795,63347753402479133,7724218861014610283,6882411419939846251,8440272971726282512,17368051674698215807,8330422592550666515,31943226007220503,2157482738275001841,10600894321829736498,3977381576445092600,16788749850953976735,2448887131833901535,2158123557260492464,17668148098585792371,17360026357605363644,10305358012427235869,572928309708937461,3106907260113322160,6072437457135407634,11664274716257452513,4255374987081366288,1420491371079991472,2892119355528723294,6102904289816301857,9808300477404864321,4256248084270361361,1628438549927830017,5971507246123793166,3544630037458128447,158249066692371167,3755426491533420395,794829194234446303,3806072796500935135,17343485856767221303,8623038817754942275,3311345294108751667,7730066685578896502,10707664787638974276,1946030144043116100,16185446337967337904,16497017437286355184,10692799419380720642,337852455589274772,16185445255619063883,1446874108336665931,1217455395114878084,4676209018807878933,4991429001273794885,2159334258500781381,4676160409609297845,4877191363370172737,4274960056382199054,5416407260244508491,3106158948598369051,12796962608942421087,2242217868411808531,1577737818923222341,9159748460953593982,1995096971842127345,13021389012574755856,2216813073488446132,12615903392572709659,12890341260860790981,7182022256550261169,17374541309694686873,1962244848874957751,17671908657128487707,1005783427205557339,4270455352921953441,6365927483150229333,5410143551134872891,1419957371295990961,11521789242051875921,4766132540986129936,2644933556124824866,17631675808944769806,1028145949933521827,5441669187147527499,17369904291061123883,1246274391343451015,16480471595447793252,13453572277219407040,5425542648651101748,5428277865228420277,17632354194741195953,13235863024164555611,6144051127875716276,5206514410159529812,6106176679699899976,9589589558294238533,5224704799078106501,5022661563034690619,13061475957543953499,1028304279613207731,6565707596433830369,11736124572088340827,77144076831886867,16226717719646470879,13019675702103983602,2062400230961965042,4746560180415716254,16103489511634972179,76034554997065394,1253708139551898382,18358002910589819263,9417373241171111013,1217162950649713336,4880092081202508820,17670733279339497019,9288029785655952475,11579231502318454875,2159081724731666618,12804212799167216438,4674547357167101939,13096251436788069557,7346849697538266195,12948606746030628667,5429999212650230706,16459264974429045835,12805055030204894714,4734604497906872756,16110799055616467422,8205282240122015329,5434586131556616992,5469091737033405291,12732997149114714965,2158700192201192624,2158102079947715879,1305575389226043638,10328899391407284,1606501298216834891,339270467554743481,12949168666992182449,94945377321570484,1042592114141040641,1689451151632851679,3524020588793197087,1009087922267304167,16216900409618231779,17428741570804778865,9515635529533889352,153374472840393860,6076575510525445509,7124505570919847252,9515635745104191298,153374472840393860,6061374762271442309,3311290829325735237,5553746542921441233,6071050258111021118,12948887635931321634,1009057052613280832,5553746748956504543,288482100661523167,801079862671488004,12732204264887297291,66129989652755379,16527719023699173860,5777644304062946821,3310392318140670110,2812128991064941281,16149366264659238944,161568701172031521,16285612196499428578,1082661474288017920,7712044929765547517,12614995001717295872,2157418684685082380,2161571549021933015,12689385678151212850,11611088096825379584,13000086978366213691,3311184462155955011,13419384433349954551,15500810134209450931,2572120552046792203,13093010886257294091,16072793340873933747,8074506982864280338,7360606815084283568,16595204433722233109,16149451211858576721,17358137826924305904,7714183348589196845,3334433153174947508,9358231927395811807,16314322576167411191,9358298753381916227,10821570329308786216,16226876145473024225,2167094542243791216,1377558202864767459,1027349709810504622,298399639182591558,7127343834027438308,4749360658734363364,5037625913428033822,12746469129308093198,2442185652577790790,10512595745555503902,5777644797990265406,6438272075419708174,1946030144039689814,13095915646049000251,16263654125246487377,12682612510815913456,1948681346171911089,6132575177667622171,1962192690523257371,11605243161027156844,11032524251818221531,13410377247201053077,12747750332728810401,11105300654337406561,1982069936443707828,13410377247198223323,16518037105006588129,1007651421534115504,13020386673039107505,9187823390146278577,5417287090410561167,11815769473099636811,1004779583973691578,12775484760227743876,12257425647595978516,13021247590075690043,3727489213113807796,4988646336845407771,17908228025473920084,4272573865254429709,1962227052567695839,1559386715047541563,4274012933608854037,1953254185606292405,10343173082539000805,1558542293369337984,4676209018807878933,4259140500337045829,1448770256252910363,13779682836918040644,18410577705728980033,17891163032485066992,15644925699206275064,4036964624950239522,16282755904644369307,12270613714250581488,5268645873337833713,2440821950895401402,1736360793179360789,4746683625131340008,7294488953203272692,4274960011961545654,13524556225238511718,17382603269958155011,6501821212995797399,14127220863793345620,1419673763157557009,6365926124717073685,1486664743313978683,4256421845581292827,4256332729875822609,1016427803393040863,1598197441778266545,16076473129050067381,1980206155417368418,16266912869605317387,5887642157425212849,15785593160927917140,1953199933468250511,16520640748755622792,5789467905590886944,16508864335680091451,4690322544825484608,5061829671717714168,5468895257569768372,5013947329105775077,5787778692564816101,17430441730736745230,12799170895951516957,13800126975968681600,5416161568321052291,1156194450846916683,5449420892829472075,16510448319083711051,8460951642702161187,7286245739709437285,3337699146193703173,9227490665760654672,16654583516918513920,17735983604472930065,2197546469750698541,13714269220733857267,16068981386932530082,10304304606285267889,2162263315276041732,13295387738179392225,122073363361543106,13098086956573327394,2157588248739778992,1165172231787981691,267647634801537284,153152190413299467,188869825791920942,2308571855340636974,121626884015549198,12703262704983453723,337852436683180804,1966695671671757643,135303564909812555,364813842175340846,1334738610061052750,75186811406651394,2157225368546893858,1949567934797644011,4733919091617836533,13668908770446678820,12776178955757663153,2457593213308977393,1998396584760449819,12745006741969373979,1018129839587791295,12713734513149087968,16144012691033320198,2315941615890456368,3323695972675619662,2315378112043094192,9430514658553241614,12712255039406411521,2159671592844570630,873118713785921531,796802676854014431,2026039338528326111,513937444999381471,49552184244821771,12948326678824622859,12747750332728810401,7104739750705215073,12732162191304356274,15825960372010873313,2428005005045973471,12804208845832172059,13061653955702665659,10448662750782063376,1206211393216942521,1202772338462023438,144397847421193006,1205752741985583634,5782692636303302800,1037805593911820518,18141026704355123810,3316178875511332714,13969884631097532262,16072791567368605198,4979589377516506305,6589247713493245726,15122913516021554027,4403946890433469338,1971199890358907364,12817837523916345823,2630933881828956997,16099850599758896626,4268386933345204689,1424619983420490463,5425478039946337777,809420541629153083,17560017192005380923,13042092327076363549,1008192648303557451,13050054286178467010,10833023172444098113,13410331802155239060,16085480507782667137,13410413417695657937,12370010605138680737,12820175363865189147,16082689681534434749,3617006464288634898,16403587233549848112,15196002393224247971,12734559194813517365,1016459707258977840,12745779700625699249,2747923766988431105,800235264440605586,15793591324520665567,9358228354475167259,12820109995609299878,7039613003564692273,6031372948489182102,2477589381374936388,13405985221911961514,11797807301186427809,16072119687360592395,4231900044328870881,12747732363893184106,1954845591152649297,15810761064723886242,13410345591593932439,16797119410406624785,16077450839491613715,10481272374935024865,6031475768313307742,15810761065529193954,16292635540496225943,12817876285039689139,5845278562827975443,4259987318376886594,13043974716613006622,5425445934095874899,13295736467204726613,6850783182900691891,7712045407778505221,16163724042095845488,5815189115362109169,1009177196894377221,1537099918156886495,7310867590185026277,12703252336032978325,11408660964983196420,12980027393649105888,5408300561152756548,5450469012070419200,5693358365142108939,3119733094291821899,1217292735989103435,5912648743747449311,16480470496204600933,13453572277219406768,5425542648651101748,5428327677316514997,12877119869708793009,5425657903647601588,13021230011342647775,4676220350415156147,4276264952469053919,12819529405814883253,6076574518398439907,9819253591758869524,4878441008391469892,16081079802211042017,3310436489823749794,4548058319358599712,13598842942371339760,13798889488236015929,17848292070991532770,10219194407860275997,3310393141875518961,1045259007257678144,12758748268174482219,17848810294101085721,153234792324111149,7366497643071257520,11542150472627720927,2178411008429341771,1004587348969359403,1307140195555193107,16506736325732880405,17876446659405210800,9236311174262366253,12803981384464042001,9159742676687397377,1948787032164383664,17387165737345030929,15123016209249649029,206931475813389406,1765720029030714899,4972573107648966972,4878870987591447007,4676210986955616485,1441960577286362181,4270688175249029185,16077362158862336735,2161694697781591265,13080007267618985231,12805055030141205331,2003853295993794996,17704798161997863755,1359887048819081517,17488792316172905970,1359834272260768045,17595097806802074389,16280032051672194845,4293219436256960135,13207654396493628597,4951116750024652469,13093284306787973918,7231450266406741556,14941561558553475870,1037052053229528593,7734563907735724261,12746771539103704693,16581832424301866480,6982133378953077681,4259949948766648382,17456591294305829606,12682782107155896605,17747402362712710004,2181068280410210861,337775130387255775,12764009533517351771,812253237418700980,9579171881630881268,5912757576713437440,7714191526229595218,17678415627524986549,12720417220537438765,267372113637036515,576743328939516639,8629705103979509624,209148131166773022,3310905550711979071,8944957493077814162,8206418382696677422,2512727604028604206,16155228832492883467,16163701930437135122,1009265990964060324,13475102146779171659,2067397467586628368,12804260519766987008,12949197515454804401,1950369912458398627,1224996836938659546,18032150172142713787,17356891518381646290,175758061941615133,1347436109644219378,732858242218320033,144696490609271358,1962174860488729118,10716709261598700315,11653767357685279337,2512743217598083514,194413455622150687,1246172991309527818,13157657222929142853,16275756824040902676,1202923656859815451,13482563492500217918,2157968252839272715,22763513736721022,5450686280395255883,214749690631680479,13020386673038570674,2021853108951326241,1534335678861215714,7758423107611280564,1490995723124304715,16302576877775306282,136935522740908337,7278947317293058306,2370705858833182734,48272593196639782,16599707365197034207,5422708945618091521,7731391414140806484,1537602464859442042,13022804305820931403,5859554624036713395,12745894722438832465,13094017309333382228,12199013773031683254,5430016506091947190,5022739669541692602,12878010458879505119,16408095943682273973,16107208438130480320,14924352697576569136,12917132126201985867,13812750977699459507,3521721672970137791,11079410776069028537,4373902545185353206,3976176216405258510,4378025517600875312,5268634042099510030,804759145960092643,17343565450170987275,12746191838471129971,11664060300926877242,12753101228824601100,2160586386789043131,8870734517074873177,17563954647640851167,12733000753934465053,12336216083795291634,6031365095897672699,13969885328833185092,18089590133114669934,13813871155692163551,809420550363225588,12732718183744408379,12392687035407365104,10441202091943834539,14199272273518393062,4818600137093675366,4818600135707260083,1966695671675024564,4299595188686532838,301164062898839443,6105448690118273963,13135684771978298079,5434643485296839471,2159802724880314475,4272636412202104334,13525629115342801723,12686110142363317435,6065778067567018943,10388942358709207529,13138208799563146638,10096492344330346244,7598336408603358384,13066274314797802217,9564152331283738100,12636892606377831243,10106885890062702685,7234000054626490104,8943570839518098747,10892918095393551536,1246154723085921942,3119687547704176971,16110602121943192553,6562117250510131282,1534335654037541087,13310190091440440500,1492431550844155062,16835784393269328715,9088801793797463587,11653721303016625385,11111189047628520219,12728954614579946814,13288745352126212641,6219073763040391606,16077455225001205594,11592511216952406610,16813395305176575481,16637307200451508,10498149879795268123,1967054748762061630,12805710779192030725,7577633380883676086,17302425404618849184,1019477093236372781,13266438187310455637,6132510964625649137,12805945262850970651,10499726013726681990,5859554002317982011,1020130780881321505,3738580387912085983,13056548795261365019,7717889234616140097,12768235313656720299,16069408510418478618,3310151298099316578,2329948374393217046,506285981851378976,5787219002577717510,9079365558931116368,2183948809640468491,6564856282251722779,800339949956149275,12683573767601844703,13093848366249091361,1988092471192285622,11669964928424612870,7124507890897051396,1157464815247618054,1954073715383403952,4495073677911200186,2427505421339673915,7735894550588168993,5022739820252653339,1499517365528768998,8205407350552425958,33107525487396725,3600471647113077471,16659069919097156383,16192180019121297200,1504258243385459072,793445102879047696,2812128991064941086,4467867703021748000,2171262923981259746,16293525409568269797,2442379151032578641,1217520564171040037,2189286110047495445,6802501099351595234,136970715703170018,16599706668372132110,12713677562292290049,4640438388798810886,4469279360829899780,16307884244708775910,7714200939925282433,4478365119702062773,6075653117255230949,2178368387955970334,6221536747420801250,2370322654191573337,2188294079812593790,6606570531662335572,1536946094076350801,5288990164444005396,2967295120885290649,12818230905461415411,15123944115788766992,608892168346220593,16219746975462007345,1231503535703077248,1577120242050732299,12804140418636386483,106735025517170192,1591503627368468001,13477727629917431330,2168396446474244283,9804674136699756299,18037110805917951505,16088110410084198173,17604608388320245457,4990240471734630429,16219483126473508180,11045472005632833601,10513686392303675526,17977922649829954271,10489975409031362589,17358331545296803886,11165520608969963821,2694646334715072773,7599097966336763173,1033669585408698665,6814086988512035817,17664839521770227045,9565613685970297389,1031414827049085214,6797671911881356651,6190512725599159273,16552749487162152462,16102332889000193520,6118636170980003249,6248017767267717646,16557253086787049111,16109913009370447508,1517964993988827506,6404715232087647205,2751301999108909838,12978980373119755582,6565708697384136259,4630801343190460702,10684425538829697602,4878628285583780196,6557259765035318062,5279826129091203163,7730224535798432745,7575785926250743476,5549243182228766736,6565726187578122030,17802702036726374174,5135759844629945885,2758816811977192555,17502360539842370430,12818047311613837613,2586788325761114597,2730945451585205342,72626046986479230,4908956627199139330,4701828671848072224,6949171901506788929,16143203376889368720,4992418166866042903,12707850829399461442,4620201427001159152,2604209662991817566,10691796664776421604,1153346875400676500,17502214131855396880,12817685325888657949,16592868393314312677,13000562875901820995,1459551537320584262,814589683456544800,306319680033824954,17798258992984637508,506292875268474925,5844359216076753158,1982058832332521518,1320710436910996235,12682507431055479124,13079261944330527009,1972983141328033457,1157426204020685081,16438953310070014080,794240676837479456,4487192594633500634,13004194463420138048,4941686971353707590,12686657746784773273,13092777760436542213,1950535005272913329,6619800738560094943,1217102327723202228,13897860284755685860,4971725438344005878,16082372992635203775,4701834652305980546,17325427128754134851,17586574529884840989,4736328532427542829,6564941053641703871,16551258132223747099,9430356330235707713,4473279292311805515,13059061557961560799,5639990093522095171,1460776538506105915,3335678259850069012,17430535713472073531,1228108728558157869,12976016106802492171,12815043262966684485,16597409434872929525,9345867191613590432,6060601992051319579,16610829084432586745,9430309037966209185,15050896577575182200,1039158225254397622,16588412053155818995,1359882633917946865,6565708710269234755,317014380967683614,7731135606534972452,1217736505031355204,1098337430409700926,16258577257073925918,12182148150101482994,1477989346588357857,103886385223687966,17515010155318682129,12745675114425735213,18212373472021241621,1418881621401133383,6075666654185855820,5737439776465096212,845464037356609638,17907650479250314849,1962191834086192141,3311185527997315614,3310626329654598452,1953332684733568183,1984868193705405939,10693264505468184091,12806613424488618329,13227880366275812113,16080976836202037681,3310400439655249042,534226208059946874,11037745653008117232,16103397682546897123,8250399346275614001,1012064027757785567,14343384470535860707,17428964039190868855,11736184927653269549,3311043125711183626,1085894182406513418,12713689042906000928,16285647380876560134,13992111895590150661,729858019547542199,3679008520650408415,10101002917679149754,18027339792800149567,1938287210196492042,12896518087438498042,4006498528423365635,14729869346778558519,12879373604480887403,11664092232253641532,63340558355193722,16081813528110023135,8174985486299771089,16213090338438528785,16714861458907800048,1250594537522205456,149206683753059103,16082601663786299755,12227586485676546978,12889207847990308479,12899485755136408224,13559771829542730936,3111417843677257627,11184892757122347194,12798046564379030239,8303708872822960360,18210090382431281099,13308315978455567191,10027837083223735480,2159936575799151563,10055187500800807809,1576786733508517651,6583721068852272926,8134021193355304497,81349434112281329,6194018351595696417,8870734432876836763,14644775680225456304,12948657598136989491,12898657547613047559,216225571078092664,206899991588905835,11466439678964068627,1454085178107043320,7124463841853879007,16290433632206774042,1157161714820062706,17416228626708435698,1441960151312621480,16139262771280705009,4579349325121387281,16086327884484652535,17446556991804611426,2243344505232028371,17604354537094831907,11664060595978887747,12786253834270518128,7714145758188003962,16589965777757413862,16589777455848813809,10609261617281213364,16081907206707573471,12369991993979724896,6046409684333912287,634742233891734801,5910501622912331582,5661113037558731270,2515587429671809136,4287025386512838880,2332930054192272095,3355991877540126816,266240419820490763,7712045408319486254,3039350168993999216,4293652255321527008,338578114711937056,17294953983831566670,3312116388459469613,10562918832727830729,1009162660995793454,4756339202715418881,10665654491585856006,482123951569391249,4468184987438855856,12932234893535041513,10310401037749597107,12837143591490101077,17372075771703012902,17854322939246295581,2171830102615078674,2788322107811196695,1658133041067730610,13453129917642972657,9088733621612831290,2171455275942146534,4457634402973524215,2379854673465143778,3311117088309584491,11650814136025029536,6925334576651722779,12978071629451665470,16576549219205242705,11736102079278725377,3310179125629415434,2286539002669299627,16583069830722533054,8870714518953238961,17415898810595689183,13407692980007966749,17415453434586323873,16082831573915945773,7039610804541439154,1957137714186361750,12889050404388758169,17417597624142377407,13093967579679338541,8206178847963345781,2638338903686980084,17705721009013465707,3595594502120980525,6576858432750705499,17582352142371814948,13092013723418387245,2179995237248787973,5278862279908942939,3312190948205658370,2766413821634851852,13410490325284425314,18031183532559055777,6108901944292214285,16070547688704918452,6570175369634030258,12299826321334448642,13432429788109441963,4263100917449764339,5489311459064548850,8731900113337956360,8134907970648783535,4272840655796407179,14496514486333836144,266912726506884864,4701791646396411921,17806830998744488775,1420297935203129645,2443617007566726065,12837143632322172702,2171774143470054950,16847154735151133407,9088801793797463585,17368037373864014313,5993716892118928429,17580859834240196369,16082902097014628099,1292570412084067377,18356418930944311553,68877]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_x_7 := toC16 s19_d_7
set_option maxRecDepth 16384 in
theorem s19_n_7 : 231 = s19_d_7.length := rfl
def s19_d_8 : List (List Nat) := [[w350,w0,w1,w2,w74,w306],[w315,w0,w1,w2,w74,w306],[w528,w0,w1,w2,w74,w306],[w3,w0,w1,w2,w74,w306],[w52,w0,w1,w2,w74,w306],[w614,w0,w1,w2,w74,w306],[w64,w0,w1,w2,w74,w306],[w217,w0,w1,w2,w74,w306],[w613,w0,w1,w2,w74,w306],[w136,w0,w1,w2,w74,w306],[w41,w0,w1,w2,w74,w306],[w476,w0,w1,w2,w74,w306],[w79,w0,w1,w2,w74,w306],[w137,w0,w1,w2,w74,w306],[w341,w0,w1,w2,w74,w306],[w0,w265,w1,w2,w74,w306],[w0,w438,w1,w2,w74,w306],[w0,w1,w244,w2,w74,w306],[w0,w1,w45,w2,w306],[w0,w1,w466,w2,w74,w306],[w0,w1,w2,w8,w74,w306],[w0,w1,w2,w19,w74,w306],[w0,w1,w2,w74,w306,w399],[w0,w1,w2,w74,w306,w454],[w0,w1,w2,w74,w306,w634]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_8 : LevelN true s19_T 8 s19_d_8 := levelStep_fast (nl := 231) (nx := s19_x_7) (decHints s19_P 1661 [6849576124705312998,1050836108739481234,2250408488013838699,17641461005652573124,10117783414498888587,17561984383134847926,4681702235600778891,10838359506161732491,2157481374589708649,11060720365852485297,15352377227899136782,17802568512698671346,17681388861910911131,3416427167239755152,11239224937291562851,10812748802693176022,1051765398138117902,12747736031081435711,17559784291678382998,845462878239317361,13524312018579230358,189415483382167043,7608376245493723359,2824283693353328418,2788409227912240910,16350310880085218034,17501642297473056609,17996717797653279408,13912448153525882738,13920483655254363927,17357640358082384631,7740366341372060265,2958343439616452274,17907190757686597134,17501763254839942961,5859562400968168149,9155299328558857761,3593606562861485600,12856487544553934376,2261409201564545574,7182022261516464410,11394641534540440094,18167326350664913638,5274241908138890242,5205980210569525311,18002852597895647990,18401427681297167537,6583000399476804365,503211016532326463,5670277421331071297,17703944864309134863,17705971332311413123,4837393391594789763,4967485973006643791,483128764676268255,11022009870746799423,12707850829685309252,17357511711623270896,17312351587468051157,4552364079854731192,16072895928247386637,2370747642026026017,17756398865798919718,1203503728261760781,4702072898034806961,10319491614992872539,9580816774947887900,14942678946200878479,6674084999886343664,13140957833957445135,10341660365447468435,1006079484477027069,17910269729159065358,17689310251724525536,4274960056383698236,8061722675655802383,2899066982952580017,2661684548190662670,1099124470579001679,13117929112585571391,14051106759918719120,3102714259533385951,50897969688066992,1100831800793169954,17303005432365646007,13478059961871495875,7768443750515108198,7714211040633971214,17482708132825097910,17757424487477833558,7548849065341160290,4231891662931775243,13118416969513513446,7737429550164811363,6777729377673879453,6858831540647296335,13141239308934156047,12031770964505892243,15249158605549281181,13317127573500536574,9626714635938427827,9844023326409995653,11669868674381053711,11517094090688401167,16203772208028524020,12750831772724240133,651721172407315206,18208299407941525689,13478744823435162212,153134541768274107,828932394870094768,2319143659688173040,9155370982436483104,5720242290674306659,7732926192435269226,825556829143093006,16096898244897525615,9365255074779916561,17539218060575683339,6189699956403317625,6251241599273999695,12720417293621874895,4559032666274640816,16070731791708774237,2440711413368773984,1519126038216445479,2318615894099631600,17745341352243134496,6823199460285572744,16589153311039266571,17736900357090845425,1006109655562587405,9621108627898164807,17910008535637689334,16081913636270065421,2254737257768379504,15635952020141081852,17705251230163475823,17606528208373444354,17607743807868903299,2648993927869547037,16069687480305382433,5095453745860001857,16096218969838317615,7256980573826663233,2157508950751703087,12695465942779556212,17496216331433778421,2159160321949872092,8786698163273069264,12633192869931318543,2158156139103999473,2161094197271589474,16626321506665881554,7493532262624876528,12391445328668303602,462849772715139439,16592939297443348514,13474807496134003443,12747035115740094651,9151563856096947046,2454005374350389286,14925176413777162726,18216147963229453871,16313996148056485664,1301518245751299570,2374208562690388428,12877231635016066943,2958343847449899558,4968874199315390706,11470144960136618959,9303858621707919857,16317137328440465839,1294135215810335731,17446714216042211316,2480119652940309127,17950834090360073067,4277049610257506820,13258262206342886463,7563998668395050799,12626737011295854070,7390190982728381369,7565976105767638681,6874339562239868175,1050066941518417556,16111222591617142626,16819702919919800929,17613315745707738032,11053364965063481101,12976022604968730518,17502845640481463109,8133319637566707469,2371472080776042005,3899547004664637846,4255504421020931769,6969523492393990929,2174727545396602521,4836288110169141563,7269484771159175906,7722968773449164441,2827886178530]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_x_8 := toC16 s19_d_8
theorem s19_n_8 : 25 = s19_d_8.length := rfl
def s19_d_9 : List (List Nat) := [[w0,w1,w2,w74,w306]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_9 : LevelN true s19_T 9 s19_d_9 := levelStep_fast (nl := 25) (nx := s19_x_8) (decHints s19_P 34 [15767618031388710415,3528868494502704596,2191918180473442157,12886685363445299215,2191861023073497574]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 10 := lowSearch s19_B s19_l_9 (by decide +kernel)

def stop_T : Nat := 5922798877852194422
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13),(4,13,29),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446462603027742720,10,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
def stop_Z : List SliceD := [(18446462603027742720,10,[0,1,2,3,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[1,2,4,5,6,9,10,12,14,17,18,20,21,22,25,26,28,29,30,31,33,36,37,41,49,52,53,57,60,62],[0,3,7,8,11,13,15,16,19,23,24,27,32,34,35,38,39,40,42,43,44,45,46,47,48,50,51,54,55,56,58,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 17179869183 30 34 (ofL [17179869185,4398046511360,1125899906908160,288230376168488960,4294967296,1099511627840,281474976727040,72057594042122240,1073741824,274877906960,70368744181760,18014398510530560,268435456,68719476740,17592186045440,4503599627632640,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_0 : List (List Nat) := []
theorem stop_l_0 : LevelN true stop_T 0 stop_d_0 := LevelN_nil true stop_T 0
def stop_d_1 : List (List Nat) := []
theorem stop_l_1 : LevelN true stop_T 1 stop_d_1 := LevelN_nil true stop_T 1
def stop_d_2 : List (List Nat) := []
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := LevelN_nil true stop_T 2
def stop_d_3 : List (List Nat) := []
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := LevelN_nil true stop_T 3
def stop_d_4 : List (List Nat) := []
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := LevelN_nil true stop_T 4
def stop_d_5 : List (List Nat) := []
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := LevelN_nil true stop_T 5
def stop_d_6 : List (List Nat) := []
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := LevelN_nil true stop_T 6
def stop_d_7 : List (List Nat) := []
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := LevelN_nil true stop_T 7
def stop_d_8 : List (List Nat) := []
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := LevelN_nil true stop_T 8
def stop_d_9 : List (List Nat) := []
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := LevelN_nil true stop_T 9
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 0 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w74,w306,w635]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := stop_x_9) (decHints stop_P 2 [200672]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 5922798877852194422
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 31) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127344__k13

theorem PEqualNP.Outside.V_meta_127344__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5922798877852194422 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5922798877852194422 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127344__k13.upper, PEqualNP.Outside.V_meta_127344__k13.lower⟩
