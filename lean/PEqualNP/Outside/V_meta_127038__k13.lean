import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127038__k13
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
def rdSt (t : List (List Nat)) (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => tabG t (Nat.mod x (Nat.pow 2 b)) :: rdSt t b n (Nat.div x (Nat.pow 2 b))
def rdLv (t : List (List Nat)) (b : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => []
  | n + 1, x => rdSt t b (Nat.mod x 16) (Nat.div x 16) ::
      rdLv t b n (Nat.div (Nat.div x 16) (Nat.pow 2 (Nat.mul b (Nat.mod x 16))))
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

def WT : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xecececececececec,0x4c4c4c4c4c4c4c4c,0xc8c8c8c8c8c8c8c8,0x3232323232323232,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xeaeaeaeaeaeaeaea,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0x5454545454545454,0xc0c0c0c0c0c0c0c,0x3030303030303030,0x2222222222222222,0x4444444444444444,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xfef0fef0fef0fef0,0xffccffccffccffcc,0x3322332233223322,0xff00ff00ff00ff00,0xddccddccddccddcc,0xee00ee00ee00ee,0x5500550055005500,0xf0e0f0e0f0e0f0e,0xee00ee00ee00ee00,0xf0c0f0c0f0c0f0c,0x1100110011001100,0xd0c0d0c0d0c0d0c,0xffaaffaaffaaffaa,0xffeeffeeffeeffee,0x5544554455445544,0xbbaabbaabbaabbaa,0x3300330033003300,0xfff0fff0fff0fff0,0xf000f000f000f00,0x5550555055505550,0xfc00fc00fc00fc00,0xfc00fc00fc00fc,0xfeaafeaafeaafeaa,0x5554555455545554,0x300030003000300,0xfffcfffcfffcfffc,0xfac8fac8fac8fac8,0xfa00fa00fa00fa,0xfca8fca8fca8fca8,0xf0a0f0a0f0a0f0a,0xfaaafaaafaaafaaa,0xfff2fff2fff2fff2,0xfcccfcccfcccfccc,0xfeccfeccfeccfecc,0xfcecfcecfcecfcec,0xddd0ddd0ddd0ddd0,0xfff4fff4fff4fff4],[0xfaeafaeafaeafaea,0xbbb0bbb0bbb0bbb0,0xeeeceeeceeeceeec,0xfeecfeecfeecfeec,0xf44cf44cf44cf44c,0x444c444c444c444c,0xff00ff00ff00ff0,0xccc8ccc8ccc8ccc8,0xfcc8fcc8fcc8fcc8,0x332033203320332,0x3332333233323332,0xeeeaeeeaeeeaeeea,0xfeeafeeafeeafeea,0xf22af22af22af22a,0x222a222a222a222a,0xfaa8faa8faa8faa8,0xaaa8aaa8aaa8aaa8,0x554055405540554,0xf8f8f8f8f8f8f8f8,0xfff8fff8fff8fff8,0xf800f800f800f8,0xff88ff88ff88ff88,0xf080f080f080f08,0x1110111011101110,0xddd8ddd8ddd8ddd8,0xbbb8bbb8bbb8bbb8,0xfefefefefefefefe,0x3330333033303330,0xafaaafaaafaaafaa,0xf000f000f000f000,0xd000d000d000d00,0xf200f200f200f200,0xff22ff22ff22ff22,0xf000f000f000f0,0xaafaaafaaafaaafa,0xd000d000d000d0,0xf020f020f020f020,0xcfcccfcccfcccfcc,0xb000b000b000b00,0xf400f400f400f400,0xff44ff44ff44ff44,0xccfcccfcccfcccfc,0xb000b000b000b0,0xf040f040f040f040,0xfa00fa00fa00fa00,0xf0a0f0a0f0a0f0a0,0xf0c0f0c0f0c0f0c0,0xfffafffafffafffa,0x555a555a555a555a,0x333c333c333c333c,0x7770777077707770,0xfffefffefffefffe,0xfe00fe00fe00fe,0xf200f200f200f2,0xf020f020f020f02,0xf400f400f400f4,0xf040f040f040f04,0xff32ff32ff32ff32,0x32003200320032,0x504050405040504,0xaaa0aaa0aaa0aaa0,0xccfeccfeccfeccfe,0x54005400540054,0x302030203020302],[0xf3f2f3f2f3f2f3f2,0xcfcecfcecfcecfce,0xff54ff54ff54ff54,0xccc0ccc0ccc0ccc0,0xaafeaafeaafeaafe,0xf5f4f5f4f5f4f5f4,0xafaeafaeafaeafae,0xa000a000a000a,0xdddcdddcdddcdddc,0xc000c000c000c,0xbbbabbbabbbabbba,0xaa00aa00aa00aa,0xff0aff0aff0aff0a,0xf0faf0faf0faf0fa,0xcc00cc00cc00cc,0xff0cff0cff0cff0c,0xf0fcf0fcf0fcf0fc,0xfffefcfcfffefcfc,0xffffff32ffffff32,0xfafa0000fafa0000,0xff33fc30ff33fc30,0xfd31fc30fd31fc30,0xffff0000ffff0000,0xfffa0000fffa0000,0xfffa0000fffa,0xcd00cc00cd00cc,0xfc31fc30fc31fc30,0xff00fffaff00fffa,0xfffaff00fffaff00,0xfffbfc30fffbfc30,0x3333303033333030,0xfffacc00fffacc00,0x33fa000033fa,0xfefacc00fefacc00,0x33fa33fa33fa33fa,0x33fa000033fa0000,0xcccdcc00cccdcc00,0x333233fa333233fa,0xffffff00ffffff00,0x3031303030313030,0xffffcc00ffffcc00,0xdd00cc00dd00cc,0x5030600050306,0xccddcc00ccddcc00,0xffffc8c8ffffc8c8,0xff00c800ff00c8,0x505040405050404,0xfbfbfafafbfbfafa,0xff320000ff32,0xfffffffafffffffa,0xff00fa00ff00fa,0xfffafafafffafafa,0xfffcfcfcfffcfcfc,0xfafafffafafafffa,0xfafffafafafffafa,0xcd00c800cd00c8,0xff320000ff320000,0x303030203030302,0x3232ff323232ff32,0xfffffcfcfffffcfc,0xfdfdfcfcfdfdfcfc,0xfffdfcfcfffdfcfc,0xfcfffcfcfcfffcfc,0x5cc05cc05cc05cc],[0xfffffa00fffffa00,0xff000000ff0000,0xffccfcccffccfccc,0xfafa00fafafa00fa,0xfa02fa00fa02fa,0xfcfc0000fcfc,0xff00cc00ff00cc,0xfafa0000fafa,0xffff00ccffff00cc,0xfffa00c8fffa00c8,0xfafe00ccfafe00cc,0x5cd00cc05cd00cc,0xfffe00ccfffe00cc,0xff33ff32ff33ff32,0x5000000050000,0xfcfdfcfcfcfdfcfc,0xfbfafbfafbfafbfa,0xffffccccffffcccc,0xfffaccc8fffaccc8,0x333200003332,0xfdfcfdfcfdfcfdfc,0x505363605053636,0xff00ff32ff00ff32,0xfffafefafffafefa,0xfafafbfafafafbfa,0xfffa3332fffa3332,0xffff00faffff00fa,0xfe00cc00fe00cc,0xcdcdcccccdcdcccc,0xffffccc8ffffccc8,0xfffa00fafffa00fa,0xff33ff30ff33ff30,0xcfcfcccccfcfcccc,0xfcfcfc30fcfcfc30,0xfffeccccfffecccc,0xcccdcccccccdcccc,0xfffeffccfffeffcc,0x400cc000400cc,0xcdcccdcccdcccdcc,0x3737303037373030,0xffff3030ffff3030,0xfffff0f0fffff0f0,0x3333030233330302,0xf0fdf0f8f0fdf0f8,0xff32f030ff32f030,0xfff2f0f0fff2f0f0,0xcdcdcd00cdcdcd00,0xfff5fcf4fff5fcf4,0xffccf3c0ffccf3c0,0xffff0c0cffff0c0c,0xccfe0000ccfe,0xffffcc04ffffcc04,0xfffffcf4fffffcf4,0xfffff0fcfffff0fc,0xff33f030ff33f030,0xffff3332ffff3332,0x3232fafa3232fafa,0x3333333033333330,0xffccff00ffccff00,0xff30fc00ff30fc,0xccccfcfcccccfcfc,0xfcfcfcf0fcfcfcf0,0xfffacfcafffacfca,0xf0f0c0c0f0f0c0c],[0xfcccfcfcfcccfcfc,0xffa0fca0ffa0fca,0xfffff030fffff030,0x30ff30fc30ff30fc,0xf0f4f0fcf0f4f0fc,0xff00ffccff00ffcc,0xcccc0000cccc,0xff33ff00ff33ff00,0x33323f3a33323f3a,0xff32ff3aff32ff3a,0xffffff30ffffff30,0xffffcf00ffffcf00,0xcc00cc00cc00cc00,0xccffcc00ccffcc00,0xcccccc00cccccc00,0x3333330033333300,0xccc8cc00ccc8cc00,0x3332330033323300,0x3337303033373030,0x333330f0333330f0,0xfbfb3330fbfb3330,0xfffffcf0fffffcf0,0xccccccc0ccccccc0,0xfefeccccfefecccc,0xfefefcfcfefefcfc,0x3333323233333232,0xff05ff00ff05ff00,0xcfca0000cfca,0x505000005050000,0x3333333233333332,0xfffa3030fffa3030,0x303000003030,0xcfcacfcacfcacfca,0xfa33fa00fa33fa,0xcc05cc00cc05cc00,0x3301330033013300,0x55000000550000,0xffaafffaffaafffa,0xfffaffeafffaffea,0xccddccccccddcccc,0xffaffcacffaffcac,0xfffffff0fffffff0,0xfffaf0f0fffaf0f0,0xf0f0f0e0f0f0f0e,0xffaacc88ffaacc88,0xc0d0c0c0c0d0c0c,0xce00ce00ce00ce,0xc0c4c0c4c0c4c0c4,0xcfcecf0acfcecf0a,0xcf8acf8acf8acf8a,0xfffefffafffefffa,0x302030a0302030a,0x3333332233333322,0xfcf8fcf8fcf8fcf8,0x332233aa332233aa,0xcf00cc00cf00cc,0xf0f00000f0f0000,0xffeeccc0ffeeccc0,0x11333000113330,0x55dd00cc55dd00cc,0xfffaeeeafffaeeea,0xaaaafffaaaaafffa,0xff22ff32ff22ff32,0xfafaeaeafafaeaea],[0xfefefefafefefefa,0xf0f000c0f0f000c,0x2000a0002000a,0xb0a0b0a0b0a0b0a,0xff02ff0aff02ff0a,0x303030003030300,0x3331333033313330,0xfffe3330fffe3330,0xffeeff00ffeeff00,0xeeeeeaeaeeeeeaea,0xeeeeeeaaeeeeeeaa,0xf0f0f000f0f0f00,0xcccecccaccceccca,0x333b333a333b333a,0xffff0c04ffff0c04,0xffffffccffffffcc,0xc0f0c0c0c0f0c0c,0xffc8ffc8ffc8ffc8,0xffffffc8ffffffc8,0x3732373237323732,0xc8ffc8c8c8ffc8c8,0x3333000033330000,0xfffffafafffffafa,0xffff3232ffff3232,0xcd00cd00cd00cd00,0xff000000ff000000,0xff000000ff00,0x303000003030000,0xcd000000cd0000,0xff003200ff0032,0xcdcdc8c8cdcdc8c8,0xff323232ff323232,0x32ff323232ff3232,0xfcfefcfefcfefcfe,0xff050000ff050000,0x33000000330000,0x33003200330032,0xffcdffccffcdffcc,0xff00fc00ff00fc,0xffcc0000ffcc,0xff00fc00ff00fc00,0xff03ff00ff03ff00,0xffcfffccffcfffcc,0x500050005000500,0xff33fa32ff33fa32,0xc8fac8fac8fac8fa,0xffff3300ffff3300,0xfffffeccfffffecc,0x5ff04cc05ff04cc,0xff00cc00ff00cc00,0xffff0500ffff0500,0xffffcdccffffcdcc,0xfaffc8ccfaffc8cc,0x505cccc0505cccc,0xfafac8c8fafac8c8,0xfffffefefffffefe,0xfefe0000fefe,0xff00cd00ff00cd00,0x323200003232,0xfffc0000fffc,0xffff0300ffff0300,0xffffcfccffffcfcc,0xfa32fa00fa32fa,0xfafac8fafafac8fa],[0x330000003300,0xcc000000cc,0x3333003233330032,0xffcdccccffcdcccc,0x505fcfc0505fcfc,0x3300333233003332,0xfffffdfcfffffdfc,0xfafff8fcfafff8fc,0xccccffccccccffcc,0xff00fcfcff00fcfc,0xcccccfcccccccfcc,0x500fdfc0500fdfc,0xcdcdcdcccdcdcdcc,0xfdfdfdfcfdfdfdfc,0xcfcfcfcccfcfcfcc,0xccffccccccffcccc,0x3233323232333232,0xe0e0e0e0e0e0e0e,0xfe000000fe,0xfefefe00fefefe00,0xff04ff04ff04ff04,0xffffff04ffffff04,0xffff0404ffff0404,0xfffff4f4fffff4f4,0xfbfbc8c8fbfbc8c8,0xfbfbfb00fbfbfb00,0xf0fff0f0f0fff0f0,0xf3f3f0f0f3f3f0f0,0xffff0f02ffff0f02,0xf0f0a0a0f0f0a0a,0xf0f0f020f0f0f02,0xf0fdf0f0f0fdf0f0,0xffffccfeffffccfe,0xff05cc04ff05cc04,0xf0f00000f0f0,0xf0f0fcfcf0f0fcfc,0xfaccfe00faccfe,0xc0c00000c0c,0xcc04cc04cc04cc04,0xffff0f0cffff0f0c,0xf5f5f0f0f5f5f0f0,0xfcf4fcf4fcf4fcf4,0xfff5f0f0fff5f0f0,0xf0f3f0f0f0f3f0f0,0xf0f0f0c0f0f0f0c,0xf5fdf0fcf5fdf0fc,0xfff3fcf0fff3fcf0,0xff33cc00ff33cc00,0x33fe33fe33fe33fe,0xf0f0f0a0f0f0f0a,0xf0f5f0f0f0f5f0f0,0xff32fffaff32fffa,0x3200fa003200fa,0x3332fffa3332fffa,0x3333fff03333fff0,0xcccc0000cccc0000,0x505343405053434,0xf0fff0fcf0fff0fc,0xf000f030f000f030,0xf5f5f4f4f5f5f4f4,0xfafacacafafacaca,0x3535343435353434,0xfff0fc00fff0fc,0xffccffc0ffccffc0],[0xccccc0c0ccccc0c0,0xccfec0faccfec0fa,0x32323a3a32323a3a,0xff00f000ff00f000,0xff00f000ff00f0,0xfa0afa00fa0afa,0xff00ff0cff00ff0c,0xffffff0cffffff0c,0xfafa0c0cfafa0c0c,0xff0c0c00ff0c0c,0xfefafffafefafffa,0x32fa30fa32fa30fa,0xcc00cf00cc00cf00,0x3733353037333530,0x3333fafa3333fafa,0x404cccc0404cccc,0xfafaf0f0fafaf0f0,0xfafafa00fafafa00,0xfa000000fa,0x4cccc0004cccc,0x33fb30f033fb30f0,0xfbfa3300fbfa3300,0xf0000000f00,0x505fff00505fff0,0xfafa0f00fafa0f00,0x33ff30f033ff30f0,0xcc0ccc00cc0ccc,0x323232fa323232fa,0xccccccc8ccccccc8,0x505050005050500,0xccffccfcccffccfc,0xffff3330ffff3330,0xa0a00000a0a,0x3332030233320302,0xfe00cc00fe00cc00,0xcfcfcfcacfcfcfca,0xcfcfcfcecfcfcfce,0xf0f0f0fcf0f0f0fc,0xfcf0fcf0fcf0fcf0,0xfef0fcf0fef0fcf0,0xf0fef0fcf0fef0fc,0xfcf8fcf0fcf8fcf0,0xf0fdf0fcf0fdf0fc,0x333333cc333333cc,0xcacacacacacacaca,0x50505fa050505fa,0x3131313031313130,0x3535353035353530,0x3033303030333030,0xffffffaaffffffaa,0x55005000550050,0x50005000500050,0xf0f0c0c0f0f0c0c0,0xf0000000f0,0xf000c000f000c0,0xf000c000f000c,0xff55ff00ff55ff00,0xff55ff50ff55ff50,0xfd00fc00fd00fc,0xffff00fcffff00fc,0xffaa0000ffaa0000,0xffaa0000ffaa,0xf3f3f3a2f3f3f3a2,0xc5d0c0c0c5d0c0c],[0xf3f3c0c0f3f3c0c0,0xf3f3f3c0f3f3f3c0,0xffee0000ffee,0xdd00dc00dd00dc,0xccddccdcccddccdc,0x3323332233233322,0xfcfcfcf8fcfcfcf8,0x33ff33ee33ff33ee,0xf3f3f3f2f3f3f3f2,0xf0e00000f0e,0xffeef0e0ffeef0e0,0xf0f4f0f4f0f4f0f4,0xfffff0f4fffff0f4,0xffbbcc88ffbbcc88,0xffbbf0b0ffbbf0b0,0xff0fff0cff0fff0c,0xffbaffbaffbaffba,0xcfcfcf00cfcfcf00,0x333300cc333300cc,0xf3f3f3f0f3f3f3f0,0xccdcccdcccdcccdc,0xffffccdcffffccdc,0xffafcc8cffafcc8c,0xffaaffbaffaaffba,0xfcfcfcccfcfcfccc,0xf0f0ccc0f0f0ccc,0xccccccfcccccccfc,0xffffccfcffffccfc,0xf0f0f0e0f0f0f0e0,0xff00dc00ff00dc,0xaf008c00af008c,0xccccfff0ccccfff0,0x333300f0333300f0,0xcc88cc88cc88cc88,0xffeeffeaffeeffea,0x33333c3c33333c3c,0x33aa33aa33aa33aa,0x3333ff303333ff30,0xf0f0ffccf0f0ffcc,0xf0f00cc0f0f00cc,0xffffc0c0ffffc0c0,0xffaaff00ffaaff00,0xaa000000aa,0xff00aa00ff00aa,0xff30ff30ff30ff30,0xff31ff30ff31ff30,0xaaaafafaaaaafafa,0xfafafaeafafafaea,0xffff5050ffff5050,0xffffaaaaffffaaaa,0x5555000055550000,0xf0000000f0000,0x5555505055555050,0xf5f0f5f0f5f0f5f0,0xfff0ccc0fff0ccc0,0xfff00000fff0,0xfff0ffc0fff0ffc0,0xaafaaaeaaafaaaea,0xff50ff50ff50ff50,0xff00fff0ff00fff0,0xfffc3330fffc3330,0xfffebbbafffebbba,0x2888a0002888a,0xcccfcccccccfcccc],[0xfff0fcf0fff0fcf0,0x8888ccc88888ccc8,0x2222333222223332,0xfcfcf0f0fcfcf0f0,0xfffeaaaafffeaaaa,0xfffc0000fffc0000,0x3fffc0003fffc,0xfffffffcfffffffc,0x55fd00fc55fd00fc,0xddddccccddddcccc,0xabaaabaaabaaabaa,0xf3f0f3f0f3f0f3f0,0xffff5500ffff5500,0xffaafeaaffaafeaa,0xaaaaffaaaaaaffaa,0xff03fc00ff03fc,0xaaaaabaaaaaaabaa,0xff00fffcff00fffc,0x5500fdfc5500fdfc,0xaaaaaafaaaaaaafa,0xeafaeaeaeafaeaea,0xff000c00ff000c,0xcff0c0c0cff0c0c,0xbabababababababa,0xffccfffcffccfffc,0xffdcffdcffdcffdc,0xffffdcdcffffdcdc,0xafaf8c8cafaf8c8c,0xaabaaabaaabaaaba,0xaaaababaaaaababa,0xfafafaaafafafaaa,0xdcdcdcdcdcdcdcdc,0x33003000330030,0x202020a0202020a,0xffff0030ffff0030,0xaa8aaa8aaa8aaa8a,0xaaaaaa88aaaaaa88,0x8a8a8a8a8a8a8a8a,0xaaaa0a0aaaaa0a0a,0xf0f0f3c0f0f0f3c,0xff00ff30ff00ff30,0xaaaaaa8aaaaaaa8a,0xaa0aaa0aaa0aaa0a,0xfcf00cc0fcf00cc,0xe000a000e000a,0xccce888accce888a,0xeeeeaaaaeeeeaaaa,0x333000003330,0xfffcfff0fffcfff0,0xf303c000f303c,0xff33fc00ff33fc,0xaaaabbbaaaaabbba,0xffaaeeaaffaaeeaa,0xaaaabbaaaaaabbaa,0xa0a0b0a0a0a0b0a,0xafafaeaeafafaeae,0xafaaaeaaafaaaeaa,0xf00ff30cf00ff30c,0xa0a0f0a0a0a0f0a,0xe0e0e0a0e0e0e0a,0xcecece0acecece0a,0xaaaa8a8aaaaa8a8a,0xf00ff03cf00ff03c,0xfff0fffcfff0fffc],[0xffff000cffff000c,0xfffb0000fffb0000,0xfff5fff0fff5fff0,0xbbbb3330bbbb3330,0xfefef0f0fefef0f0,0xeeee0000eeee0000,0xbbbb0000bbbb0000,0xee00ea00ee00ea,0xbbbbb0b0bbbbb0b0,0x3333333a3333333a,0xeeeeeeeaeeeeeeea,0x3333333c3333333c,0x2222222a2222222a,0xff22ff2aff22ff2a,0x2222aaaa2222aaaa,0xf0f0f0faf0f0f0fa,0xff22ff20ff22ff20,0xf8f8f8faf8f8f8fa,0x1111333011113330,0x22222a2a22222a2a,0xffaafaaaffaafaaa,0xaaaaafaaaaaaafaa,0xbbbbbababbbbbaba,0x7733753077337530,0xc040c040c040c04,0xcfcf0000cfcf0000,0x303333003033330,0xfafaaaaafafaaaaa,0xfff0ff00fff0ff00,0xf0ff0f00f0ff0f0,0xefaaeeaaefaaeeaa,0x30cf33cc30cf33cc,0xbaaabbaabaaabbaa,0x222222aa222222aa,0xaaaaaa0aaaaaaa0a,0x33333000333330,0xffaaaaaaffaaaaaa,0xfff0f0f0fff0f0f0,0xffff0000ffff00,0x3c0f3c3c3c0f3c3c,0xccccc8c8ccccc8c8,0xccccfefeccccfefe,0xfafaf8f8fafaf8f8,0x30000000300,0xfffff8f8fffff8f8,0x3737370037373700,0xffff00feffff00fe,0xf0f0e0e0f0f0e0e,0xff00fe00ff00fe,0xfbfb0000fbfb0000,0x404040404040404,0xf0c00000f0c,0xf0f0fffcf0f0fffc,0xfefefafafefefafa,0xfe00fa00fe00fa,0xccfe00faccfe00fa,0xff05ff04ff05ff04,0xfafafefefafafefe,0xfa00fe00fa00fe,0xfff3fff0fff3fff0,0xc000f000c000f00,0xfb00fa00fb00fa,0xf030f000f030f00,0x33fb00fa33fb00fa],[0xc8c8cacac8c8caca,0xff05f000ff05f000,0xffff0004ffff0004,0xff05fa00ff05fa00,0x33fb000033fb0000,0x100330001003300,0xccffccfeccffccfe,0xcc00fe00cc00fe,0xd0d0c0c0d0d0c0c,0xf5f5f5f0f5f5f5f0,0x3000303030003030,0xc000c0c0c000c0c,0xfc000000fc,0xffffffeeffffffee,0x55004400550044,0xffbbffaaffbbffaa,0xffafffaaffafffaa,0xff33ff22ff33ff22,0xcccccc88cccccc88,0xffff0f0effff0f0e,0xf0e0f0e0f0e0f0e0,0xff00ee00ff00ee,0xffff0044ffff0044,0xffffff44ffffff44,0x44004400440044,0x3020f0a03020f0a,0xf0e0f0a0f0e0f0a,0xffeeffaaffeeffaa,0xcfce0f0acfce0f0a,0xf0f0f000f0f0f000,0xf0f5f0f4f0f5f0f4,0xff55ff44ff55ff44,0xf0a0f0e0f0a0f0e,0xf300f000f300f0,0xc000f000c000f0,0xf0b0f0a0f0b0f0a,0xcf00cc00cf00cc00,0xff0fff00ff0fff00,0xc000cc00c000cc,0xf0f0f0c0f0f0f0c0,0x5555555055555550,0xaaffaafaaaffaafa,0xfffdfffcfffdfffc,0xaaa8fffcaaa8fffc,0x3000000030000,0x5555545455555454,0xaaffa8fcaaffa8fc,0xff55ff54ff55ff54,0xf0f0fff0f0f0fff0,0xf0f0f3f0f0f0f3f0,0xaa00fe00aa00fe,0xc0f0c0c0c0f0c0c0,0xff5dff0cff5dff0c,0xfff3ccc0fff3ccc0,0xff00ae00ff00ae,0xff55ff04ff55ff04,0xfff3ffc0fff3ffc0,0xaeaeaeaeaeaeaeae,0xf3f3f300f3f3f300,0xffffeeeeffffeeee,0x5555444455554444,0x5555550055555500,0x30003000300030,0x5f5d0f0c5f5d0f0c],[0xffffffdcffffffdc,0xafafaf8cafafaf8c,0x5555554455555544,0xf5f5f5f4f5f5f5f4,0xaaaaaabaaaaaaaba,0x3000000030,0xa0a0f0e0a0a0f0e,0x5050ffdc5050ffdc,0xffffaaeeffffaaee,0x5555004455550044,0xf0f0a0e0f0f0a0e,0xf5f5f0f4f5f5f0f4,0xccccfffcccccfffc,0xf0f3f0c0f0f3f0c,0xaf00ae00af00ae,0xf000c000f000c00,0xf000f300f000f300,0xfaaafbaafaaafbaa,0xfcccffccfcccffcc,0xfffff300fffff300,0x5f0f5d0c5f0f5d0c,0xa0f080c0a0f080c,0x3f0f3f0c3f0f3f0c,0xf0fff0c0f0fff0c,0xbbbbbbaabbbbbbaa,0xaaffaaeeaaffaaee,0xa0f0a0e0a0f0a0e,0xfaaafabafaaafaba,0x50ff50dc50ff50dc,0xffccfc00ffccfc,0xf0fcfcc0f0fcfcc,0xaeaaafaaaeaaafaa,0xaaeaaafaaaeaaafa,0xffffccc0ffffccc0,0xbbbbaaaabbbbaaaa,0x1111000011110000,0x3333222233332222,0x7775333077753330,0xfffffff4fffffff4,0xbbbbbbb0bbbbbbb0,0xdddddddcdddddddc,0xc0000000c,0xaaaaaaa0aaaaaaa0,0xa0000000a,0x2222222022222220,0xbbbbbbbabbbbbbba,0x1111111011111110,0x8888888a8888888a,0xaaaa0000aaaa0000,0xaaaa0000aaaa,0x4444fff44444fff4,0xffff4444ffff4444,0x33333f3033333f30,0xff0cfc00ff0cfc,0xbb00ba00bb00ba,0xff11ff10ff11ff10,0xeeaaefaaeeaaefaa,0xfcf0fff0fcf0fff0,0xafafafaaafafafaa,0xaaaaa0a0aaaaa0a0,0xf0f00000f0f00000,0x2233223222332232,0xfcf0fcfcfcf0fcfc,0x44ff44f444ff44f4],[0x3000330030003300,0x3303330033033300,0x333333f0333333f0,0xf0f0fcc0f0f0fcc,0xb0b0b0a0b0b0b0a,0xf1f1f1f0f1f1f1f0,0xeaeaeafaeaeaeafa,0x7373735073737350,0x3333f3f03333f3f0,0xaaaaaa00aaaaaa00,0x2323232223232322,0xcf00cf00cf00cf00,0x4f4f4f444f4f4f44,0xbaaabababaaababa,0xfafefafefafefafe,0x4000400040004,0xffaeffaeffaeffae,0xff330000ff330000,0xffaaffeeffaaffee,0xaaaafefeaaaafefe,0xffffaeaeffffaeae,0x5555040455550404,0xaaaaffeeaaaaffee,0x3333cccc3333cccc,0x1111101011111010,0xcc00cc0ccc00cc0c,0x1111110011111100,0xc0c0c0f0c0c0c0f0,0xc0c0c0ccc0c0c0cc,0xf3f30000f3f30000,0xc0c0ccccc0c0cccc,0xcc00cccccc00cccc,0xffffffff00000000]]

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
def s0_d_2 : List (List Nat) := rdLv WT 10 1 0x4002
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
def s1_d_2 : List (List Nat) := rdLv WT 10 1 0x2004003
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
def s2_d_2 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 434041037028460038
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (15,3,[0,1],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(15,3,[0,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 63 2 6 65 4095 s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_d_3 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxHeartbeats 0 in
theorem s3_n_3 : 1 = s3_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 2170205185142300190
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (85,3,[1,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(85,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 15 4 4 4369 65535 s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_d_3 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 5 0 0 0x0) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxHeartbeats 0 in
theorem s4_n_3 : 1 = s4_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 1880844493789993498
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (51,3,[0,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(51,3,[0,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 3 5 1057 32767 s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_d_3 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 1736164148113840152
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 65 4095 s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_d_2 : List (List Nat) := rdLv WT 10 15 0x5013300801048c0200411300801040c0203c0130040e034c020000c30080b000c020000a300809000c0102000301c01000c0600400301401000c02010033
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxHeartbeats 0 in
theorem s6_n_2 : 15 = s6_d_2.length := by decide +kernel
def s6_d_3 : List (List Nat) := rdLv WT 10 12 0x801000144008010001340680200400400801064004008010000e4008010000d4060020040040080100017400801000164008010001540080400400400801000034
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 15) (nx := s6_x_2) (rdH 0 1 4 18 0 0 0x775567aaaaa1d) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxHeartbeats 0 in
theorem s6_n_3 : 12 = s6_d_3.length := by decide +kernel
def s6_d_4 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 12) (nx := s6_x_3) (rdH 0 1 4 12 0 0 0x555555) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxHeartbeats 0 in
theorem s6_n_4 : 1 = s6_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 85006740066533678
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (255,3,[0,1,2],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (1285,3,[1,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (771,3,[0,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(255,3,[0,1,2],false),(1285,3,[1,3],false),(771,3,[0,3],false)]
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
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5,8],[0,4,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 2047 5 11 17600780175361 36028797018963967 s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_d_2 : List (List Nat) := rdLv WT 10 1 0x1c06c043
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 3 2 1 0 0 0 0x0) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
set_option maxHeartbeats 0 in
theorem s7_n_2 : 1 = s7_d_2.length := by decide +kernel
def s7_d_3 : List (List Nat) := rdLv WT 10 11 0x780100026400801094204078040042240781b0100140701e01024407002010204070020102340780100022400801084204078020101f4078020101d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 1) (nx := s7_x_2) (rdH 3 2 1 4 0 0 0x733) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxHeartbeats 0 in
theorem s7_n_3 : 11 = s7_d_3.length := by decide +kernel
def s7_d_4 : List (List Nat) := rdLv WT 10 16 0x78020042a00141e0040009101c0780100024507802004000a541e0081f004005078020040007541e00804004255078020100108142807802010015078020102300541c0780201101e008010002050a01e0080100141c07802010005078020100108542707802010015
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 11) (nx := s7_x_3) (rdH 3 2 4 51 0 0 0x4db907874f1eaf590729e6b104cb52f34b0d68cd) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxHeartbeats 0 in
theorem s7_n_4 : 16 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := rdLv WT 10 9 0x1e008010002d50b01e0080100141e008010002b50701e0080100141e0080100021509c1e0080100141e0080105501e0080400501e00804004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 16) (nx := s7_x_4) (rdH 3 2 4 221 0 0 0x58c4c5a62c62605830026016098c0131ac6ac5013061347d62f9972c60f05a6366b182c8fcc18161c04c000b26b02a804130594613412b0262d3) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxHeartbeats 0 in
theorem s7_n_5 : 9 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := rdLv WT 10 1 0x7802004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 9) (nx := s7_x_5) (rdH 3 2 4 26 0 0 0x24913242d34ab) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxHeartbeats 0 in
theorem s7_n_6 : 1 = s7_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 120473128306213292
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (255,3,[0,1,2],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (1285,3,[1,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(255,3,[0,1,2],false),(1285,3,[1,3],false),(13107,5,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(1,0,2)]),(2,[(1,1,2)]),(2,[(2,2,0)]),(2,[(2,2,1)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7,8],[0,1,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 7 7 2047 5 11 17600780175361 36028797018963967 s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_d_2 : List (List Nat) := rdLv WT 10 2 0x682e0c0c1a0bc2e3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 7 3 1 1 0 0 0xb) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxHeartbeats 0 in
theorem s8_n_2 : 2 = s8_d_2.length := by decide +kernel
def s8_d_3 : List (List Nat) := rdLv WT 10 8 0x1e068010b9002000330c101e068020c901e0c41a00902c068000c102c0682f00101e0682e30b01e0682e4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (rdH 7 3 1 7 0 0 0xf728b) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxHeartbeats 0 in
theorem s8_n_3 : 8 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := rdLv WT 10 7 0x1e008010b902c078020042e50781a008000cd41e068020003050d01e0680200141e0682f0080050b01e068004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 8) (nx := s8_x_3) (rdH 7 3 3 36 0 0 0x79072f78d7d32f34b9699164d540b) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxHeartbeats 0 in
theorem s8_n_4 : 7 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := rdLv WT 10 5 0x7802004000b542c078020040050781a008004078020040008542707802004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 7) (nx := s8_x_4) (rdH 7 3 3 118 0 0 0x2c3005869b30c058185c69c6983971a800aa1169800002c3002d356196180b6d36d31606059b) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxHeartbeats 0 in
theorem s8_n_5 : 5 = s8_d_5.length := by decide +kernel
def s8_d_6 : List (List Nat) := rdLv WT 10 1 0x7802004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 5) (nx := s8_x_5) (rdH 7 3 3 26 0 0 0x496014c902c4cb) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxHeartbeats 0 in
theorem s8_n_6 : 1 = s8_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 78814196088176920
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (4369,3,[2,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3855,5,[0,1,3],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (255,5,[0,1,2],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
def s9_Z : List SliceD := [(4369,3,[2,3],false),(3855,5,[0,1,3],false),(255,5,[0,1,2],false)]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,1)]),(1,[(0,0,1),(1,0,1)]),(1,[(0,0,2)]),(1,[(0,1,2)]),(1,[(1,0,1)]),(1,[(1,0,1),(0,0,1)]),(1,[(1,0,2)]),(1,[(1,1,2)]),(1,[(2,0,1)]),(1,[(2,0,2)]),(1,[(2,0,2),(2,2,0)]),(1,[(2,1,0)]),(1,[(2,1,2)]),(1,[(2,1,2),(2,2,1)]),(1,[(2,2,0)]),(1,[(2,2,0),(2,0,2)]),(1,[(2,2,1)]),(1,[(2,2,1),(2,1,2)]),(2,[]),(2,[(0,0,1)]),(2,[(0,0,1),(1,0,1)]),(2,[(0,0,2)]),(2,[(0,1,2)]),(2,[(1,0,1)]),(2,[(1,0,1),(0,0,1)]),(2,[(1,0,2)]),(2,[(1,1,2)]),(2,[(2,0,1)]),(2,[(2,0,2)]),(2,[(2,0,2),(2,2,0)]),(2,[(2,1,0)]),(2,[(2,1,2)]),(2,[(2,1,2),(2,2,1)]),(2,[(2,2,0)]),(2,[(2,2,0),(2,0,2)]),(2,[(2,2,1)]),(2,[(2,2,1),(2,1,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,8],[0,1,2,5,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 39 39 8191 3 13 67117057 549755813887 s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_d_2 : List (List Nat) := rdLv WT 10 32 0xb03b0c8c2c0045130b03b140c2c13c0130044e118c2c0ec4e30b04d004c2c1300130b03b12cc2c0e44a30b000124c2c1200030b03911cc001144630b039114c2c1100030b043000c2c0e44230ec41000c3f1000130fc31004c3f0ec0030fc39004c390f80130e83d000c3a0f00030e83b000c3a0e4013010380c0c2c0dc043010240d8c2c0d4043
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 39 6 1 0 0 0 0x0) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
set_option maxHeartbeats 0 in
theorem s9_n_2 : 32 = s9_d_2.length := by decide +kernel
def s9_d_3_0 : List (List Nat) := rdLv WT 10 48 0x7807194004078070042e4070070002d40b01c01c0041743e00400409c020f8014078180f8014180020004a40e8640040041803d008004180180046340e86006001418002004624180020005b4180180046140b060060014078050004a40e85f0040040783c01400409c050045e40e8270140140e85d004004078050045c4078050005b409c050042d40b027014014078020004a4078020043240b01c1680040b0280680040b0271680140783700804409c020103040781a0103840b0270680440b0280600140783500804407002010364078180102440b01c06004407802164004078021600140780200c574078020105640b0550080440780201054414c1e0080440b01e148044
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3_0 : LevelN true s9_T 3 s9_d_3_0 := levelStep_fast (nl := 32) (nx := s9_x_2) (rdH 39 6 5 29 0 0 0x9f93a1b93a501a8c16a3171f5058387a8) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_d_3_1 : List (List Nat) := rdLv WT 10 48 0xb05d1080041bc1e0084240786e0043240b01c0084b40b0010a40e4078010c8244078021405b4008010c83040bc020043240b01e0684b40b01a000294004000903040b01c0001240b0010841240786d0004a40b0270084240b000074144004000e03040b037004004078001283840780211c2e4008001283641b0020004a40b01e060424004000903640b0350040040b0000ac0c40b0180041d40b0270040c4004000e036417401104004070021040040781a1040041a0020043240fc6b0040041a0400080141a01a0006a40fc680680041a0021a40041a0020042e41a01a0006140b068068004078070043240fc670040040783101c014070070006640fc1c01c0040fc5d004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3_1 : LevelN true s9_T 3 s9_d_3_1 := levelStep_fast (nl := 32) (nx := s9_x_2) (rdH 39 6 5 27 9 0 0x14018f82c2e1ea305838abb3a2bafa5) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_d_3_2 : List (List Nat) := rdLv WT 10 10 0xb05d0043240b05d004504078020007140b05d0044e40b05d12c0140d01e0084b40b05d0004a40b05d11c004078020047040b05d000454
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3_2 : LevelN true s9_T 3 s9_d_3_2 := levelStep_fast (nl := 32) (nx := s9_x_2) (rdH 39 6 5 17 16 0 0xaaaa9555) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_d_3 : List (List Nat) := (s9_d_3_0 ++ s9_d_3_1 ++ s9_d_3_2)
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := (LevelN_append (LevelN_append s9_l_3_0 s9_l_3_1) s9_l_3_2)
def s9_x_3 := toC16 s9_d_3
set_option maxHeartbeats 0 in
theorem s9_n_3 : 106 = s9_d_3.length := by decide +kernel
def s9_d_4_0 : List (List Nat) := rdLv WT 10 48 0x1e0145f00400509c1e01401407802004001d543a0780200400507805004000b542c0780500400509c1e0140200541e00801000575078020040008942c0a0020040050a01e008000754280780200429507802004001d1473078020040050b01e1680100141e168020000c50785a0080104941e008040002450b01c0080400141c0785a0080050701e008040a541e008040003050d01e0080400142c0781a0100050a01e0680200141e0680201012507802010010e142c09c0201001509c1e16802005427078020101d509c1e0680201141e008040043651bc1e0080400542c078180100150a01e0600200541c07818008045078180080403141e0080000c5b507802004030b941e008010007250b01e0080400d41e008010005650b055008010014550780201101e0080100054514c1e0080100142c0785200400507852008044
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4_0 : LevelN true s9_T 4 s9_d_4_0 := levelStep_fast (nl := 106) (nx := s9_x_3) (rdH 39 6 7 139 0 0 0x90194c5095e5f80694680cb751a85e0592e338a5193e4782789f0188ea3407f04b80c6f05a03b88f018dea341545703380c4705a5500617a17a1b40303c1f01c2702c1f01903da6802e0181e5180ea3b40) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4_1 : List (List Nat) := rdLv WT 10 48 0x270080100036507818004000e142c09c18004005078020042e05941e00801104005078020001609142c0700200016507802000160c1434078020001650b01e06800059468008010007851a002004001a943f1a0020040051a0021ac010014680680200101e008010007851a0020040018542c1a0020040051a01e0680200141e01c0100066507807004001dd43f078070040050780719c0100141c0780700101e008010007750fc1e0080100141e01c010002d50b01e01c0100141c07807008005078020005b05541e0083e00400507802004150e142c09c0200415507802004150d946f078020041550b01e0600105546000801000765180020040018d43a1800200400518002190010014600600200501e00801000765180020040018542c180020040051801e0600200541e014010005e507805004001d543a07805004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4_1 : LevelN true s9_T 4 s9_d_4_1 := levelStep_fast (nl := 106) (nx := s9_x_3) (rdH 39 6 7 144 31 0 0x85c803059c75dca76077fc159c1f96dddf39ef7bae901c0ca81bf00d02db74060b565cbfb4ec7a4066b2284a75bc034a359d01a8d51731caf455d4f12dc1b941d2f23e9fa49d20375a810f00d02d01a0e0b539c679ee8df) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4_2 : List (List Nat) := rdLv WT 10 48 0x781a008000a541c008010003050781a0040009142c0701a0040050b01e0040004941c078020001250780200421049482078020040050780220401001427078020004a50b027004000e142c09c020042e50b027008011f142c008010001d5078020001d05141e2000200400507802004001fd41e008010007e50783700801001427008010003050781a004000e142c09c1a004005078021f40100146f07801000385078020004a41bc1e0080012941e008010004a51bc1e0084700146f078020042e51bc02004000d941e060020004a50b018004000d942c078180042e50b01e060011f141e008010007b5078350080100141c00801000365078180040009142c070180040050b01e0040003141e008000ac0c507802004001e94790780200400509c18008010d9427078180043850b0270600140781800801075427078020040c5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4_2 : LevelN true s9_T 4 s9_d_4_2 := levelStep_fast (nl := 106) (nx := s9_x_3) (rdH 39 6 7 136 67 0 0x40305d4e40182d4f80e9751a035190194e53cce82c51a039fe2705a2bcaf00e6f05a8c879dc7f23b80349723c6f85e677da5740657cbe8b91a0385e5731954602d01c6ea3058bf1f8ae44f093e3388e038be1f51a2bc578060b0182c06a301a8c06a3059460b22719e1f23d00c1680d46) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4_3 : List (List Nat) := rdLv WT 10 37 0x1e00801228005078020005b22542c078020043250b01e008011414340780220c0050b01e0080113942c0780212c015078022200100141e008010b88750b01e0080012942c0780211c0051bc1e008011f142c078020004550b01e0084200141e008012180050701e008010c942c070010002450b01c0080016d42c0700220c0050b002004000a541e008010a40e5078850080100141e008012100050d01e00400091434078020005b5078020043240d01e008010c941e008010003250d01e00801141434008010003050781a008010c942c068010003050b01e0680016d42c0781a20c0050701a008000c141c0781a0002450b01c068004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4_3 : LevelN true s9_T 4 s9_d_4_3 := levelStep_fast (nl := 106) (nx := s9_x_3) (rdH 39 6 7 96 86 0 0xcaf3de7eb67964ea6e7adc0329cc787acbe37ba80da1e47b5d058a36af01dbe0b4065394f53c4ed701a6e6767ac740694f539eec72a8c05a0182c060b01a8c06a301a8c165182cabc97a7c9f) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4 : List (List Nat) := (s9_d_4_0 ++ s9_d_4_1 ++ s9_d_4_2 ++ s9_d_4_3)
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := (LevelN_append (LevelN_append (LevelN_append s9_l_4_0 s9_l_4_1) s9_l_4_2) s9_l_4_3)
def s9_x_4 := toC16 s9_d_4
set_option maxHeartbeats 0 in
theorem s9_n_4 : 181 = s9_d_4.length := by decide +kernel
def s9_d_5_0 : List (List Nat) := rdLv WT 10 48 0x788d0080100141e0080100038509c1e008010003861bc27078020040060b0270080100141e008010001d509c1e008010001d60a0270780200400609c1e0680200400609c1e0080103548c0780200400507802004000d941e06002004000d986f078020040051bc1e060020040060b01e0600100141c078180080100181e008010000c507818008010000c60785a06002004006078180080122d4270781800801509c1e060020040060b01e008010001660701e0080005941e068020001651a0020040041a01e0080100141e01c0100101e01c020040050b01e0080100015609c1e0080105541e06002004155180020040041801e0080100141e0140100101e014020040050b01e008040040060a01e0080100141e168020040050701e0080400141e0680201000509c1e0080400541e060020100150b01e00801000036078020100341541e0080100141e14802004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5_0 : LevelN true s9_T 5 s9_d_5_0 := levelStep_fast (nl := 181) (nx := s9_x_4) (rdH 39 6 8 1050 0 0 0x5196c860b36c000000cf33df21af740e2bc1601a8c86f1cffd00ca30190de3c2f63e0b019460305aff78e434071b0580c0b01946816430580705c9b90deba406518c5c86bbcff8a775a01bac830f00019ffa0b12f009784b80351812f01c0d48baa8d05a17e09f08f00c0b10c0035d80d4600c860032182c860b10c00000316cd7db6bfcfb88721b97058060b33740302c06db72ee1d93a8c06059cb96d21aa22e406a0cf787f51adb5ee80d0605a8c065180c946db00db6d3da390f480c62edb5de059e70eeb3722eaa341687381bc0619ca6a00ca63070032a8c00838041c17c0182c08380cd6519b60006430188c060b0006a3059460b2a36da0b2182c5b64310de227c035182c8654682d0033595facf56e923701a8d3b82d1380cabf81a006ab01946048e87c01a9ad0051e9bc06130181605500800000691b82cb03002002a84000000caa349ac200000194d0f79ff3ce8b380d4669c1655c064f7bad0035580ca3017729e00d4a6801bf33e030980c0b02a800040003459c165758000115400200006551a4a60010000c6688b80d464dc1643c33c778c707f14e1dc1f80688b82d96a02fd0030de5518cd039d013e801919ecb546006a3050006cb033806a33401a0b00305808f40018cc00c87f65aa300351828003658806a33401a0b003058280031980309a40fd01701a8c1782c07acc86c000270007000680b82d56800080655184d00004) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_1 : List (List Nat) := rdLv WT 10 31 0x78020040016d42c078020040016d82c07802004002258340b01e0080100182c078020048300181e008010002e50b01e008010002e60b01e008010008761bc2c078020040060b01e008010007c6078900080100141e008010002450701e008010002460d01c078020040060b01c0080100141e008010002950701e008010002960a01c078020040060701e0080004d48f0780200400507802004000c141e06802004000c1834078020040050d01e068020040060b01e0680100141e068020008e50701e0680200141c0781a0080100181e008010001250781a008010001260785a06802004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5_1 : LevelN true s9_T 5 s9_d_5_1 := levelStep_fast (nl := 181) (nx := s9_x_4) (rdH 39 6 8 499 136 0 0x12b24d0b85701816019460325ce714740693b3f39e8fca70182ca3059cd01896e31ce164b9cf61d4560368bc9f49a8c0b51aa3641ae709e0302c0328c28e80c86e7d0759dcfc276fe03059460b2da0310db62dbcc86ae7ea788c06c1f6ee83518165519cc960b38c000000d0b46f25b575ae3dc1601a8c973bc06518dbd0192e77d2791e0b019460305c779de4b95a030580c0b019468164b05a40651921c9719c03a1e4dc96d3d678ef81a23f80703200019b7a0b012709386f80351801bac9380302c4b000d86035180325800c960b2582c4b000000c7347771be758e35c972fc160182c06058fdd01b8e5fcaf92ea30181697e73496a4d511720357e33d46b8e37a4d01816a30194603251b8d203243b8e3381601b8debc5f21eadc6394671800192c062b0182c001a8c165182ca8dc682c960b17192c45f915c73806a30592ca8d05a0066b48803358033f75460003fc1fe16e00c16006531fe) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5 : List (List Nat) := (s9_d_5_0 ++ s9_d_5_1)
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := (LevelN_append s9_l_5_0 s9_l_5_1)
def s9_x_5 := toC16 s9_d_5
set_option maxHeartbeats 0 in
theorem s9_n_5 : 79 = s9_d_5.length := by decide +kernel
def s9_d_6 : List (List Nat) := rdLv WT 10 13 0x2c07802004005078020040023941c07802004005078020040004d41e06802004005078020040022d42707802004005078020040003541e06002004005078020040005941e00801000155078020100100141e00801000035
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 79) (nx := s9_x_5) (rdH 39 6 7 736 0 0 0x16051800b52e3a03440e5186dc0b528ba0342be51841c0b31c8f15c1f051801af000000d460182c200000350592dc74164b080a3019460192de734ecf9413d00d460328c03258ff17e07e0180584030580000006a308030580000d46e35551b8c20580371a501802c0605806e327e50474030580c0b0b703700c28c000351800df0003518060b0800000d4164345d0590c251a827a01a8c06518064320305180ca300c869b8d733c21c178060160004030580001a8c200c160000351b6d5546db081600db64a08e8060b0181601b6d280c0160302c0fe09c0381935840800000ca30500302c14000375929800408000ca30500302c14000365919a8c200c161010200810002e00d564260000080351840182c200) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxHeartbeats 0 in
theorem s9_n_6 : 13 = s9_d_6.length := by decide +kernel
def s9_d_7 : List (List Nat) := rdLv WT 10 1 0x7802004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 13) (nx := s9_x_6) (rdH 39 6 4 24 0 0 0xa305a2a8ca0b2a8ca0b55) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
set_option maxHeartbeats 0 in
theorem s9_n_7 : 1 = s9_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 285641095054282
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (255,3,[1,0,2],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (286331153,4,[3,4,2],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (84215045,4,[3,4,1],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (3342387,4,[0,4,2],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (983055,4,[0,1,4],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SliceProp true s10_R s10_T (5570645,5,[1,2,4],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_9 : SliceProp true s10_R s10_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_10 : SliceProp true s10_R s10_T (252645135,7,[0,3,1,4],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_11 : SliceProp true s10_R s10_T (16711935,7,[1,0,2,4],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_12 : SliceProp true s10_R s10_T (1431655765,8,[1,2,3,4],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(43690,3,[3,2,1],true),(3855,3,[0,3,1],false),(255,3,[1,0,2],false),(286331153,4,[3,4,2],false),(84215045,4,[3,4,1],false),(50529027,4,[0,3,4],false),(3342387,4,[0,4,2],false),(983055,4,[0,1,4],false),(5570645,5,[1,2,4],false),(21845,5,[1,2,3],false),(252645135,7,[0,3,1,4],false),(16711935,7,[1,0,2,4],false),(1431655765,8,[1,2,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_12
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(1,0,2)]),(3,[(1,0,2),(1,1,2)]),(3,[(1,1,2)]),(3,[(2,0,2)]),(3,[(2,1,2)]),(4,[]),(4,[(1,0,2)]),(4,[(1,0,2),(1,1,2)]),(4,[(1,1,2)]),(4,[(2,0,2)]),(4,[(2,0,2),(2,1,2)]),(4,[(2,1,2)]),(4,[(2,1,2),(2,0,2)]),(5,[]),(5,[(1,0,1)]),(5,[(2,0,1)]),(5,[(2,1,0)]),(6,[]),(6,[(1,0,2)]),(6,[(1,0,2),(1,1,2)]),(6,[(1,1,2)]),(6,[(1,1,2),(1,0,2)]),(6,[(2,0,2)]),(6,[(2,0,2),(2,1,2)]),(6,[(2,1,2)]),(7,[]),(7,[(0,1,2)]),(7,[(1,0,1)]),(7,[(2,1,0)]),(7,[(2,2,1)]),(8,[]),(8,[(0,0,1)]),(8,[(0,0,2)]),(8,[(0,1,2)]),(8,[(1,0,1)]),(8,[(1,0,2)]),(8,[(1,1,2)]),(8,[(2,0,1)]),(8,[(2,0,2)]),(8,[(2,1,0)]),(8,[(2,1,2)]),(8,[(2,2,0)]),(8,[(2,2,0),(2,0,2)]),(8,[(2,2,1)]),(9,[]),(9,[(0,0,1)]),(9,[(0,0,2)]),(9,[(1,0,1)]),(9,[(1,0,2)]),(9,[(1,1,2)]),(9,[(2,0,1)]),(9,[(2,0,2)]),(9,[(2,0,2),(2,2,0)]),(9,[(2,1,0)]),(9,[(2,1,2)]),(9,[(2,1,2),(2,2,1)]),(9,[(2,2,0)]),(9,[(2,2,0),(2,0,2)]),(9,[(2,2,1)]),(9,[(2,2,1),(2,1,2)]),(10,[]),(10,[(1,0,1)]),(10,[(1,0,1),(0,3,4)]),(10,[(1,0,1),(1,0,2)]),(10,[(1,0,1),(1,0,3)]),(10,[(1,0,1),(1,1,3)]),(10,[(1,0,1),(1,2,3)]),(10,[(1,0,1),(1,2,4)]),(10,[(1,0,1),(1,3,4)]),(10,[(1,0,1),(2,3,0)]),(10,[(1,0,1),(2,3,2)]),(10,[(1,0,1),(2,3,4)]),(10,[(1,0,1),(2,4,2)]),(10,[(1,0,1),(2,4,3)]),(10,[(1,0,2)]),(10,[(1,0,2),(1,0,1)]),(10,[(1,0,2),(1,0,3)]),(10,[(1,0,2),(1,2,3)]),(10,[(1,0,3)]),(10,[(1,0,3),(1,0,2)]),(10,[(1,1,2)]),(10,[(1,1,2),(1,1,3)]),(10,[(1,1,2),(1,2,3)]),(10,[(1,1,2),(2,0,1)]),(10,[(1,1,3)]),(10,[(1,1,3),(0,2,4)]),(10,[(1,1,3),(1,0,1)]),(10,[(1,1,3),(1,1,2)]),(10,[(1,1,3),(1,2,3)]),(10,[(1,1,3),(2,3,2)]),(10,[(1,1,3),(2,4,2)]),(10,[(1,2,3)]),(10,[(1,2,3),(1,0,1)]),(10,[(1,2,3),(1,0,2)]),(10,[(1,2,3),(1,1,2)]),(10,[(1,2,3),(1,1,3)]),(10,[(1,2,3),(2,0,1)]),(10,[(1,2,3),(2,3,1)]),(10,[(2,0,1)]),(10,[(2,0,1),(1,1,2)]),(10,[(2,0,1),(1,2,3)]),(10,[(2,0,1),(2,3,2)]),(10,[(2,3,0)]),(10,[(2,3,0),(1,0,1)]),(10,[(2,3,1)]),(10,[(2,3,1),(1,2,3)]),(10,[(2,3,2)]),(10,[(2,3,2),(1,0,1)]),(10,[(2,3,2),(1,1,3)]),(10,[(2,3,2),(2,0,1)]),(11,[]),(11,[(1,0,2)]),(11,[(1,0,2),(1,0,3)]),(11,[(1,0,2),(1,1,2)]),(11,[(1,0,2),(1,2,3)]),(11,[(1,0,3)]),(11,[(1,0,3),(1,0,2)]),(11,[(1,0,3),(1,1,2)]),(11,[(1,1,2)]),(11,[(1,1,2),(0,3,4)]),(11,[(1,1,2),(1,0,2)]),(11,[(1,1,2),(1,0,3)]),(11,[(1,1,2),(1,0,4)]),(11,[(1,1,2),(1,2,3)]),(11,[(1,1,2),(1,3,4)]),(11,[(1,1,2),(2,3,0)]),(11,[(1,1,2),(2,3,4)]),(11,[(1,1,2),(2,4,0)]),(11,[(1,1,2),(2,4,3)]),(11,[(1,2,3)]),(11,[(1,2,3),(0,0,4)]),(11,[(1,2,3),(1,0,2)]),(11,[(1,2,3),(1,1,2)]),(11,[(1,2,3),(2,4,0)]),(11,[(2,3,0)]),(11,[(2,3,0),(1,1,2)]),(11,[(2,3,2)]),(12,[]),(12,[(1,0,1)]),(12,[(1,0,1),(1,0,2)]),(12,[(1,0,1),(1,0,3)]),(12,[(1,0,1),(1,1,2)]),(12,[(1,0,1),(1,1,3)]),(12,[(1,0,1),(1,2,3)]),(12,[(1,0,1),(1,2,4)]),(12,[(1,0,1),(1,3,4)]),(12,[(1,0,1),(2,1,2)]),(12,[(1,0,1),(2,4,2)]),(12,[(1,0,1),(2,4,3)]),(12,[(1,0,2)]),(12,[(1,0,2),(1,0,1)]),(12,[(1,0,2),(1,0,3)]),(12,[(1,0,2),(1,1,3)]),(12,[(1,0,2),(1,1,4)]),(12,[(1,0,2),(1,2,3)]),(12,[(1,0,2),(1,3,4)]),(12,[(1,0,2),(2,1,2)]),(12,[(1,0,2),(2,4,1)]),(12,[(1,0,3)]),(12,[(1,0,3),(1,0,1)]),(12,[(1,0,3),(1,0,2)]),(12,[(1,0,3),(1,1,2)]),(12,[(1,0,3),(1,1,4)]),(12,[(1,0,3),(1,2,3)]),(12,[(1,0,3),(1,2,4)]),(12,[(1,0,3),(2,0,1)]),(12,[(1,0,3),(2,0,2)]),(12,[(1,0,3),(2,1,2)]),(12,[(1,0,3),(2,4,1)]),(12,[(1,0,3),(2,4,2)]),(12,[(1,1,2)]),(12,[(1,1,2),(1,0,1)]),(12,[(1,1,2),(1,0,3)]),(12,[(1,1,2),(1,0,4)]),(12,[(1,1,2),(1,1,3)]),(12,[(1,1,2),(1,2,3)]),(12,[(1,1,2),(1,3,4)]),(12,[(1,1,2),(2,0,2)]),(12,[(1,1,2),(2,0,3)]),(12,[(1,1,2),(2,0,4)]),(12,[(1,1,3)]),(12,[(1,1,3),(0,0,4)]),(12,[(1,1,3),(1,0,1)]),(12,[(1,1,3),(1,0,2)]),(12,[(1,1,3),(1,0,4)]),(12,[(1,1,3),(1,1,2)]),(12,[(1,1,3),(1,2,3)]),(12,[(1,1,3),(1,2,4)]),(12,[(1,1,3),(2,0,2)]),(12,[(1,1,3),(2,0,4)]),(12,[(1,1,3),(2,1,0)]),(12,[(1,1,3),(2,1,2)]),(12,[(1,1,3),(2,4,0)]),(12,[(1,1,3),(2,4,2)]),(12,[(1,2,3)]),(12,[(1,2,3),(0,0,4)]),(12,[(1,2,3),(1,0,1)]),(12,[(1,2,3),(1,0,2)]),(12,[(1,2,3),(1,0,3)]),(12,[(1,2,3),(1,0,4)]),(12,[(1,2,3),(1,1,2)]),(12,[(1,2,3),(1,1,3)]),(12,[(1,2,3),(1,1,4)]),(12,[(1,2,3),(2,0,1)]),(12,[(1,2,3),(2,0,4)]),(12,[(1,2,3),(2,1,4)]),(12,[(1,2,3),(2,4,0)]),(12,[(1,2,3),(2,4,1)]),(12,[(2,0,1)]),(12,[(2,0,1),(1,0,2)]),(12,[(2,0,1),(1,0,3)]),(12,[(2,0,1),(1,2,3)]),(12,[(2,0,2)]),(12,[(2,0,2),(1,0,1)]),(12,[(2,0,2),(1,0,3)]),(12,[(2,0,2),(1,1,2)]),(12,[(2,0,2),(1,1,3)]),(12,[(2,0,3)]),(12,[(2,0,3),(1,0,1)]),(12,[(2,0,3),(1,0,2)]),(12,[(2,0,3),(1,1,2)]),(12,[(2,0,3),(1,1,3)]),(12,[(2,0,3),(2,1,2)]),(12,[(2,1,0),(1,1,3)]),(12,[(2,1,2)]),(12,[(2,1,2),(1,0,1)]),(12,[(2,1,2),(1,1,3)]),(12,[(2,1,3),(1,0,1)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,6,7,8,9,16],[0,2,4,5,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 232 232 33554431 7 25 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_d_2 : List (List Nat) := rdLv WT 10 24 0x1bcab278ca6004aa32588e2a8c1a2a49832a06f29cc96288a732989e294c6f2909e32889e280ca228c9e32889e260c972889e31bca1278c6f278a031bc9f278c9d2701832509b060c961bc9a306899260c6f2509831bc97250c961bc9531bc9424cc92244183
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 232 8 1 7 0 0 0x93) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
set_option maxHeartbeats 0 in
theorem s10_n_2 : 24 = s10_d_2.length := by decide +kernel
def s10_d_3_0 : List (List Nat) := rdLv WT 10 48 0x961bc9432ec961bc9442586f2501842586f2f08e42586f068cb42ec6f238c742ec6f24c8e42586f068ca43209c0681842586f3241a43206f0689843206f25c1a4298c81bc1a43206f068c742586f068c642581c30cc542ec96070c442ec96070c34298bb3081842ec1c304364298bb070364298bb1bc1c42ecc00701842ec96060bf42ec9c0701842581c2f8364258bd0703642581c2f0364298bb0701842ec960703642586f068ba425879060b94248b8068184258911e418425879068b7425879068b6425879068b54258b41e4184258b31e41a425879068b24258790689842c4961e41a42586f068b04248961bc1a425879068af425879068ae42586f068ad4298ac1bc1a4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3_0 : LevelN true s10_T 3 s10_d_3_0 := levelStep_fast (nl := 24) (nx := s10_x_2) (rdH 232 8 5 15 0 0 0x503d403a093) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_1 : List (List Nat) := rdLv WT 10 48 0x298e21bc1a4298961bce142986f068e042986f0049e4298bb1bc9e42ec961bcdf42986f0689e4258de0684a42981a128984298dd1bc1a40781a3709842ec6f2700142586f068db42581a128b24368960684a4258d90683642581a360c642581a2d4c64298d135c1a4258d6068ae42581e068d54298d13501841bc1a3189841bc97068c64298d11bc1a42986f068d342986f3481a406818318984298d20681843446f2701a4298bb1bc0142581a340c64298d1068d042ec6f3048e4298bb1bc8e42581e2541842501e060c742ec9b0608e42501e0609342ec9c0608e42586f33c8e42586f0689940688e3389842586f2e48e42586f3341a4258cc1bc1a42ec6f2389842ec6f25c8e4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3_1 : LevelN true s10_T 3 s10_d_3_1 := levelStep_fast (nl := 24) (nx := s10_x_2) (rdH 232 8 5 18 5 0 0xbc4990b173f43c45a5e938f893) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_2 : List (List Nat) := rdLv WT 10 48 0x2586f3f0c64298013fc384298d13f8014298d11bcfd4298d11bcfc42586f004fb4298d11bc9e43a4fa060f943a41e3e4f84008012649843a4f71bc8e43a4961bc9442986f3d8014258d20e08e4344961bc944258c90043843d49c060014298f51bc0143449c060904298d11bc9043d0f30703643d0960703643a4f30703643a41c0d8f243a4f1070364298e93c01843a4963c0364258ef070364344e80703643a46f3b8014248ed060014248e2060024248ec060014258011d8b74258793ac01425879060ea43a479004984248e91bc0143a06f0047442986f004e742586f2f88e4298bb35c014298bb060e64298bb060654298bb3400142ec9c060e542ece42701840781a38c984
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3_2 : LevelN true s10_T 3 s10_d_3_2 := levelStep_fast (nl := 24) (nx := s10_x_2) (rdH 232 8 5 13 8 0 0x1781c1c1c4990b12685b2f) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_3 : List (List Nat) := rdLv WT 10 48 0x2986f0051243a46f28401427018279114270184409e43cc1e2783642986f43c9e42986f4389e40789e1289842986f2784a42986f11c9e41bc9c0049e4298182784a40789e128c742589e128364298184349e4270182782b4258a2278364298d00049e426c184309e4078a10609e41bd0c2789841bc974309e4258a2278c961bca227906f24d0c279096060a22790a81bc9e32a06f0609e42a0961bc9e42586f2509e442c6f0049e44286f0049e43a06f37c0143a4962889e43a4a81bc9e4298e9424014298e90050843a06f41c0143a4d90043643a46f37d0643a5051f43643449c0610442586f0050344086f004c6425801404c642586f400c643a06f004c64258fe004c64
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3_3 : LevelN true s10_T 3 s10_d_3_3 := levelStep_fast (nl := 24) (nx := s10_x_2) (rdH 232 8 5 53 9 0 0x49af87323849a0e684981cc4988312620cfd7c45b793abb3a787d424d55c41a24c3c41a80093) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_4 : List (List Nat) := rdLv WT 10 48 0x258c909c1a4320270689843a01e0612342586f430a740080148898400801338a04078013391b42586f334b942a06f0091d4258022891d43a06f0791d4258e2009214258e23f81e4258911bcdb42a0e21bc024258e2008a243a0e21bc1e4258e20792042986f0051b4298e21bd1f4298913886f4298e21bc1442986f478014298e81bd0f4298e81bd0e4008a40049843a01e0611d4078014711b43a06f4680143a06f004b242a06f009194258022891942586f460db42a06f45c0243a4f9304364298e91bcf94298e91bd1643a49c060f943a49c0611644549c0600143a41e4501843a4012889843a46f004a043a497004a243a46f27c0142986f005134298e9004a543a46f290014
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3_4 : LevelN true s10_T 3 s10_d_3_4 := levelStep_fast (nl := 24) (nx := s10_x_2) (rdH 232 8 5 12 18 0 0xa6e37abb3a7c789387) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_5 : List (List Nat) := rdLv WT 10 48 0x4289609cfd4298e809cfd42586f06937429802279364298273f49e409c022ac9e4298274d49e42582737d3542586f37c1a42a0270091d43a06f0793442986f2781d42589e0743642a06f09c9e4258272889e42581e004aa42992c0052b4298d13f5334298d14c8fd429931004ff4298bb498014298d13f4384298d10093043fc383048e4298ff0e08e42981c3fc3842992f3fc384298813fc384258ff0e12e42a0270052b4258384b48e4008012a49842592c4ac8e43c52a09c8e44a49609ce142992809c014298e909ce140781a49c98425925068c6425926068c64298d14981a4298d14941a409c1a318984298d209c1a4258272680240688e4909842586f068a942586f09c944
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3_5 : LevelN true s10_T 3 s10_d_3_5 := levelStep_fast (nl := 24) (nx := s10_x_2) (rdH 232 8 5 12 20 0 0x5fa24edebda769cde9d) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_6 : List (List Nat) := rdLv WT 10 48 0x2992a4580042993900800453c96510fd453c96230fd45381e2349e4298182781d42a0270609e42581e2354642588c0094d42581e5314b42a06f0009e4258002889e4298e95285b4298e95245b43a5480005b43a547078004078025189842586f37d454298e20b038425c023e4364298d1510fd4298d1230fd4298013fd434298d10d08d43a4fa16d4242980150438429915071404298bb0713f4298bb0601f42593e0693d42581a4f4c64298d14f01a406800318984298d2068004258272501842582c2540042586f2500042586f0693b432027068c74298bb070624298bb0708d42a027008a742992a09cf94298270093a42992a09d1642993909c024299164e0384299154c8014
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3_6 : LevelN true s10_T 3 s10_d_3_6 := levelStep_fast (nl := 24) (nx := s10_x_2) (rdH 232 8 5 8 24 0 0xbcf893) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_7 : List (List Nat) := rdLv WT 10 3 0x258385408e42992a000f94298020013a4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3_7 : LevelN true s10_T 3 s10_d_3_7 := levelStep_fast (nl := 24) (nx := s10_x_2) (rdH 232 8 5 0 24 0 0x0) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3 : List (List Nat) := (s10_d_3_0 ++ s10_d_3_1 ++ s10_d_3_2 ++ s10_d_3_3 ++ s10_d_3_4 ++ s10_d_3_5 ++ s10_d_3_6 ++ s10_d_3_7)
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_3_0 s10_l_3_1) s10_l_3_2) s10_l_3_3) s10_l_3_4) s10_l_3_5) s10_l_3_6) s10_l_3_7)
def s10_x_3 := toC16 s10_d_3
set_option maxHeartbeats 0 in
theorem s10_n_3 : 339 = s10_d_3.length := by decide +kernel
def s10_d_4_0 : List (List Nat) := rdLv WT 10 48 0x2ed570781a0615572586f0781a525879068185714961e41a060b05248961e41a0614961e4b8068185258790681856d4bb2587906818525879068181fd556258790690960781a060b05248960781a0614961e41a060c1525879068185694a625879068185258795641a0614961e41a060335258341e41a061556258790781a52586f1e41a42586f1e41e0694bb258185600152581e068af0314960781a030ae534496068185614960781a3400c52ed57078180054960781a06119555c1e068185554d155c1e0681852ec961e4180055562587906801525879068185554d12587906818525879068181294961cc790681852581e068181294961e41a0602b52581c1e41a0614960781a061545298961bc1a02d4961bc1e0695352581e068182b54ac0781a060c15298ac0781a0614ac2586f0781a5548960781a0614a625951068185
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 102 0 0 0x2703381784b05f07f4037027449a12c13c3d807c05c25863049825a06e12605e12c458138909606e24d212c4980b16612d03755024c3ac2580f80b88b12609618c1261ec509618c1262cc4986b04b1262cc00704b00f0075) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := rdLv WT 10 48 0x2581e068185914960701a060b252ec1c0781824d4963901e0681852589c0701a0614960701a0607452581c0683658d54f2581c0683652581c0695b0d9496070363150bb2581c0d90bb2581c0683652581c5881a0d94da2581c0683652581c5841a0d9496070180d8c552ec96070180d94960701a470365558960701a0d94961cc1c068365368960701a0614a62ec1c0600152ec96070010d94960701a1f436525873068010d94960705a0683652981c068185554960701a5543652581c41c1a06154f2581e0681852581c068183194a63441c068185344960701a0d94960781a2d80c52581e068185814960781a2d40c52581e068182e94962d01e0600c5258b30781a03149657c1e0681852581e0680c2c95562581e0695e52581e0680c2614b12581e0680c52586f0680c5694a62586f0680c52581e068185755570781a0615b5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 58 17 0 0xeb0b62ec2fc29a166425c25c1361760b609b414c0b626d22624c7584584d86b12613e09751360ce0be11e05704f09608e07e22c0dd027) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_2 : List (List Nat) := rdLv WT 10 48 0x961bc970688e52ec961bc8e42ec961bc182394961bc1a4708e52586f0688e31d5562586f0688e52586f068932394c80781a060c15298c80781a0614c80781a060c753201e0681824d4c82581a0616b5320960781a0d94c82586f0690c82586f0781a5320961bc1a0614960701e2f818553c96068183194960781a060c6553c960781a0d954f2586f0781a50781a0615b59d4a60701a0615b52596a0781a061496071690681852581c0615a3154a62581c060c552581c078363154961bc1c078c552581c0606c3154bb258c20781852ec96070185994bb2581c5a01852ec1c078183054bb2581c0615a5298bb070184298bb2581c0614a62ec1c0781852ec960701e0d94bb2586f0701e52ec96070181b14bb0781a0616752581c068185994a62ec1c068185259650781a0614960711a0681852581c078bc0614bb0701e060c75
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_2 : LevelN true s10_T 4 s10_d_4_2 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 98 24 0 0x30e24c9989390931135502ae29e9126a22e12c24c25a24c11893447c45d116005ea812621e84b42dc43d09f427c4d89314626c3bc439c27c27d022c05a0b61be1aea84b89350970458eb0a705b) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_3 : List (List Nat) := rdLv WT 10 48 0x961bc1a3190d12586f068c652586f0781a3194d12586f5c41a53446f0781a3054d12586f0695a5298d11bc1a4298d12586f0694a63446f0781a52581e0681834d4963481e0681853441e068182614961bc1a060c65298d11bc1a0614d11bc1e068c753446f0781a24d4d12586f0683652581e068185c156f2581e068185300d10781a0614d10785a068c753449c068180054961bc1a004c65298d11bc1a005496068180acc65298d1068180ad4d12581a0ac3653456e0781a0614d12581e0696d5344960781a3414bb078183048e5298bb078182394bb258185ac8e52ec96078362394bb2586f0788e5258940781842ec962501e061496078bc0608e52581e0681832d4bb07818238c752589b068182394965b01e0681852ec1e060932394962701a0608e52581e068ca0614961bc1a238ce52586f0688e2614b12586f0688e5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_3 : LevelN true s10_T 4 s10_d_4_3 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 111 51 0 0x2849825810f08fc8498632175049887c89d04b20c68930960630881c7fc49a8fb87bc8584f89321618e24c12ea42c4581df1cf05fc858b78bb8b3a2be2ae8eba24c258a78e3a22d09f8a38d79126a31e25e07e44c05e4893037) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_4 : List (List Nat) := rdLv WT 10 48 0x2586f068364194963641e068185298964141a0614964141a0d90964141a0603652581a060c66014d12581e0697f5344960781a3614d12581e0697e53449635c1e069496068183195a5344960781a30d4d12581e068b55298d1068183194a6345710681852989606818319496068180ccc65298d1068180cd57d2581e0681853457c0781a0614d10781a0617b525834068183194a6344340681852581e068ae5e94d125979068185344963581a0614d10781a0617855dc960781a5d94d10781a2b8c753449b0781a0614d10781a0617553449c0681843449c0781a061496068185acc65298d1068185ad4960781a5d01855cc960781a0614d15c81e06818534496078d40614960781a3183653441e068c10d94a63441e06836534496068330d94d1258340683652586f0781a34d4961bcd20781a53446f0781a2614d11bc970781a5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_4 : LevelN true s10_T 4 s10_d_4_4 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 44 74 0 0x50e09684d93fa4de4ee99b481c7fc22c99c97d096842e18c85c43c95c8fd10f23f12626c8dc45e12c93c3192390b893) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_5 : List (List Nat) := rdLv WT 10 48 0x2ec961bc015694a62ec6f0050a62ec961bc015298bb1bc1e0054bb2586f0789e52586f068015994a62ec6f0680152581e0684a2614b12581e0684a52586f0684a5694a62586f0684a53dc961bc1e0694961bc790684a52586f068011d14a62586f068475374961bc1e06949607818004b952581e068184754bb07818004985298bb1bc1800541e068014709852586f4681a0054961bc1e2f00152586f0781a3714bb1bc1e004c752586f068012c94961bc1e0691952ec6f078930054961bc9c0680152586f079170694961bc010d8c552ec961bc010d94da2586f0680152581a0604a5694a62581a0604a52581e0684a31d5562581e0684a52581a1283642581e0684a0d94f72581e0681852581e068d01294961bc1a1283652581a0044a0d94961bc1a11c3652986f068015554961bd07068015298961bc1a4194961bcd90781a5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_5 : LevelN true s10_T 4 s10_d_4_5 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 98 81 0 0x20f0498632a71130932df47bc35c85a80934afc0fc3594b80dd1261ad02723702704984b2b700f4319130c655e24c59d1b71570c652e19f2a714f242e24d25618c4994786b1261ac2586b44984b0d6812612c3580930d610791f84991f94384b) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_6 : List (List Nat) := rdLv WT 10 48 0x960781a0609952ec1e004ae31d4bb07818278c752ec1e1680131d4bb26c1e0600152581e0681861549607818464c552ec96078184654963341e0681852ec1e060016114bb270180050bb2701a0600152589c068183954963909c0681852ec9c078180054960781a060db52ec1e004c10d94a62ec1e0043652ec960789e0d94bb258010ac3652ec960d0010d94960d161004365258bd078010d949660c1e0683652581e069820d9496078bc0043652581e068dc0d94960781a4643652581e068186094961bc1e33c0152586f0781a38d41e068013389852586f078012e54961bc1e0691d5258e21bc1e0694a61bc1a0049852986f25c1a0054a62586f06981553ca62586f0694a61bc1a0055b52586f5a41a0054961bc01568c55298961bc013154bb1bc1e0049852ec6f25c1e0054bb2586f0056652ec961bd680054bb1bc1e004c15
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_6 : LevelN true s10_T 4 s10_d_4_6 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 74 93 0 0xdb8318eb86b09633e0c654e18b98780b44989fa14c3195388b1c70bf29f0e70df20f21612e24c4d86b04615e18c29c6fcc1c6dc6bd1a719f2ff29f2bf22646e4cd11f42cc41e8499078c78632a70c3824c858931f720f) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_7 : List (List Nat) := rdLv WT 10 48 0x2586f008012b54a62b06f008015298e954418005496078be0043652586f078be005496078be0608e52581e068186414960781a63c3652586f0781a63d4960781a0618e52581e634180054960781a0618c52581e30c01315496078b5004c552581e0618831549607818398c552581e0600162d4960783c060c552ec96078d80054bb2581e0618a52ec96078183e54bb2581e004c452ec9635c1e0054bb079890600152ec96078c30054bb2581e2d40152ec96078186214a62ec18005665298bb5a0180054bb07818005785298bb060015ad4960798706001561896078180054bb5c81e0600152ec96078183994bb3001e0600152ec960783c0614a62ec1e0609e52ec9637c1e0614a62ec180042b52ed6e078180054bb2581e0056d5298bb060010cd4bb5f01e0600152ec96078d00054960781a060f952ec1e060015ed4a62ec34060015
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_7 : LevelN true s10_T 4 s10_d_4_7 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 36 99 0 0x79430070030b733f48588788387f99b87b80b43bc83ccbd0cf1165be02c4580b2d718f84f90b31f508b) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_8 : List (List Nat) := rdLv WT 10 48 0x258790619a0054961e402004b2525879008012614b1258790080152586f008012c14922586f008015248e9078180054e91e418004c15298e91e4180054e92586f1e40153a41e664180054d107999060025298d10781801d4d12581e01c3652ec960799806159565c1e06001565d96078010d94a665c1e06001565c96078010d94e96581e004365654e965018005595345940600252ecd1259940615953a41e060015298e9650180054e925994004365298d1650180094d1259940083653a01e060015e15773a01e0600153a01e060011d14e81cc1e0600152586f004141d14e9079930600153a41e060016494e9078011d0c753a41e004365e141e060012797850785a0049e31d4e9078181d10653a41e168364194a63441e0619153441e0087431d4bb2581e1697652ecd10785a31d4a63a46f0040b52981e0600139d4961bc1e004e75
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_8 : LevelN true s10_T 4 s10_d_4_8 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 52 104 0 0x8e6be07e24c0dc0bcd5c09c6ae12c0584b00624d400184580313669e09614d0000c0c611624c259a39433471168eb) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_9 : List (List Nat) := rdLv WT 10 48 0x344960703647d4bb2581c00836534496070366894d125802090365344960d0020d9496071a100836568096070020d94bb2581c060c65298bb3441c0614bb34496070365298e93441c0614e934496070365298d1070180514d12581c0503652586f008ee0054e9078180056053a41e060ee0054e907801030985298e91bc01031496061580049e52581866d580054e9078180055d53a5571bc1e005557078180049e555c1e0619b0054961e41867c01525879060016794961e4180091d5248b8060020054963b479060015258e21e4180094961e402004b75558961e4016754961e4ec0600153a479060015714923a479060015558e9258790054961e4180049e525818004762c149225818004765558961e4011d959c2587906001525879060810054961e4af008015258790619b0054961e402004ae525879060010894961e4b6008015
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_9 : LevelN true s10_T 4 s10_d_4_9 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 63 108 0 0x25ce7c25c4da11666c26c27c0184b89b09f0974e5ce5c259af8034d5c258d5c10e10e71e70e0fe83ba0ee6ee0de6de6fe07711ab8930961ec5212c07c3d80b893067) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_10 : List (List Nat) := rdLv WT 10 48 0x2581e005ac03554f2581e060fc553ce8078180054a62581c3f41852581c6ac010d94966a81c00436525983070020d94f3070020d90f32581c0083652581c6a43642581c008363c94da2581c0087d52581c6a0010d9496070023703652581c004220d94e969c1e0600153a41e060015ed4e92581e060f95298e90701843d4a63a41c0610e53a49c070180054e92581c6983653a4960707d0d94a6070180049e52581c0049e0d94a63a41c061a553a496070366954e9258f0078185298bb3a41c0614bb3a4960703652981c0619b0054960719b0043652581c009a40d94e9070364190e9070180d9065298e9070184194e92581c0d9065298960701868d496071a30d90960701868c3652981c060023fd4a63441c0611f5298bb070180094a634418008245298d10d0180094a63441c061a253449c07018009496070023fc365
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_10 : LevelN true s10_T 4 s10_d_4_10 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 62 117 0 0x858eb0b70af0af0b64f5c79e26cf5cf1c29c29c898eb00617ea85301609f2163ac25c27cedc25d3af500b13600c27c25c4d80305d89b00184f84b84f89b09709f09f09f0bf097) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_11 : List (List Nat) := rdLv WT 10 48 0x3a4961bc4a2394e91bc01238c753a46f24c012394bb3a4961bc8e53a4962501e0614a63d81e0600153d81e0600131d4963d81e0043652586f3d81e0054d126c180088e53449c060022394961bc02238d352586f348022394d11bc022389853446f25c022394d11bc02238c753446f24c022394bb344961bc8e5344962501e0614e9344961bc8e5344961bdaf0094d1259ae0781853209c060020054961bcc90080153206f008012614c81bc970080153206f0080131d4f5320961bc0153a4c82586f005496078186b40152581e06090371496270182400152581e45c182414f507818004c15298f5078180054f507818004c753d41e060930054f52581e0043653d4961bc1e0054d107818240c15298d1078182414d107818240c753441e060932414d12581e240365344961bc1e241496078183f16750781a0613859d4e90781a061675
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_11 : LevelN true s10_T 4 s10_d_4_11 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 58 124 0 0x89a2ae12c29e093427507c4584b224c75c71cfbc91318f1870ab8a7840f41ff89fa26e25e1271170499ff9f79fba4f9d11680b) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_12 : List (List Nat) := rdLv WT 10 48 0x2ec965e4180054bb258d60600152581e060016e14d1078180058452ec1e060015d54bb3449c0600152ec961bc013194bb2586f5c4015298bb3446f0054a63a418004c653a4961bc013194a63a4d11bc015298d1078182794d107818278c75344960789e0d94d12586f0789e53a41e061b73e54e907818005b653a41e005b543a4fa005b443a4fa060016d14e94c8fa0051293a4fa0600153a4fa0043643a4fa060010d94e91bcfa0051293a41e004f853a5b30780142586f6c8012394961bc0238c8e52586f008012654020048e3389852586f005b12394961bc024748e52586f334020054963886f0088e5258cc1bc020054f72586f0088e52586f009b01294961bda80048e52586f008dc2394961bc02004cb52586f45c022394961bcca0080153a49b060012394e9270180048e53a46f0048e2614e91bc970048e5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_12 : LevelN true s10_T 4 s10_d_4_12 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 102 134 0 0x12c22c058eb112642c2278498eb20f44f22790b511d0fc09309600309b0d614c00313612600c12688b04d80189b024c01824d1160960498df8dfa1b8db8d7a34e34e33e4cc65cbda1789316716715f04628e3ae38e02cffc63cd7c187093) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_13 : List (List Nat) := rdLv WT 10 48 0x2586f079b90054e807818004c652581e060fc3194a6344186e4015298d1079400094a63441e3f418529896061b900549607818005bd53a01e060012b949635802004ae55dc96079bc00549607802004d553449c060023954d13909c060025258ef078010d94d12581e6a43652581e6ec010d94963481e0043851bc02004c626146f25c02004c652586f004c66894961bc01050c652586f008133194961bc1a008c652586f6e8013194961bdb9004c652586f004c647d4a61bc02004d352986f348020054a61bc02004ff5298d11bc0147d4a62ec6f008015298d11bc0243d4a63446f0090e5298d11bc010514a63446f008135298d11bc1a0094a63446f005a2506002004c62614a6348180080153446f270020054961bda10080152ec960797f00549607818004fb52ec96078015f94d107989060015298bb060013194a62ed71060015
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_13 : LevelN true s10_T 4 s10_d_4_13 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 64 139 0 0x247a3f80b0068ce1164ce4be24cc5d0b661e74e82e3ac93c91d1fd23c43d10f55545723708980322f483c41ea2f8eb006883c8fc8fc75907a44e44c0190f953885c49a2b99b99b) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_14 : List (List Nat) := rdLv WT 10 48 0x298e96fc180054e9259bf0043652986f005550514a61bd9b0080152586f41c010514e841c1e0600153a01e2bc180054a60799b0043652986f66c0142986f0799b0054c00781866c0152581e0619b3e54a60619b0042b52599b0042b0d956e0781866c0152581e66c015b54e907818465065258d9008010d94e9078183e50653a41e1f4364194e9078181f50653a46f3641e0054e91bc010d90653a4d9078180054e90789e0d90653a46f0789e4194e937c1e0610653a41e0610f4194a63a46f0050652581e278364194961bc1e279065259050087d0d94e9414010d90e941418004365298e9414180054e9259050043652581e061a34654a62586f68c0152586f68c010d949607818005be52581e0600140d496068180b4c652582c0681831950207818004c652581e40018319496078186e4015258186e401569496079b9004365
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_14 : LevelN true s10_T 4 s10_d_4_14 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 66 151 0 0xc4d8932e74d748580b00061260065ce41e42c0190b12699e50e3ac8580325f84b4cf0498031264cf04b4018934c74858498eb20f21624d2fc136907a5788788780b4a7497) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_15 : List (List Nat) := rdLv WT 10 48 0x2581e0056d279496078d00049e5078184309e31d41e060934309e52586f4309e42586f0610c2794a8078182790a82581e0609e525894078182794961bc017309e52581e0049e72d496079ca0049e52586f37c0127949637c182782b53a0df07818005496078b50049e52581e060f92794a63a46f0049e5298e90609e0ad4e92589e0ac3653a56e078182794e92586f4309e545496078182794e92a01e0609e53a4961bcdf0054e907818005c953a49c060016954e907818720015298e91bc016955c73a41e060015298e9718180054e9259c60043652ec96078017154e907989060015298e9060015994a62ec18005c45298bb70c180054e9078180058452ece9270180054e92586f005665298bb3a46f0054a63a41e005c253a496079c10054a63a46f005c053a496078014214a63a4187002b53a4967002b0d94e95b81e061c05
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_15 : LevelN true s10_T 4 s10_d_4_15 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 92 155 0 0x25a24c758efaa7e88b1cf514bd47ca12617f28baa4e8b7890b44845a24c7590b0eb49fe5ae4858eb21624cb7c5d93dd3bd42747596ba6386320f01666c3bc02c24c7596f88b44d8932e74df0068edc859d7893) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_16 : List (List Nat) := rdLv WT 10 48 0xe91bc930050c53a46f079cf4298e9060011294e907801128c753a4960044a0d94e93dc1e0600152581e30c012794a60781843c9e52981e0610e2794960781843c9e526c1e0600127941e060017389e5270180049e42701e060012794a6060012796b55c81e0600127949607818005cd507801278c10d94a6078012783652581e6989e0d94960787d2783652581e0607d27946f078012789851bc970780127946f07801278c152586f0049e5694a61bc012790a62586f0049e52986f078012794961bc1e2784a52586f0784727941e060012789852986f0600127946f07801278c751bc1e24c012794961bc012783652581e0609e1294c0078180049e5298182782b4298960609e0ad41e0609e0acc750781824c9e0ad4962782b0d90960609e0ac3655b896078182794a6060012782b5258012782b0d956e078180049e5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_16 : LevelN true s10_T 4 s10_d_4_16 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 147 175 0 0x53f1261ad04b024c358935a701600d67c2586b006b2e1ac7580b21612d75c45973c42cade0f6b5ea18c0587b5af116b0e28cb9c8584d8b9d21612c4990b0960f612d71d57c3dad7aab8932165ce1d65ce24c3dad7a224d6fd6dc5da8391b2b641e5be24d13c75893216ab2e44983d8935a7016b3e1ed53f126b2e12c3d89354858398bb210b039a22c4d842c1cd53c85a073537116aee26c75893) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_17 : List (List Nat) := rdLv WT 10 48 0x3a4c20781831d41e06001764c754541e0600131d4e926c180050c53a41e061d80054e907818005d753a41e060933e54e90781824d1653a49c060014454e927018004e553a4e4270180054e9270180051053a49c060017595293a49c0600153a49c060010ad4e9079d50600153a49c060014315150781824c0153a41e284180055293a41e061cf52581e005d40d94f42581e0043653a4f3078010d94e9078010d8f253a41e060013c94e94a81e0049853a46f0050c2614e91bc1e74d0e91bc970050c5298e91bc9c0054a63a46f4a8015298e91bc0143d4a63a46f00581553ca63a46f0054a63a46f0050e53a41e0044a2614a63a46f0044a53a4f71bc1e0054a63a46f0044752586f078014494e9079d00049853a41e004362614a63a46f005d25298e91bdd10054a63a46f7400153a46f0050c31d4e91bc9c0050e91bc9c078015
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_17 : LevelN true s10_T 4 s10_d_4_17 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 114 191 0 0x2b786b09600ccaec7ec9e22c35af784b00624cc5c059ff85330f126bce02d91c2580309600d561c2580186b00b64709600d11600d7dd59d1167aebbe79e24cf1cabea00c4d82ab893509644c01aeb8498eb3f70935cf475a00d71cd7c358030d624d6fd35722656c6ae85e5b70935ff286812cb186b025ad795384984b) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_18 : List (List Nat) := rdLv WT 10 48 0x2586f008a40054a63746f0080153a01e06001261496078180051b52581e061e4005496078024743652581e0091d03549607818474b952581e0611d0514960781878c0152c4e80781800541e004144709854681e0080126141e6a0020049852586f4680105141e008dc0049852586f004142c94961bc024311952586f45c0236d4961bd177880252586f0791845d4961bc02004db52586f45c0243149600801128b253689600801129496078183f04a52581e060017854e8078180044a53a41e060f9305496078183e5e052581e061d03e54e92581e3e43653a4961bc1e3e54e977c1e060f953a41e061163054e92581e4583653a4961bc1e4594a63a4187780153a41e005dd7494a63a418004b25298e9078184754a63a41e061dc53a41e0610f6054a63a41e005db5298e9079400054e9078183e4c753a41e0611631d4e907818768c75
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_18 : LevelN true s10_T 4 s10_d_4_18 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 48 203 0 0x16070931d650cadc75b53b57a22d126a1b957aacfecee4a7d0d652e24ca3c3584b06b0963ad9bca42d01600642c) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_19 : List (List Nat) := rdLv WT 10 48 0xe84681e0600152581e061ea0054e8078183700153a01e060012c9496078183f11952a01e06002465496079e60611953a01e06001465496270184100152589c7a41800549607917061e852581e45de706149607918060db5258e4079180614a8079170600252581e45de6061496009820ac3653d0f3078010d9496009190ac3652586f0780129d4020050c33898507801050ce26141e6c8020049850780238c012614961bc1e7900152581e0091d0e14961bccd0091d52586f0791d2e54961bc024311d52586f0791d0514a63886f078025258e21bc0236d4963886f5c4025258e21bc1e47d496244e21bc1e5258e21bc024314963886f0781452989c008012614a61bc01050985298e21bc024298e21bc020054a61bc97004145298961bd0f0514a62586f794015298961bd0e0514a625802004a55298961bcfd0054a600801128985
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_19 : LevelN true s10_T 4 s10_d_4_19 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 66 215 0 0x4b69f445b4b84b68f3ff4b764767f0a6ceebbe7be24da1d1d6aa1b983ba3aa9c5dc3d6e76ff5b7d56d754e994019f3266dae5fea24d3f74bdd83c758934672bf6b7) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_20 : List (List Nat) := rdLv WT 10 48 0x298d109c1a68949609c1a3fcc65298d109c1a3fd4e925827068c65298e9344270694e93449609c305258d209c1e0694d109c1e0689852586f09c1a3194a63446f09c1a53449609c1a0d94a62ec2700801529827068013fd4960a01a0043652582733c0223949609c1a6c88e525827068022a549609c022e48e52ec9609cff23949609c940090bb25827250025258270688e7c949609c1a2389852c49609c1a2394961bc1a2392457c4961bc1a2394bb2586f09c8e52586f09c790694c8258270694153a4c8258270694c82586f09c1a53a01e2d818005496078017c03652586f078017c14e80781863c0153a01e06001775496078017b1dd52581e060017bd49607818005ee52581e008017b54e80781843d0e82581e0610f52581e061ec43d4e8078180050f52581e060027ad54f2581e3f41852581e060025194960781848c145
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_20 : LevelN true s10_T 4 s10_d_4_20 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 62 238 0 0x20498018937a7096f5e18d09618d09618c41e0dfaf1e34e02fef0e177797777041bf1268d3889a093521612c858eb10b76f) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_21 : List (List Nat) := rdLv WT 10 48 0x25827008015994a609c02004ff5298bb008010e14a62ec27005f3529827008012794a62ec27004615298bb09c013fd4a62ec2c09c015298bb09c022794bb2582737c0252ec27008c12394a62ec270088e52ec960b0272394a62ec1c09c025298270680227949609db200430525827009270c149609c02005fa5258277e41a0054a63a42706981553ca63a4270694a63a4270689e53a49609cdf0694a63a427069c0525827068012c941e068014909852586f7e01a0054961bc1e069275298270680126149609c010d8c55298bb1bc270054bb25827004365258270684a0d949609c1a11c365298270699b0054a63a427069065258270683641949609c1a319a252581a0083831949609c1a319f3525827068c67dd49609c1a319f6525827069f43194a634427069f554a4a6344270694a634427069f45298d1068020e14a634427069f35
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_21 : LevelN true s10_T 4 s10_d_4_21 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 55 247 0 0x8ee47720f483cb9c4981320f20f16f8b5c7dc8587bc098932160d7167a24c1d67977d7126bc7844c093036887887be3af6e04d23f23f) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_22 : List (List Nat) := rdLv WT 10 48 0x961bc02004a952586f009342394e9258271288e53dc9609c0223949609c026c04a57c4961e402005492258270080153a49609c790054d1258274ac8e5258273fc382394d1258272500253a49609cff2394963fc382390d1258ff0e08e5258270088e34d496348270088e5344270088e2614d1259af0083853209609c014ad4c82582700934532096005410e149609c02004b05258c909c020054c809c02004985258270052b2394d109c0223a02532027008018094a625827804025258020e0133194a6344020e0135298d109e0000949609c027fc8e525827008132a549609db104c8e5258277f8022394f14a827078015298f1008010e14a63c46f0080153c4270088e7f54f109dfc0088e5299fb09c020054a609c020057b52989609c023e5529258270698152989609ce10094a609c1a008e0525802004385994961bc02005665
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_22 : LevelN true s10_T 4 s10_d_4_22 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 30 253 0 0x178f1a7240f049913417101ddfdddcfee8ee41e8fde24d7df2f72ef) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_23 : List (List Nat) := rdLv WT 10 48 0x967d0010e0c6529802004ff0e14a6345f4004385298d10090f0e14a634402438385078013fc38305496004ff0e15a5298013fc38429896004ff0e14a6078013fc3852581e3fc382394960701e3fc3852581e004387dd49683c1e0043852581e4bcff0e1496078813fc385258013fc383194965c4013fc385298d1004ff0e142700801318985298270080134d4a63482700801529a0e09c0200549683427008c65298d1834270094a683027008015298e909e0b0054a63442782c0252581e0052b22d49609c014312b52581e0052b0e14a6828270080152581e005b10894a609c02006095298d109c020894270080131a025258270092d23949609e080088e5258270093460549609c0281d3457c49609e0623949609c028148e52582700a0423949609c02006035258270091d23949609ccd00801500801239242614961bc0249c8e5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_23 : LevelN true s10_T 4 s10_d_4_23 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 48 257 0 0x24391dd1bd611d1dd1dc417c13c1fc1baa54024debc44cf4e00c06c40069737978071bf) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_24 : List (List Nat) := rdLv WT 10 48 0x9609c020061e5258270080187549684002004c65258270080140d50209c02004c65258274000231949609c014acc65258278700131949609c024d0c653a0270080131949685c02004c6525827008fc31949649802004c65298d109c014ad4a634427870015298d109c024d14a686c27008015298d109c028694a634427008f9529827008018654a634427860025298d185c020054a63452600801529a1609c020054a685427008015298d109c028514a63442784c025298d109c028494a6344273f50a6344273f40253442700a1100550a34427008015298d1840020054a634525008015298d109c023f14a609c6d004ff529827004143fd4a609c013fc38509c023fcc12394a609c023fc8e52981c09c023fd49609c02004fb5298bb09df40054a63a427004ff5298d109c022794d12582737c025258010e0c67dd49600438319f65
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_24 : LevelN true s10_T 4 s10_d_4_24 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 41 267 0 0x95e94e92e91e8fef8f02e8eb02642c3ae17defc03604d401c2ba3383dba2fa3bbf3b08f07f06e8ae89344f49f) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_25 : List (List Nat) := rdLv WT 10 48 0x2582737c0207549609cdf00a2152582737c023e549609cdf0081352582737c1a00950a09c020049e53a02737c0200549609cdf009a55298bb09c0270149609c1e00a235298e9888020054a6258016b0385298963f4010e14a6258024c001525827004142c9496078024748b5258273340247549609c024311d5078010512426141e009270049852586f079340514a609c010509852986f09c0127949609c012783652586f0789e0754961bc1e8849e52586f09d0c2794a63a4270044a529827008018814a609c023e55552982700a1f00550a09c020055552582741c023e54e809d070080152582737c020054a666c020043852982766c010514a609d9b0046152982c09d9b0054e909cdf0090652582737c024194e909c010d9065298e909da300549609da30043652592c078014ad49609d710052b5259250080131949609c02850c65
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_25 : LevelN true s10_T 4 s10_d_4_25 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 45 272 0 0xaa0e24d3fc5580342bc27b00efae8938a722713e12d4578712604c018c32269ae00c0984c70063ae1fdffd8177cf) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_26 : List (List Nat) := rdLv WT 10 48 0xa609cfd005fd52991509cfd0054a6258fd005335298964c8fd0054a6258273f4145298270080189d4a609e2600801529802380010e14a61bc0238001529827008e004d496008010e13752586f008014dd49609c0204d37525827068024dd4a609c023808e52981c09c0238149609df9004145298e909c016c54a63a4270091d5298e909c027714a63a427638015298e909d0f0514e909c0152d815298f509c020054a63a427794015298e909c016b14a63a427438145298270080144d4a63a4273f401525827008018954a600801278385298270049e7cd4a61bc020049e5298270090f2794a609c024389e5298270089e04d4a609c012786152982c09c012794a609c022781d52982700a2127949609c1e4d49e52a0270089e42a09609c0227949609c028909e5258272500227950b09c020049e5258df008010e14961bcdf008015
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_26 : LevelN true s10_T 4 s10_d_4_26 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 66 281 0 0x120e8df43ba24e1bd48ee3ac83cbbe3bd02606c00c099fbbefb0b80346f8b9c5ce24cb3c01aeb973d45ce5ce8a7633d8c714be25c28f8a2e2878938bf) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_27 : List (List Nat) := rdLv WT 10 48 0x3a41e0680d59d496068006b0c6553c960781a8bd54f2581e06a2e52581c0788d315496070000d8c55298bb308020014a607002000ff5298bb070000394a62ec1c0080d5298bb070001854a62ec1c000ff5298bb0b01c0014a62ec1c0088b52ec960706122d4bb2581c0788d5298bb070180014bb2581c0003652581c068002c94a60701a66c005298bb070020014a60701a000ff5258270090c29d49609e2d0080152581e004384b54e809c1e009345258278b0024d149609e060062b525827008f98a949609e29008f9529827008f97f54a609dfc008f9529827008f94e14a6258023e4385298961bc023e550a25827008f9529827009167f54a609dfc00916529827009164e14a625802458385298961bc0245950a258270090f5298e809c0243d4a68a0270090f5258270090e3e5529258274381454289609c024394a63a0270090e5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_27 : LevelN true s10_T 4 s10_d_4_27 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 34 289 0 0x4d87784f84fa0d702727e12e84b84fbb3af3f01f15eacceb21e597db1c4990b7ef8ff6bf8f7) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_28 : List (List Nat) := rdLv WT 10 48 0xa63441a001f75298d18d81a001496068000b8c65298d1068000b94960b01a318875298d10b01a21d4961bc2c068c65298d11bc2c0694963481e0680053441e068002614961bc1a000c65298d11bc1a0014bb0b0003048e5298bb0b0002394bb25a350008e52ec960b08e22d4bb2581e2348e52ec96060212394bb258270608e525827250020014962501e0600052582706a34239556258270688e52582c2f8002394960b01a0013752582c37c1a0014960b0940010bb2582c2500052582c2f0002394960b01a0013b52ec960002e2394bb2582c2388752586f0688e8cd5292586f0688e52ec961bc2c2394961bc2c1e41a52ec961bc002394961bc1a8c88e58c4961bc1a2394c82581a0002e5320960b01a21d4c82586f0b01a53201e0680031d4c82586f06800532096068180854c8258270681852581e06a2e59d6300781a001675
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_28 : LevelN true s10_T 4 s10_d_4_28 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 73 297 0 0x443c8fc43c47e1d72ef2fea3ee42c7bc4988584990b12642c49cb7cafa5be57c85a06ccfc85c77c5f88b02fe42e57c5dc59d95712621619fa3bc49c5f8eb21642ce424c75ca7893096893) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_29 : List (List Nat) := rdLv WT 10 48 0x298bb0b0002794bb2582c37c005298bb004000b94a62ec2c004875298bb1bc010014a62ec2c0048b52586f0781a8fd4961bc1e068f95298bb1bc2c0054960b01a1283652983466c010014a625a3c00800525a3c078028f94968f63c0780253a4348f01e0014e9078001d1065298e90d0004194e925a3c0780052581e0693d4194a63a50506800525905068000d94968ec1a000c652581e06a2e31949609c1a038c6525a3a068003194960b01a034c652588c0680231949606818084c6525827068183194960781a8e4c6525a38068003194960781a4fcc6553c960781a4fd4a6344270680e5298d1208020014a63441a060215298d109c1a0614a6344340080d5298d10d0006894a6068003fcc6525a0f068003194a63441a001c45298e9068003194a63a4d10d0005344964f01e0694d12581e0693d52581a000c68dd5292581a000c65
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_29 : LevelN true s10_T 4 s10_d_4_29 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 36 305 0 0x2df21622cb5c83c41e44c41f1df17e3ac598037cf7cf10f10f10f10f10f10f096f8ef8ef8e47e4ae47e18c8fe61e63d) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_30 : List (List Nat) := rdLv WT 10 48 0x2581e2f80118949609cbe0088e52581e06a5463d54f2581e06a5352581e0601f3154960781800652525a510788d005496008011716652588c0080159949600801941665258020040093d49600801939665298bb93402005496008010a9665298bb008010a94a62ee35004005298bb0081f0014960788d005665298bb0788d0054bb2581e2349e5298bb09c010394a62ec180042152ee4c078180054bb2581e0601f5298bb09c180054a62ec02194005298bb92c0100149600801929665298bb0080192949609da80043052582700a490c149609c020064857ec960788d0054960788d0057b591c960788d00541e008010024659141e008003e54969101e0085b52581e008005194a60d0023800052581e90c003e54a63a482004005298e96fc1a0014960781a4f64252581e0693d905496078fd000f95298bb004007dd4a62ee40004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_30 : LevelN true s10_T 4 s10_d_4_30 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 21 306 0 0xcfc8599b8c7c83e67c83e4fc83c83e67d20f32731f02663e42d337) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_31 : List (List Nat) := rdLv WT 10 48 0x9881e004006b14968b001001ac5258fa008003e54a64541c3f400529896070fd9854a62581c500fd529896070fd0354a6008e00002452981c060023814960788d0066053a41e97c0059d4a63a41c3f4005298e9214010014e9070000d9065298e9071a3001496071a3000365298d10700294d4a607002002195298d10725e0094a63441c00a5d5298d10713f0094a686c1c008005298d1070029714a634485008005298d1008000894a60700296c00529a5a070020014a634659008005298d1960020014a63441c00a2e52981c008ff0354a6070023fc8b5298bb071f40014a63a41c000ff5298d1008240354020040031a025428d1070020014a63441c00a5753a41e060019594962300204cc652588c008019554e907818006555298f1070020354a63c41c06002571ce90b0010014a63448f0080d5298d123c180094d12588f234025
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_31 : LevelN true s10_T 4 s10_d_4_31 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 10 308 0 0x26bd09f0969a7109f) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_32 : List (List Nat) := rdLv WT 10 48 0x258fa0085b5094e94ca703e8015259323e80216d4e93e802000f953a4963e80016d5df258fa0080053a46f0b0fa00549607a4316d4252593207a4316d4a625a430005b577c9607a430014a6258029b85b53a49607a6e16d496078029ba6f577c96078029b9496078029b45b525a3d0780216d4960780216e6c5259320780216d4a609c020066b52982c3d8010014963d81e234015298273d8020054961bc028fc8e5258003fc382394d12582c250005298270080150549607801504385320270080131d4a63d42c0040053d4960788d0054d107890000c752581e06090925496078019a9ac52581e005ac0e1496078019a5ac525a68004006b1496078010026752581e006666b149607801995ac53a01e004006b1496004004acc652581e006644ad496078016b08752588c078016b1496078014ac0d5258016b00d3194960780198dac5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_32 : LevelN true s10_T 4 s10_d_4_32 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 28 310 0 0x45989313624c0da2384b1262cc4989b03616624c0d88b41f09683e24ccfd03e6dd94f3f7) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_33 : List (List Nat) := rdLv WT 10 48 0x2581e004ff9e94a6008010a8ff52581e004ff50d4a60081f000ff529801000ff0e149600a7900400529802006783fd4e807801000ae53a01e00677001496078013fe765299b9004003fd4a690001000ff529a74008013fd4969020f0040053a20f07801001496008019d5665298bb9d0020054e807801001f752588c008017dd496008014f4c652582c0040040d402004003189854082c004003194960b100000c652580200673319496008010027253a02c004003194960b0fc000c65298d14f0020054a63442c3f4005298d10b0025294a634402220005298d2008010014a63443f008005298d10b007001496078010027152ec964f01e0054960b001000fb5298e9004007dd4a63442c0009e5258020048a3194a6344020048a5298d10d00221d4d1258340788d5298d11bc022254a6344341bc0253a42c078016d54e99c0fa0005b5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_33 : LevelN true s10_T 4 s10_d_4_33 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 27 312 0 0x9cf4cde63d2be5fd29d25d23d1fe61d19c019134bb80345711689e1d738e9f384b9bf) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_34 : List (List Nat) := rdLv WT 10 48 0x3a4970b0010d94a61bc2c0049e5a046f0780216d4960b001088365298e91bc012254961bc1e2404a529a801bc020054e9a006f0780152986f008015ed4e91bc1e0057b5298e90d06f0054960d002128365298e90015516d4a666c005545b53a02c41c010014a666c010005b52986f0b19b0054a666e4b0040052999b008010a94e90788d2790653a42c37c004194e9078880010653a434078874194e90d06f0790653a505004000d94a63a67f0040052581e68c014f549609c0297cc654081e004007dd496079b90046252581e6e48d005496231b90080152581e9f801001496079b90063952581e4fdb90054965c4016b00d52581e0067d6b14a63448c0090f5298d13f4003194a6346703f4005298d1078fd9854a63441e500fd5298d109cfd0014a63441e3f40d5298d1230024394a63441e00a7c5298d10094a3194a63441e00a7b5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_34 : LevelN true s10_T 4 s10_d_4_34 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 27 314 0 0x13624c8581b0067ee7ee1264d700642c00d31c798931370dec37ceb9183) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_35 : List (List Nat) := rdLv WT 10 48 0x961bd0c0009e52982c0049e22d4e80b0df004005298bb0b1c00014a63a42c5240153a4960b001a1d4a6258fd0005b5298960094a16d4a63a40043c5b5298e94380016d4a63a4002785b5298e97000016d4e92581e5245b5298e90001616d4a600a860005b5298e90100016d4e907a850005b5259480080016d49607a840005b5259470780200149607802a0c005298e90048a4298e90d00121d682078020049850b11a0080126142c079b20049852581e0091d21d4960b01e474385258e20b01e0e146f078023e49851bc97078023e54961bc1e3e43852586f37c023e54961bc1e3e54552586f078f952d4961bc1e4583852586f009167114a63886f0b00252582c6c8010d94960b0016c43652582c0091d0d94963882c0083654a497008010d94961bc023e43652586f009160d94e91bc2c079d353a46f2702c0054e90b0010d8985
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_35 : LevelN true s10_T 4 s10_d_4_35 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 32 316 0 0x1657c4d973a7f803a1713743e42da17415d07d03a84999ef9e79f74c1b3ce89b) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_36 : List (List Nat) := rdLv WT 10 48 0x2581e060f951549607a91000f9525a90008003e549607a8f000f952581e008f9a39496078029b8f952581e148003e552925a8d0091652581e008f9a31496078020028b52581e00a8a3e5496079e300400525802000f92c949607916001b152581e00800a254960788d000f952581e0080053541e008003e498525c1e008003e54960b0df0014552588c008f921d4960788d3e50960788d3e48752581e0094621d49607802534875258023e5c421d5292588c008f954a4960788d3e54960788d004f952581e4594b21d5292588c0091654a4960788d4595292581e0094c53a42c0010f6054a63a42c528015298e9220010014a63a4010004a52982c006880014a665c2c004005298e90fc010014a60b00043c9e52982c438002794a80b0002790a82582c0009e52582c250002794a6004000b89e52982c0049e21d4a61bc010009e5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_36 : LevelN true s10_T 4 s10_d_4_36 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 36 326 0 0x9f7a3fa47503746e42d00743e24c006bae22cb9e29790ba2f147ca2e11628cb9c4d973893) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_37 : List (List Nat) := rdLv WT 10 48 0x3a49607800a694e977c1e0014553a41ea64003e54e925a2c000f953a49607a573e54e925a2c0010f52981e3f4002794a60090d0009e529a4b004002794a6008010a89e529a35004002794a60788d0049e52581e2349ea61496079612349e5298270040e2794a6008002781d52a027008002794a6060002782b5258002782b0d94a8078180009e5298180042127964c078180049e52581e06001a5d4a609c180049e52581e0609e07549609c184309e5258df0080117149637c020042a5258df0788d00549637c8c008015258df060010b549637c1e0681853a01e06001a594960788d279a553a4967188d00549600801a55665298bba5002005496078023e69352581e00a2322d4a62edbf0080052581e009493e54964f8020053d525a29008003e5496079d0000f952581e00800a494960788d3e48b525827008f922d496078183e40d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_37 : LevelN true s10_T 4 s10_d_4_37 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 44 329 0 0x46fac788b577126aee28cb9cb9c1990b09690b0f612c06c49973d2bd17a93e89e8bc85d278b9cb9c19d2bb13e65bd17e42ccd88b997) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_38 : List (List Nat) := rdLv WT 10 43 0x96078010e1505258270095023949607801002a752581e2fa540054e80780100150525802000f9a994a625aa5000f9529896a90023e54a625802002a35298960788d3e54a67f002000f9525802434003e54a6258020a8f95299fc009160014e8078180010f52581e84c8d0054a62588c005ac52581e006a26b1496078023e6a152581e009eb03554f2588c0090e5299159c00100154f258fd000c6553c96078fd9854a6259443f4015299150794000554f2581e500fd553c96078fd0354a62588c3f40152581e0094a3e5496008011713752581e068184dd49600801a813752580200400a7d4a6900e000400529802a78e00054a6008e00042a5258020042a4dd4960788d77801525827009de239496078003e69d53a496a70003e54e92581ea6cf95
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_38 : LevelN true s10_T 4 s10_d_4_38 := levelStep_fast (nl := 339) (nx := s10_x_3) (rdH 232 8 9 27 332 0 0x2a5d2a90b1274ce9071174de06d9df9074d788ba67036cebc77813) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := (s10_d_4_0 ++ s10_d_4_1 ++ s10_d_4_2 ++ s10_d_4_3 ++ s10_d_4_4 ++ s10_d_4_5 ++ s10_d_4_6 ++ s10_d_4_7 ++ s10_d_4_8 ++ s10_d_4_9 ++ s10_d_4_10 ++ s10_d_4_11 ++ s10_d_4_12 ++ s10_d_4_13 ++ s10_d_4_14 ++ s10_d_4_15 ++ s10_d_4_16 ++ s10_d_4_17 ++ s10_d_4_18 ++ s10_d_4_19 ++ s10_d_4_20 ++ s10_d_4_21 ++ s10_d_4_22 ++ s10_d_4_23 ++ s10_d_4_24 ++ s10_d_4_25 ++ s10_d_4_26 ++ s10_d_4_27 ++ s10_d_4_28 ++ s10_d_4_29 ++ s10_d_4_30 ++ s10_d_4_31 ++ s10_d_4_32 ++ s10_d_4_33 ++ s10_d_4_34 ++ s10_d_4_35 ++ s10_d_4_36 ++ s10_d_4_37 ++ s10_d_4_38)
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_4_0 s10_l_4_1) s10_l_4_2) s10_l_4_3) s10_l_4_4) s10_l_4_5) s10_l_4_6) s10_l_4_7) s10_l_4_8) s10_l_4_9) s10_l_4_10) s10_l_4_11) s10_l_4_12) s10_l_4_13) s10_l_4_14) s10_l_4_15) s10_l_4_16) s10_l_4_17) s10_l_4_18) s10_l_4_19) s10_l_4_20) s10_l_4_21) s10_l_4_22) s10_l_4_23) s10_l_4_24) s10_l_4_25) s10_l_4_26) s10_l_4_27) s10_l_4_28) s10_l_4_29) s10_l_4_30) s10_l_4_31) s10_l_4_32) s10_l_4_33) s10_l_4_34) s10_l_4_35) s10_l_4_36) s10_l_4_37) s10_l_4_38)
def s10_x_4 := toC16 s10_d_4
set_option maxHeartbeats 0 in
theorem s10_n_4 : 1867 = s10_d_4.length := by decide +kernel
def s10_d_5_0 : List (List Nat) := rdLv WT 10 48 0xa62581c0681852581c0781a0615b62581c078183154bb2581c0781852ec960701e0681862581c0781a0611c62581c0781a060c76558960701e0681862581c0781a0609362581c0781a0607a6258730701e0681862581c0683642581c068180d954f2581e068180058a62581c068180058bb2581c078180058960701a0043652581c068180043662581c0781a061556344960701e0681862581e06818030c162581e068180315a6298960781a0600c62581e5641a0600c62581e068180315b62ec960781a0600c62581e06818030336258340781a0600c6558960781a0314961bc1e0680c555c960781a0614961e41a0610961e41e0681852ec96078180040c6558960781a0040c62586f0781a0040c62581e068185540c6344960781a0600c62581e068180ac0c62581c0781a0600c655c960781a06001625879068180054961e41e068180058960781a0600b3058a62581e0681802d8961bc1e0680b52b0960781a0614965441e068185
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_0 : LevelN true s10_T 5 s10_d_5_0 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 536 0 0 0x59845879e1d786ce1af864e0a6a15f91d6ab3508b0add0a1d559808b01685daaaa11618385de157a13fa80b28eb4045854e13b8b3475a22d42585304b0a6459a3ac2584de8531668eb44593316612c29809e12d12644c133a459a944d8eb33b13690a62cc2984ce1364a90a62cc85313608dc14d022c3ac12b88b08bc2070bb424f0459022703fe26c758047e26c90532059a82171d688b566859aab3116823e4833e08b92069c197096093821e22d208384b43d830e0a780cf014e06384b0c666c0582fe0a388b0d607f80b709602f8b309614c7580f704b41a708b4026e07795412c22c24c2582ee2cc01ce06f84b1d604b412711602d4025aaa92019c4984007382589302aa825845a449900df0282589304b0c606c0599b02bd023c010e08b0931d624c7587b1027c07f014e84b0c666c25812e80ee1ac80ae12c05f16612c298eb096027983288b512695b12612d04984b092449812c12612c12644c3ac2589309688b48930027201f800f007c0071668258126005d04b05984984b1003d408b0096845916680458258b3012c5984b08b) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_1 : List (List Nat) := rdLv WT 10 48 0x961bc1e068184198964141e0681852581e068183194d12581e068183198d12581e0681860194f344960781a0618d12581e5c41a0618d10781a060c15344960781a0615a6298d10781a0614a6344960781a0618d12581e068180cd8d1258340781a0618d12581e068182b98d12581e068185e9977344960781a0618d12581e068185d98d10781a060c75344960781a060c76558d12581e0681863441e0681824d4d12581e068185ad8d12581e068365344960781a060366344961bc1e0694d12586f0781a0618d12581e068181b18960781a060013198d10781a060013058a63441e068180058960781a060012b98d10781a0600131d8d10781a060930058d12581e068010d98d12586f0781a0058d12581e068180ad8bb2581e0608e52581e068184708e62581e06818238c76558960781a0608e62581e0681824c8e62586f0688e42586f068182394c82581e0681852581c0781a0616362581e0681859d54f2581e06818553c960701e068186
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_1 : LevelN true s10_T 5 s10_d_5_1 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 476 123 0 0x1445893096042e2cd0022c25921663978e0e37f8dae33b8c8e2ff8bde2cf810b87ee1160963ab87ee38b8bee22ccda10b8a4ea2cc3f71c3c3ef33611666c5e7518fc5df0b363666c22c18d175c45842ec6d422c66d422c6f71b3c18c66f18dc5cf16fc59711610ba0b8ea3179266c5171d64cda88b189c6c71a7c25863116809750969831a9c25a06311666d058f0c62af88b063445818c2599b0c602586330622c2585874286308b018caa66d116b0310f9d409b504b0636062bf8258318afe0960c6126aaa87beaaa2bfb23009354cda825aaa66d6462a78a7e10788b19b11666c116b8c5470a6e103818e22c2599b09666c18d116063422c25b4309b14bc1ff48eb466049aa085ccdaa2898e257a88ee88dea08b626119c88b5117c4370963ad096115d11612d113c75a22c0d885e22d55084991300105c039c0049a44c126aa1d6024c40704b0930961d612c024c0fbc2175008b04b555459859e10b843e22d03d70cdc085c59811612c166a025a8b3083c2c7) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_2 : List (List Nat) := rdLv WT 10 48 0xda2581e068010d98960781a1f4010d989607818004363158bb2581e060010d98960d01a060010d98960781a0051c0d99562581e068010d98da2581e068180058960781a0607d0058961bc1e068013398961bc1e068012618b12586f0781a0058961bc970781a0058a62586f0680152586f0781a0055b62586f078013154bb2586f0780152ec961bc1e0680162586f0781a1294961bc1e068011298961cc6f0781a0058961bc1e0684752581e068180049862c4960781a060016298961bc1a0600162586f07818004c562ec961bc1e0600162586f0781a0051c62586f0781a004c76558961bc1e0680162586f0781a24c0162586f068010d94960781a0604a52586f0781a0604a62581e068180044a62586f0781a0604762981e068180055560781a06001554c762581e068015543662586f0781a005556259070781a0600162581e068af060016298960781a0610662581e0681831d066558960781a0610662581e068364194960781a060364198961bc1e069065
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_2 : LevelN true s10_T 5 s10_d_5_2 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 469 240 0 0x113614b8ffe12c75847e1238203c28704b080709fc18c23f0a63ac14c22c2772489b09bc12c7ff44584be00964c3892e42b9126a4b3924e307918e24784b1d644c30f8837489322fc487257c75903e48f893266303893447f0eb09640fa849928e49791ee477919e22648931e7c78f173c5c7151c8af223c3ad0931d6919a901e26c01cf89346624c958024c44d5555201d91a94c11dc4ef068e24d1d6812694c551f5c7b71f3c061f412612c0e7037d07af00499131d6847e44c49a630931668f4e26c049a98c4984b059824c86f217c5a706bc8988b1d62db9222c1a719b219c8984b226165c7ef065c03f203c4992b11612c44d33684b20fc827201c46f44670eb48935163c7e7117c04b1d691263ef88ae8eb449933161c44f126a91326611f9131dfc57f1f5c7b71ebc23f1e9c0968eb096093012d424d5435a630d60b6e8930037812c49a12c35a22c096809309644c3ad017c0963cf88b08bcb8c3d83184584d844e12cd0d04987971d64668217087c45983014e033c78f11610bae31dbc31812cc188b025813624c77f686076716609b077f1d7c0961668efe26c093466424c166093) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_3 : List (List Nat) := rdLv WT 10 48 0x298bb078180054a62ec96078180058bb2581e060012b99772ec96078180058bb2581e062aa0058bb2581e060015ad8bb2581e0606c0058bb2581e0609e52ec96078180049e62ec96078180042b62581e068180056662ec1e06818004c16298bb0781a0600162ec96078180043362ec960781a0609e62581e068180057b691c960781a060016298960d01a0600162ec960d01e0600162591a0781a0600162581e2f0180054960781a060dc52581e068183700160781a0600156cc762581e06001314c762ec1e0600131d4bb2581e0600131d8bb0781a0600131d89626c1e068180058960781a062a90058960781a060012c99562581e060013158960781a061195558960781a0611962581e06818005196558960781a062a862ec1e060930054bb0781a060930058962701a0600152589c0781a0600162581e45c1a06149607917068180058960781a0055b0d9896078010d8c552ec96078010d94bb2581e068010d98960d01a004365259620781a004366
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_3 : LevelN true s10_T 5 s10_d_5_3 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 391 312 0 0x116336a0c658793ee47b91ce43384595aebacac7141c3670d5c25719b23bc35f29dc2586311606d33652381b33618c45913fd4cdac0c45a66d64619f911602c42c94de02c9ef237c458016808b49e721666d4a9f62646b865e66c0588b0160155e543919e22d75864e90b1336b1300a8f1b7c458eb22a1c458d9e3ac99b49df08b09642b831f0c5c22c18c9b7213c12c4d70c3c02ccd86333618c9af211c22d0c7c04b01666c3d83188b0c604b418c83f43d898e183863299c45852f83184584b33618c12d0f618c08b48988b1d612c697445897e041b85ee0df84b0bfc52788b0c1a83d934e417817fa02587b11612cc180a7096209d0517941e06300b12bc2ef11618c45863144e11602c458919b103e0960d0e66c5575012d1d612c81f19fc4585ce25385be21738cd8058336205c04b01606c0589b0afcd0c02b70e9c4d893203da18026d569613689ee157869e127831b03201c26c9df6960a9c4da3ac26c6270eb008fc4da14c44da14f84b) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_4 : List (List Nat) := rdLv WT 10 48 0xd12581e169760098d10785a008c75344960785a0083662ecd12581e1681863441e060020057863441e16802004c762581c060020047462581c168020043662581e0619a0040b62581e060020055462581e0600202d0f62581e06002006ad6298961bc020040b63a41e0600102cc16298e9078180040b63a4961bc1e0040b62581e0600139d49607818008012b58ac07818008013058a62b01e060020058ac2586f07802005aac2b096078180058e92b096078180059522581e060020058a625951060020058e92595107818005896078be0600152581e2f81a0600162581e068b60600162581e0681863d4960781a0618f0058960781a060015158960781a060017758960781a0600143d8a62581e0681860594f298960781a0618a60781a0600156d8965a41e06818005896078180055a3158a62581e06001315896078180056b315896078181b0013158bb2581e060015998bb2581e06001aada472ec96078180058bb2581e5a0180058bb07818004c152ec96078180055a6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_4 : LevelN true s10_T 5 s10_d_5_4 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 246 357 0 0x11661399b00618d00618cc1f00618c01831800309600c31845866d4b171abc0194ce18c55f08b0b5c3ac11b80301660c04701660c85982e24c03f09600cbf71d644c059830c1711609660785f7a60394302580b409688b01604b00b03602c22cbff00bc058c1804e12cbf730600fa8eb28600b8025800f0032fbc00717640184b19b08b504b43ff005983222c1f719b508b0fbc217012c0599b216911690b085c957085c43f1dbd658598e0e4a7928e22c3cf2e324fc1e3877e49b876ea22d24bc3af5c628c49911689b0e5c964e48b870e22ccd80b11642caa72951e963e66c45921ea42c37f1161c793fe4838058a1e1bba66d8d99b06308b23fc36f636a22d) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_5 : List (List Nat) := rdLv WT 10 48 0xe96581e060015654966501800801625873650020054e92599406001534496650180095952581e060020058a62599406002005896650020043652586f650020054e925994078180058d1259940781800989607993060020058e907818008015e189607818004145e18960781800801ac189607818006af52581e06002006af62581e060020051965dc96078180041462581e060011d1a262582c060020047462581e060010507462581e06002005926ab896078180080162581e0600108949607818008010898961cc1e06001051896078020047431d8960785a008012c99562581e008011d189607802004365e19772581e008010d98961cc02004365368960785a0080162586f008011d14a63a41e168180058e9078180057853a496078180047463a41e1680131d4e92581e168010d98960785a0600127989607818005911d18960785a005910d989607818008744198960785a008364198e90785a061065298d10785a0600263449607818008746
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_5 : LevelN true s10_T 5 s10_d_5_5 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 310 390 0 0x2c0cc70401808b0cdf335c00c14c00624c006024c4588196e00c045803022c4329c0188b400c06c66380332fccaf196e0ca7026c00c09b001853000624c0060093200d0968031162800663b805a06c05803096001800a730602cc1a00c258030c7f412c0198de12c00652c00181d801822614c0585348998ce617800c26cc5f00612c00614c0061ac29847e0030a61263a600313304897000c24cc6f400c258c5f00662b962e016637800c22cc67188e803096016803313ca67025800311600c9d300661f84b405a012c62380330fc02d0060cc803022c0188b00608b00618c985e) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_6 : List (List Nat) := rdLv WT 10 48 0xe9078180040c3058a63a41e060010318e92586f07801031896078180049e031896078af008010318960781866c01031896078020040c2b989607818008015759572586f078020058e955c1e0600153a5572581e06001655c1e06002005556345570781800801625879060020055c62587906002004b06248961e418008016258792e018008016558961e4020054e92587906001525879060011d94961e418008015558d125879060020058961e418008011298961cc790600200589607818008012c18922581e060020058961e418008013058a6258790600200595625879078020058961bc790080153a4961e41e0600162581c1e4180080162581e66418008016298e907818006b263a49607801ac8366298d10781800ab263449607802ac83662ecd12581e062b26344960799806002607ab1008010d946f07ab100801565596078180080166581e008010d95961bc1e00801565d96078180054a66581e060020059962581e008010d99972581e060015
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_6 : LevelN true s10_T 5 s10_d_5_6 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 387 413 0 0xeb351c258034259cde22d353c759a7ea12c019c9e3acd370f612c0d80b391d375c0d80b033cda70f600ce3f4d9f03602c0c7365c459cae0c78eb355c72782ee04d4f0096a05788b006004fa02bc09737bc16f1b0e4d5f373c16709706cad8e1f1ace6aba379cdc744982be84b836449a0ab89ace86ef9b7e12c24c04dc04382595b54377c109634dd023c1265209656c25824c2595b404b056d0f603f9284b0c6023c07700de12656c258b312680ce6af825e12c44c059aae5ec059a9e00c127351c11f109680184b359c69f913126087a6b381deaa04b34dc2b6000e709322602c01aa12c0184b42cc25809e1a5e6938034cc730667b8eb32fc4d8cef3a66738eb32dc01a657a74cca7422cc19a1e66cccf260c1ec74c26c74c26c01807b001893001824c00c24c019a0e33fc026c00c09b0030630018024c4588200c045800ccf7096677863339c4588200c116) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_7 : List (List Nat) := rdLv WT 10 48 0x258730700200436636896070180080163a49607818006b3691ce92581e0600163a41e0600159d4e92581e0600159d94f3a496078180058a63a41c060015298e92581c0600163a41c07818004c763a41c0781824c0163a496070010d94e92581c060010d98960701e060012798e92581c078186958bb3a4960701e0618a6070180080155589607002005550d989607107060020058960701e0619b0058a62581c06002419896070020d90652581c060020d90663a41c078184194e92581c078184198960701e061a353449607018008c66298d1070180094a634496070180098d10701e0600231d8d10701e060930098d12581c00836534496070180083662ecd12581c0781863a4d12581c0781862581c06002004c66298d10701800801634496070020043662581e2d8020040c62581e0619a0040c62581e060020056062581e0600243c0c62581e060023b80162581e00801030b2655896078025780162581e008010309862c496078020040c6298961bc020040c6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_7 : LevelN true s10_T 5 s10_d_5_7 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 320 465 0 0xc1b099c24c75803097d50cb0bb022c12c17600c458c188b00b053003488b3f1cfb70d9cf9f095c3ac0061af9ece75784b00614c30700612c14c5d80342ef1161d61767df9f5e1579f2e1279eee7af8ea71361d60a665b803502980309fcf6f0a600c6580b521622ca56688b00b50061179f1efac2271d67c3beb00610f8cb006aacc019ecefacf570f773d7c09b006fac2cc1e9e09b47b78033d1c02c22c00d21960bb0458030bb55664485988b5661d8e22c7588b1d622c0188b30622c018eb3063ac16c00d43673afd513b01afa757803060e0b642ef00b350abceb753a9d5416cca70060b600c27f0b608b336aab311600d420f012b88b4207049e13683fe0fb9b0e3acd7f0e8707bc2598301642c019d1e73f82580b2860df9aee0db9cee0d78d6f00622c1a7359ce6f1260cba6ab8eb) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_8 : List (List Nat) := rdLv WT 10 48 0x344966bc1e0600263201e06002004c763201e06093008016320961bc020054c82586f060020058f532096078180058e932096078180058960781824001471896078182400131d9562581e060900058960781824c900058f52581e06001534496078182414960701e061ab00581e060020053859d89607818005676898e9078180080159d8960781a0600259d89607818ad00200594f258180080131989607818008016b1a472581e0600200594f2581e0600168994f2581e0600243d94f2581e0600105194f2581e0600204d94f2581e068180098a62581c0600243d8a62581c060024398965941e060020058960711a060020058960701e06002371896078180080159189607018008012c98963901e060020058962701c060020058960701e45c18009896078182140152581e060850080162581c008010d963653c96070020043662581c5880200436636896070020043662581c009a60d9496070021f43652581c0087d0043662581c008014703665589607002004366
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_8 : LevelN true s10_T 5 s10_d_5_8 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 216 514 0 0x2512f439c437286f88b10bc357d5224e24d11f2760041709309693b101c21222d439d0b70c188b1d6a1be22c0da15e422d412d54055508b19600d05f0ffd08f11768438a02c3f700690b4019085c85842e1fde3f9c75a18f8031d618ba02e0c3c2ff05ee00c14c2e71fbe78785be00c29933000030230eb0162cc2cf1d6beb16702c2c7226d0a7c2989b3b3c2970068138533f5c50b30826c14cfcf4ecf1d6029a2cc26c298eb053091c04ee89b426f) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_9 : List (List Nat) := rdLv WT 10 48 0x258fa008016d14963e818008016d18964c8fa0080153a4fa060014258fa008010d94963e818008010d98961bcfa0080153a4fa078180054e9078013e10966cc1e0080152581e00801ad949607ab500801ad98964c81e0080152581e06002006b662581ead4020043662581e90c010d949607a43060010d98961bc1e90c0152581e060023708e62581e06002004cb62589b060020048e62596c078180080162589c060020048e62581e45c180088e62581e328180080162586f00801238ce62586f008012389862c4961bc020048e62586f25c020048e62586f0084a2394961bc020051c2398961bc020048e31d9562586f008012398961bc93008012398961bc180084a2398e9078180048e31d8e90781824c012398e92586f0048e53a4961bc180048e62ece92581e0608e6258f6078180054f53a496078180058d1078180088e31d8d10781824c022398d12586f0088e5344961bc180088e62ecd12581e0608e63a4d12581e0608e6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_9 : LevelN true s10_T 5 s10_d_5_9 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 502 556 0 0x12e73a609b0e9809b00301b25be00313625ae00c4980312600312600c04980b17696780b18300602ca803196000116258e74c1361d3004d80180d92bf000c4d8256e00c4980312600312600c049802c5da02c00c258cb096128cb00632c008b0162ed01600116012a7004b00304b100612c01800931d309b1d3026c00c06c003136003126003012600612c0182584d8e984d82580180d803096003136003126000c1261d691f89ae887a46e26780b445c90f91346dc4bf09660c05896e24d21746bc4a7229e016883a45e06c87f922701606c01893e943892e9126a907a32e247a27e6b7913234e357ca121d1ace9038932268c7911fd137224d1ff2b6469d0931132b608467489351f7461c45f44bc25822b8930968f78930468bf9113c49a56c89a3ee263a39e87384b00688f7a25788b01686f88b006126226a08ee8f3822ce40447c499a6e12c3ac11a88de12609622d402c12c280b03602d422c00588b2161168c3898e00d0b7517f44af1168578aa08ee8bb849a2ce4ec8af8093511bc9d8a11680b) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_10 : List (List Nat) := rdLv WT 10 48 0x9607802004ae0d98966841e060020059a02581e060020058d12581e060021f58961bc1e0080134d8961bcd2078020058d11bc1e008012618d11bc97078020058961bc02004c65344961bc02004c66298d11bc020054a6344961bc02005896078180080134d8963481e060020058d107818008012618961bc18008013198a63446f060020058d11bc1e0080131d8d11bc1e24c020058d12586f008010d98bb2581e060013198bb2581e0600160194f2ec96078180058bb2581e5c4180058bb3441e060013058a62ecd1078180058bb2581e060015e98bb2581e061760058bb3441e0600131d8bb3441e060930058bb34496078010d98bb344961bc1e0058bb34496078182798e92581e060013198a63a4d1078180058e93441e0600131d8e934496078010d98e9344961bc1e0058d12581e0609e534496078180049e62581e00ab700549607802adc010d98960781800ab700589607802005b554a4e907818005b763a41e005b70d94e907818005b70d98e91bc1e005b75
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_10 : LevelN true s10_T 5 s10_d_5_10 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 384 605 0 0x20c612d3b701666c2586309600d427469c61f1d612c89941f096475913233e30b946f249c8cb8c1e00c31a8ce9df923e24d18f181d54cbc4ed45ff454f09304b514d3c5f71d61263ac498758930c69dfaa91ee99fa2769126001a8b9e8a8e24c3ac8ef53271260062e38b6e12c44c05a78e00c059130b5e9e7886f0b4e00d2762cf8258eb218c867276059720fc8c38b1e00c31a413a2fe24c58709640380315fd09618c49a71e9a79d8e3ac4599b11642cabf4b6f2cbc5da70e99b1169a3a5a790b11666c05a2ec22d533f4c7cebf09606c05815ea18d116309ccd8a770c698b983e08b540588b04da61e75b824d54c1d177045a66e99780b08b006116b8d1d6993a63e75783180309698b801825b431369879d4e3ad19893475a983a2ce22c0588594a00580458e981360060363a604d8eb000612c12ef0060093096003226003445abad2cf4abc09b69612c717609b00309626c2589b09600d2bf02580189b0930060934a6400312b7176126) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_11 : List (List Nat) := rdLv WT 10 48 0x3a505078180054e925905078180058960781800801ae989607ab9008010d98a62581e061a30058960781868c0131d9562581e061a3005896079a30043652581e061a30043662586f079a30054961bc1e061a300589607818004c66898960b01800801319896078180041431989607818008133198960781a06002319896078186e80131989607818008017dd896078186e40152581e061b90080162581e061b9004c662581e060013191f634496078186e401653c96078180051f6298d106002004c66298d1078180090f6298d1078180090e62989606002004c6634496078180090f62581e06001050ae625ab8078180080162581e061bb005496078186ec0200589607818004ae47d89607802004ae5e98d1258d6060020059772581e0600147d9772581e5d8020058d107802004ae31d8d126c1e060020058d12581e060024658d107818008015d58d1270180080153449c07818008016259a1078020043666809607802004366344960780269836634496078021f4366
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_11 : LevelN true s10_T 5 s10_d_5_11 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 226 656 0 0x1611612c90cb008b0062ed40184b006aabae33d5c31860c88b136d0c26c3d3c0aa7aa9e3d1c59aaa789b1268cc8981260b31261d6913116126a2fa9de02d796a97945753dc3ef2a2787de511d4a1faaa2eaa67a84582580b336a1b942f54e9d4e704580b216837a0ee9c78e2e93ff27ee60d53371c1c01a42ca5f88b425851fc00300b336116a6de363a96ea53a0969bb8d6e06cc97533635394ee34f8030c652fa36e00c697291c60d35f1a3c4efc28bd3570c6306006a034385570c69df941e22d1af3c3c67f0c612d3b5c31a76e76784b3a6653a24c12c01863) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_12 : List (List Nat) := rdLv WT 10 48 0xe92581e061c00ad8e9259bf0781800589607802006bf0d98960781800801afd8a61bc020055552586f41c020054960781800801af9896aec1e060020058960b1070600200589641c1e060010518960781800801af5896078af008010d9896078af060010518a60781866c0150781866c0131d4960799b0043652581e0619b0043662586f0799b005496078181b19b0058960781866c01af1896aec1e0619b0058960781866c010ad8bb2581e0619b005896078180090f4198960781800919419896078021f43641989607802005a40d9896078180087d41989607818008016918a62586f008014198961bcd9078020058961bc02004364198963641e060020058e907818005c44199293a41e060014198e9078010d90653a41e060010d90663a46f078014194e91bc1e060014198e907818279065298e9078180050663a41e0600131d0663a496078010d90663a4961bc1e0050662581e0609e4194a62590506002005896414020043652590506002004366
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_12 : LevelN true s10_T 5 s10_d_5_12 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 391 688 0 0x1485a7d38eb00684b00684583d8030f600612c00c5ac24c00d1e7c598163f401beb000062d6001875acbe3cb90b003485a00c2587b01698b00307b2c8eb1fac6e00c02c22d61f3e3d75ae30f60060f600c3d8630f600308b21d313674c4dac2e7c3b4b6860f60060f600c2587b024019d3000624c0030934a68cc01a74c01b8330600d290b280308b016ad390b4c1aabeaf3803561c259efe3ac01abbe096acf878f1263adf5955757dc7584b575c89824c787573c018efe24d5f700612d54f12609655c722602c018931ddc00b222c1d6adf80f7717626c49ab9e26d04b02afe2ec13612cae79ede26cc3f1169577012d5cf136adb824c00c4982ec498758424c17624c400c4980184b44589304b5005a00611602cacfa22cf671d622c75ae31d6ab7800c2586309600612d5973a626cf5f096d0c75aace2ed563c018498eb46624c75a802c4590b11602c4580355bc76f157f559c003b3826c0189b4abb8ebe) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_13 : List (List Nat) := rdLv WT 10 48 0x78180049e31d496078180049e31d81e060930049e52581e060012796b62581e0049e0d9496078180049e0d98961bc1e0049e52586f078180049e62581e0606c0049e62581e0609e0ad496078180049e0ad896078184309e52581e060017309e6258df078180049e62581e06001b009e62581e2bc180049e62581e06001279d664a496078180049e6298e9078180049e63a41e06001278c763a496078012783663a4961bc1e0049e63a496078182782b63a496078184309e63a49637c1e0600163a41e06001305a56298e907818005a563a41e0600131da563a41e06093005a563a496078010d9a563a4961bc1e005a563a4967181e0600163a496078180056662ec9607818005c462ec9607818005d664a4bb2581e0600162ec96079c30600162ece907818004c16298bb3a41e0600162ec96078187400162ece907818004c762ece90781824c0162ece92581e0043662ece92586f078016298e907818005c063a41e06001700c763a496078017003663a4961bc1e005c06
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_13 : LevelN true s10_T 5 s10_d_5_13 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 402 723 0 0x30eec1fafde1ecc4f00b0c653787b402c066805a62e12c0581b01661bc507b306ebf380b11600588b00b0c602d2163ac05adec05aaacb930f136c17980f3efc8589b025b4b6864f783db7b619d41ed867609c12c3d80b116aaaac33b8b563c983893521624d7df2161260eb4a646cadaf6ebcfa33237d016aa88b5f5c2591b01612c05ae2c8584b14a910b1162f2e20216bbfa8458eb016a8a24510b009ce22d01690b016e0d48588b1d602dc180b577f116a56783301612c0587b016b2781b0163adc19cb485a22c75802d77711656baede2ec75814de00b09600c9ef56fd76713612d237d5b75d5c01875ae7ea42d3fdd5477c058031d602d2b3d5af3fdccdab8f9f6e3ad7175c63ad70f0c612c0184b00688b0c69f5e6863ad707449919803556ef5b1c22c01adce66c0588b63666cb3716ce22cb5f5b7ccd88b4cd88b0e3c05a08b475aad7e56b9f3e0c600c2599b0c6537822d40588b1364f79f2e24d1d691be8f3ad4e22d69700b5d63ad67f4c187b09600c02c4dad1ed2c26c75acee12d424d298eb2) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_14 : List (List Nat) := rdLv WT 10 48 0x298e907818005dd6298e907818005d262c4a63a41e060016298e907818744016298e9078180050f6298e90781800581653ca63a41e060016298e9078180050e63a496078180050f63a41e06001710c763a41e0600131dd664a4e907818004c763a41e70c18004c763a41e060010acc763a41e06001430c763a49b078180054e9078180055a31d8a63a41e0600131d8e90781824c017599293a41e060930058e9270180050e92701e0600153a41e060930042b63a41e060930050c63a41e061cf43a496b041e0043663a4da2581e0043663a496078016983663a4960787d0043663a4da2581e0600163a496078181f40163a4961bd2a0780163a46f078012614e91bc97078015298e91bc014298e92586f0054e92586f078011298e92586f0780111d8e907818004985298e91bc180054e91bc1e004c753a46f078930054e92586f0043653a496078180044a6078180049e305496078180049e5698a6078180049e529896078180049e6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_14 : LevelN true s10_T 5 s10_d_5_14 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 572 806 0 0x1b4f00612c00d096cd780309644d006a12d9a700660da076cbd9473fbc458031d6cffa22c75a1deab7933767dd9ef116c9f9fcebac3acc1ab26ead38031d601600c12c0184b003096a00c12c01a84b0061ad83f09600c3584b006ccbafdea12c01b5ce12c01805825803096003025800d92f297c22d21f42580184b00612c00c2580184b0036a7c5d84b006ad4bab4ce6a7da970160198f04b647cb97945eb6780b55012c280b0661c0cc7b30e096c8b941e116d47a42e7efb4fe1ad60dc4584b003597f57e711602d09600c80b17680b00cbb825800458009600d8e71367eba9d3475996e24d3a63ac01b1beaf39f9e025803096803096c6babbe44c01b46e3acd079336ec67924ecf3803483d0eb00304b001849a5b000ce98cc79987631c91f401893003481d1d622b00612d9af331e80322650c019135289358af5ddd71f23dd6bf5a9d9df003673c1d60000c24d8a723bcacfa64e5657d8970068ff9132b600d1a6eb11e12694312600c258eb2988721bce7700604b000611600630600622602c00c25a200650c801849b0fe433b2de39bc00cc1700b04b61dc83f659c01a3ee875803025800604b4960530de413a3dea00c49812c0c33900eae7995f00604b00184b12612d5617c0191301600d09600d8f762fc42c02ccd80b70602c3d80b116005845805b16e42c75b83578721622c02c1ed90f63bd8af627d87f4445b09e605cfc72162edc1805ae32b5c02d8a7445a63ec238eb) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_15 : List (List Nat) := rdLv WT 10 48 0xb12581e008011298a62586f008011298f72586f078020058961bc7900801129a811bc1e008015b086f078020054961bc1e82c0152586f078010894a62586f0080111d8dd2586f078020058e90781800801261896078180041426189607818005b152581e06002005b162581e0600247549607818008014758b12581e060010518a62586f008017498a62586f7440200581e008014709852586f468020054961bc1e008dc0058961bc02004b252586f078020051962586f270020054961bc1e009cf52586f079170094961bc1e45c020058da2586f00801529896060020044a62581e00801128c7655896078020044a6258020044a0d9496078180044a689896078180084a04d8960781a060021298f72581e06002005896078180044a0518961bc020044a0d98961bc02004470d98e92581e061de0059292581e061d00058e92581e060f954a4e92581e060f963a49607818004f963a496078184595293a496078184598a63a418005c45
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_15 : LevelN true s10_T 5 s10_d_5_15 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 425 874 0 0x1bc712645f9ace1ad677c4988af4d57509c019130eb355cbd8eb675c01a4ae453844f8931d656c25800c4d800c49800c049800c4d800c01260031360003049875800ca58006126006089b39e24c01911e12600dc771d644cbff23aca1849910e00c709d1d680b2f6000c87f405a001ab87ee1f90ee43f9116a3a6cd7c03669d217ca380e000018bd849a42ba947875909e91f908e0018a1b78e4837000c24d20bc9378eb000c12c663c0184b00612c01a77e12612c81f00304b197700612c018024c00304b5001825a87593348bd102e12c0003096126ddf8030963ff86b65bc4987ef006226cb38031f9c2586b224c7df0961ad95f00307d70d63d79132b60d60061ad1260d624c75824c1ac2580350161ac2580be1ac2580597b016cab8031f1c3584b1d680be44cad8031edc8984b12612c758f4e1ac259131263ac25b6ae11601606c01b71e06c10b579ab62ed67a977f4bfd10b116bbf96beaf7a5fe02c018eb08b56580db61ed63a80458f33fdc75805adce3ac01600602d) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_16 : List (List Nat) := rdLv WT 10 48 0x258cd078180080162581e060014641462589c060020051162589c06002004e56258e4270180080162589c060020051062581e060020051162581e45c1800ac562581e45c18008db6258e4079170600262581e45de20600262581e46117061496078180080136d8960791845c1800589607917060020ad896079170600243189660c1e008010d989607802005820d981e00801b103653cc1e008010d94f32581e008010d989607802004363c98961cc021f4010d98da2581e0087d00589607802370010d989607802005190d995625ac30780200589607818008016099562581e0087d00589607818008013c98961bc1e6c80152586f0780238c01607802004ce2614961bc1e005b152586f078024754961bc1e008014758961bc1e009dc52586f0780274d4963886f078025258e21bc1e008016298961bc9c0080162986f008012614a61bc97008015298961bc020050f6298961bc0200581653ca62586f008016298961bc020050e62581e00801128986
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_16 : LevelN true s10_T 5 s10_d_5_16 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 366 913 0 0x9379f301600ca3f40a73061adabf09600c49b56ea4f943e453c05a14daaf525ca17126d538037b612c0180b43580186b09600dbef767c05a14dd97006ec7b7ce12c0180b419b500b19b37be025b7ae50380b03600b0d60966f3c01a12c0190964e7a09e4e386349bf009b074c00c06c83188238b304d849863026c25b4ae18da4f40fc49b48e8178eb0060d614c4d8931d300681384dba02e4d7a4d3825899f13612da3f000650c0034a7ca1a4cbba8e947875932e94b931e943a930ee0f9100001927f2f604bfa0715c006ba3eae8ba4eea4bb926f25fc75800c4d800c0126003136344e00c4980300498398e54019d314019f372fdbd70eb266933a92de12c01b9ae3acd0b803458dc8700692ce1d6006226142700674c01c1300189580191300644c401a92bed03a7fe8931d600d9ff1264abbeb1d6859b3ee4a7b3de24d3f74018eb4018eb5c87679c46380335bc35893) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_17 : List (List Nat) := rdLv WT 10 48 0x2581e2f8180080162581e2f81863c0162581e0618f0041462581e0600263c1362581e068180098f62581e06001051dd62581e062c900549607818b2402005896078180098c00589607802005dd7498a62581e060024758a62581e060027718b12581e74402005896078180050f6898960781843c1452581e0600143c1462581e060020054562581e062130080162581e0600243d816298960781879401653c96078180090e62989607802005db6298960794000801629896078fd0600162c4964681e00801625a82078180080162582c468180080162581e060020052362591a078180041462581e060020049962581e06002006c862581e2f0180080162581e2f0183700162581e060dc0041462581e060023701362581e06818008dc62581e060020058562581e06002006c762581e060012c9a262582c06002004b262581e06001050b262581e06002b180162989606002004b262581e06001465a262581e060024642b62581e060024311962581e060024641362581e06818009196
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_17 : LevelN true s10_T 5 s10_d_5_17 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 125 953 0 0x80b0cd805aa00625d782580b2ebcba76d3de47367e6cdd006050846cbc85bc3ee53a1debc2ed93801b63ea6f8eb723c45aa6ba0cee0f8e981b4458019e0704b703d116a51e53f80b4cd805a19b00b0d652b84b11301600612c018dffa096da3930602dd6f37ee80340a700b) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_18 : List (List Nat) := rdLv WT 10 48 0xa63a427068015298e9258270680163a49609c010c14e9258270781a2798e9258270781a70189609c1e068012618b1258270781a0058961bc1e068014919f12586f0781a0058a62586f09c1a0058961bc27068010d98961bc27078013158bb2586f09c1e0058961bc270781a1298961bc270781a11d8a609c1a0080155589609d070680200589609c1e0699b0058a625827068024198e909c1e0690653a49609c1e0690662586f09c1e06906625827068023194d125827068023198a634427068025298d1258270680263449609c020c14d1258270781a3fd8e93449609c1e0698d12586f09c1e06989609c1a008013198a6344270680200589609c1e068013fd89609c1e068010898961bc280781a00589609c1a0088e4919f125827068022398bb258270088e53a49609c1a2394961bc270688e53209609c1a0094960781800801641896078b60600105189607818005f052581e0619a006cb62581e2f8186680162581e0618f006ca62581e06002005506
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_18 : LevelN true s10_T 5 s10_d_5_18 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 375 974 0 0x1312604c498c18019224e057811c3ac09800cff3bebe07d5c1269501bc03efa3bd9e3ac2591ec75ebf2265c49a4bfbd6e12d099c01e22624df371561137ffdff7112611357abd3d4e81e7c498037c9dfef7460f2e40ff38f1e24dd181980312600609318624c75849830c24c30d00310935f67517fdf3f511c2ac0935376fbba2fb812604c49813126306006afb7aa2e7be6e9ef8558930260035f5f171c3eae12604c1449a801aaa8a9e156012600d7c7c547055a024c2ad0462263d7e4947b1deb7093113408eef57940bd8e007a5c49875aa499824d22604988980f47a00008820ba24c06cbcf09660c05a62c500b10b01609600581b01666c058036d666c05bcde19b) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_19 : List (List Nat) := rdLv WT 10 48 0x3449609c1e80002625827008132392467c49609c0204c8e63209609c0204d4f109c1e008017f58f109dfc078020058a63c427008015298f1258270080163c49609c0223949609c1e33c0200589609c1e069b200589609c1e0680249d89609c1e008012e58a62582700801b31a472989609c020059292989609c1a0058a6258270680260594f2989609c1a0098a609c1a0080156d89609d690680200589609c020055a3158a625827008013158960b02707801315896070270780231589609e510780200589609c020056652ec9609c02005666258270780200566691c9609c1e0080162ec9609d680080162ec2707802004c162ec9609c020055a6298bb09c020054a62ec9609c020058a62ec27078020058bb25827078013fd8bb2582c09c1e0058bb25827078022798bb25827078022398bb2581c09c1e00989609c1a008015998a62ec270680200589609c8200801525827008011d149609c02004304919f125827008010c19fb25827008015258270781a005f26
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_19 : LevelN true s10_T 5 s10_d_5_19 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 253 1037 0 0xab4948049a14f00da2ae14701301b11383ddf27500ab01b11350093001b81dc4cbbe1f0439f0781fe0277bfc4bfbdee04cc1a24d475813849df9f0936067255dd1a15602702f929e128e7c9dfef424fc49b824bc7c9c073e2849803648b81309383fc85a24c90f21624c09920f057be4e47f8f9389302624c55813126227067aa47bc01ea03905fa24c4778473b063c14f04baf77809b03609f21691be409a89de24d2160268347235c024c01be3e4678934000301b0032660003091268c191309311300937b5d) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_20 : List (List Nat) := rdLv WT 10 48 0x2ece9258270088e625827008012389862c49609c020048e62586f008012392467c4961bc020048e63a4961bc270048e6258270084a2394961bc270084a23989609c790080152586f09c790080167c49609c022390663449609c0223ace6b34d1258270088e67c4d1258270088e625827008ff2394d125827008ff2398bb3449609c022398e93449609c022398d1258020e08e5344961bc270088e63449609daf0094d1258276bc022398d1258276bc02005896b3c27008012398c82582700801b39acd3209609c020059f13209609c020058c825827008015058f53209609c020058e93209609c020058c825802004385320961bc27008016258270080123ace6258270080123a026b349609c020048e67c4960a0020048e6344960a0270088e6320960a027008016258270780249c1362582707802005ff625827078016c413625827079fe00801653ca62582700813671ca62582700801625827008133194d125827008133198a634427008135298d125827008136
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_20 : LevelN true s10_T 5 s10_d_5_20 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 292 1074 0 0x127113a3cf12e28f87fdecf871cb1893883d0eb93d8e81b286bd7e253e4927f449bd6e6ae2571137abc49c4de50c24e2472864883d0112656c0d844cadb0eba0409303604c04b2b6f5395330606c2264ec44e1b7276893306113306444f10fa09301b1133dde01eef885c7bbc8bba1459c50498898932770fb824d5376226f5793b00d804c24d457c000365ac0d860c9d889c35e893879c30690efbd3e224e447de9710024c9daa6ec899e8f13b0364ec0d93b86de1af22606c8991265acc18dd81b11326ec8981b2264dd80dc2ff0c3c2ee00e16f1156a89ef0c55801b53e7026863c55801bc315606c018ab) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_21 : List (List Nat) := rdLv WT 10 48 0x298e909c02006d8625a0e09c1e0080163449609c0231ad86298d109c02b614d125a0d09c1e009ad72582700801529ad609c020054a62582782c02005a0c25827078020058e92582707a0b0058d12582707a0b00989609c02006d5525827078014ad49609c1e008014ad8960a01e008016c58a609c020060252582700ad400420625a0a09c1e0080163a42707802006026298e90a0270080167c496078020042262989609c020042262582707802006096b4c9609c1e00801625827008010882063a42809c1e0090662582707802089066344960a027008c66298d10a0270094d125827078020898d109c1e008018098960a027008013198a63442809c0200589609db20080123989609c0249c8e525827009270048e625827008012a549609c02004a923989609c02005b123989609c024d08e57c49609c024d08e625827008014d08e67c49609c02b488e625827b44020048e625ad009c020048e625827008e023949609c020066b52582700801239f26
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_21 : LevelN true s10_T 5 s10_d_5_21 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 275 1108 0 0x38d3e3371d7197a00c4981b8d1cc180d80193b00604d19f80191938ab53062ac01803604c0038cdc9d803015600719b8eb8cbd193a00d09340193b0060036186fd461e8031f38bfc4995300602645ee00c226460e00303330717ba44c00689329645df17b8031d68031d60032260cc00313b00d93b0030260031830064ec0064ec45de00c9d90038b9e1b701b4dd8ab00361130558934a7c0dbe1ef8393b8a1c01b5f0f0098dd93b89fe17f7bfc006c0993b49fe177126f7b81b2f65ae277044def75879d27606c9d92d640d860c6ec024c44c0930131bb000931131ed7224d) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_22 : List (List Nat) := rdLv WT 10 48 0xa6344270080143d8a6344270090e5298d109c02004146298d109c02005a263449609c0243942707802004ff30589609c02004ff5698a609c02004ff52989609c02004ff62982707802004ff625827078013fc38625827078023fc8e62581c09c1e008ff62582707802005f762582783c1e00801625827008013fcc66258275c402004ff6298d109c02004ff63449609c020056662ec9609c02004c662ec9609d71008016298bb344270080163a49609c02004c66298e9344270080163a49609c1e004ff63449609c1e0089e625802004383194d125802004383198a634402004385298d1258020043862581e004ff0e14d12581e004ff0e189609c1e0080134d89634827078020058d109c1e008012618961bc27008013198a63446f09c0200589607802b700152581e00801b69496b6c1e00801b6989609c1e00801b698e93e827008015258fa008010e149607a43006d952582707a43006d962593207a4300549607a430043852582707a43004386
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_22 : LevelN true s10_T 5 s10_d_5_22 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 380 1130 0 0xab02606c098030368f7d3f7101318300614098eb917d3ef5306f9393b5e18eb4f5df7f156f9393b455a01266ec047af227c1ef1e7c1ee8f1e4578fdd417424d7c7c04c44df27833c60e4278efc55a3b7911e43f026c46e006b1d7813449c74f1cfc72f1bfbeee2ac46ee093833e36f7dbc0182ac4981b4d3c7588934d1c85820cf533f907d32f7d9c24cf93a4271d6993c83e2adf5f622700642d4c1c01b0cfbf9ef2c9d849a91bfa3ac24c758930eb478f1b7b077a91267ccb5c32efc7889bcb09d893477e3ac498f9aaa443e9126aa00e30f126ac42e3ae35f883c018132357096226a3ba2077d3d1b3a1ff7d1c018634dd93b7cfc0963ac319835113803c9d8006f9b8f984986981b0498018f98498f98698f984980d80031d660c49801861893256e00c01261d61261a61f304980d8018f98698f984980d800189b00189300180931f30d31f30930360930) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_23 : List (List Nat) := rdLv WT 10 48 0x2582707802006e3625907008010e149609d0700801b89896aec2741c0200594f2582741c0200589609d07008010518a609d9b008015298270799b0080162582707802006e1625abb09c1e0080162582c09c1e66c01625827078024d10663a42707802279066298e909c02005066258270780227906629896008010e10663a46f09c1e005066258d909c1e0080162582707802006e062989609da30080163a49609c1e68c0162586f09c1e68c01625827b7c0200549609c1eb78020058d125827078014ad8d125827078024d19f1258270080131989609c02004c668989609c02004c67cd89609c020041431989609c026e80131989609c02004c67dd89609db90080131989609c02004c67d989609c02004c6b39acd258270080131989609c02004c647d89609c027d0013198a63442700801b39acd298d109c020058a6344270080152d8a634427008017d5929298d109c020058a63442700add0058a6344270080147d8a634427009f40058a634427008017cd8a6344270090f5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_23 : LevelN true s10_T 5 s10_d_5_23 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 251 1173 0 0x181f30eb00330600d0ab036b2f8034b58032026226026963f2cce00612706fbe4ebfde04d63765cf21600d1838b3d5b7401ab3e7f9c499f271d72d7ab1e824c7593b400624c75804980309302600df2796bd5574126889893003006c75801b2a7b28bc47f29fca0e30729f8ab183517dfd72768ab949dfc77962ad5515cddca6e4ed7866ed50fca52f3207bf7ea1bc80efdb93b947c559bb2768b9d5226a17a590de3ff276bf5e2acdd89d80322600606c8989daa004c75bf4e2ad30723b8ab41d68ab7e7c09a27660c55a3ad40f490ef9393b646f1d7217c7df07b93b5f9715660c75c1cefc3abcb22ac09c7ce9ff82ac00604d) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_24 : List (List Nat) := rdLv WT 10 48 0x27078020049e30589609c020049e5698a609c020049e52989609c020049e629827078020049e62582c09c1e0049e625827078022781d625827078028849e6258270090c27949609c02005cc27989609c1e0080198189609cdf0080152582737c1e0080162582737c020049e6298e909c020049e63a49609cdf008016298e909c02005a562582707802279a563a49609c02005666298bb3a427008016298e909c02005c062ec9609c1e009c063a4968881e008016298960080143c38629896008010e181653ca625802004386298960080143838625827008012c949609c1e0091d525827078020051d607802005242614961bc1e009270058961bc1e008014d18a609c02004985298e91bc270054961bc27078012799f12581e008011298a625827008011298e925827078011298f7258270780200589609c790080112989609c020044a0d989609c02004470d98a609c02005557d5929298270080155594f29827008015558a609c02005550518a600801554385
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_24 : LevelN true s10_T 5 s10_d_5_24 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 354 1216 0 0x317e42e0df316e3ae0df12604d562be64f511273a7ce8ec11e04c61cdae04c44c60df2782fd8a712720f8130eb006c4fb3ab89321604dbda42c75813663f9bfc498036637337b8befcc5e1481ee72bdba24d2f7a5ef0eb165bf905d503642c09a842d5e7c49a04e0b75ddc49c17f02b8c31d600c3ad73f9b1e0b7971e04f5c7df2796bd9add6c71213ad7f05fcd7eb538939afe047837ca1cd5e3acc18ab5401a3e71263acb58932761a68eb1271ef96b0eb489a50c01943301f8018036174dc01cceec53e8138a5e28f301b9631d4f4cce001b13f84cbc50f013c4ee8eb3564bf80316300658c01b00f809800c44d1af800c09800c60c00ca180328600c89943003286003093993e00f989c01943003286aa8eb22624e2572b731389300604e24f8d7c5137801c48e04e24f00713384984b02656cfff80311309624c0d9ff722609644c03660c01a8ab46182ad66f1272ef8134b5801c1be0d31f3979c9d9f3003113) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_25 : List (List Nat) := rdLv WT 10 48 0x9609c1e0093405189609c1e008194d189609ed1008014d189609c1e820020059f12582707a060058a6258270098e0058a625827008f954a4a625827008f962989609c02004f962989609c024595292989609c024598a6258270090f0518a6258270081943d8a62582784c0200589609c020054b60592925827008016058a625827794020058a625827008016b192925827008014398a6258270090e0518a6258273f40152989609cfd00801629827008014e181653ca609c02005386258270780200605625827b9402006e662596a09ee500801629827008e00054a609c1e008e000589609c02005375258270780200537625827008e00053762596a09c1e00801625827008e0b9001625827078023808e62581c09c1e008e06258277e40200549609c1e00a040058e925827078024758e925827078027718e925827078016c58a63a427008017c98b1298e909c020058a63a4270054b5298e909c020050f6298e909c0200581653ca63a427008016298e909c020050e6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_25 : LevelN true s10_T 5 s10_d_5_25 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 284 1267 0 0x132fa80196b02716b80362bf9f7c0d813156026216aac4b5a27d4c2e42c55d13f30bc9de04c3ac156036a126c335002ac3ce12f9f5dcaf2c25e81b869c7580392be12f9f3c4980dc24e3ac498039f1e7bf729e7b79a9c5580340dd12e1d624d9ebdc9fa17d611f013036409893013540d813036124f81350be2ac098031d644c018930273cfcd3ee47a49722ac89362b702660c098e300606d4098931d604c49889c1eef9381312604c49801b08b8027407d00e376aa00d8131bb12604c4980337604c4986ed0268930018036c0df1538138abe7ef4fce9fdc0194300644c00c2591328680351d69f3c0983ac00604d681e777449802659ff12703391d6893156475b3ef02f809b3de24e76f51433063ad) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_26 : List (List Nat) := rdLv WT 10 48 0x1e068020015b59d8a60701a0080056d8965a81e068020018960716906802001896070020015a3158a62581c008003158960b01c078003158960701e0088b3158960701e060003158bb258c2078020018bb2581c008005998bb2581c5a0020018bb0701e008003058bb2581c008005698a62ec1c008005298bb2581c008006298bb0701e0080062ec960701e000ff62ec960b01c0780062ec960701e0088b62ec960701e0600062ec1e068020016762581c06802001666298bb0701a0080063a41e0680059d4e92581e0680059d94f3a4960781a0018a63a41c068005298e92581c0680062581c0781a002346558960701e0680062581e06801001ac691c96078020040062581c00801001666298bb07002004006298e90701a0040062981c068020015562581c41c1a0080062581c0781a66c0062581c06802000c66298d10701a0080062581c0781a000ff6344960781a8000062c496079b20080162582707802004a762582700927004a9625827078020052d62582707802790016
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_26 : LevelN true s10_T 5 s10_d_5_26 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 147 1319 0 0xf5c61879f4afd2ce0f1c3bf0edc3afa57c45873e04c4dad39e1c7870e1161bf8377a57c1b7d2be04c4581304580b22ae9a7543673cbe97f06be1a67e997825c357402688b0d1c09aaa38c337065e1174ab864e061811602c30c11602c5580b15604c458131162ad00642c0257116b6c117d2bf4b3843e30d15610788b5e1d2ae2ac2071c681b753c7cdd6743ac813276c5bee9f8759bb026) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_27 : List (List Nat) := rdLv WT 10 48 0xa63442c068010018bb07802000c12398a62ec1e008002398bb2581e000ff2398bb2582c078002398bb25802000212398bb2581e0088e22d8bb25827008002398bb2581e060002398962501e0080052ec962501e0080062581e068008d08e6558960781a0008e63a49609c1a0008e62582c0680023a3364a4960b01a0008e62ec960b0002394960b01a00232239a312582c06800239896068000b88e52582c0688e21d4961bc2c0688e52586f068002394961bc2c068002398c82581e068005058e9320960781a0018c82582c0680053209609c1a008006320960781a0600062581c078be0080062581c0781a6ac0060781a008004e16762581e0680059da263a41e068020016762581e068000396762581e068020356762581e0681800167653c9606802000c6653c9607a1800800653c960781a001ac653c960781ab9c00653c960781a001a2653c960781a0000e653c960781a0080d653c960781a0600062581c0781a001ac64a4a62581c068006298960701a060006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_27 : LevelN true s10_T 5 s10_d_5_27 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 247 1340 0 0x22d7188b151eb1f82bc50f21604eb17829c5072174afbdde026a277d60f04f90babdd1264859a97c49d5df573d4beb56f88b0555e0f7390b4139c45b553bdbe26fd5af56781b506753f911681311753ba02c75845875d51f54388ef537d4bea2a57222da93c51a24c118eb04752387589b475811d47e0758931d6008d23ac118eb1269131263ac012751ba12c3ac00934899208c3ac12604751384b00499131161d608c75812cf4f9e9708b1d602c08b5105da89ea2712750b84b550161ff908f0c369ff421c02d22cc12e9f70fdc71a9085c085c258e31d60274bf853) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_28 : List (List Nat) := rdLv WT 10 48 0xa63441e168020018a63441e068180018a62581a008003198d125827008000c18d10d01e008005ed8d10d245078020018d125834008003198a634434008005298d1258340080063441e068020017b62583406802000c66298d10d01a0080062581e068003fcc6653c960781a000ff63441e068003fcc16298d10781a000ff6344960781a3fc8b63449683c1e068006344960781a000ae6344960781a9dc006344960781a001c463a4960781a000c66298e93441e0680063a4d12581e0003063a4d125834078006344960781a001f76344968d81e068006344960781a0023764a4d12581e0680062582c068003194d12582c068003198a63442c068005298d12582c068006344960781a0002e6344960b01e068876344961bc2c0781a6344961bc1e0680063441e008010017b62583400801000c66298d10d0020040060781a004003fcc162981e06801000ff62581e068013fc8b625a0f0781a0040062581e06801000ae62581e068019dc0062581e06801001f762582c06801000c66
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_28 : LevelN true s10_T 5 s10_d_5_28 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 146 1380 0 0x1863ac9d6b87aebc707011600c4581311600c759831d6156278f800dae9c6df15636b822c558d9f5e3beef5df838cbedf5bf843425abb7ae1ebaf7d9c22d404eba77d7cfab88b0036b7fadddae3dae1cb5b7d6be2ffd69f597802fb822d23ac0988b026ad9eb57173eb47ac9c458b8eac0c75a9818eb5646aa022ca55df1f08604c054f08b) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_29 : List (List Nat) := rdLv WT 10 48 0xa60d002004005558a60b01a004005558960d107008010018960b107068010018a60781a66c010018960d01e66c010018960781a00400b85896aec1e068010018a625834008004198968f01e008005258348f01e0080063a41e068007110664a4e90781a0010663a434078004194e90781a002344199563a41e068004198e90781a22d0653a4270781a0010663a41e168004194960781a001c44198a63a41e068004198e925834078004198960781a002374199292581e068004198a62582c068004198960781a0002e4198960b01e068874198961bc2c0781a4198961bc1e068004198a625905068020018e94141e0680053a4964141e068006259050781a0600062581e06800319a262582c06802000c662582706802000c662581e06800038c662581e06802034c662581e06818000c662581e06800319f762581e06800319f662581e069f4000c66344960781a001ac653c960781a7d0006298d106802000c664a4a63441e068006298d109c1a008006298d107802000126
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_29 : LevelN true s10_T 5 s10_d_5_29 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 193 1405 0 0xc85d95ee8c458f3e5c60f2f65788ba59dfef404c01d8fee8eca7156858ee22d42ac22ec8f001604c4583ac02c22c00c30d045802cc188b00604b0260c31260330960c31360cc00c4983300306601680306600c198006045813b1fdfe71176338018c3543c788b5c624c11849826c7589303608ec671dbc02c045818697f5d5447b0dd52f2b2fb11ec1f50fbd43ef565ea12dfbfaefdfb7b03d5faf69f76bc71c5d5bfd76e04df9f564e35ef9) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_30 : List (List Nat) := rdLv WT 10 48 0x2581e068014f54960781a0053d0019292581a004007119292581e3f4010019292581e068003e59292581e069160018960781a00400ba18b12581e068010018960b01e068003e59292581e0680121d8a62582c0680060594f298960b01a0018a62581a004000b98a62582c0680121d8a62586f068010018a60b01a0040056d8960b169068010018960b0010015a3158a62582c00400315896078010002e3158960b01e004873158961bc1e004003158960b01e0048b3158bb2581e004007dd8bb25a40078010018bb2582c004005998bb2582c5a0010018bb0b01e004003058bb2582c004005698a62ec2c004005298bb2582c004006298bb0b01e0040062ec960b01e0009e62ec96078010002e62ec960b01e0048762ec961bc1e0040062ec960b01e0048b62582c06801001666298bb0b01a0040062586f0781a0063364a4961bc1e068016298961bc2c0680162586f0b01a0043662586f0b01e004c562ec961bc2c0780162586f0b01e0684a62586f0b01e06847607802004005557b6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_30 : LevelN true s10_T 5 s10_d_5_30 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 174 1430 0 0x58df5cb8075aad17201b217663d56e036b4c0992aee8d65855809929f677823ad9d69d9ce08eb575a766f823ac9c45928e5c624fc937116497ae314624c4d824c4d893b43c09da0e42cb4f245c11642c45921e04eb1f241d8d81323fd8d88b02622c0988b48eb08bb3fd75d9df67391ef65fd9be23bc02758bd33e473d9af063885a46fad51ec0c75b5439819136a5f026d60ec0c8d70116bac8cfa9fd158bdf224da9dcb2fc75893ad1c759131363aecb71361d612c4d8930eb591d4de8eba99c26c7584b) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_31 : List (List Nat) := rdLv WT 10 48 0x2479141e0080100189607802004005ed89691034078020058a60d002004005ed8a60d245008010018960780200400bad896ba81e008010018960d1f8008010018960d01e6a0010018960d01e00a490018960d002004001d18960d01e004000898960d01e008001298960781a008003e581e008010015b5ed8a60d0020040056d8960d169008010018bb07802004005ed8960d002004005998a62ec34008010018960781a004007c98960781a006e90018e92581e068003e58a63a41a004007118a63a41e0680060594f298e90781a0018a63a427068010018a63a41e004000498a63a41e168010018a62581a004007118e925827004000c18e90d01e004005ed8e90d245078010018a63a434004005298e9258340040063a41e068010017b6298e90d01a0040064a4960781a0009e6298e90781a0009e6558960781a0009e63a4960781a2788b63a49637c1e0680064a4960781a700006298e90781a7000063a4966fc1e0680063a4960781a7008b62582c078be0040062582c0781a8fc006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_31 : LevelN true s10_T 5 s10_d_5_31 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 108 1445 0 0x2a2ac758ab1d68054b80190bb2bd151e022ca870368eb005813819ec6759622ebaf02702f8030661003aedc49811600c4581311600c5580b1561161d6000ec7fae9c0458eb1163ac05c0ae3ac0587b03612c3ac02e04f036b4be0471d602d0ebab1cbdfaafeccf) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_32 : List (List Nat) := rdLv WT 10 48 0xa62ec1e060010018bb2581e004002b98bb2581e004000d98bb2581e060002798bb2581e06001bb58bb2581e060010858bb25827078180058bb2581e0600400589600801000335998a62ec02004000cd8bb5f01e008010018bb2581e92c010018bb2581e008019298960781a0009e3fd896079a8004000c189607802924000c1896078020040092189609c02006320c1a3125827008010c19fb07802004003058a67ec1e008010019fb25802004000859fb2581e0080122d9fb25827078020059fb25827008010018960d01e6ac010018960d01e00a3f00181e00801000c15ed8a607802004005ed81e00801001385ed8e907802004005ed896078020048b5ed89609c1e008015ed896078020040d5ed89607818008015ed81e00801002ec5eda4725802004005998960780200400599a472581e004006b189607802004006b189607802000f9591c9607802000f962581e00801000f9691c96078020048b691c96078020040d691c1e008010017b62583407801001ac62583407802000f96
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_32 : LevelN true s10_T 5 s10_d_5_32 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 95 1453 0 0x166fd2ff6ebdb7e06e977801c45b57b95fe66d116c0c45a489b03801eaef01b0331176d3813216557db5edb3e2a9d153e8134a9f1176cbdb1f6c39224d18300709f849b07f80384fc0d909b8fff006c26e24c7ffad6741fe00d07f042c01941fc8596af8ab) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_33 : List (List Nat) := rdLv WT 10 48 0x960080100166aad8bb2581ebc4010018bb2581e0098a0018bb2581e008019418bb2581e004006b18bb2581e008003e5a4725968008010018bb25a4d078020058bb079890080100189600801001665698bb2581ebc0010018bb2581e009880018bb2581e008019398a62ec02004005998a62ed68008010018a625802004005998bb07801000ff3058a62ec1e004003fd8bb25a0f078010018bb2581e006770018a62ec1e008002798bb2581e0009e3fd8bb258df07802001896078010009e3fd896008010002b5998a62ec02004000ad89607802778010018bb5b81e008010018bb2581e008010a9896bbc1e008010018960780200400ac18bb07802004005e18bb2581e00400abd8bb2581e0080046589600801000215998a62ec020040008589607802006ee0019862581e008010018bb9301e008010018bb2581e8d4010018bb2581e0081f001896078020056622d8a62ec1e0080122d8bb2581e004ff22d8bb2581e0089e22d8bb2581e2340152582700801001666298bb09c02004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_33 : LevelN true s10_T 5 s10_d_5_33 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 125 1467 0 0xb8dee2f16de2d9d0265b78032165af803485dc3e5a7968f7138b37165e8132cdcb27b43c05da0f4e7a58fa9a7833ed0f11767fc17e56b80b10b01767bc16e56788bb85c0990b2b1edafa57ee0f157e92a7c098018b170a4741feb75ee07b7fdf2715fe0276e7a00eb0f606adc783fedf7013b35e9977c9edef2de71366d6f336825831b236069cb033abfe987044ecdf6dbf) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_34 : List (List Nat) := rdLv WT 10 48 0x1c707802004004e19c73a41e008010019c72582c008010019c72581e008010359c72581e060020058d12588f008003198a63448f008005298d12588f00800625af407802004006259f823c020040062588f078029240062588f008010022b63449623c0222d496078be00400185896078be00400541896078be0080023989609c1e2f8020058960781a63c005418960781a63ef30018960781a00400541896078020040d51589607a130080100189607802638010018960781a0098e0018960781a84c010019292581e0680060594f2581e068007d592953c960781a00189607af0004003158960780262000315896078020064e31589607a35004003158960780207c0031589607802004009498960788d004c552581e004000d8c562581e06001084c562582707818004c5625a51008010015a6298969440200400625a51078020048b62581e00801002f2625802004000b56662582c008010016662581e008010356662581e060020056662581e00801001f762581e6e402004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_34 : LevelN true s10_T 5 s10_d_5_34 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 108 1479 0 0x2ee9f5c5c01a83fae2e01b013016156f0c500300d803000da803ab1ee772f5c85c1fe04cbdf50062160bb7013849d6580b461d70e0265cb971e5cb8a312772fdcae04c4d89304dd3be66c26ee4f012e9d7805c458a311624c45aa01712644c80330838136107545d517) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_35 : List (List Nat) := rdLv WT 10 48 0x298d1008000914a634496008000918d10701e008005ed8a634434070020018960a00200400319896070020040d3198a63441c0080043d8a63441c008000518a634428008010018a63441c008010358a63441c008040018a607002004003fd8d12581c6bc020018e9078020040095989607818008019598e907afa008010018960b2fa0080100189607afa0080103589607818be8020058960b0020001331989609c02000133198960780204c0d3198d12581e804020018a634402000133198a6344270080004d8a63441e00af90018a625802000133198a63441e800020018d125af80780200194f258020001331994f2581e0081303589607a0100800553c9607a0100800607802004004e25563a41e008010025562581e008010365562581e06002006556298f1008010025562989600801002556298f1070020014a63c49607002001896bdc1e008010018960780200400bd98f107802004007f58a63c42700801001896bd41e00800534496bd41e00800671c9600801002556
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_35 : LevelN true s10_T 5 s10_d_5_35 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 114 1492 0 0x1169e4e02602c55bc3156003045875815681b01601300674fa68e95f156f0c9da03644c15600d801845d2ae68c0ddd9e803336005a89ef0c405800303602e18f03602c085dd6ea00d5170055d38f4afa81300300d91303605584580b) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_36 : List (List Nat) := rdLv WT 10 48 0x69c96078180080162581c07802000f96078020040058d7b653c1e008010017b62981c008010017b6298e90d01c0040062981c66c020040063a428078020010663a41c07818001066298e90700200106629896071a30080063a4960701e68c0062581c0781868c00634496008000a4c66344960a002000c663449607002034c66298d1070020014b6298d107002001f564a4a63441c008006298d107002b74006298d1070020011f6298d1070027d0006298d107002002fe6298d107002002fd67c4a63441c008006298d107002002fc629afb3441c008006298d1008000a54a634428008005298d10a01c008006298d1070020000e6298d1070020354a63441c060020018a63441c0080068981c07802000ff30589607002000ff5698a607002000ff52989607002000ff62981c07802000ff62581c078023fc8b62581c008003fcc66298d107002000ff634496070020016662ec9607002000c66298bb3441c008006298e93441c0080063a4960701e000ff63449600800090c66
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_36 : LevelN true s10_T 5 s10_d_5_36 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 218 1502 0 0x3401c618031861d62ac22c558eb017657d2bf4b39f1e100301763f9ecf4afdf1f4afdf1e7aba806c04c0197ab8abbc7c9da3ac5580b215668c9e6ebb7e95f5e3e4edbbfe9c71562bb7cd1af0c9da00644c5598315600180d98315606c4ec01860c400c06c00c09800c60c8032760064ec0189d80301b11314dfa8ab5e58eb0363ac0d80b03660c0d80b1d660c75de1f4dbdddf5eb89dbcb2760b652fe0064eebcf3c5d4af8ab49db4e3d38e1169e7e02652bf4d3ddee2aef0790fc81308b3674d38031563b1c08b0162accdd34e9d7f4af805ddef5d39d5e88b) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_37 : List (List Nat) := rdLv WT 10 48 0x53c9607ae70040d653c960780243c0d62581c078016b00d62581e004006b2fe653e620780200400653c968b00200400653c96078020065c62581c0080043cc662989607002000f96298960700243c0d6298960721300800629896070fd0014a62581c3f4020018a62581c0090e0358965a802004004dd8965a81e0080004d8965a81e060020058a6070023800052981c078023800062581c008e00013762581c008e0b900062981c008e00040062581c008010013762581e0080122e606258df078020040062581c078027780063a41e004000396763a41e008010356763a41e060010016763a49607ab40040063a49607801001ac6298e9070010014b6298e9070020010f6298e907002438006298e900801000296298e90a002004006298e9070180040062981c008010009e62581c37c02004006298e907002001a56298bb3a41c008006259f8008010002462581e00a490002462581e00801002ff62581e0040067424669c1e008010013863a5a70780200400669c96078020040d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_37 : LevelN true s10_T 5 s10_d_5_37 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 120 1523 0 0x20fe21602c36efffbfdd00690b00690b41d602ac04d51d604efa7bf3d0671d68032160f1c0188b02622db51c0988b02622c0980315660e9c7a57c346804cd1d00e022c84b2172f780354ff8cb01603fbc04c75a7f3803402c297f00301642cfc7a57c019f6f4afc33be3c02eef73e7c401d07f) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_38 : List (List Nat) := rdLv WT 10 48 0x2581e00a5f0016762581e008010030762581ead001001a262581ead0020040d62581e008010030662581e004006b06162582c07801001ac62581e008016b08b62582707802005ac62581e004006b00d62581e0040005dac625a0f0780200400625802004006b0c662581e004006b305653c969a00200400653c960780286800653c960780200704653c960080100166691c9600801000c6653c9607802000f9691c9607ae700400653c9607a2f0080162581e004006b1a2653c96078023f000653c96078020062e653c960080043cc6653c9607a13008006258020040043cc662581e00400051ac653ce80780200400653c96078020065762581ec0c020040062580200400c08c662581e004004ad49607802004004ad94f078020040080994f2580200400b55acd258020040031994f2581e004004ad94f2581e8700100194f2581e008004d18960780200701001b002581e0080100194f2581e00a5f00194f258020040d319896078016b00d553c96078016b00d62581e008016b00d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_38 : LevelN true s10_T 5 s10_d_5_38 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 73 1537 0 0x17d7803016e04ec09d107fa7df00fbfff05f705700690b00590b00690ba7bd01683bd3ce21781fdfee80b485a0de02d18f980be02e00c05ddce003bb9f03738606d0069eb300f016a00d1b680b) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_39 : List (List Nat) := rdLv WT 10 48 0xe92581e000ff2398bb344960b0002398e9344960b0002398d1258020002e2398d12582c0088e21d8d12586f0b0022398d12586f008002398d1259ae078020018d12582c6bc0200181e00801001413058a60780200400505896078020054122d89609c1e008015058e92581e004005058f5320960b0010018e9320960b0010018c825802004000b98c82582c0080121d8c82586f0b00200589607b0b008010018960780200400c298c82582700801c25b083209609c020058c82588c0080153201e00801000c76320961bc020040063209609c180080163d41e00801000c16298f5078020040063d496078010014163d4960b01e0040063d496078020048b63d49609c1e0080162581e240010023463449607890000ff63a4d12581e2400062581e6b4020040062581e6a0900040062581e240029240062581e24001000c7655896078900040063d4960781800400634496078182400062581e060900063268c496078182400162581e008fc0016762581e008018b96768c01e00801001676
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_39 : LevelN true s10_T 5 s10_d_5_39 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 104 1551 0 0x889c45dd08b459ea8f550e7963aea6f27752f88ab88b457f0af5006112711688fd48ea8fcf2c7593ba8dc05801801b11300093a8bf09f00751384b44993ba85d0f701784bcf8e877801a867b07fcf8e8678445d83fe10e22c036888b88b4c1a12f507d40e) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_40 : List (List Nat) := rdLv WT 10 48 0x25a701bc1e0080163a6703e8010014969c0fa0080016d8964ca703e8020058e9b6cfa008015258fa00801b69496b6cfa00801b699293a4fa008010018e90b0fa004005258fa0080016d4961bc2c3e8020058969c01e90c0016d8964ca7007a4300589607a43006b652581ead643006b66259329c01e0080162581e90c0016d4961bc2c07a430058964c82c07802005896078029b85b52582c078029b85b62981e008e00008e62981e008010026b625827078020066b6298f6078020040062582c3d81e004006258f6078020048b6258273d81e008016258f6078180040062582c00a3f0008e62582c008010013762582c008003e48e62582c37c020040062ece92582c0008e63a496004000b88e63a4960b0012388763a4961bc010008e62586f0080123a3364a4961bc020048e63a4961bc2c0048e62586f0b0021288e62586f0b07900801607802000ff3048e62981e008003fc8e625802000213fc8e62581e008ff2388b625827008003fc8e6344962501e008006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_40 : LevelN true s10_T 5 s10_d_5_40 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 274 1559 0 0x6c0189b1a624c00b0c61c0458d5a5af8bb8030c35c5bc0d84da34d12630600c24c96b80312618601263e61261a61f304980d800c09a22d2cf002c022c79808b1ab4adf14f006186222c2ac207981b09600d1a63cc49b89f81b09b1a68931d309b1d3026c00c06c0184d8d3c3bc4990ab08b207984d9130063cc4984d8d3c3bc498ab445a1562845aa81b0274079a3c39c8019bbc37d867a3ae445a37e12c09a65ef46fc24c2581bab1f0c7aafe82701604c85aab79c1c45a3cf12c05d51e28c498a3aa1c26c25aa5f09309753fbfb2a09c49d4ef383875d4de0931d656c759130963acadd4cf227c88f4e3849a22f0b788bd16f) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_41 : List (List Nat) := rdLv WT 10 48 0x2582c008013188762586f00801000c662582c00801034c6625a6800801000c662582c6e801000c662582c6e401000c66258020040031a6f62582c004003191f6298d100801001f76298d18d802004006298d10b0010014b6298d10b0020010f6298d10b002438006298d1008010002e6298d10b002004876298d11bc02004006298d10b002000166298d10b0020100062989600801001f762ec968d81e0040062ec960b001000c662ec960b171004006298bb3442c0040063a49607801001f763a4960b001000c66298e93442c004006344960b01e0009e6258020040016cc66298d1008010005b6345df0780200400634496078020048a6298d10b002000896298d10d02c008006344960d01e0088762586f07802005f7691c961bc1e0080162586f0b002004c66298d11bc2c008016344961bc1e008896344960d06f0780263a41e009b7000f963a41e00801001b6629896009b70005b63a496079b70005b62581e00a6e0005b677c96078026dc0063a46f0b01e005b762582c07802005b56
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_41 : LevelN true s10_T 5 s10_d_5_41 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 169 1585 0 0xad7c259e5b59784bb0dde580b94bd543f50dd542f5c75ed0fadfc018ab3075bba13ff013356a7ee8ebb3beb675e5875d9cf8d7d6ae7963acc1b66fab270a639e00d216a69e3ac44590b268e1162aed0fc71d33fc73c01a65e08b5c62adc71eba74c9c42d4c1f1bf11642de1e36e475b8cf90b3c30eb1578d7e32e3ad639f53fe1072164eeb4f075d97e4ef19fc65eb47485a13e00d12676fe2ce42d2ff4bdc05989be24f653b15fc47ec772178abe25f88789b1278c78ebc53d025913) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_42 : List (List Nat) := rdLv WT 10 48 0x9607802006753fd8960780200400c358969001e004003fd8969d01e008013fd8a600801000ff3198a65c402004003fd89683c020040031989683d710080100189683c1e0040047d89600801001666018bb2581e008019d589607802004003ed8bb25a74078020058d107989008010018a634402004005998a62ec02004003198a62ed71008010018a634402004007118a63a402004003198a63a41e004003fd8e925a0f078010018a63441e008002798d12581e0009e3fd8d1258df078020018d12581e00949525802004007dd5a62581e004007dda262581e00400051f762581e0080122df762581e00801035f7625a0f00801001f762581e6e401001f762581e004007dd1f62581e008017dc8762582c83c020040062582c079b9004006344960780200673691c965c40200400691c9607802004876344964f01e0080163449607802c3000634496078020053d63449607802000f96258020040031a3764a49600801000c662582c00400319a262582c00400050c6625802004000b8c66
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_42 : LevelN true s10_T 5 s10_d_5_42 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 97 1611 0 0x1ca9c01e52f94fd78ea6cdaefcb943e46e8132dbf1d790dd3a7327f2d3d3970169c7da1f68399b5387aedc05d75e99be39f77bc84f8e788bc71e41f4c7c0590b01720b815606c0180b00793be4de38f3a29ff91f8ebc8dd81390bb5bf21f63bf5cfb2671d75cb90b571ed70e02d45fc89d457c8bde1b5b7bcb) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_43 : List (List Nat) := rdLv WT 10 48 0x298d107802002126298d1078fd0014a63441e3f4020018a6344270090e0018a63441e0090e0358a63441e0094a5298d107802528006298966e402004006258020040052cc66344960080043cc663449607a1300800634496078fd0014d12581e0094a52581e00801938ff62581e0080100317629802004000acff62581e008010a8ff62581e008010031662980200400084ff69301e00801000ff62581e0081f000ff62581e008010031562581e008010031462981e008013fc8b62982700801000ff62581e004003fc386c4c1e00801000ff62581ec4802000ff62581ec4402004ff629802004003fdf7625802c4001001f7625a0f07801001a2625a0f008010002d625a0f0780100014625a0f078020048b625a0f078020040d625a0f0781800801629802004003ff0f625a0f008010030f62581e008019e0ff62581e00400050ae625ab8078020040062581e6ec01000ff62581e006770001462581e008010030e62581e6e401000ff65b81e00801000ff62581e00988000ff6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_43 : LevelN true s10_T 5 s10_d_5_43 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 112 1623 0 0x9c94e6ec0d844927c09e65ea6ac09e42f24ba9bf993a9ae400cc1aa06c202790780318302654df001a99e06c00984580984581b004c0181b006a9c7cbdd72e783ddbc1d07be5be44dc2fc00f2b7b43f2afcb5f28f41ff2a7367967b94ba81b026200c09e55e) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_44 : List (List Nat) := rdLv WT 10 48 0x968e802004003198960780297c0031989607802004008798960780200400c7189623002004c652582706002004c662582700804004c664081e00801000c662581e40002000c662581ec6c02004c662581e6e801001f76259b9008010015a62581e6e4010006162581e6e4020048b625827079b90080162581e6e4010000e62581e6e4020040d62581e061b90040062581e6e401001f662581e008018e4c662581eb780200400625adf00801000c662581e008010031a62582700801c64c663a01e00801000c662581e008fc000c662581e00801974c6625a3800801000c662581e4fc02004c662581e6e5f40040062597100801001ac634496078016b00d62581e004006b11f653c96078020065d653c960793f008016298d100801034c66298d100800058c66298d100804000c66298d16e402004006298d100801002ce6298d100801c64006298d107802000f96298d10080043cc66298d109c020010f6298d10780243c0d6298d107a13008006298d107802c60006298d10090e000c66
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_44 : LevelN true s10_T 5 s10_d_5_44 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 108 1642 0 0xb0fde5995fc0593b797763d85e1937e70e036f2c9dd83e096649f2afaa4f9cfe48f2abaa3f297b9bfaa1eb07fa9fea8baa8b80db9bbd82f28f9016003645f29ba9ef93be44f293a9df297d81f28fa51fb01c05e6df8f3b9b3e01ee07f82fb5ff8c1801e55e02d4e700644c60c85c9de02c098006405c95e60c01e69f9879bb) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_45 : List (List Nat) := rdLv WT 10 48 0xe907802a58004198960780200400c758e9078010014b4198e9078020010f41989637c1e0080041989607802c3000419896078020053d41989607802000f94198e90b001001c44198e90b01e0009e4198e9078010002e4198e90b01e004874198e91bc1e004004198e90b01e010004198a63a42c004004198960b01e0009e4198e90d02c078004198960d01e008874198e91bc2c078014198960d06f078024198969fc1e0080121d8961be7f078020058a63a505008010018960780200400b8189641402004000d98e94141e060010018a625a7f00801001896079a3004007118a63a41e68c010018e925a7f07801001896079a3004008dd9292581e68c010018a62582c68c01001896079a3004000b98960b01e68c0121d8961bc2c079a30058960788d68c0152581e00801002ba62581e68c010003662586f079a3004006258270781868c01625a3b00801000c662581e008018b8c662581e00801001be625a2c00801000c662581e0080195cc662581e008010010362582700801038c66
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_45 : LevelN true s10_T 5 s10_d_5_45 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 147 1653 0 0x60c018ad38134b7e2163cec6f1d79d7802d5b70068a34498eb1479e789b0931d626c0189300309624c0182b006b1fd59f1163ad718ebcedd58f08bcf3f3c71e63ad1663cc4db3c71263ac12626d1e62cc4d893cedec6755bc0180bcefec5f00359dbe76f7c7cb5e5026b8d55704624c0d82309313612626c498cd85981b05980d8030277c3cb4e22c0d849cb4e44c06ec57963d627cb1eaa3a56f0172b7e4bf2b3aa7e588e2ade58abce9e57f) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_46 : List (List Nat) := rdLv WT 10 48 0x298960d06f008016258341bc020043663a4960d06f078016258341bc1e0084a6258341bc1e0084762981e008003e55562981e00a1f004006298020015516d4a6258020015516d8e92581e0015516d89641c020015516d8960799b0015516d896078020005bc8d89607802c880016d9df2581e0080055589607802000f95558a6008010015516d9df0780200400555b212581e00800555896bd41e008005558a61bc2c008015558961bebb0780200589641c1e00801c8189641c1e008003e589641c020040016d8961bc2c41c020058960b107004000518e841c1e0080100189641e2c0080100189641c1e0080195d8960799b00801c7d896aec1e008003e5896aec1e004000518960799b008003e58a60b19b0040052982c0799b0040062581e66c010005b62586f0b01e66c0162999b008010002b65b81e66c020040062581e66e4b0040062581e66c020042a62581e008010031e62581e84c020010663a41e008003e50663a41e0089e22d0663a41e060002790663a4df07802001066
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_46 : LevelN true s10_T 5 s10_d_5_46 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 137 1660 0 0x499d0bf19700612c99e84e00c2590068935779e390931a640e6171873078858558d05c085e83e2ad11642db53c7988bd01c0181b2d642c75e7fe42d2ff80196b10b597f40f02690b97dd65700642c006b1380130063ac05845b407b2bc85aeb5c6356b1fe7fe00c04d6373572e7a01600d71600c216b0fe7ef9f7ac1e880301600c85abde04c85813400604f3df971d5af) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_47 : List (List Nat) := rdLv WT 10 48 0x2c07802004ce2618961bc2c008012c98961bc2c078016c58961bc2c078024758961bc2c078027718961bc2c0780274d8963886f0b01e0098961bc1e00a3f0059291bc1e008012619291bc97078020059292586f008017119292586f0780152d8961bc1e008f954a4961bc1e008f962586f07802004f962586f078024595292586f078024598961bc9c0b0020058a61bc2c008012618a61bc970b0020058a62586f0b00152d8960b002004363398960b002004362618b12582c008010d989625c2c008010d99292586f008010d98da2586f0b0020058e91bc2c078012618e91bc970b01e0058e92586f0b0017118a63a46f0b0015298e92586f0b00163a4961bc2c0043662586f0b01e0049e62582c00801128366a046f0b01e008016b086f0b01e0080162586f0b1940080162586f0b01e82c0162586f0b002004746258730b0020043662586f0b01e004226298961bc020048962586f008010d88963a4961bc1e0048962586f07802128896a00961bc1e0080162586f078020057b6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_47 : LevelN true s10_T 5 s10_d_5_47 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 247 1672 0 0x15286698e3ac01ba5fa13634c26f4971a660f4d7d2dda09c3acbdfc31eccf6a2ed2bf50fd37da77803551dfa538dbfa0a42d126217663a7070b3a2ff49f1366d7d0012690b09600f48f25658c759133063ac9591343ac803d21c44ca26f4af68fe12c8989b47584b54018eb00650f4871d612da3fe91e803ac25a22600c3ad158758030eb4561d650c75849e8ef65fb45fd0bc75800c75a2b006226a1d612c01ae2c2160ebd09ecb70963ac8987584d8d344984d8d303612c018d320624c4d8eb00640c499330fb09600f46721f63ada2fe33e007a27be309600df1803449803433f44747d8034867ba1fe86e24c01893) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_48 : List (List Nat) := rdLv WT 10 48 0xa63a42c004006958e92582c718010018e92582c004005998bb2582c004007118a62ece90b0010018a63a42c005c00018bb2582c079c00018e92582c079490058a6258020010f16d8a6258024380016d8a63a4010005b5298e9258010005b63a496078002785b63a496079c00005b6259f8008010005b62581e6a0010005b62581e008010032562581e00800c905b629896008000585b63a496078000585b62581e00a860005b629896008040005b63a496078040005b62581e00a850005b68c496078020105b677c9607802000f9677c960780200016677c960780201000629896008012294e92581e0048a52581e008012284a62581e00a3f0008962581e008003e4896298e90b001000896a001e008010023364a6800780200400629a800b0020040063a6800b01e00400607802004008cd7b64a41e008010017b62982c008010017b63a42c078010017b6298e90d02c0040062581e0080121d7b6298960d0020048763a4960d01e0048762586f0b11a0080162586f0b01e6c8016
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_48 : LevelN true s10_T 5 s10_d_5_48 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 171 1705 0 0xb8f8ebba7d718ebcedee9f5b1c116c73c7599bb3ff5e75afc45ebcfad3805aeb1d66ad6a7287aef8ab4059006b59fd6fc45b5b7216a9117ad7eb4facbeb0e04c3ac09805adb0eb6aae00c7588bd07c00d511600c05803b53c0d803d65f58f5117aafeb0e08dd5fd5222cc1a3ac6aae00c75849b1b700307584018eb0498eb09600c24c85e8beba7cd5e12eb6d84be89f74fe88ed0fc55e86e08b0ab075ea9fa17daee307aa7e35eeacc1b9e7ea7e12c0197bd4df4cf1d6) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_49 : List (List Nat) := rdLv WT 10 48 0x2582c078003e54b62586f078024580062581e009160023362582c00916001c462582c079160014b64a496008017108764a4960780152c8762581e008f921d5292581e008f921d89607802004f921d9292581e0091621d8a62582c0054b21d8a62582c638010018960b0010014b6058960b0020010f6058a62582c794010018a62582c004006b18a62582c3f4010018a62582c0094a0058e92582c005c421d8a63a42c0040043d8a63a42c0040060594f298e90b0010018a63a42c0050e0018a63a42c00400bf59f1298e90b0010018a63a42c004008d18a6558e90b0010018a63a4010002e5298e90b00121d4a63a46f004005298e91bc2c004006298e90b001000166298e90b0040040060b01e00400278c162582c004002795a62982c004002794a62582c004002798a60b01e004002798960b10c0009e52581e004000b89e62582c078012788762586f078010009e62582c078012788b62582c005cc0009e62582c37c010009e6298e90b0010009e63a4960b0df004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_49 : LevelN true s10_T 5 s10_d_5_49 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 296 1725 0 0x1a7790bd37db4b81b1d676f6b703710c759fbda5c0dad3290b55036aa42d51d604c559b3b81321784bb94e2ac098eb11790beb9ee47b66f007907eb8e12f677d8ff5bf681c45802688b67fd84b8ebcedc458ab639e3ad9f7117b1beb6ebac3acd5b3de50d0019131d660c75800609660c758030a3d85ecef02600c05801ab4c0181d612cc183acc181d6137b07d9ce3af54f050d698eb0a180181300311301600c24f607b37d00328600ca180328600ca1800ca180328609622600ca18ebd65c01a8eb40acd61c0190b62fc09b83316e3adc188b026888b10bd85f60f62bf477d81c098c370604c3ad71d9fe22f1c7629c098eb11642d89fd7de7570262817df217aff822d5579485b7b1d690b0eb37b509690b1d604dbdb83116bdb8eb70622d79f409d9ee02c45d9ffad7aeee30c75802c3aecf7cf7d73f) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_50 : List (List Nat) := rdLv WT 10 48 0x9607802000f923989607802000f904d89607802004f922d89609c1e008013e589607802004f903589607818008013e589607802000f905589607802000033e589607802000f9ca5929259c6008010019292581e7940100192925802004005999292581e004006b192925802458007119292581e4580052d9292581e3f5160019292581e00916a319292581e00a8a45989607802458003e5a472581e009160019292581e00a8a00589607801002e805189607802ca00100189607802002e83e58960780245800ba1896078020011d52581e008010011d62c496078010001464a41e008010009864a49600801000b264a49607801001b164a496078020011d64a496078027700062c49607802000f962c496078024580062581e00800058f962581e00801c9c006c9896078020040064a496078070040062581e00804000f962582c0040052dc462581e008003e48762586f07802000f962581e008003e6ec62582c37c02000f962582c078003e54562581e008003e63362582c008003e5c46
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_50 : LevelN true s10_T 5 s10_d_5_50 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 73 1756 0 0x369f21604e5ef21654b80b21600c85bb9b8168bee7eee5f68bbb97940d8139a1ce27803036edee00db8fb71701b10b6dee81b510b006cedb6a7ab6afb4ffdb9f4f75b5b90b) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_51 : List (List Nat) := rdLv WT 10 48 0x9607802700003e58960780200400cd18a62ec1e009c00018bb2581e700003fd896078020022352ec96078020022362ec96078027008b6298e96fc020040062ec966fc1e0080064a49607802524016298e9078025240163a49607802006876ccc1e008010023762581e01c010023762581e008010033262581e008014f64262581e008014f64162581e008010024264a4960040052dc464a4960798e0040062581e008003e4c162581e008003e53862581e008008c8f962581e008003e73168c49607802000f962581e00800cc0f962581e008f922d49607802000f922d89609c1e008f952582707802000f962581e008f903549607802000f903589607818008f952581e06002000f962581e008003e6606258df07802000f962581e008003e54562581e84c02000f962581e00800cbcf962581e008003e72e62581e00b2d000f962581e008003e72c64a496008003e5c464a496078003e54b62581e008003e72b62581e00800ca8f964a496078003e54562581e009b7000f96
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_51 : LevelN true s10_T 5 s10_d_5_51 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 106 1770 0 0x5a7eef7e42c45ebcfbe3cd7fbe7cd6e20166af7c7b4be6af59fc2ad01681b017aefcd5e60f5d706660c06c0181b5a4e6d1f1d658c2580325d57dbc79b6b9de3db83a12fde3c26ef46f0fbc383fdcde1dbbf90b461a6ef491dc3ed175fde42ed3f5) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_52 : List (List Nat) := rdLv WT 10 48 0x9607a35004002798960780200400a5d8a6078020049e22d8960788d0049e529827008010009e62581e008002781d6258270090c0009e62981e060010009e62581e004002783662581e060002782b62581e0610c0009e62581e060010849e625827078180049e62581e060040049e62581ece4010009e62581e00b380049e6258df008010002d6258df008010002b6258df07802000136258df0781a008006258df00801000216258df078020048b62582737c02004006258df078020040d6258df07818008016258df008002782b63a0df0780200400625b37078020040062581e008010033662581e06001a589e63a01e00801a580062581ebc0010009e62581e00801a549e62581e008003e49e62581e008003e5a563a41e00801001c962581e0089e22da56258df07802001a56298e9718020040063a496718020048b62580200400599d662ec96078020069562581e008010033562ec96a501e0080163a41e62402004006298e900801001666298bb00801001c46298bb70c02004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_52 : LevelN true s10_T 5 s10_d_5_52 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 157 1787 0 0x485b7b1d604f84fd7dc1990b02706ff14e72d07b716dece58333960cc42d419812da5df6fc0f82599bb79f607067c43bc2380b783f007affa24f837ab9f607117c3bf0bfc23f0df32384b016baffae0deadf4859016dec75ab7b991d11684b2260cc0584b036bd397a71d7c07acdceaade6dfe01e5ef2172f7a03642d9c1c05a4bcbebde42e6cf5e3c09801b7ff036af0e5e1c75aefe5cdd6f9f363885e76eb87bbf3a04cb37017bef99b5bdd6efc73d6e701666e9cf56df) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_53 : List (List Nat) := rdLv WT 10 48 0x96078020033b3e58e92581e0000e3e58e92581e008f90358e92581e060023e58e92581e060003e58e977c1e008003e58e92581e000f95158e92581e000f952d8e92581e000f90518e92581e458004e189607802458008d19562581e009160018e92581e061160018e92581e4580052d8a63a418004007118a63a402778010018a63a402006e90018a63a4010014b7118a63a4270040052d8a63a41e638010018a63a41e0073a0018e9078010014b6058e9078020010f6058a63a41e794010018a63a41e004006b18a63a41e3f4010018a63a41e0094a0058a625802778010018e92581e638010018e92581e0010f051896078020064e27989607802004008958a6078020010f2798a60780243800279896078020010f2798a6008002782b529896008002782b65b896078020009e629802004002782b65b81e008010009e62581e92c010009e62581e008010a89e62a01e008002794a82581e00800279896079e60009e525894078020009e629802004000849e69301e008010009e6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_53 : LevelN true s10_T 5 s10_d_5_53 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 155 1814 0 0xde9cff73fddbd3b72e6ddf8f76d3f216a803600336602db5730600c05800604cddcfbe60c01cf9ed9ddb2f02642f3b79efe7b7c73c099ab117c67df4f3cfb63e04f66f306d8f95e1c7590b9e5c0190bd8fe777651c45b63733b7b27ec9b8309e42f87718640216c23b03e605f8bfe2dd807445afee3ac09a24d7f71d604f827362f09cdc85f0fe2f9ee19c458d89e72f5f1c10b045842db0fce3ebdf845833e17f8af837f857) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_54 : List (List Nat) := rdLv WT 10 48 0x14f2581e0090e0358a64541e3f4010018a625a703f40100194f2581e3f40057c496078fd0040062989609cfd00400629896078fd00661629896079403f401653c96078fd00800629896078fd0040d64a4960780252801629896078020067b62981e008010022762981e898020040062581e060020074162581e008e0006a0625802004000b53762581e0080004d3762581e068020013762581e0600200537629802380010013762580200400d0137629802382e40040062596a00ae400400625a40078e00040062581e00a9e38001629802380010002b625802004000ad3765b81e008e00040062581e008e00042a62586800801001c462581e01c01001c462581e008010033f62581ecf801001c4625802778010015a62581e009de0008e62581e009de0048b625827078027780162581e009de0040d62581e060027780162581e00a040040062581e006e90001462581e008010033d63a496078003e53863a49607b3c000f962581e008008d0f962581e008003e5e065589607802000f96
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_54 : LevelN true s10_T 5 s10_d_5_54 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 109 1823 0 0x3cbfae6bc45f19f7f3d0efcc781359a3eb9f4338ab204c22ce67f987013665e06ce67f7efb433a7337bf5c117cbfbc2e7327bf3d40de60e60e857a13c85b957026d03f55fd02fcafd04e80b545cf29fca3983e4fd48099a3e4df92f2409803e47c85b07f8134cd8132ab72fb8f90b) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_55 : List (List Nat) := rdLv WT 10 48 0xa625827078023e58a625827008003e58a625802000f99818a625802000f97118a625802000f90ad8a625802458003058960780245800bf59f12581e009160018a625827009160018a62580245800711896078020062e43d8960780200400d218e8078020010f53a096078020010f625a2c0080043d4e8078020040043d8968b0020040043d896078020065743da282581e0080043d89607a010080043d8960780200400d1d896078020010f031896078180010f05189607802d180143d89607a13008002398960701e84c0200189607a130040005189607a130080122d89609c1e84c0200589607a130080103589607a130010f05189607b45008010018960780200400d11896078020065343d89607802000f943d89607802000f96058960780243c0d60589607a13008006058a62581e005ac03589607801001ac7d594f2581e0080194d8960780200400d0d94f2581e9780200589607802438003e58960780200400d0994f258024380031989607802001eb553c9607802001eb6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_55 : LevelN true s10_T 5 s10_d_5_55 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 76 1848 0 0xdebda47d7f790b56e2e22c80d90b00601e3f73ce3c6ee35c042de27006885813221602c00c05b9bf10b5b99c05afef5a2f44fbcb790b01642f9a7013e6fde1f) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_56 : List (List Nat) := rdLv WT 10 39 0x2582c07801001f062582707802005f0625a680098f0040062581e0098f0074d62581e008005408e62581c0780200150625827078020055062581e00400b295062581e2f801bcc0062581e00a5463c0162581e004000515063a01e0098f00400625a2c0098f0040062581e0098f0065762581e008010034c62581e0040052d9162581e63801001a262581e638010006162582c0798e0040060780263a9900400625802638010013762580263b4b0040062581e0098e0001362581e0098e0048b625827078026380162581e0098e0040d62581e06002638016258020040052d3762581e0098c0040062581e008010034a62581e63801001f5629896008003e4c162989656402000f962581e00800bf4f962581e008003e62a67c49607802000f962581e00800d24f962989600800084f9629896078023e48b6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5_56 : LevelN true s10_T 5 s10_d_5_56 := levelStep_fast (nl := 1867) (nx := s10_x_4) (rdH 232 8 11 54 1857 0 0x42de771d604de772163ac09cbdfd27af46fd23bd1f80b6e6fe8dd79bc0181300590b0130066ec09883f802cbb702655a47dbb3ef5f09790b84bd) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5 : List (List Nat) := (s10_d_5_0 ++ s10_d_5_1 ++ s10_d_5_2 ++ s10_d_5_3 ++ s10_d_5_4 ++ s10_d_5_5 ++ s10_d_5_6 ++ s10_d_5_7 ++ s10_d_5_8 ++ s10_d_5_9 ++ s10_d_5_10 ++ s10_d_5_11 ++ s10_d_5_12 ++ s10_d_5_13 ++ s10_d_5_14 ++ s10_d_5_15 ++ s10_d_5_16 ++ s10_d_5_17 ++ s10_d_5_18 ++ s10_d_5_19 ++ s10_d_5_20 ++ s10_d_5_21 ++ s10_d_5_22 ++ s10_d_5_23 ++ s10_d_5_24 ++ s10_d_5_25 ++ s10_d_5_26 ++ s10_d_5_27 ++ s10_d_5_28 ++ s10_d_5_29 ++ s10_d_5_30 ++ s10_d_5_31 ++ s10_d_5_32 ++ s10_d_5_33 ++ s10_d_5_34 ++ s10_d_5_35 ++ s10_d_5_36 ++ s10_d_5_37 ++ s10_d_5_38 ++ s10_d_5_39 ++ s10_d_5_40 ++ s10_d_5_41 ++ s10_d_5_42 ++ s10_d_5_43 ++ s10_d_5_44 ++ s10_d_5_45 ++ s10_d_5_46 ++ s10_d_5_47 ++ s10_d_5_48 ++ s10_d_5_49 ++ s10_d_5_50 ++ s10_d_5_51 ++ s10_d_5_52 ++ s10_d_5_53 ++ s10_d_5_54 ++ s10_d_5_55 ++ s10_d_5_56)
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_5_0 s10_l_5_1) s10_l_5_2) s10_l_5_3) s10_l_5_4) s10_l_5_5) s10_l_5_6) s10_l_5_7) s10_l_5_8) s10_l_5_9) s10_l_5_10) s10_l_5_11) s10_l_5_12) s10_l_5_13) s10_l_5_14) s10_l_5_15) s10_l_5_16) s10_l_5_17) s10_l_5_18) s10_l_5_19) s10_l_5_20) s10_l_5_21) s10_l_5_22) s10_l_5_23) s10_l_5_24) s10_l_5_25) s10_l_5_26) s10_l_5_27) s10_l_5_28) s10_l_5_29) s10_l_5_30) s10_l_5_31) s10_l_5_32) s10_l_5_33) s10_l_5_34) s10_l_5_35) s10_l_5_36) s10_l_5_37) s10_l_5_38) s10_l_5_39) s10_l_5_40) s10_l_5_41) s10_l_5_42) s10_l_5_43) s10_l_5_44) s10_l_5_45) s10_l_5_46) s10_l_5_47) s10_l_5_48) s10_l_5_49) s10_l_5_50) s10_l_5_51) s10_l_5_52) s10_l_5_53) s10_l_5_54) s10_l_5_55) s10_l_5_56)
def s10_x_5 := toC16 s10_d_5
set_option maxHeartbeats 0 in
theorem s10_n_5 : 2727 = s10_d_5.length := by decide +kernel
def s10_d_6_0 : List (List Nat) := rdLv WT 10 48 0x2599407818008016298960785a06002005c9607818008015e19772581e0600200589607818008011d18960785a0600200474725873078180080162581e16802004c76558960785a0080162581e168020043662586f0785a0080163a4960785a0600162581e168180059162581e16818009066344960785a060026344960785a06002005c960701e168180080172581e060020040b305ca62581e060020040b72586f078020040b63a496078180040b62b0960781800801625951078180080162581e06818004c16298960781a0600162581e068180055b62581e060013154bb2581e0600152ec960781a060016258340781a0600162581e068180051c62581e06818004c76558960781a0600162581e0681824c0162581e068010d94960781a060010d98961bc1e0680152586f0781a0600162581e068180055562581e068184194d12581e068185344960781a0600162581e068182394960701e0681852581c0781a0600162581e068180314960781a060010318960781a0600b5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_0 : LevelN true s10_T 6 s10_d_6_0 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 1968 0 0 0x31668018b340030962cc258b300622cc29a2cc018532004581b100022c213c80184b0030fcf9ec3c78203c07df0068cd8030ebecc30213c018eb000603600612c0580184b00622c400c75808072400c66c01acab104e205c0fdefcc01a1f5df9a2661e9c3c3bf30e9e136cbb2800c2580313600c12df980b036fcc22c12c45800c4d87b71d600c258000df980061ffdf981006899800e0d8126ca30407cf00612c0184b03bb8030eae04be7600c12c00606c00188b08018458080319b001a9b00188b00304b50724ca74c758bf30063ac1f1c0f5e12c3cf876f7e61d1c097cac25a0062cc0961160018258000622c006bf30030eb001899803436000c45849825a7b91612c40181bc1600660c058800cc184018eb336104006cab0f2e00c45801825800c458100652c400184b00606c01806c00c2580303600c00d8840803116006c0188b00622c01804588018c1810904006a2d003a9600d858cd80309600c983006425cab03608b51720c0184b00647580309681b8f61c5c013837780b30642580341c7c387a22c00fa0d8e12cc186e706bf1d644c59a04b0e0e46c0001709300612c36f80383612c7584b0598258eb04b11304b1d600c2804b408b09600622d01612c30612c0580301b3c0963ac1adc09600c09683638eb500812c05983409681b004584b0030003c22c0190b340258eb166012c598812c0581b000001c22ccd8eb00c1e66c2d39d58c180b1ccd821f3e3006f80270eb58666c22c533622c2599b4258458a66c45875866c7599b1d682bf88b0cbe191c2ff85f70b3ef8c2bba078e12c082eeac1df889a4063d022e22c1af832f056e0abc10b805fdf1810f0eb019e007ccda116054733612bc207983022ccd805dc017e08b1d666d1d6bec4599b09666c19b81b5f622c5029f850733684a708de101c1dba0002de0116bec022c25800045aaa54cda06ccda12d33614dc297de309be66d093e119c1ff83af56e699b08b5f62077c059c083803b88b95608b415fc75a866c0415bc45820f0372ac25852709ae125c1fb88b3372ac45b73408b5f6015f005b88b299b7c6822d075822c5981b94612c247822f9d593308b053e1d6045aa30029c45866c2599b0457074e096336075c0ab80258eb3368eb08b19b65599b116a4ccd8458a2aa66c01cf825f3b0357064e09dc1378207039e053c025f3b096a4c258eb212c45812e39804b1161009681e38eb18333622e558c188b6f1866c2599b096113c1cb99b09774c25aa22e5591160c7c13381c7028e009f09601be4984b1219b01c782599b096f8c758a09611612c8e604b0097ccd81ff037e04fc02588b09622d09688b1f18eb5289b0be3034f062e049e07dc4d801277c603fc598eb09096070eeac4db9584d8825abe35212c070ef8c12c4d825f2b025830f048e011f7c603dc02589be5604b336425a0b09622d1cc09622c204b55080e1cead4a24c899331260f7c898931d624cf8c068e0c1c08fc0f794a24c06ddd58933ab16624c0eb299b7c6825a88993311728c44c45849aa85d584b1d612c499330975ec898930960bfc11baa22e51911606bdf18937c624c012e12c033893916005c25893336822c4cda983022ccd803bc00be08b1d666d1d6045afb11666c12ccda12d7d88b19b22cc0022ca66caa2cc08b5f60404584b0022d5031ea9519b0965f611666c22d7d891169425a55336aaa22d46c116808b8eb5022cbec045afb11684b95612d540d88b0cd8100e70015c45c831163e31d610022d5412eac7580422d51808b09608b096528b30be31d614a22c7584b2a308b1d6116a8c459545994258b3243ab1d622d34c4599b21668404585984b946485981b244583ac000471171ecaa9244584082588b0040502588b0258045a425a22c258492011612c11666c84b7c63ac50096008b0969166004580412c0081045804b) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_1 : List (List Nat) := rdLv WT 10 48 0x1562581e060020048e72581e0609300801239c961bc020048e52586f060020048e63a496078180048e634496078180088e632096078180080162581ed38180080162581e060900054960701e060020056372581e0600200567653c960781800801653c960701e06002005ca62581c060020058960701e060020051c72581c078180080131dd562581c078180080172581c0781824c02005c9607818008011ed8960701e060020047a7258730701e06002005c96070020043652581c060020043663a4960701e0600162581c0781800801555c960701e060024198d12581c078180098d12581c078180080172581e060020040c305ca62581e060020040c755896078020040c62586f078020040c63a496078180040c62581e0600200555031cd12581e060020040c72581c0781800801031d572581e060020058961e4180080152587907818008016298960781800801ac9c9607802006b20d98961bc1e00801ac98e92581e06001ac98d12581e06002ac981eac4180080156581e060020055962581e0600200589665018008015
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_1 : LevelN true s10_T 6 s10_d_6_1 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 1546 283 0 0x1bfe6ec0e3a00622c2580309634dc6fb8eb46ef88b036369c45a06fc35bc0188b402c697aa81bae12644c0367c40006dc00d6704cb8004982a8758931b9e22624c118365d0001af0498d5f04b09304b0024c3ac22cfec06d4621a01df406c388b1d608b4058349d11602c0181a9e08b54622c25801808b0eb3eb517968077d108b036445803045b131160060d1f022df58eb7d600cfac0184b00612d45e5a0349d084581b000069c22c001bf300612c00df980030036006004582a83ab1d61008b03600800022c2cc018c47033efac5b788b5f58166a2f7c5eba54c6980197459beb16600c22c7584b00309602c802cd7d600c2580309679690168bcf13b605a818f408b8030b315ce30fe0581870eb00622c60c4580316600c5982980182f1c5dfaab2db113488b16fe2d7c5938b1f15be1d6017f556043c60781571664018eb67188b4258030a62edc58b814f00612c0184b0a63ac0d88b400c59a3ac25803180e68c0a38531664018eb45d788b2262c3c45a04fc00c5980018d300300b3000c25803045800ca016612c29813709877e612c3a78930b317ff42e0d812f48b302e9c067616ee2d5c2c1c56b89b0758012767603fc4d9214c4638b307ff17fe0299136524298b303ffa05cf80a62d3c57f8758531361d1c011f00f70a684585300622c3ac45829822ca02c01a8bb4c18031762bfb08b113500612c0184b4a21a816740838b47167e15de22c1d622c7588b16600d40778eb006fac3ad116ab3006166845801a42cc504580dab30b31163ac0811600c758c18eb0062cc018b3475beb1d62beb08b500349e58059d2b34c4c4ec018eb7d60b3475a80838116acc0738a7f01be3ac4d7983016484b0068258a8f150e29dd116033d09b7096134e44c75825a2a3ce5825f1b08b004f8037a12c01813ee267c025801ac1b409629bcad84b08b093004b84b00ce00c258a3f0062cc258758265e0d80258eb04b0061412f8d8097c6c12d403b84580311609602c09660c09660c01828dc51784b006fec75827bc4c780960061ec02f9096803144f16c4ef98301600c21dc84b0c612c03b805730612c018c18a1f7d6275c0d88b0062cc25853008e3ac258030eb130e06c45825a136e3ac009698339600a04b10ee22c00d40047801faa840265c08800969244984b12600021c00dc12ca00d306c204b1d706c012d83604b48995b00012e0d88b00622e0d9093001fc25802f097712ce846b803306245c7588cfc8612de04af8136251ce9824bc48784d8eb0231c5989b1d7cac26c12c00c04d84b00304b0018930018024c49f8124e0031d60018045f8b3003af624c0184b00622c41006022c00622c00cc180b003120f78c018c1811fe0037f63ac11ce22dc00604588200c45a006036803306008df115e003a3622c01860c00d0f68030f6001822c05830602c0181b008b060c0011602c018b34000d0c68030c61008b036000001160031d6235c00c59a00400c25803016803008b40188b00300011600c59a0006231c29a00c2984022c0d81000008b) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_2 : List (List Nat) := rdLv WT 10 48 0x9641c1e06002005896078af060020058960781866c015298960781800801419c96078180080131d067558960781800801419c96078020043641989607818008010d90672586f078020050662586f0781800801419ce9078180050653a4960781800506625905078180080162581eae4180080162581e061a300549607818008013198d12581e06002004c6753cd12581e06002005cd107818008013058a63441e060020058a634496078180080172581e06002004ae63449607818008012b9cd12581e060020057a75dcd12581e06002005cd12581e061760080173441e06002004c7634496078180080131dd5634496078180080173441e0609300801634496078020043663449607818008010d9cd12586f078020058d12586f078180080172ecd12581e0600163a4d12581e0600162581e008016dc3662581e06002005b70d9c961bc1e008016dd8e907818005b75258fa060020054963e81e0600200589607802004f852581ead40200549607ab50600200589607a430600152581e060020051c239c960781800801238c77
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_2 : LevelN true s10_T 6 s10_d_6_2 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 1622 459 0 0x61d6000612c0184b18b600c60d202e05a0c1c0b116fac45c0b16de833f000c4584018eb040180183043b80184b14be00d066e10860c5401a0c18901600c188b0c1885b388b14ae00622db980b116bed1297247e88b16be0cbc7588b7d622d71890b8eb23be48dc01832703622c00c3184b00623ae12c00c25983e1688b0060c7c25801825803096473c24ce48bc13674c02d5c598062e13624c943826d68626c758241e2cc4d8eb09608e3809b09644a1c92f8b4f1361e7c18788b475920709626c8f3846fc2590b3494389b092b922712654c498030930018930598060e1268cc49a00624c75893059824c758236e1263ac00d249e54c00c4980bfd00311624c7584b00304b235e917660ce16551968002d1c01e5c22c80c0023fe11612c00458c18bb4183785983540584580b30600c022c59f801a030161165f622c059831163ac47dc4584b003096003166fac2cd08b00612c01921662811602c0d80005ee11604018eb1000601b0060022ccd8b3453365516608b5f6011606c00059b800116224e103f100747bbbcb44ede58ae7505de822700611600df58ce709600612c55422c60c45bcb19ce44fc81ba3f7c59782e71d622cc188b40188b0b319cefad1f9e447c16b8759e58183c7dfb6b1830033eb0030163b6b043e166c6cc18630c188b00622c018eb1161d622c60d1d6fac75831840bde58fff02ff8fb75c663630691163060b277d62b7c4b3878f015bb1b042e3ac45beb23ac60c8138eb0beec6c7b7a22c60c58f82af020fe0031b3149e4107801845800c7590a00c258c188778867a17bc01829709618c45d33003412c7d7828f006287df5a06c458030961d7c0190d7ac685e7217e0a1c25a18c0183184b1f4e22cc1877f00660c13fa03fdc0a6e3e7c0c600636bc58b81ddc1d5c04ee18c1038458203188b00311600c259830c612c2978631ece026f00612c0180d88b00309600612c3180309660c25de344580304ce07f7a140137c7cb806306d38b0f00311618c458025f0c607fc26df58eb7d63acfada184b68612c24f8f8f68612c3d7cd0c3a626ce989b0583beb15ae024f68607dd212c18d818fe718354201c258318fe7046715fe257c3b78247484b0631168499006aabeb1d6fac75beb1d62beb1fcec8d198eb4663ac1ff8f874663ad198f5713b00189300624c00c6cfbeb126fac49808fd1981ef200d4c1a3ad00612c01950960ebc9d8365c00c11b8008b5551830bde85e75547a7a3d1c33622ccd86c78af712ae1d9c08b17d80b011685e78eb230600c258030969835405abec05800c45803116361c57780183c5ce9826c3a6026ce989b1d6076f8b31363ac2581d0e026c00c13612c4d84b44da12c018f0f1d63b5c2589b1d1e09639fc0184b40031360f0700624c01893001893006024c40e9f0018eb03b3c598030eb039dc09300602c5da02c60c0180b2a00c65800045b73007738ec708b0063afc2580116060c054018b304c1804580b0060c00008b0160183000c258b30963a7c59803128b30062cc4c18011602c0c180022c013060000022c00800025860c054018b3060c04580b00c1800022c05810063ac0803166001800d8018004580306022c058150062cc00183000022c70781d7dc622d016351c0188b4381c6f38daf039e00c6bb84b00612c69f8eb40d88b00612c0184b) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_3 : List (List Nat) := rdLv WT 10 48 0x2581e008016983662581e0087d0043662581e00801470366558960780200436636896078180080162581e060021f40162586f07802004ce62586f078020049862c4961bc1e0080162586f25c1e008016298961bc020054961bc1e008011298961bc1e00801d3d8961cc6f078020058961bc1e0080111d89607818008012618b12581e060020058a62586f060020058961bc1e008014718961bc1e0080131d9562586f078020058961bc1e24c020058961bc020043652581e060020044a62586f0781800801129c961bc1e060020044773a49607818005c464a4e92581e0600163a41e060013054a63a41e060015298e92581e0600163a41e0600131d4e92581e0600131d8e90781824c0153a496078010d94e92581e060010d98e92586f0780153a4961bc1e0600162581e060012794e92581e060012798e92581e060016958bb3a496078180058e92581e060017018a6078180080155581e060020055531d89607802005550d989607818008015543672586f07802005556
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_3 : LevelN true s10_T 6 s10_d_6_3 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 2057 619 0 0x569c12c423c184e2cc4d84b04d84b4e98a1363ac08c716626c758097cac26c096126012c136159f04b2425ce987581ffdf9a3ac04b256e421c183efcc60b808ee025afcc09609b0258e9825c13181e08ae0963ad04c75f3309674c4d90e98030259d3025c031d700c759d304be66096840389b806301c113d0960030313e09700c75801a019d3004b3a604b0b8fc0300acb8096883788b8062fdc1fdc111c25a7e62b1e09648378031d6fcc0188b09600c4d8012c0592a720ce7e612c4d8021f812cc3f8000ce98018bd8e3782696c21b80065d7e0980352d80312648060dc01c2300708c2afe00d358b18827980700638be11a6b085e000c12c00c3ac00c44c00c3ac20be00c4980174f00700c00700d00690c00c50d2200c4997ff006389e01a43084e00182f006f6c019d30063ac018eb2e7e00ded82aee00d098958031d600c7591300644c208e40189348031c3ef6d09841f0758030965ddc5cfd2200c00ab7956722b0061134a24d26be252e40bc8138bfb80197bf0105d158eb525bfcb67c1b4c6557c56c00624c018931c2f06c49c1b12603ef4c60f9c417d0061261d6099783687588995b2261d698c00189b0018930018024d08006117e2cc824c0007ef006fcc3ff8037e6200d1d899800d31800c1268ec1ef8b34b6389b126555c8d8930061260061260b300f5c24c01893401a631263ac2582cc1263ac24c44c24c75801a119767000e1182a9e00d163100f152e41e7800c258031d60061d600188980184b016101f00622c00700c00380648018a1a400c458031162a3c01a0f1c75800c60c00660c00612d10015470068ac08984987ff97170a870030e3e8ac1dfa00060960062f6383e09b5b074e0063ac00183ac609801d9349600c4990006096153f00612c0184b0ff72e1e00c703c230960e7c00182580180960061d600612c0184b00031d60200e01800c758018258d58018a1a00624cb838031bff00d118397000c12c0030eb17b6054dc0184b00612c018eb0063ac898258018fef1beef6c803126904b071e00182a5e12c0191304b12871fce2dfe5b3c1ffc0196c700e1c084b0063ac012c49804b2ac1b0d698c35a549c56c00e0d89383624c0189300624cb6ba0dfd06de203e80311624c096273c7584b1261d600e0d84b01622656c8984b01680186b4ad837bc00c1bb88b1d609600612c8984b48d80189300306cf06c258eb09600609644c0163ac0b4380b88650c58dc05a2189fb927700580309600b306016b0c0584b00301622c80b0075802c3fb58600c2580309650d2c4e579d10d50be7511651dc9f3926f1e3e3fb01630600c05888600c75951f14370c1e4f5c058fec758a7f0030e2e1d602d618c184b00184b00622c30622c018eb09658680d6198310fec75a50969833358156f15478863ad288b4a87946f285e17fc9e7939f02f1dfd853b89770fce1c3c7580b58602c0eb002c3063acc18031d600c258030961832bef7ccc18559e2180342f3c4595070bee247e3dbcc1bfb177eaa60c00a9f853fca3394270a6e4efc9cba379c5dba03e782598300404b00622c012c500c1803004b14f70a5e246e3d9c0184b00609600612c05800612c0184b00184b00612ca02c0153704b6a602804b00653bc507c26f93b70168ddf175e8109622c004b007f629be517ca0b849f275e4e3c499c9178f5f1e2e74c0ba77f63ad73309674c412c54be21a40967f674c12f99812ce9812f99812c2a5efec018a6b846724be3c3dfd8b9f096f0f8e12c058c180b006102580302588b212c1d600c8994300644d2200c014fec01952f443299e515ca0783ff274e4e1c495c9138f571e0e400d0dd71fd8eb09600644ca1801913016200330608037f609600ca1801913b2621000cbfb0063ac531c1d7924f200622c6e7bfb14de0061c1d2a016b88d2aa80b243e0f4f1e8e285cba14ce0f7e11602c2580b2036e6240581b405a12c05afb0b8e16fc2805a39788c940588b0b8e0b7e248e02c4580b2822c02c80c02c018eb202c2580180b5f602c22d406d540580458b8f2fb1165f622c75911612c00c0022d0be71d6aaa00c2580309633778d5502e380b0b7e22c05822c6e38b87005a06c9401604580b222db980580309600b1160163ac80bc2612c058c180304580b00307b09afc5b00670630611716c5bfb8306be1663ac018eb00613175d660d719830f600c0f600c3d83570030261e1ec018630061ec001845801a058e99a59d313674c4dc0b16eed2c1a784d8eb40b1d6096130769674c25b433a60f600630674c84b07b00612ce9932704b25fe1ec00c25a0401c5b00674c00c5ac01893000c24dbd834700030eb09abc0b0060eb097ba53003466) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_4 : List (List Nat) := rdLv WT 10 48 0xa6258270680200589609c1e068020055b72582707802004c562ec9609c1e0080162ec9609c1e06802005c9609c1e008011f98961cc27078020058961cc270781a00801725827008010c14e9258270781a0058961bc270781a00589609c1e06802005557258270781a0090663449609c1e0680263449609c1e06802005c960a0270781a0080172582706802239496078b606002005896078186680152581e0600263c0162581e06002005dd6298960781800801775ca62581e06002005d272c4a62581e06002005ca62581e061d10080172581e060020050f629896078180080143dca62581e0600200581753ca62581e06002005ca62581e060020050e72591a078180080162581e0600237001629896078180080131dc9626c1e060020058960781800aa900589607818008012c99562581e06002004b27299562581e06002005c9607818008014659562581e06002005197558960781800801aa1c96270180080152589c078180080162581e0600273d496079170600252581e45c1800801625962078020043663689607802004366
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_4 : LevelN true s10_T 6 s10_d_6_4 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 1461 798 0 0x4cc099224c098933063ade755ce7f9cf7396e00c8980191321c7f38ee8ac082e70dd698559224ce039bef377e6edcdc383ac558eb1568040f0931568dfba33533626c02039c2710224d1989322600644c09840004980322600c89aa455a04d5519b51980ffce0fb03466a94c36ae91268ab40181266dfc1fba5309300189b003126003024c000d26600c758558031561d600100613300194b26600195b024e5d913024cdbb83df4c624d24cc1c6f0006ebc000849913000049875a713c15d98cd8031563062ac0189300624c00d87624e1d9237ce6f7c6e7c499b4f76624dd98930eb549331d6266cb34266a44c558898ab11326624c1ef9130499bd7372e88ab26624cdb78da39331264cc49875a00d1c24c8eb0068cc3ad4662ad01b0061260030498ab0a0183a24c0ab4661260ab0931563ac055a815d18cd8031d63063ac0189300624c00d78624de1893475a331d68cd011fac0ce8c455a00c75a330203de0930ab03644c00c0912692661093226008006dd0020000930001c0300612c00e018030030680188b159e00d0d3e060c001888600c7580309602c0fec05801830064431d62b1c00c39fa4357a02c60cf2c1830061161d67d622c2580182594357a80b0033cb1434ba1a3c00382600317b433f800c12c60c280311646adc00cb3f84b003ce684b2eee59dd00c01a1199af1a9f007a6cb37a84b4bb78019832cce8b6963f16b258e447d16c55b872f4867721600c3ac22c60c7584b0030965016fac66398272cbe69bc6639137194ebcc458eb30600c75981f2cae88b0cde7d6485c75a166449cc0b964f198e697c333980f2c8e22d225e327d65c0b3061d660d475a0030600c25c13096803096175f82600c60e09901704d1834325c45c13191e856730618c317e5d5c18300611600c8c971d612c00c12c67dd0abea02c1cde321c50aae854f000c258afb80309600c258019131d60006096000c75803012c0581c0184b22600c004b10c7400c458e5f84612c01828f84b001825810063ac00180d80304b0160030145c12e0199af1d30ba7c03006e2b8068a1c0318ee2a9c40fa143c01825800c258033a600c12e0180b183063fa22c00ce98033a63ac0184b00612c0191d600c258033077cc1ecc5b97477118e592bf217ea1977427fa13bc018258030c7f47584b00309602c60ce598309602d0030f672c00613dc4580309660c2598b00184e710ee12c0184b0030602e7e0960577cc1802580b00857983006aa0026784b016000c1812c75bdb004b2e7ef6c12c2bae60c004b016183214e863788b0e4f18cef6c2584c70c1803005cdc12c0adf983004b01606c000004580b0055060c05cbc012c183002012c01845803231bc758c18b93809630604b0171cd09602c0c180347238c5f400097e096e04b4133a63ae09874c04be6674c04b3a644dc13186e090e04b0e984b006012e018eb8063ad00c056bc12d109713700c61784b08fe1d3025971f80602598c7) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_5 : List (List Nat) := rdLv WT 10 48 0x9607802005b70e1896b6c1e00801525adb09c1e008016258fa09c0200549609c1e90c0152582707a430080162989609c02006d863a49609c1e00801b61c961bc1e00801b618d12582707802b61ad6258270780200589609c1e82c0200589609c1e00801809acd25827078020059f125828078020058a62582809c020058960a027008010818e92582809c1e00801725827078020042262582809c1e00801089c961bc28078020058960a027078024198d12582809c1e0098d12582809c1e00801725827008012392467c49609c020048e625827008014e08e63a49609c020048e625802004382394961bc270080123989609c020055523989609c022390653449609c022394d1258270080123989609f510080123989609c020058153209609c020054c825827008012398960a0270080123989609c1e0080104d2477c49609c1e0080104dca6258270080104d8d1258270780204d89609c0204c8e53c49609c1e00801625b5009c1e008016258270781a00801491df1258270781a008017
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_5 : LevelN true s10_T 6 s10_d_6_5 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 1793 947 0 0xf984986987cc1265ac498eb084bc698930eb0843c04980d80189322624c89a24c91913000060ca1d3e00c4982ac09830600005580000600368018eb24600624c00c055801806c000009830060ab0269230ecf00624c0c180000ab000060ca401893055813060c0000ab18301b0061d600c44c49874f80312644c15604c30651261cee00c24c15604c183000558001a0ff22600c06c41ce00c5580315600660c09801a0d7cb600c60c20cf00063ac831c2ac803126905f803bb63ad05b800c4d801889800c01260018eb000c16600c7582f9e24c00c89803156003455880304ec8003a462ac415e000185580302680315610062ac06c01905f84980327600c0015680d80312680311312600624c7582ac4498be780312604002ac10438030a980340de54c00d0079e772a6000301b00315604c409e00c7580322600c558200c9d80189da400c758031d64ec00cb59e6f2760030ab000cc1800c89800c89a40be0018ab0030f3391315600606f41801983026200330600644c00c44c0206740ae0063ac8980301b100f8033ffe2260031560080fc00d22600322600c0d80300d8018ab00606c01801b204f006a60c89803701800d01b9229600652c5f1c01a3b14b405e805c0934766ddca00c12600c44ca581314b0260062ac44c24d0018eb00644c0000c55800740c01913b5600c8980188997c70068ec0063ac0018ab1130934766dbc00030036500654c00c5580315600c02ac00630600032760019276200c9dd5300613b40193b00322600c98300644d15681b15600c797c9d8899bb1133ece37622677dcdb38dd8044cdd89337689301b14dd806c537606c44c37611347dbc499133ebea8f3790367cbcf8b8799c899def36be30681b3cde30606f419eaf0799c2261266ec024cdd8932f6024c899bb48989337608933760499bb12660c024c0da6ec09347dbc8986ec0375cfab80daba03dee24ca18369e003d2e24cc18001eef0024c113126089803d1e00024ca6ed244c126822603dcea024c0d889801b4707a1d412609606c44c001260366ec0d96b04980d9133767b1c898126eec0d9bb00d9bb036306026eecdd81b3764a9800126000036eec06c89800930000da44c9da44c9d9bb24ed46d5d1266ec89349d86cfa24d8a69bb01b7760364ec797c09300d9e7f1e6f22601261bb001b2763cbe04981b8a68036eec0d983003644cdda44c024c0366ec0d96b0036eecdd812601b37606c60ddd9bb0360266eca9e832a6000000126036eec06c89800006d2264ed22637649da4499bb224d2761ace89337606ceec06cdd80dbbb01b2763cae1de71b3f12601b479bc8980498036776006ddd81b2760930dd801b2763cae049806ca6ec89a004981b411300930368226006cefbebb22ac8033668eb3bde8018ab22600c052c8acb4c20f079e071563ac15604c55a04cc18030ee79dc715600c898018ab73605028ab01b0eb30345580061568cc55a4a58004983b7e03644c024c08000015600c89803226a028ab01b4663ad198032333030100ab00003006c2960063aca5800c002ace4f813388e6d9e4d893200c75a2ad33680189322600ce4b9131d6713ce1f9b5f) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_6 : List (List Nat) := rdLv WT 10 48 0x1f13a49609c1e008017298e909c020054a63a49609c0200589609c1e008012798e925827078020049e73a49609c1e00801695cbb3a49609c1e0080173a49609c1e00801701ca62580200438525827078020049862c49609c1e0080162586f078020052467c4961bc1e008016298961bc270080162586f09c020043663a4961bc2707801625827078020044a62586f09c1e00801129c961bc2707802004477298270080155549607802005550e1896b3c270780200589609d07008015258270799b0080167c49609c1e00801419ca6258270080141982707802005384198e909c1e008014198e925827078020050672581e008010e10662586f09c1e00801419c96d48270780200589609c1e68c0200589609c1e00801b398d12582707802006ce7b34d12582707802005df13449609c1e00801725827008013194d125827008013198a634427008015298d1258270080162582707802004ff63449609c1e008013fdcbb3449609c1e0080173a4d12582707802005cd12581e008010e18d12586f09c1e0080173a42707802005b76
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_6 : LevelN true s10_T 6 s10_d_6_6 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 1590 1067 0 0x1130031d600c89983be68eb0060eb85644e159835f328691328691328684563ac306055bd2379698eb4a24d4ade943d27f9cff49ce937c83fd033943071fd1583ae15813075860c0191300644cc1943be660c04c0c18eb30600c75ad31567006b4c24d2b38e7b8ab2397438e60d159c7755472c299e919cded471e436e24d48589348589337b093075a5300644c00c898aa8558c18eb466735d28ae93dce6ba39f896719c24c3ad0063ad281e849919a35f093475a86fc9d39cd749ae7dfd270e424ce2fa530932868eb3060eb004563ad2893520391c3a19f432e7cc4563ac0044de98089a48f0123b8030b193596300342de58c019f772c69ace2b80061d60018258018ab02600644c018eb217f0062ac04019430031430065eca1920062ac018ab28600cfb7943486713d00019130030fb39134b6711c00c758001d9b22600c3ac311e96c01849900018eb000191300191330ee00d21800c75801889a00624d22f8033ebe44d219c3f1d600612f45801983026200330600322600622600644c00644c048de00d1581130031d612642be915c00c559130032268ace1b800006089803012d21b801a42f22600644c259c2f00303ac01809624c258eb0018c1800191328600650c0080328786c01850d383e8dfc913c019430031f5728648ad92630018930fa795b12656c4993190bfa00c24c3ac01a6322606c0987cfcada1562263ac00d2b60019f47382e2ac8980187cdc898eb48d800624ce0795b22600644c258759131830062813480e5ac4d7c0196b02615681b0265ac00c8e0382ac0991300479e60c01bbb18313e616b3e624cf980930eb11fb96b3e61d64a63ac9d9f31830062d644cb59130000c1a0063acb5800cb58018ab2d600cf6396b00000c18034b589ab8032d65026060c0196b00315604c446ffc55891830061d600c8980191328130066f625ee00cded0c18933060934a62ad198ab6f66fdc60d15600cf97913003113007a0c898153183472e8e1c94b81301b02606c01855800c559bef02615606ddd81b02606ddd98315644c00c558eb23671560c1849801893071824c60c4998312600c1260e31261d61831261830495d1bf8930c34101b893061837ce1261d6049830c498eb00c34c1922745598309337be3ac55a330930eb46be34d0930d33e6049834c12606c24c2a64ec498eb1260d30012644c54c89f134a9800624cdeba0062ac89801849875a3570000300368018eb2a600c0055a03600c49a3300644c00c898130498ab04236e8930ab04980055800613b0064ec019e7f276000693b0063ac80315630600c9d80345de4ed1678033e4e44ea1801913401e00c9dd6b45ce4ed163a8cd19b9f1f2260062ac019133068cbc89d3b4558033e2e6ec9da2873cdda1af240fd0b393b3762addd8ab276400e4f0f8de79b8f02aceecdd9132768bbd17381b276aa1566eddd81569276881d43cea1a7206e1bb1566ec83bd0139e17378e015677660c06cdd8eec0ab77622677660d4ec9da44c9da44caa891d0fba73fd0eba867c902f42be4ed42addda156183276839c807cfff93c1e377e6e1c0ab036eec898137760ab0c180322600c899832774ecc1a23f1cf71d650e3983432e409c0981b40981b03062acc1803156006781cddbaaa366437e863d18187c3d224d819b7f00615600c898019132813466739c558c1849aac0ce73a1873e0e6e9c75803156093455aa739d198f87436e7bfc758ab4662ac49a51d63d5d1567bdcdcf849a93b1d64ec7593b1d6293b54663ad198eb4663ac4ec3e624cf98933dde4ec4993b1264664ec8993b22606cc0c276401a98300644c01913475b56c759c1f2760019ee7372e30600c24c3c1c018930c300934a60426e30c498eb0093) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_7 : List (List Nat) := rdLv WT 10 48 0xd125834078020040072581e06801000ff6344960781a004003fdce9344960781a004007344960b01e06801001cbb2581e008002398e92581e068002398960b01a0008e5320960781a0080062581c0781a0080058dc960781a0080059d94f2581e0680200194f2581c0781a008007298960701a0080062581c0781a0080056dc960701e008003158bb2581c078020018bb2581c0781a0080073a4960701e06800653c960781a00801001ca62581c068020040072ec960701e00801001ce92581c0781a0040072581c0781a00800555cd12581c0781a008007344960781a0001363c4960781a00400625827079b2008016258270780249c0162582707802005b167c49609c1e008016c5c9609c1e008014d19f125827078020053477c49609c1e00801b49ca6258270080152d9292989609c020058a6258270080143d8a6258270080160594f2989609c0200589609c020050e52989609c020050e629827008014e1496b40270780200589609ee500801525827078023800162582707802005f263a49609c1e008017c9cb13a49609c1e008017
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_7 : LevelN true s10_T 6 s10_d_6_7 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 1307 1208 0 0x63ad3bf93068ab42845afb022d7d89cdc4dbf8a83d08b2fb01b2fb288b2fb0011606c01808b491d6bec001ef08b01354297f4a6d5ce67a01df2a08b62608b0ecc022d4369eecd01602937116a8c45891d6108b156022d208d1d6823036ea8eb00a4bc22c75800045874602045a2e8c4580d86cfdd1a01a71168ab016067dd1a757222d143fa7d754f7e9edd00ab5032e33dd7462ac08b01602ad74604c445a405a9ebce8c2ace8d40c78caf455a74702622c55a22c030e015604c45813116a1dd42ba80f500e9f1c2ac89e9d3cfaab055802feaad501605dc8ab559a74f5029d4700b788b55988b0ab026008b01622ac30d204d5508b45398e016756680b28ab409cdc0af84580b15602c55a91860aecc0022d4ecc0993bf9116156045c11668d3b78137369d9c4ebe9cfc2ac08780b22ac30d156822c083855861a2ac05aa3008b201de2add18ab445ab3116ba30ab556608b626111600e700ab022c2ad01b5f615622c036015604580dafb006d7d82ac45801b0ab01830061d61132860068eb02628604c00ca18c478034b62860067fdca1a3b6e2ad2d9daf060c276921c018558898018ab0267f7c93b03604c9d93b6e3ac00c3fde3fce276793ced38019f317bd362f690d2df97b187700690c208f3f9e5ecf1fa430062261d600cf98031132f604c60c098018ecfa2ac7cc0063ac019132d7a4c247f474e8cdc3f8e3f6e2d6a00c44c2ac00c8981b0265ac3068767d1d600678c0067efc5580311330664c0067ebcb591318322690d02f60263ac12d3813169a68f115f80980315601330602644c00c09c2b0262ac813007580322600c89828601308ae15969aa3b1ea2ad343a66f483e8abd159d8702d6259f498e609c098ab0450e04d13fa80ab00998301322600604c759026eec098559bb037a0c2a69126993d2cba4bf303e04c00ab3afeeec559dd8ab2260062ac7590005580322600c8982768ec78eb4c8e963d25b98170098ab0262ad20bbbb3c5e75dc09923c7604c000112f80126000d81311303602644c00001b00981bc7624602624d12c3a4af301e04c0d81303604c55889dc09915602660c04c44c04c018898131830060268ac758a0ab02630600c0988ac0985a600c7581328930265ec00cbd88ac1d604c89800c8980385604c4e000060c00cbd8018eb2f6400c5597b0067e7cbd8000030605a600c7588ac09860c0197b0032f604ca06c098b4c7589060cc0c1260c19130032265511d64662ac0189300624c00cfcba4499818001850c019f8728696ce438001a50c018eb1830062ac8032864b6e00c89dfb00326b00650f15a5af4b7e5) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_8 : List (List Nat) := rdLv WT 10 48 0xe92581e06801001c474a4e92581e06801001ce90781a004003058a63a41e068010018a63a4960781a0040073a496078010003063a4960d01e0040063a4960d01e06801001ce92581e068002798e92581e068010009e72ece92581e06801001ce92581e069c00018960b01e068010023372581e068010023764a4960781a0040064a4960b01e06801001ca62582c068010018960b01e068010015b72582c07801000c562ec960b01e0040062ec960b01e06801001c961bc2c0781a0058a60781a00801001557258340780200400555c960b01e06801001557259070781a00801001c960781a66c010018a62581e0680200106725834078020010663a41e068004194e92581e068004198960b01e068004198964141e068020018960781a008003198d12581e06802000c6753cd12581e06802001cd10781a008003058a63441e068020018a6344960781a0080073449607802000306344960d01e008006344960d01e06802001cd12581e068003fd8e9344960781a0018d12582c0781a0018960781a00801000c673441e0680200400305ca63441e06802004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_8 : LevelN true s10_T 6 s10_d_6_8 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 1120 1355 0 0x2e6f5e8e00b594e22ccd80163ad7378131166ad116bb5d757ac9f00b43b00b3b300b3b30030eb58666c4580311600c22c66c11666cbb302622c0988b183177bc3b5dbe488b5d9eba9c4f4eecd3b3875871fdd9aa22d61a336004d77793d7ac5f559e9e7ce3b8459d98558e08b0e37bb3402c01822d51822c00c22c0185580b156401a2bb3164bac572abf1161d61160067662ac99b4022c7588b080b411629c67005901802d0008b00608b00622c0588b080b411600b09600b111602c0d938be01604d4c7ad472c3222d1627aaa700eb5863ac08b03605075ad8c0989206d623aa9f3b30eb53b31d6d8c0988b1d688b14c3ab4fc03ac0988b02622d703adef5b2eb63d6a78759222d67bac3f550ea9fd4ff81d6a105d69ba822c20796638ab4bed40284f116a101d693a9d4f5f622c3ac098022d11d69026aa845adcc52fea77c9fbc45a83ff5a3ea737d5079156808b6e61160fdd23ac99875accd075a8898758937c60758931613aa67507589375629571d624c0eb116026b3fd67b88b4ebe701c1af8132cdf5c68034858eb277f0062ad67788b59aeacd022c1a38eb598e2ad67388b2fb02622d3bf809a598e88b7469d5cdff833f3368030422d40d803008b3361169d3c01606c0581b1bf7066c09965f9623ac5f587e6fbc19788b746b8d60b8018ab4164bac57116156006156116acca08b48c330600845a4198c346f9d066108b40600b03c0022cac47336461803022cc1803008b403366f7c00c0581b01606ccd845ac0700b51568022ca0c1d42ad7d88b1d604582ac22c2add18ab40051162ac058015602f711695b79597aab5c552ef0d0ab0de7bc35417791874459d1a8d708b202d786a35d5cf9bb569eac7d551e6f1c17388b33600caadc458ab51ae04c459a3445ab17416b8c19e1ab0f6d674615674600602c76d666c2ad8d99b11600c4580319b08b3365d181311604c458c18ad1de1ab27636ab075c62a87746c6c2ac377ee8d5015bb1b445ba3466c009ab3f116aa7d8daacf54fe6edc1578459d1956384586ebdd1a11604c45803045b130458018458031d63063ac80350ae8c22d59aabf0ab0033a32b31d64cda808b1560a7c2a826e9c22c0dafb556e88b036a02c0d80b5f60459553ea7af33680303660c0588b00b18311600c458032866cdcf801845a475aa815d180045a823f53a3156a93d503bc34e8e1566e3c11388b00666ca83c4599b11600ccdaa3f0ab043e011604d718ab548ea8dd4ff88b7469cfc2acdc38217) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_9 : List (List Nat) := rdLv WT 10 48 0xbb07802004003058bb2581e008010015a7298bb07802004006298bb2581e00801001cbb2581e004003fd8bb2581e008002798bb2581e008010009e72ec9607802004000adc960780200400bb58bb2581e00801002ed75dc96078020040065dcbb2581e00801001cbb2581e008010002172ec96078020048b62ec9609c1e00801001cbb2581e060010018bb2581e008040040072581e0680200400599cbb0781a00801000c17298bb0781a00801001cbb2581e008010003372ec960781a004003fdcbb2581e068020009e72581e00801002320c1e312581e0080100030725827008010003067ec96078020040062581e00801210006258340780200400bb1c9607802004005ed8960d01e008010017b791c960780200400691c960d01e00801001c960d24507802004007298960d0020040062583407802004008c9e3125834078020040072581e008010003262583407802004000c9c961cc1e008010018961cc3407802004007258340780201001001c960781a008010017b791c960781a00801001ca6258340680200400725834078020040056dcbb25834078020040072581e06801001c46
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_9 : LevelN true s10_T 6 s10_d_6_9 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 792 1514 0 0x1364fe6d6b69c02d4fba81f336743c0c1edac99b63666c22d026b67d40b9d070c0e22c9dfc09b1b222d33681308b02622c66d204d93bae316cbad87636116c97d75b23753dea03d3ffa76f63cec6bce7f9cef630e05ff636c5fc0988b4efe4098cdad8f500e73dc2fb8ac95d9238a79d3fbb1a739ce16e3ac5dd11602c42ca2d7f633e735c0b8e02d8b38458016902df845a04d21616dd0269dfc0599b445b127626433600ccd803336001809900602c0199b01b00666c00666c01b15f036c5dc4588018130066cc019cb00633600ccd803036a803336179d026a9d762ae900666d222d6061369813813336a686b57d3960cca73d3f399b03666c0db033362c8ccd80322600c913445ad67538e00c8980322666d19b14f116336a03666c25831ab59d396116a6fd3efa06ccd81b0bce66c0d824cd822ccdb14711600c0d80303606622c0181b589faf6f5aae9f3ce5f85af02600ccd950788b01622ca8fc0585a7008b026c4dd7b3aa375a9e22d75a7c7396e167d02690b0b2e66c09a77f00666d58999b43117010b1e187b911680311698779830031830065e1e15b3849a49985580093617e22612600d8049845b0570269dfc01a80004580303600c0da9c8f508b000064cc0181300606c0180b00612c0181b00326600c08b18338032169dfd7bfaaaad0754aeaa9dfd80b80308b02600c2ac058030eb01b003036b0175fcebc1d5af8031161561d622d80baff755540181b00606d3a3e8cd72bffd7b7a80355fbe2acbbfc458ab56ae3cc458eb26685580308b02622c80345deebbbd55855845acff597ead1d59faa470eb0032ab48031569116983003183000182304cc01933000c04c22c0180b0ab01b0eb0018a32064cc0181b000193300194b00195b023001826600c24c0da24d47d80326600c0d80303608c558fb00606d7c7af775dceacdc2c38030ab1162ac3ac458134f0e857f045af875ece5dbe2ac45ab271d615dd00690b15600d3bf855ab35d59809a77f266d156845856f2f1758ceab7d0ec02d0ec22d61ae6f08b03602c0d80b5) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_10 : List (List Nat) := rdLv WT 10 48 0x3c41e00801000c16298f107802004006298f12581e00801001cf12581e008002398f12581c078020018960780200400d558f12581e00801003557d509607802004006d50f12581e00801001cf12581e0080122d8f125827078020040073449607802000896a00960780200400671c96078020040062989623c020040063449623c1e0080062588f07802004008c9e312588f0780200400725b50078020040062588f0080122d496078be00801001896078be068020040072581e0699a0040062581e0680263c0062581e0680263c01001c9607802004005158960781a00801001457298960780200400b31e4729896078020040074a4a62581e06801001c960781a008010010f7298960781a00800605d4f298960781a0080072981e068020040056dc965a41e068020040072581e008010015a315ca62581e00801000c572581e0080100021315c96078020048b31589609c1e00801000c572581e06001000c5625a51078020040062581e00801d4c0062581e008010016662ec960780200400599cbb2581e00801002ab791cbb2581e00801001cbb2581e5a002004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_10 : LevelN true s10_T 6 s10_d_6_10 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 959 1624 0 0x1336666c00ab36b0559b332b006c0980d8130366cc85581331b2e331b01a6381560361dcf156d27cc6c1564099b334bf3b8e015601160361dbf15606c22c0000515603615980d85595980d800c06c0181b006003600602640180b00666c01806c00606c018036200604cd980180b001b00600d80303600c06c0181b002acd984b33604cd0c00ab0006c5581b32300644c019134d9a06c0191300600d8055845a81b00615611606c00c00ab008b00001b0ab08b1156c11c9dfc05a900ab00606c0181b142ac01815600c1561558ab7360d13da2380ab01b0032ab0ab0162ac0190a2ac06cc4cacc00da0f8ab0362ac0d95981b15600d115698300322acc1803036000314b003016006000d800c03600603600c02ac6763ac0ab08000000d8576003633600c22c60ae9dfc09aba3d366a91700b33680303600c0d81abcd7f99b33e70161a9c66c00d0ec22db1ac303600c22c058cda1d802c0d80b036876033600678633678615622c74602c01845983202d3c300d2e6b7ccd80b00666c88b0ab0d1e000988589a7f00481303600604c8586874efecefd3b2e9dfd86fb347116c27d943af33b1e1d6bc5c026cedd9d3ab97511e761c85867711604d3bf845ae8c09845abcfd7179d7f0cde746b05d65855ab6f009aaf375c4e75dc33388b0135f0eb81c45a8773ade197cb37d718131169dfc04d7bf9663adff286f50ce759c32badf750be757c327911699b4cd3c0988b5fee5bdea15ceab864702622d3bf8135c604d9a38a366be445a24c5181300622d00616e7826d423893336226c66c4d813136ccfc04c06c2581304b01b19b03622d6eb89333624d9ab91300311624c44c00c89ab75c116a0fc1266c0458cd88b012c06c04597fba77f006a00004580303600c0da74fc22c080302600c0d80301600c2580303619b0060458cadd943ab23f4eeec7bd8db9d373a4ec63d40184593bfb05f280b02602d91780d80181b65fec17d94badb7505e74bc31781311666d6e388b01622d02642c313a77f625ea66d2f7760becb3d430f8135947b0573365b5e22d6df90b504e22d41b9d173368617) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_11 : List (List Nat) := rdLv WT 10 48 0x960d01e0080100163753c960d01e00801001ca625834070020040073a4960d01c07801001ca6070020040055589607107008010018960701e66c0200400729896070020010660701e008004e10663a41c078020010663a4960701e00800419c960701e68c020018d12581c008003198a63441c008005298d12581c0080062581c07802000ff6344960701e008003fdcbb344960701e0080073a4d12581c07802001cd12581e008000918d1258340701e0080072581c00801000c66344960700200400319ca63441c008010018a634496070020040072581c07802004003fdcd12581c008002398c82581c008010018960780263c0004d896078020040095994f29896078020001372581ebe80200400671ca62581e00801001c9607802000133198d12581e0080004cc6753cd12581e0080004dcd107802000133058a63441e0080004d8a634496078020001373449607a000080063449607a000080004dcd12581e80002004007320960780200013653c960780200013629896070020001362581e008010025563c4960780200400955dc73c49607802004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_11 : LevelN true s10_T 6 s10_d_6_11 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 919 1691 0 0x40190b11600d3bf967788b616ee8c02d3bf9346a93d80784593460dd5c2adaf38eb055861908b1863ac0180ab59fe04c02ad3af868c5bf82ac018ab00668dba7bbb15668c0180ab03600c0ab59de34601302ad3ab868c5b78c30168ab277f00b59ae2ad59a74f16ce15600c0ab0062ac018d1b737156b2fc3462d7c0981b02606ddd9a302adb9781160061c611600634622cd18130459a311601611668c458b25c6188b086182d1c45a0c3011600b0c34d1ac57167e2ad59b727156822d59855813022d002ac166e22d01b1fb6276c0ead3d5165e02aceec02addd9133bb30668c2addd9830ab30668c559dd983155b2fb6375407b61f5aff9568ed79c55a492768ab2942c9d27604c0d81377605580303660c098ab01318315660c019a3156eec019b2ba8072d85cd7dd59f8068c58f871aaa1166c1ea21f31302ac04d59a7f71166cd53fb80315611602c5599b455aa7f75662bdc55ab311600b5557e2bbc4280ab2b30162ac00c0d9898ab0031d64d1855a116055bbb15278ab77613a394573815677603677606ceec000ab03660c0ab3061ad3a76f2a4742ac0dbbb15606cd1849cfc515be2ac9da2ac06c18315603668c2ac38d045a73715600cd18ab34600ab022c06c22d006ddd800ab08b01b77600dbbb0ab04580d8458d981560161566ccd7380305599b15601606cd00ab366802ac0980b36666c0182ac06c00c0d855b52f3c5ebcc00240980b67ae002606c0981b0262ac0590b15602600c0d803026a34cf3c4e6a5e43c3e5231e156f0c0ab6a2e0161a8bb5473c2ed15c2ac058d45d0ab36b0160ab3362ac00c1566cc00c06cd991566361e0f15698d81335270d13c2ad8d8855a6cc559e070099a23815602d0360801662ceff8018059397806c019397805581161de715606c01161156016232dd455bc30055855604c34c7697e0ab73634cf5050156d21c05b30f660e00c15603600606cd21da6b81a438ab) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_12 : List (List Nat) := rdLv WT 10 48 0x14f2581e00801001a2753c96078020010f653c96078020040043dd4f2581e008010001472581e0080100302653c960780200400c09ecd2581e00801001acd53c960780200400753c960780200400039d4f2581e0080103594f2581e0600200400753c960780201001001d4f2581c00801000c672581c07802004006b1d4f2581e00801002fe753c960701e0080043dca62581c008010014b74a4a62581c00801001ca62581c0080043d8a62581c008010010f753ca62581c00801001ca62581c0090e00181e008010013859d8a607002004004e18965a81e008010018965a81c078020040072581cb94020040062581c078023800062581c0780238001001c9607802004009818960701e008010026073a4960780200400acde473a496078020040073a41e008010016763a496078020040059dd4f3a49607802004007298e907002004006298e92581c00801001c960701e008010009e73a4960701e00800695cbb3a4960701e00800729896008010002462581e0080100232091e312581e0080100024769c96078020040062581e008012180062581c07802004005ede472581c07802004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_12 : LevelN true s10_T 6 s10_d_6_12 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 738 1774 0 0x1016a2dc6678ab0169dfc2ad2768ab204c42c04dc7b8cc70ab013455a80b21632fd9e793bf80b3468ab71aef0c9da00613b0064ec00301313b00602c80303600c9d800d27600c0d800c9da400c2580301600cb580304ec0181b5550064ed457a4018ab5e5869a4ed5301f09680b4b5b50f514e4ec0d93b036276f2c9d80309600c25a89f00612c0184b27600c0d80303600c0d8718e1561c6e39d807a8974058033462ac098ab40590b34602d3bf803346af0c9da10ab026e01db7f8ab3460098eb0162acd5a6ddea23c055809b7ff465382ac013156026855809b5cf05580305580315604ddd80ab1bfb804c44c09855852327c04ca41c38cd18d0f0e318668c38c022cd18e300611604c4596d81311604c458099558019558758ab0062ac01c2b0e1ddc2b9a30062ac718ab09600cd1a6ec68d82393bf80b013543780303600c0d92ff9a341c6709e04c018e300638c2ac0d8030ab0263465b634601303604c0d96d80196d8031c600c268d08b1a331308b1a302600c2acc19026959868d2f39898e330688b02600cd191560458016216294bc00b04b08191780b03600602c6180b21622d3bfb7cf45f7a77f6f1ee05c55b08f701f12c5f38619a31c6027bf51ee0c3517be33fd09602c30c11602c30c11668d3db8bd70162ad3bf805a2ac9dfc058c3405a7af179e15602c458c188b0162ac058ab5558d18bbddbabadb488b6faedf1d407b7bf4ede1d627a72767505e3aab40058d1aeef156a01db9bb6174f3e2efc6180b4858b971162ac05a77f0ab559805a2e3cace19b72708b005ad83c5c3855955835ff6bee0ab2ab0130060ab7360ab00322ad0062ad00688b30600630600c055813608e02d3bf8035002ac0181b00606c2ad400302ac00181b00604c0194b00602c0191300606c00c29600c2ac6ededd9dbafb5ef0061162ac458758ab0161869ddd) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_13 : List (List Nat) := rdLv WT 10 48 0x9607802004009ad8bb3a496078020008e7258f6078020040063d4e92581e00801001c960b0020040023a3374a4960b00200400239ce92582c004002398961bc2c0080123989607802000ff2398d12581e008003fc8e72ecd12581e00800239ce934496078020008e7344960b0020008e6344966bc1e008006344966bc1e00800239cd1259af078020040072581e00801001416320960780200400505cf532096078020040073a4c82581e00801001cc82582c008010018960780200400c258c82581e00801003097c209607802004006c20c82581e00801001cc825827008010018c82581e008010358c82581e060020040073d496078020040063a4960789000400634496078900080062581e24002004008c9e312581e240020040072581ed38020040062581e060900040062581c079ab00801001c96078020040059da272581e008010000e59dc96078020040d59d89607818008010016772581ead0020040062581e00801d5800653c9600801000c662581e00801001ac653c9607802004006b1d4f2581e0080100305791d4f2581e00801001d4f2581e00ae7004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_13 : LevelN true s10_T 6 s10_d_6_13 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 943 1850 0 0x46ec008b0fc7a6ec004581337668c018022c06c00c0d845bbff78ee7dfc6e3c4b002c12c101604dc1f80b01045802c0d80b03602c4580b21622c02c0181b00602d41b7e422ddcb8db7531ef15c05c2b222d8c688b530ef13d01600eb14bfa0efbc458eb045a8dd7788e80b01dc388b4063ac22c24758230eb444c3ac77ae8931d600a55c126edbd0961d6004983ad4effc53e1e889d08b01b01329e708b6260116a79cf83baef02614f39dfb9eff1b1e822d77de7bdc6c380b3ae708b0eb14bfa1168ab28d9f51ddf8022c0360001308b204d0030f6f8131931afe0f6b8d67c00d8130066b3e7b3d4ee5c1422c0180d809b30f744e00cec5c11603600606c762ea4fcf5383b173b8f3d3e355c09dc3a9373d2e353c22c7580b108b4558014978a359d766e11600606c0181b00606c00301313b00b200c03600303600ddab81b00327600604d00301600d80301b00606c0180d8033b4f01b113276ecdc02927440361bb0362ac0d8933b2f000d93b1d64ec0589d800011600d893b03622c0d80309600c25a6ec55a12dd5ba91f00612c0184b7d681b08b60ae04d3bf80b544022c0181b00606d41a4e756e1161d9803022c018116a8c0eb9c116babf3b300308b3a302622c018116c4d08b4e8c06ce8c00c1a3e755eea9c458034445a60c00c22dd5f9833a9f00064cc0181300301b003006c00c0d80180d801944cc45a0203612c904cc0d822c036008b18602c5593bf805b0b7156a45d4878d1751fe341c05ba6f1862ad2a68ab2ff7016e0bd4779a3455a2cc018ab4018699a3704e14738698b32a64ec6980b01b1d602c69ba6700b0eb01b153036e07d46f95309600609600612c2acbfdd3bf80305c0b8015600c0d8030368cef000606c01813200c0580322600c0d801854c0180e87dcf7b9b7734ed45d46bb97f72aee47c67382adce7b80f5733e9e1d5c8bb907466fa00c2ac661e8134efec13c05813679e03600606c71ae85d827a8c7721e02c098ab40590b4efee37d49da02dbb38c35609ee77d016b047216a2fc55a8cf71fe4ed) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_14 : List (List Nat) := rdLv WT 10 48 0xbb3449607801000ff72ecd12581e00800279cd12581e00801001c473a4960780200400319ca63a4d1078020040073a49607801000ff63a4d12581e004003fdcd12581e008002798d12581e008010009e734496078027000062581e00801001f763449607802004007ddc960b01e00801001f773449607802004009bde47344960780200400791c960b01e00801001cd125a36078020040073449607802004008ddd2934496078020040072582c00801000c66344960b00200400319ca63442c008010018a6344960b0020040072ecd12582c07801001ce9344960b01e00400734496078020040016dcd12582c07802000897344960d02c07802001cd12586f0b01e0080174a4e907802005b7001ce90b01e005b7001896078026dc0016d8969c02c078020040072586f0b01e008016ddc1e008010035753441e008010035763a4fa008010014969c0fa008010018d13e80200400525adb3e8020054e93e81e008010018960b0fa008010018969c01e90c0100189607ab590c01525a70078020040062582c07a430040062582c078029b80162581e008e00008e6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_14 : LevelN true s10_T 6 s10_d_6_14 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 1163 1946 0 0x3fcf022dfe7b2570163dfc22dffbaadf15611615602c2adf8fbfef7c7eab5d0e78f7701611602c4580b7c8e045ae322ad3fe71d6f8ddfeb8ab6c2eab3d0e38f6f11636680b648ebec0588b3bff6c1e6cd0df81b0165f60065f67c8e8c180197d88b7f9e06c0580311602c42ca005be2f39686dc1e9e02ce580d802016006648e07a3808b00ab00b36602c0182ac058c180b0558202cbe6f5f23aa83d442e917700603600dd13acc1d03630603600606df5fab71d55b8eb00606d7bde9dfd5f678eb2169dfdf0b88b7e7e06d1d6a95dcf7afcbd987b327749e42d7bcecc3df5b8eb7cce2ac8581b306aabc0dafc9c75aaa70363ad3bf881b47581b4efe7e3e3ad2a9f55f1f855be27549eb567552eafbd503a903f7bbea467c22c5cf78a173debe5f569eaa3c81b8eb0458eb1161d622c60d23ad6362d977c9eb8c2ad222c6adf0fbe07568ef7fd5238aa1ca7fd4817bdd74c6d41168eb1831d6b63d8dbe37116356acfd53f90270458ab5b8eaaf8bddfb8f871d6bec458ab49555fbbef1eae8eb4859831d69dfc60d116c4c0da1d681b7b9e42cc4de183ac88b156bdc748eb0368eb5918eb5a3e4ed5debaa6702688b575bd471d63c7c00b022c79808b6e622c3ac0f4fc6184586ac783bd8f0061861162ad111642c3d371561e7f88b05583ce71168f34596e22c1e600b0130f311679de6adebf84da34c798935e778eb0068f4bc75bcf700002ac06c08b01b002ac08b0006c0ab022cc182ac01b0ab08b02ac60c06c058c37a8e02cc181ebb800008b01601eaf8c180ee711660c022c018d58031ab00b135622c02602c0980b0d59e9ba0011600c0d9ab0363bbd00606c2ac22c0ab0008b30601560003605580d811600000260ca1dde00c4982ac098183000015600b186802c09822c058c3022c05bd3f18622c00061830684dc618c183b1c4598300635600c3ac08b0eb02626ac45804c058130161ab1168f30008b00606cd581b1d9e80303615611600c6ac018d58058d5804c05813016356f3fd0008b00606cd581b422e80303615611618301508b8031660c1808b016018300004580b0061d600c6ac02c6ac02602c0980b1ab1e60011600c0d9ab0363a7d00606c2ac22c018d58031ab00b0eb02608b0eb01604c058130163568f30008b00606cd581b1cee80303615611600c6ac018d58058d5804c0581301600c0d9ab0363a7d00606c2ac22c6ad40022c8dd804580984587e5d2f79bb08b00608b34608b0131bb) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_15 : List (List Nat) := rdLv WT 10 48 0x3449607802004006b1d4f2581e008010011f753c96078027d001001d4f34496078020010f7298d100801000c66298d1078020040052dd29298d107802004007298d1078020010f6298d1078020040043dca63441e0090e0018a625802004003198a63449600801000c6734496078020040052dcd12581e0080043d8d12581e008010010f7344960780243800607802004003fcc162581e00801000ff569ca607802004003fd8a62581e00801000ff72581e008010002b3fdc960780200400084ff72581e008013fc8b62582707802004003fdc960780201001000ff72581e00b10004003fdc9607802004003fdf7725a0f0780200400625a0f07802004003fdc9607802004003ff0f72581e00801000ae62581e00801000ff2b9c9607802006770018960780200677000ff72581e00801000ff319c9607802004003fd80753c9607802004003fdc960797100801000ff73441e00801000ff305ca63441e00801000ff73449683c1e00801001cd12581e008010016672ec960780200400319cbb2581e0080100180753cbb2581e00801001cbb2581e5c4020040072ecd10780200400305ca62ecd107802004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_15 : LevelN true s10_T 6 s10_d_6_15 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 722 2047 0 0x3a1f613fb2df575e80b0ab11604c0da02c8591471564efe02dccb9d07b9c7276c077216ae9c559a32768ab836ee6dc098777017e003c22f840e376d51d5cfa44fd460c2adf5fa3066eceed4fabdb7fa2bf0133062ac04c1d6ffdd36ef572e8abc55847d4e2287291370130c181026855809b5cf44fe06c098c18ab03611f4f88098c182844ee5225e2455a0dfbf1f376ffbc09b9a777604cddbbb6a5eadbc376449c0d8133bb0033bb3e6f460c00ceee0db8dd81b02630640988b0ab0262ac098559002621602678c88f80d80009a006e69c00ab036004c08b376002630604c222c225f02606c22c409803785ed9bdb5aa3f366895cdac04ccdb27f1836361b308b0ab6cce893dfdb81363622e0439b34459026366636117061de13b65f6c9ed69ca8de0b7c147448e88de09f98d8822e04e06bae364ee306366ff9db2ba23f02615604c559f378134d9c08f6266cd0266cd006bc1f36688b581940191b3043782ed91da1aa2f0260363f9f81de04ccdb1a703630606d819b332336606cd981b5116f03cd991300311300322608622c0d80181b003036445a6cd821e744eafe3d6e3c09702600c2acfe3d987aff7d82380b4efe5fb781301668c0daa89c0181b00606d441ea7f1f033d937a04d36680de22c59878aa1f0d980336600cd9800c06c00c04c80333600c0d8c1800d8bb9b300618c45a06c550b8100604c019b300602c0198300636600cd9800d93381b0066ce02fb63f563e881d013c5588b36644581308b661ea6cd471ab171d62ae02b9b3111643fe6cd027011ccc3c4581364feac3c018ab1c6116ac9ddb1bab0743eefafc5581315602c2ac45aac9bc0981b55ef00ddcfbc00f6c5e87bc098458ab1162ac05855b9ef800ef97db13a1e71fbe3ac4599b5b8e1168132163f5c458134efe644e22d97bb2a7336813277f11630dcfb8ab65be22c7e78137eaefffd3367cae22d6df90b11643be66d1f8ec9fdb580b1f7e8c3022d156ac9dd8dbe4f7faed87d0eb8fb7) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_16 : List (List Nat) := rdLv WT 10 48 0x1293a41e008010010673a41e008002790662581e00801001c4419ca63a41e008010010672581e008002790662581e0080100237419d292581e00801001067298960b00200400419ce90b01e004004198e92582c07801001067258340b01e00800419c961bc2c0780200506725a7f0b01e00801001ca6259050080100190507802004004e18e94141e008010018e9259050780200400725b520780200400625905078020040d6259050781800801001ca62581e68c0200400725a7f078020040063a496079a30040062582c079a30040062581e68c020048b625827079a300801001c9607ab9008010018960781868c010018960780200400319a272581e0080100014319c9609c02004003198960780200400038c672581e00801034c662581e0600200400319c960780201001000c672581e009ba00400319c960780200400319f772581e6e4020040062581e6e40200400319c960780200400319f672581e00801002ce62581e00801000c6b39c9607802007190018960780200719000c672581e00801000c647dc96078027d001000c6734496079b900801001d4f3449600801000c67
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_16 : LevelN true s10_T 6 s10_d_6_16 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 915 2130 0 0x113bd116b27c93783ac44b751cf8491c802d306002d022c05963388b1109c0591891e88b6e6eb17d1cb923f1d622c75ae3444f1d7107c017121ce5a38f090f80b3960402c00c0588b21622c01622d6279036a2078eb2ff7206d6238eb0369dfc3ae203a247965fac3f252e116eed10bc75c3ff30646188164bc47f08b0524af11bd0c311687584587581160c30458c18c3535658ae22c9138eb5f63ae20b81168ab62338f30eb09b4699126b09c75a22b849875c3e708b285580302ac018ab006347113c55c42f0260055ac170d192170008b0e308b068c459a308b00b08b34611602c0c300581e22c18611ff11710dc058ab4efe01630d34602e20bac0723ee000603680180b001b00180d80303600c2ac058d327602c68c000022c0360d311606c0184b006455aaffc0184b00603604c45a77f0135c604e21788b880f107e1ffb72f46ce477cbfdd3bf803156822e20b8ab004580303600c0d855822cc407336803022c01811680b008b6e4e02c19b46be006a2ad045afb026045813008b0148dbb0f1c2ac098cd81305581319b00015600d844d81b22600622c499131170f1c06c019130061270efc0803026006003600606c00c06c00c28cd80dc7c06c25833606c59903608b00d8022df8babf7464e469dfd780b22ae15b93b4559016fc3d18b91973770afc55af0c9dafe9c02cdda00c6ecfbdc9db5df6abeaf9c37621c3a1ab93b1564ee1a78ab01b113276e55c01b2768bbe16380d93b57be9156bcb0170c1ca00c6ecfbbcd75daababd7113b7964ec0580d80b276e47cfe5e17f80b03630603627606c55bef7579ef2d27612c00c85ee12c00c258ab6bbe81b00303600606df6f93ee728c3c8bf93b61979983abc7460ebf87809e02d838e00c22c04d82ba77f2fd9dfc3b30f01604ccd81b500606c0181b522de459d156e7bdf6ba2ff22be7f0f0bbd5dfa2f7016c2a71566ec9dacc3c00309d803276000c9d80301640181b183001a2ef27600d036000327600c09900602c0198300606c276003156e55d03600c9dbec745be455dfbf80b4fb9d276c0272aedc559bb45ae4ed0170a5ccc3c5580b849e04c22c5588b157025d016229e41b70ab) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_17 : List (List Nat) := rdLv WT 10 48 0x960b01e008010017b72583407802004008cdd292583407802004007298960d02c00801001ce9258340b01e0040072583407802004876c8496078020040062581e0084b0054961bc2c07802004ce72586f0b01e00801261cb12586f0b01e0080172586f25c2c07802005c961bc1e008018cd9292586f078020058a62586f0b0020058961bc2c008010d98e92586f0b01e0058961bc2c078020044a72586f0b01e00801d3dc961cc6f0b01e0080172586f0b01e0080111dc961bc1e008012258960d06f078020059292981e0080100155753ca60780200400555ca60b00200400555896078020015516d89607802004005545b72581e008830015562586f0b01e00801555c96aec2c078020040072581e00801002be6259070780200400b89c96aed07078020040072582c41c0200400653c9641c1e00801001c9641c1e008010001472981e66c020040062581e66c0200400af1c960780200400b85896aec1e00801001896aec1e66c020040072582c0799b0040062581e66c02004000adcbb2581e66c020040072581e008010014b419c96078020010f4198e90780200400711067
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_17 : LevelN true s10_T 6 s10_d_6_17 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 989 2212 0 0x484f908f20fe41bc8278d0e00c22c7588b0ab1d68031164efe00d55bb3116c2bc0181b4efe4d5b00708b26ac1d720bc55bdff0eb903f19fc5593561d688b88fe1d7205e33797e9e60c75a26c3ad1a6223bbdf70eb04626606c9981b1337563ac26600558045c5ef022f780ab045801b0ab08b01b0558030022c00302ac06c08b0000006e3ffa3ab97bb46a8038f7e8edf1d3e39396300612c018eb0962263acd598e8e94350071edcc18031d644d1d9e39f8eb8eef1c7c958eb226a000c75800cf15c3ad6a38001a2b1d600dfd8eb00624c8030eb00612c01913543ad15c73721d6feca180eb54f79d449bc4f169f87584b5401875a2b075803075a2b0eb226411c3e3838eb113075849c5df7bae8d5f19fc3ad69baa8031d6803025c6ff1130eb0971bbd1afc4da353c6771d65a5e12d03ac009612612c3ac44d401875bfb075803075bfb0eb28640a3ad99a15a3f11bdec7a34fc66f3c471d64adc6978ccef0fd68b8eb1131d6786e44c7584d8d320624d6c5adbb2a4cc3ec26c69a32f8935a1e3ac44c7584b0eb22650eb4a583dcf404980312680322600612c758937c61261d65ef380184b00644c75a1263ad5da1d68b31d64cc44677b8e1d6a24c3adf180b455a41f4618dd809a4170ab001308b8c8e8bfeb3fc85b8359ee3564d7e2ef8033830ab1d600c7580322b7aeb356eecd58a2085845842a20181fa42d08b45bf1d7157c80b3060063ad817803081561160156116d25c80d97165ac42c758038bae45b71d7155c02c09842cd5a00099f3269e00099ab02606c09b3cf01b0030130168fbc6acc1a0160268ab47ce0061d602c018758131ab00980b02602c6acacef21611716bd67384d5d1ab267e2ac6ec09a3df01715fd2168f5c99b902602dc1f809a60d00b00980b02602c0988adf159dc1809845c54f6e9ebad71b8359be23cf478e60c262ee0cc184b9c05b831ab3068002d6679d3477e002c019ab001606c05b22f01b00301600c3ac016026356c0fd605e06d3bf90b036acc700606c0181b23b73564d1c0980581344592df00313568058758130061d602c0980b02602cd588b35622cacd7216116dcd7d84bdd1ab475e90b25ae40581367ae0169834458d988b0164b3e27788b00981b489ce02678c9638013400c098ab0132162ac098ab897eb29c93b98311600588b) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_18 : List (List Nat) := rdLv WT 10 48 0x4a49607802004003e5d292581e0080100329791d292581e00801001c96078024580054a496078024580064a4960780200516001c960780200400ba19292581e00801002e872c496078020040062c5292581e00801001d292581e008010001674a4960780201001001d292582c00801001c474a4960b01e0040052dc960b01e008003e59292582c07802000f972582c07802004003e5c960b01e009160019292582c078024580074a49607802004876298960b0010014b6298960b0020040043dca62582c0080100181753ca62582c00801001ca62582c008014380073a4960b001001c46298e90b0010014a63a4960b0010018960b01e004002798e92582c078010009e73a4960b01e00400695cbb3a4960b01e0040073a4960b01e005c0001ca6258020040016d8e92581e0040016d89607802004008c85b78c496078020040016dc96078020001616d896078020100016d89607802010010005b777c96078020040062581e00801229496078020048a00189607802004008cc8974a4960780200400225ca62582c008010008973a4960b01e00400225e802582c07802004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_18 : LevelN true s10_T 6 s10_d_6_18 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 993 2314 0 0x130fd81bcbef5e6b97c0d8131d681b4eff219d56581b908eabcd81bcbe702ac008b000001b02ac06c08b0006c3cd866acb607ebce5f7acb65dfa5b781b4332cb540dab2d72bb02f1d6b99ca1aae4f0030a1800602628600c058032860364006a50c0181b0019430065ed200606c0181b5723800c14300650c0181b55540194340da4018eb40181b006406c018967f2c1e573cad78f5e0657fcadf959f1e9c3ae58790b5e6216bcc21712c04ac731e7c80c58714885acabf8f2e22d21fd8039e43885ae3f956f1e3c0d803356116f1fc098eb95de3cd658f3156b2c1170cc1560008b1e606c7981b8f0e3cd036156045a1e6a42e557c77f123ad53f4f206c75ae3728606ca181b1435a628710c75850c075a54b8fabd8ebe0262ac0131d6204e52fca8f7d4f24fd7998271163acd58026652ba22d717981f776885e3ad0ab7cde3acd1a3ae527ae27302e027291c45be9f926eb2cd58759ab1d6980f22680eb24b3c4bf31c5c02c2580163ac22c0587584b2c322680d6198335612cb0cc18759833561d6b0cc1875a5116c9df931f25fd6cbc95f92af24bd21dd77bc82f1d6924a1a3ad156f8e1ea494302602c0980b03ac02cc18131d602660c058eb30600cd58eb58600c75845c9d75b1e891ef8dd249d77780d595678e0e00d5522439f1788b08588b48594a67c6f754aae22c1d6dcc1565026bed6bf805ab5fe25bc91f896515c458eb0061d68ab445940f2fb44171d688b7c8e3accda3ad56bfc94f78ee4e9c05aa48b88b6e61163acd580b13872868492f924e3ad1117191e31fc5ff7c3ef6bc0eb91df235c0987581300603adcd875a44f803028eb58c6e7b4e22c7588b03ae473c8cf00b30600c3ac0188b2030eb5461d6912e00c3ad3187c4580b3060063ad00688b917e60c00c7584b30600c55a22d0ab08b41561163ec45903915e11603620606c459032630fa3ec1181f656d03ec22d229c3ec06c3ec06c3ec0d8231d611612c0d80180d8030000eb607eb02f0369dfdecb8038c1f17ddf0bbd9703ac0181b00606c1420403ac018937c1e00c75893003ac0030003ac8031260018231d6000c2580302600c8980301600cad803036001801d600cad80312600606d486f006661e40d9ab0369dfc019ab90ceb6e1d88b90eef81e3579a379ab90be7362ad1171a7cec3cd5c8572a3661e4efe5346f475bb0f40dc68f) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_19 : List (List Nat) := rdLv WT 10 48 0x9607802004002782b72581e0090c0009e62581e0080100021279c96078020049e22d89609c1e008010009e72581e060010009e62581e0080400400279c9607802005cc0009e7258df07802004006258df0780200400279c960780200400d61896078020069600189607802006960009e72581e008010009e759d292581e008010009e7298e90780200400279ce9258df078020040072581e00801001c4695d292581e00801001a573a41e00801000c1695ca63a41e00801001a572581e00800279a563a4967181e00801001ce92581e008010016672ec960780200400711cbb2581e00801001d674a4bb2581e00801001cbb2581e70c020040072ece90780200400305ca62ece9078020040072ece92581e004003fdc96078025240154a49607802005c0001ca63a41e008017000072ec96078027000063a4966fc1e00801001ce92581e009490058960b01e00a3f0040072581e00801000168ddc9607802010010023772581e00b0c0040062581e008014f5496078020053d00192925802004007119292581e0040052d89607802000f954a49607802000f962581e00801000f96
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_19 : LevelN true s10_T 6 s10_d_6_19 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 932 2440 0 0x108b295e3ac09cef7202d39680b026c0bc05849c70502094fc85cf4f0a53a797822c29b7290b9e4e405adec758139dbe00c05a00ce5ad2e4d39cb06672c198859a581306604b69638479dae04c0d8c184b336c67dbd9cb17160e581b39606d49af445a72dbdcf1f09644c00c9d9e44c00c899cb43d9935e72c458a0939608b3973c5c22c096dcc12ccdb16701b39602e74b81b0160cc05a12c0d80180d803017267c8580b70602d21622d29b949f3968eb00b707e00c3ac0058130166acbc7f89beff1d81fcce7605e06d3bf90b0265be790b500606c0181b54a4e947d5016e0c05c9979cee22d4a2e525d026016c93c0e580301600304b003013200580333600200c0980330600c0580339600c0d872c019cb00672c006a06c02ca3f8eb70690b11672d9bee88b5dae51dc55875802e4c788b64bf12d767a50f28de30c758058131d602c3ac02c75802c0980b930f395d927c507896badd283943f00b6d7109e717a06c7581b4efe04d718eb986f101ca1b8cda22e4bfb7c749fe50bc75b4775c63ae727c41f527b8101622c85822e6ef80b11602c55a77f00b68ee2ae61ba882f25dd280f38fe613ce1792de93bc9ff80b08b01622cf91c05ce0f92ce4fdc5599b11601681327de22c9dfc09b1b655e22d97799b40981b4efe984e3ad96b88b27cf381d33611666c45a83733693df3660164f5d045a3ad5ff3c95f64bf37bdbdfa4e7279e22c05b2579bce1160ab006008b016001815603604581fdf8000206d757a3acd59439b6e92ae22e6f7c335d4e016bad371c75926f939f30736bc4580b0ab29253d49b7e2935c00587580b1d610166ac422d74f84b499e4ddc0162ad10005c94700606c0180b06602d499e00c60c05803004580b0459987a77f3c8f0eb5d1f221d857bc975d0e60e3e39ab475a40c06c00c75a03600606c7d80d8030eb2ff74efe00c0226bbf3f00eb00606c0181b0003ad133df9b80300b9fc3ac0030003ac803475ae77000612c0181300644c0180b200c0d800600758032c600cb183ad35bd32be60b973780581d65329e607809875809a90b5e6485c4b02a954554c8748b78c0e514aa216c4b579cbc765bba8965e606d65cbef579c607898efcbd2dddc57cb90b5596cecb4740187580980b707e04c0581367ae4efec0dc0d80181b) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_20 : List (List Nat) := rdLv WT 10 48 0x2581e3f401001496078025280154a496078020050e001d4f2581e0090e0018a62581e3f4010018a62581e3f40200400729896078025280162981e0080100138605d4f2981e008010013872581e0080100341625ae50780200400b99c965aae5078020040072981e008e00040062581e008e000400d01c9607802004004dd89607802380010013772596a0780238001001c9607802382e40040072581e008e0004000adc960780200400059c472581e0080400400711c960780200759001c472581e009de0040062581e009de00400711c9607802004007c989607802006e900189607802006e9001c473a4960780277801001d293a496078010014b73a49607802000f964a4e92581e008003e5ce92581e00801000f973a496078024580064a4e92581e00916001ca63a402004007118a63a41e0040052d8a63a41e008010010f7298e90780200400605d4f298e907802004007298e9078020050e001ca625802004007118e92581e0040052d8e92581e008010010f70780200400278c162581e008010009e569ca607802004002798a62581e008010009e72581e008002782b6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_20 : LevelN true s10_T 6 s10_d_6_20 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 980 2554 0 0x2608b026020d38055822c001b02605581b026045800d804c018022c098006055803026045820cf800081b5968eb3563ad733a66f28748bc559026116a02933d23f09a5f0000988b5cce240981b02606d0262ac41f70261c53855acb15604c0da132f950261d60263ac099ab02622d733940dc09ca77116c1ef713e5962ad32b913349e9a470002622d281781394de00c0d80302600c60c098034d2782ac41d70260ab0134c9e68d1bb4c8e80098858099e34001301604d9eb80b34604c0d801804d31b8d18e302637602698bc60cc6c09845813116a3be04e8e797181311604c45d1af79aee1ddc37b85731b04c4e987cc198d8c1a8eb813117467c68cc1a0bc8fa34ee13d44c2e983c6ed00603600cd1b88f330f660e02c098c180d80181b4ddae23dc33a60711660c0980311638c459a3388fa38e404d3061169bb70be22c97dcc1a90264c181334600cd1983475a02d00602d01b00301b00602db5900b645ed02700611630574efe04c059b33365c1b805aa80303600c06c005af5f00328600c05800328600580303640af57000650c0181300660c0180b200c0d803050c0194300181b284380b08b01622c059b300596bf1d602e6b7813a18f425c3ac42e2590b5e642e25af3a24f355d242c5544b52d5eb37fc85c4b9ceef6fd685f885ccaf89696a711739de737b2d79bff147dedfabd3cb4f80b0eb00b1d604c1170cc55acb1570cd65d0b7208b4330022d206d0cc2d2e422c3ce60bc33625968f1d6a0ee1383cbd1c2d0e02d1d600b3060405a3ac2a0ae380712d390130c181204e52fd04f9ffedffd79a59f2cbe22c04c058eb0133295d116bcfd2cb96573b1f889e3ad1160ab7fde8eb949ebcdd2c7964f013948e22e7fbb7f7596bac3acc18eb52c396473068eb01604c07fee5e2e01606c0980005a0063ac0980b044ef00981b01600026801cfef157139d2c7e02c3ac02c7581300b93de21601672d2bf8547c059cb026002ccd80b70602c458016116017279c85a5772a2e3ac02dc180b9d0e42c459cb405813401649df939ee0d11173f9d3f3dbeb90b27c7cf6f4ade957e7af8543dc1cf4702630dc180980b02602c60d71b25f00b93ae88b7faf3f7d2b395070261d602c7581300b14014b72173cdc4584eb71000c0fe73b90b) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_21 : List (List Nat) := rdLv WT 10 48 0x960780263c01002ca72581e008010015062581e0098f00400541c96078be0098f0040072581e0098f006f3001c960780263c010001472581e008010001652dc9607802010010014b72581e00801d700052dc96078026380100189607802638010014b72581e00801001dd62581e00801ce80062581e00801ce80052dca62581e0098e0040074a4a62580200400711ca62581e008003e59292989607802000f972989607802004003e5ca62581e0091600192929896078024580072581e008010010f689c96078020010f051896078020040043c1472581e008190010f62581e008010000e43dc96078020050f03589607818008010010f72581e008040040043dc96078020075b0010f72581e84c020040062581e84c020040043dc960780200400d69896078020071800189607802007180010f72581e008010010f7d5d292581e008010010f72989607a1300801001c96078020040052d8174a4960780200400605c96078020010f6058a62581e7940200400753ca62580200400319ca62581e00801001ac753c96078020040052dd4f2581e00801001f574a54f2581e00801001d4f2581e00add004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_21 : LevelN true s10_T 6 s10_d_6_21 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 683 2645 0 0x153fc059b0f54df1568cd983416a73b3e726ccd8380301b1987ba2702666da0780b18301b003036b40f67ee02c018ab340fa9ee35ee02d67de6cc558c1a80b35de60d15698301666c0199b30680302680347581b00301b006026cf3da03ea00c558e315612c80b3769a309604d30474efe02d678e026aa00c0d80303638c8139ace06c04c0030bd803000980328600c0d90000330600c098032f600c05900606c0182f600cbd800c0d809b359e833ca9f01615604c558133760134dae3ac09cd6f0174f9e9db875950fe6afa485af3216bcc8582aaa6cf52f3a54e42d79d2ef465769ef885b329d79a6c71574bbe973b9e7a54f195e11bae2fd35f8130eb0263ac0980b14f5c82ad6588b59622c2cb000ab481b135b8ab4b2c2ac3cd981eb2d79a6af2166a5c0980b2162acb5a04c80b501700d47a9a78a61e2840181fd2ef2162acd4380ba65e04d25ad026605e02c8003507242e2d8030268031e316b10b0161d60363063accf7e98b80b276e3dc5ae2d82d606cb581b455a5ac2580182580180d80180d80310b1565ad02602d9eb8030eb0130166ac027149e0d7ab03f99aec0bc0da77f21602cb3bf216a00c0d8030369a77a5de2ad016026e6bc0030b5803000980301640193b0000330600c09900602c0196b00606c0182d600cb5800c0d80990b02602c858ab2d6d29f455af31160130eb0263ac0980b009d2d7735f085dc57af34d2f415e54ba68f08b026a56e81b676e9a1c7581b4efe1d730bd413d2a3c4d3790260ab2162ae94781315604c45a77f1d8f813885e22e617d047950e99fcd338ab026e6de94b855d2c7983f40fe53fa6774058558131567cde04c71c1bf11602680b675e2ac05a77f0ab740e4ed0164efe2ac61bf1f983e3adcf399d3a2acd18ab519e4ed) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_22 : List (List Nat) := rdLv WT 10 3 0x2581e00801001f062581e6680200400b2dc96078be66802004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6_22 : LevelN true s10_T 6 s10_d_6_22 := levelStep_fast (nl := 2727) (nx := s10_x_5) (rdH 232 8 12 53 2725 0 0x402c42c02ce5a1b2701672c02c12c02c0184b026383f000b33602c0d8018363e02db58cd8d98059b17) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6 : List (List Nat) := (s10_d_6_0 ++ s10_d_6_1 ++ s10_d_6_2 ++ s10_d_6_3 ++ s10_d_6_4 ++ s10_d_6_5 ++ s10_d_6_6 ++ s10_d_6_7 ++ s10_d_6_8 ++ s10_d_6_9 ++ s10_d_6_10 ++ s10_d_6_11 ++ s10_d_6_12 ++ s10_d_6_13 ++ s10_d_6_14 ++ s10_d_6_15 ++ s10_d_6_16 ++ s10_d_6_17 ++ s10_d_6_18 ++ s10_d_6_19 ++ s10_d_6_20 ++ s10_d_6_21 ++ s10_d_6_22)
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_6_0 s10_l_6_1) s10_l_6_2) s10_l_6_3) s10_l_6_4) s10_l_6_5) s10_l_6_6) s10_l_6_7) s10_l_6_8) s10_l_6_9) s10_l_6_10) s10_l_6_11) s10_l_6_12) s10_l_6_13) s10_l_6_14) s10_l_6_15) s10_l_6_16) s10_l_6_17) s10_l_6_18) s10_l_6_19) s10_l_6_20) s10_l_6_21) s10_l_6_22)
def s10_x_6 := toC16 s10_d_6
set_option maxHeartbeats 0 in
theorem s10_n_6 : 1059 = s10_d_6.length := by decide +kernel
def s10_d_7_0 : List (List Nat) := rdLv WT 10 48 0x3a4960781a0040062582c0781a0040062581e0680200400555c960781a008004198d12581e068020018d12581e068020040072581e068020008e62581c0781a0080062581c0781a00801001c960781a0040004d89609c1e008014919f125827078020058a62582700801525827078020053863a49609c1e0080162581e008010e14961bc270780200589609c1e0080155589609c1e008014198d1258270780200589609c1e008016dd89609c1e00801b618960a0270780200589609c020048e52582707802004136258270781a0080162581e06002004c1629896078180080162581e060020051c62581e06002004c7655896078180080162581e060930080162581e008010d949607818008010d98961bc1e0080152586f078180080163a49607818005496078180080155589607818008014198d12581e0600200589607818008016dd89607818008012398960701e0600200589607818008010318960781800801ac98960785a06002005896078180080102d8960781a060015
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7_0 : LevelN true s10_T 7 s10_d_7_0 := levelStep_fast (nl := 1059) (nx := s10_x_6) (rdH 232 8 11 3868 0 0 0x22d4687aecd336ecd4cd9833361166978c184598333611669798308b87694a284599b325cc8f0c272f9c22dd9979e2dbcb4f11640622c00039bc93336174c45924c45a947585cd8ab0a5116156116e6c898eb08b0ab1167362ac32fcc87183e5ef88b0eb08b7363ac22c5e3b9b1167362ac4583ac458000bea458eb0e6c998ab2bd88b24588b33680304599b04581311681319b2022ccd845968e00b03602c0d99b1c9c01983006004f11666c15666d15608b30622c01afb11666c0222ccd88b5f622c066c8ab3060020280808b0038f83798002388bde6116bec080000116a2e9d74699b746a66cc199b0965f630611660ccd845afb306116f0d288b57d84b17d84b040859bafb11600071790666c28d88b000fd7dc835f622c45b38ab5183022cbec08b30608b5f608b1564a0111680d866c045ba3167e059b88b036bec4581b90606e4181b90638788b03746c006e22c48311639b156108b1560021160b9b008b36581b01bfdcdecb26606c0002f117b2c0845aa30008b096006ca515617362ac2944585584b2a32262ac4582ac22d518ab08b0aa311615612ca8c5584587363ac15622c08f62ac39b2662ac9a622c00275471ed5188b33642ad08b3464458558116a8c5588b02ac1162ac08b42ac1160120558011600ab0371ec15622c0dcd3000f88b11ec05581160100ab045800d815600360100ab01b22622c00036226000060c018289c0898130c18030107e1130261f1c78f4b60899830078cc899830263ac260c7580315613062ac01889803060c089860c089e330226a3ac5178031d690c01a4329fc018287c044d45588970062ad137e4af8030447820dc1130f7e3c3a43089983226c6622660c44f19889a515956e60d1594ee53798328fc89ad316bca172268fceaa4f389b7251c93f306233c8872261edc77f456009838c603063ac60c041600c0eb02626bc30600cbd80197b105e46302620b07580322630640191300644c558318cc181315600d058c18ab098315600c1d6a44ca1945e91328660ca1a60d0ac5590ac558150ac01830004df281c82c7588561d6a4767455a269c99f247c907306231c877286209c8563ac0e6e82c7584898eb1058eb009df265c91723fc40f844c75882c758044c20b0113306480330600d08898031d60489803e4681130a0b00601131d622601d6263c90f006a2ac3a7803156845f885f0205c2263ac0e5e82c7580260e298030600d2d6121c0196b2298133062ac3062ac0196b003156203c8a604dbd872705580322630640191300644c558314cc181315600c7584c18eb006eec30654d3061156098328934a9843f449815660c0042b8201c001c7c2addd8559130807e7015644c1563ac2002ad48993b225d2264ecc193b4c1a9dd8ab1dd9137762ac0a7760c1a8eb4663b3a3ad1998346698349db030dfd2763bb156060c2acc185593b22dc427908e2ac3ff87f70eec55a331ebc38b8e1e2ac000130600d2460d3c01893055813030600005598315600c44c1415600c898102ac01a0b1d60a00ab000c22ac01806c018934018444c022ac0191300002acc1842ac0191315600e6582ac758402acc19200cc180311320062ac0913007b0d022600d1da00d475874f0063ad1d840898ab0068ab5006044c55807cf0898ab4761c1c55a489a449a44c177a24d4a06c44c0d8f9e44c1e9c37f8932940d88981b489812606c44c0da4a5842ac0360082c758040202ac0d8758055983082ac89840015682c055a49985cd8ab8e6ccc999835126a60c49913266893522624c55973624c73644c5589315610005f482c7587363ac14a2ac9991565cd89339b15624c03ac2ac758559831d61831d6000c3d30063ac051f306d8c0581d602c00fbcc18031e98eb087c00c0f70063b6307580358630612c60c80309600d0184b05b198301612c0188b098311600c1d6060c3acc1875a915fd096867f195cc180b5e15dde98eb2c30962c30960145c50f01618eb044d4854e88b44a708ce1f387be60c052ef4c75842e0e382ee077802fd618eb030612c60c0184b00317bc258ade00c2583060d4c0580c1803061e147c1309600612c011ed4c09600c7584c18eb006a4cc1803b86d4cc180b116130622c00e11a30600159c0141c4ff0004b127c22f875e1d3803060e143c2300a38008704b52612c018eb08012c01913012c01a0302588b0804b006a3ac2bf8031d700c01c0340c180309600cc184b003179c258abe00c258c1852612ee1829309630612d445816700622d08ae1cf80305fe13fc03083c25813f00612c00fea4c258018300aae09660c258037a63ac140258027b9830002580340609602e35825801cb9830060bdc2777b60212c4592000ee12c058f4c75813bc0ccc125c44f0e3c35f012bbd31d6006f666484b0a9ef4c44c25c6b1212c7a63ad0812c0a9ef4c009ce0004b123c4470e1c3570127bd31d6037e04dc0019c12cc18409682c0002588b0812d5420a9e7a604df4163ac2260243887e1bf869eaa0bbc7a63ac00be82c75983240198300617a600c09692401817a60963ac12c09ae82c0182260eb08984b086e1bb8035116053c0188b41738f4c75840e12c1b7025e00c0e7096005741612c40697f69837f6a30644d70e35dc3306b70d30655886a814ea10bc4270d9c3473060b7c2477f60ff835e09381be10860c5401c5b060c1b980b060c45860c458038b608fc4583ee00622db98027811600c7584c18eb00612c60c80309600d0184b05b998301612c01afb0c18b345306551660a008b060c0011b8011700047022d7d8458eb0822c258411680c080022d475beb0a9d1d6fad306fad4c1a9059d096954c1955e597da035f612c053a5f612c105f622c018308b306116fac2d7045e11381ef069c087820e22c003f5f601b845860c054018b304c1804580b0060c00011602cc188b006f4c7582822c01a12c144580309600d01810022c15412f4c7584008b0360422c758000017811660c208b54611612c208b40604008b306a2cd4c18b30bd31d6116554599053d0962cc90f4c75845462cc258a8c0758226a511603ac22c7580f380ff1160013aa3007c22d306c20408004b488b83644584b11600005c0078259830812de98eb050009644c025a03025a7304b0062cd0003425a00c2584022c0d81008b09600045a60c1411600de98eb050458034e622c01c73008b006fcd00660c900660c018eb2a00c75bf32400684b40184b08b006104e612f51a4e71cd3984b00688b5006fcc88b009622c0184b11612d39845c7311612d22cc0204012c0d80045804b0000708b04b30610258eb08025a0300971ac008b4be35288b7c6445aa955d588b2268e71aca5116f8d288b203288b8e688b) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_1 : List (List Nat) := rdLv WT 10 48 0xe92581e008010008e72582c008010008e62581e0080100155239c96078020008e4198d12581e008002398d12581e008010008e725b510780200400239c9607802004006058c82581e008010018c82581e008010008e72581e240020040062581c078020040058dc96078020040059d94f2581e0080100194f2581c0780200400729896070020040062581c07802004004e1ce92581c078020040072581e00801000246258340701e00801001c960701e008010015572581c07802001066344960701e008006344960701e00801001c960700200400239896078020040004cc1729896078020040004dc9607802004005541372581e0080004d066344960780200013634496078020040004dc9607802000132398960701e0080004d89607b5d008010001372581e00801001a563c496078020040063c496078020040004dc96078020040022589623c1e008010018960781a00801000c17298960781a00801001c960781a008010015b72581e00801000c562ec96078020040062ec960781a00801001c9607802004000c18960d01e008010018960d01e06802004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7_1 : LevelN true s10_T 7 s10_d_7_1 := levelStep_fast (nl := 1059) (nx := s10_x_6) (rdH 232 8 11 3674 433 0 0x8b8562ae158ab42b0dd822c533e1580bd740a5388b1d602f3c22f7181bdc606c209e15ee302df117b8d0160a0fa22c0d80b03602c28ce08b54622d018505c04584b60309691d6108b1560527c22c758002f1c08b000bbd6db1d6000517c22d018eb000001160ab08b01b37606c09808b080f15606c22c02ac08b77606cdd803600c0366ec0ab022c05809983003306eecdd80ab00022c01b0201c55806c08b01b3060055804580036eec1560008b0001b226001b7762aceec5581dd8ab517ae88b37644585dd88b369837606c07ff776005afb4c0db14d3066ec06ddd98301b7768978ab204e503c4581b154c0d800ab008b0dd80225e2ac045801b07f715606c22c01b8a681b30601b77605581160036002ac022c0366ec00dbbb37603604c04580360fde2ac0d845806cdd806ddd9bb0ab022c058099830030156000000045800d80fce2ac036045800dbbb0558022c00000d9dd8ab1dd8ab03bb156a283e8459bb222c2eec4598337606c7760366ec06ddd80dbbb1127156215e2efc459450360dd81b01f7ddda4ec0d88b4167a00d800ab008b006ceec00dbbb0ab011600d83eb8ab03611660c3760224e2ac08b000d8e6c559830822c55822d51808458736008000045890361cd93303611606c800afc88b006c0ab3462ac01868c15647fc058d1802acbb700660c0182acd1856e156eec559a3475c559a311668d116eec55834606c05592cf293ba4de68c00005d7855868ca98156282af4a98156eec002ac25840015606c2015683bb156a4e07425a52673463bb156c534d18ab776050a7174e5b38ab50364ed40d83464ec3bb14153a4ec5593b415660c346022ae896f855a481c45947dc55c5342addd802acb9f9f606e7d81b1564ee7d82ae7d853e0ab30668c2ad2df1830ab30668c2ad2df30615695569639a355692fa4ae68d237156b6cdef47bca2855a3be68d1c7232e8c7a28e89f8ab113156aad09f172e5af8ab279834644c3258ab014b84f315600d34638cd1983006134718c22cd188b34654602d5180b46fcd188b34622c02622c0988b2a300660c019834632a308b0ab34660cd1803534615600c2ac6319a3156a8cd18558a068c0d845a02d2381d481c5580b15602d461a60c058c38562ae158ab1615845868c2a3406a8c059a9e8f3aa30168568ab45bfa5ab91b746bc8b788b07588b1d622c2dbd51969f38c0dce303776c25ddb096856048ea8e71842ac54622c008b3800055a4a5805582a31160559830800559518005581b082aca68d22ac22c2ad008b54680ab116055a2be1d6015622ca8e7581b9d606c559339d60ab2a30060ab3462ac0184d1815602ccc70559a3002acb4700660c0182acd1847e02acc18ab006eec559a3008ab3462ac459a3445bbb1560d181b3060080ab4d194458327c02ac06fb00ab0046fbec0dbbb0000400559833462aceec60c2acc19a30ab77660c2ad7762ac7762ac0a112f7762ad45bfaaccd1ab34d1a2ad89987e8ab1dd8ab26d83464ec2918ab0eec0117cdb2761563060559dd815660c156eec28028ab116ae22c558bff1161a300225e2ac0dbbb15606d598b3f15736c0dcdb0362ac0dd23055822726d80ab0022c082ac022c0001b022c0080d91300002acd98ab36310df3660ab01602acd8cc1803107f36602ac0999b15601660c00c0ab36622cd8c45822ac0d981b05598315600d1566cc05586cc156b0c45ac31161618214e821ae8678427c2ac7582af5d81bd7606c1edc55ebb2c34098202e8ab03604c0d98302620ee8378ab02644c201e15604d6182ac89b3d82ac0366cc15602c05584580558116bec0d9b3006c018d9815611606c02cc18019835f66cc05580045803605580d811603660c0015608b0006d7d805580d84b00000d98300a429d1569b328ab5f612cbec25805f622c000f5facc0d82fb036b734c19b3036becc18813900715606d7d966e22c54b036002ac08b0d9801560b37116003615611600db7340d983036bec0ab08b001b01560011600d80f4e2ac03604580d8419c1560045801015612c00003644c02040558a8c458ab09600559aac0d8005582a3036105f00055aa30000ab008b00d9b30558036becd980d80b003615600d845806cd980558135f66cc22c0d80598300301560458001560000d8156036045800dafb005581160003602880ba1569b328ab2fb0962fb096005f622cc19b30362fb01b366036bec245581b5f6165e22ca281b1b30363660362ad0f3e81b05f600d800ab008b006cbec00dafb05588b0003615611660c366002ac59788b001b015600458400001b02ac06c08b001b306102ac11600006cc184040558a8c4585584b2a315612c15181000002ac459206c2ac0d9045581b01560a8c0d815666c5599b15660c01877f99b39bc04ce6c0986b799b6c673615618be66cc0f39b0058ab0162ace6c0198300660c031db199b0ab58666c22ccd98333600d4cd84580308b16c666c1162819b03615619b15666c55a04d2381d369c4581311660c7bb9ebe7779dce73381322604c37bdcd9b3e04d6188b58622cd0f56188b0d67357d61867fb9b5861569174e96ce22cccf329cc57313cc070b977365af83ac558eb15726c0dc9b0360efee6e4de4322790c89805fac393666d04599b0458131166cb81319b19ee022ccd85c7804599b1ddc0198300600b711666c22c5599b455afb11666ccaf11666d7d88b014cd800cef0005c3804582876f4cd8015e4022d7d8458ab08000022c0d84022d49c0e8ab52a66d0019cebec45adcd336116bec4bd716fe5ab808b503666d40d8143b3a66c00a72bec22ccda08b46d38ab530619b011b1e2fdd0d2f19be116dcd022d7d85bb8045cab0372ac0dcab1d7c4599b956009f1172ac7362ac1aae000c4700022d24cc073f7369331560011660c208b546000011606c208b2aa60d0b9b15608b06a7aa31160ab0758cc7327c61f97fe22c1d62ac458558045a499a81b266a06c9987364cc5582a308b26688b299b736891160558022cd470ab11673608b30dc3ac08b546008b94606e5181b39b1164ce518025c45ca3) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_2 : List (List Nat) := rdLv WT 10 48 0xbb3a496078020040072581e008017000063a49607802005c0001c960b01e008010023372581e008010023764a496078020040064a4960b01e00801001ca62582c008010018e92582c07801001896078020040016d8960b01e00801000897258340b01e00801001c9607802004830018961bc2c078020058a607802004005558960b01e0080100155725907078020040062581e66c02004006298960780200400419c1e00801001384198e907802004004198e92581e008010010672582c0780200400419c1e00801001554198964141e00801001896079a30080100189607802004003198d12581e00801000c6753cd12581e00801001cd107802004003058a63441e008010018a634496078020040072581e00801000ff63449607802004003fdcbb34496078020040073a4d12581e00801001cd12582c078020040073441e00801001066344960780200400419ce907802005b70018960b01e008016dc0073441e008016dc006258fa008010014963e81e0080100189607a430040052581e90c020040062581e00a6e00549607802004004e08e7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7_2 : LevelN true s10_T 7 s10_d_7_2 := levelStep_fast (nl := 1059) (nx := s10_x_6) (rdH 232 8 11 3778 671 0 0x116927f1d6aaab2babec33617db70e1dae02cecf116e7780b045a9ee91fafb34bef184bbc612ef199bbc666ef1949e096ebeef182ac0058058dc1560004580b30603602d018015603602c25806c059831160003602c0ab01b022c003602c898401b002c55a201b7f01606c0581b40581160170cc1a4e116dcc01612c01622c02c75901680c02c60c08b00b03772c05dcb291c12bc05dcb01660c0584b405dcb0160eb3563ac0186ac02c6ac0364ed7b94df0eb347c019831d660da9f1d600c01d6b0c759ab5863acd5c2b1d66ac45906ac2580001d6655d5f735600d170eb0d5963000759258d61800007581b083ac8981b050075a8566ac75ac31d682c301d6aa4e07540da653d5ef35642b1d60d0f5863ad40d94350360d594310aca18eb058649430eb3061ab00eb6c6875ac30eb8c6875c2b00eb54b03a88b363ed7794d70eb341ed184bb4612c8eb286d4b8ebb46007598335612cb0c60c3acc19ab0eb58660c3ad58612c58612c0dd7b74e5863ac44c75a5116b46e651d5d7573cd5b6ee6c5cdef6b9c75833fd618eb2cd835644c05af6a3d98c758586166c8983acc19ab1568563061d660cd5875c2b3061d6c2b15642b1560542b1d64063ad5339d4c9fb26eadfab1e6adb6f361e6a7b5be3aca6790ac75964c1ab286026fb4febd63ac42b0b2650c2040759a2f689cadbab0e22c3ac458003ad256c001d644595b511660c20075a030001d6a8c3ac8981b05048eb156822d0558116ad78758008b1d606c7581b695c75dbb0361561166ac88b5463ac45aa315622dcd84587584b5bb1581cd5a475845875a116075a1560192f569c07588b0eb08b0eb73762c25d8b096475933693c75d8b01d605581160d0f800ab0045806cc18400ab00d84b006c8988b0000d81560360458000d913080d855420eb113021d6ccd0043ac44c001a17649d59f55dd5448298e00cd70eb1830137068130d1bc530130ab40d8138a623be2ac09b83199e2ac30604c09e78a60094e060c055800ceb983026eec0c181300635600c4d5c5300b1ab00980b02602cd588b35622d21681b331d21608b6e665f8033066acc1890e8033068a66e61161d66acc19ab006cdfa6ac3ac018758cf7c533560eb19af6e66ac75afb06ac2580000306409966fd09604c314c09818302714c09855bbb40da2988eb88cb71560030606c098139f14c011fc00801830162ad405a8ab01660c016e602c0c188b0c1891cf116dcc05845afb40d9b9865788b016009c70060c0d80b011bdb980c188b1560c182ad329e22cc1b2ce2ad94740982ac0d81303604c08e382acca70c181b09b715608ce30644c0982ac0d9dd8ab03604c0dbbb3062ac898645c2ac3acc6f8ab03062ac0237e0045826bc60c08b00060c45818308b00c18643c008b0060c22d230cc18193f10011b700c97022c0134fc2c198085e22c0e1611640600320e000008b4ca78ab30630d0306022d937405822c0d80b03660c05808d7864784580183267c109c45860d0180b04581b2fb11606c0581b30622c7598ff11680c319e11602c029831568288b055822cd580327d04582ac190e117c0c0df0303621fbc0c0d855845b81afb1161d60c6ba22c3ac0d8eb1160ab0458eb0c63808b096b6600022c02ac06c08b01b002ac022c0d9830036055800d8055bcc181b183055bbb0101569a3288b0ab096635c000000031fc2ac34606c2ac0d90015622d083e81b02accd915660c116bec1162ac202040011a7000022c33606c55a25fd03611606c80103c804585ebddd8acce6ec2bceeec559bb156eec55bbb1157143dc63b982e2ac3764ec09577768a101d2762ac9da02aceecc189d7bbb2b17aa12d0ab3066eceec2ac0d93b550364ec2ac275ec0382fbebd396ef56af5ddabbe1bb1566ec5588cfbbb453d0ef31beb593bad64ec253ddd81ffab5802ac1ddb00e589d11606c60cdd877606d5ac0d80156c0393af40776960f116b6fab4fabcbabc7868c559a315677687398cf50c0dd4303750c9dd432767760fdd50ddd8ab3bb0ab5dfd6cf1dfeb47b6b1dd8ab0c18776156dad0df18be6078ab060c3bb007de018302addd80c181b000c18156eec44ceecc18bbb1563bb0ab4b1b5dbd6c71ddeb43ae30aebbbb2855bbb42ac30608cbbbb451c2ad8da1ae315cc0715653b30665330604a3bbb003e7029d805581b1dd913026eec156306577604ddd91377604c3062ac60c55a57bc45aece3b9c75983636b2f983776ae7a04d036eed02606c0c18ab30604c5588c7bbb44fd0cf313c00183093f77607be30695366165705f622cd9845afb152fc8c3a26e22d7d85fb8458289374d982fb08b366808b2fb3066ccac5ea8ab476fafb08b3066ccbec22c0d9b3550366cc116aaa0edf59fc5f6b2786cc459b3116a5ba2fe185ebecbefac66ceb19b3ac649797dab1811606d7d9832c4e8ab5f6b3f81b18336617d81b5630360022d2c1e2ad55567f1dbe817dab8eb23ab1f866c4599b116a57a2ee5f74cc0dd330374cccdd333374cc927036f5f6533011606c5f680c05afb011695ef15692671d64c1957d80b5f680d7d80b30617dab7e80b40dafb40581b00588b01622d4a745bc309d7d97ce0060c91f03675f618308b548e07523aca60d5dd8eb7763addd8eb15dd8bec75afb1d6673abec75afb415622c5588b0d588b35622d409d187e97fe06d49f77622ddd88b0c1f5f65efd8309760c25d2b3074ac0d86fed2b0367765f6b060558004598300ab008b001b02ac06c08b000d860c000000156008b018300ab08b0006c2ac22c06c15604581b306003602c61a02cc18158f000011602db980aafaa7e11602d018008b00120e30601a388b3060008b01600c6ac018d580589ab11601301604c0586ac45a3cc0022cd588b0eb0547d1161d600c75854dc5588b0eb0a8b808b00606cd581b0d3d00606c2ac11644c543c6ac0558004598300050154f15600000d8156036045800004c188b15644581306055811606c0200cfc000000130604c55813096547c0ab02622c8ab11604c0c18000002ac30604c558132262ac0d88f7156018315606c4738ab0019b8001831162ac88b0306055811606c011be0400030611602c558422c05818308b0162ac211602c0306000004581b016008d730606c4580b22622c0d8327116018311606c18b88b0000c188b1564458023dc01938060c0ab022c00da318459bb008b37622c09808b082f8c66ec08b1568c62ac459bb044581bb03600c1166ec11668c08b01602660c00c60c01822c0da6ec08b) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_3 : List (List Nat) := rdLv WT 10 25 0x960799a00801001896078020075f0018960780263c01001896078020040052d8a62581e008010014b74a4a62581e00801001c96078020040043d8a62581e008010010f7298960780200400605d4f29896078020040072581e0080143800629896078020050e001ca607802004004e1896b941e00801001896078020075e001896078023800100189607802004007118e92581e00801001c474a4e92581e00801001ce907802004003058a63a41e008010018a63a496078020040072581e008010009e63a4960780200400279ce92581e00801001a57
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7_3 : LevelN true s10_T 7 s10_d_7_3 := levelStep_fast (nl := 1059) (nx := s10_x_6) (rdH 232 8 11 2029 937 0 0x30602c55842b09602c0c180b10ac7580b018301642b1d680b27efa06c0583f3db180b0c180b10ac018303602c06ef6c6018302ac0022cc18002ac022c06c0306002ac008b0001b02ac06c08b0000001831dd8ab0060c5583bb0ab2a7efa12d03062ac3bb1447c7e39f7e2ac03061dd806e70000c18ab004c3c6eb0c0988c63ac665d79f0264630262c31d61f302623197b0260b0c92f612c098ab02644c0998302612c0998302660c098ab1c9f58606d3edc09a81b02606cbda04d40d8001358604c75b93e04d618799c09ac31bdf026b0cfe7bf3e2fae4bfc0997bd360aef027a6cb0c25804c55804cc1804cc180982c30262ac813226d3604c03ac78fd8561ab1d66ac758e4f81300586a8f9f5156fefbf8efc7beded23af9f0ad2f75867cbe732279cc89e732879cca18573c2bce658605e2f026453013663c55af2ebc7813114c51f1e8ab0f1813114c50d6e96b1565ad02ac0991302660c0981b02660c099830262ac0984b4fb7026a12c09bbb4ddd36f0365ad026a06c0051e5f37aefdf8131569bb936f0be397bf12ef0269739798132d7a4c15be04da4c6af01560133060133060132260263ac81377604c89b498130ab0dd82ad222df47795c55b79e813000ab3e1f4181bd0606c2b5c55b418d4e7762aceecc8b8558eb22ac04c89b41802ac5ebd7761a315668c55a3e7c75aabe7ef27bbb6f1c4ddc09a6de2adf670262ada3f3bb4b7d10f3dff2d913cb644f2d93bcb64ec2b3dddb2d8d3e0098004580bc380156045801b30601b02622602ac03604cc18ab00d81340604458000d81302b1c5580d813022c003604c898401b000131168f239bbf02606c0981b4098ab17b702612d70ab5962ae29809983013113009913013183009ac31d6282ac04c0de3b055f81363b1a5c0991302644d0278ec30602612cb0c2582c31d6026511604c258f18c098b0c75860c098156f18c60c09858603061d604c5580c181358607c7c0000003062c302612c58612c1618eb026183204ca57e81b02612af8c604c5863ac0060c0d81302a9e318c18130b0c060c0ab0022cc1800ab008b01b03060055801160003605580d811600001018305f6022c0306552bf455a12c17d8458c188b0c18aa0e4a9d29f11617d84580054f8c185f60001831161e3f85602c03631d632deb3780b2158eb06c3b630161d30162159431d60d8c92862ac0584b01680c059831ca785612c0598301660c0584b01606d4a5c05a81b01606ca1a02d40d802e1580b1d6e5380b8561e6f0170ac002c6ede158ebbba7e661c35fc05943c5602d0ac14bc05e2b15600b09600b306016b0c02cc1802d0180588b202c25b1580b003ac729c0582159e3756186ac759ab1d6856a927f5116ec7badee97b9fecbfab2eb0cd77bf612efd84bbf650efd94342b05275877ec058ab42b15602c60c0588563acf139d673bfdd1f01642b1d60d6f6c602c30602c42b3063ac051f6c601830eb016b0c60c2580c180b11600c180b0eb09658622680d6198318562ac8561d6ac30962c30eb0c18375f0ad61875a5116bc2eec3babe777ba2ee7b8497e158eb06b3ac31d65f330666b306053bc2bbe650c7580a2eb0c17ccc180eb0162c322604c0581d6202e1581358644c058130c18eb30602c75a04d6180b58680c0980b03063acc18131d6374f0ad61a499c45bc1e3b9c559967597cc1c2b495d619abe000c18537c2b3060a1eb0cc1a5405806e7db9805b2be2c8eb1f8a493d1161b988b0160a299d396026796e611672d04580b09602c80db980b30602c55a94b80b515602c0d80b30602cc180b09602d7d9dae76781b39680b50360a201b97755c0588b3b5c767997701622c02d12c34fc69b80b39788c05e23297c131c05e23022c02c80c0163ac805983005a0300b5f602c25b1180b08b48ab50d98116dc7a02c0124708bc1606f0581bc1652b825f88bc165f622cbec458eb2633c22c02c25b0588b) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7 : List (List Nat) := (s10_d_7_0 ++ s10_d_7_1 ++ s10_d_7_2 ++ s10_d_7_3)
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := (LevelN_append (LevelN_append (LevelN_append s10_l_7_0 s10_l_7_1) s10_l_7_2) s10_l_7_3)
def s10_x_7 := toC16 s10_d_7
set_option maxHeartbeats 0 in
theorem s10_n_7 : 169 = s10_d_7.length := by decide +kernel
def s10_d_8 : List (List Nat) := rdLv WT 10 15 0x2581e00801000c1629896078020040062581e008010013863a496078020040062582c078020040062581e008010015562581e0080100106634496078020040062581e008016dc0062581e008010008e62581c078020040062581e008010001362581e06802004006258270780200549607818008015
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelN true s10_T 8 s10_d_8 := levelStep_fast (nl := 169) (nx := s10_x_7) (rdH 232 8 8 1195 0 0 0xc19130095e3063932261cb8c18e4c8991b9c76c60c18726015e03061c98c1a0308420060c0898183113306226a80d61c57501ac39ce60d61ca793e60c44772644d563aa5d581e7dee3dc39830a1dc991322f37eb0d8cc8998cc0c1913023ee4c014e18cc118320318301019f3830660e9fe318406008b8c184060060c898430680c4200183101a91385715d2270ad3070ad40c18021f901a9ef4d3aa7bef5db3b473065fe9de1582fe406b8644cb8644c0087dc3306017d0182e18c1a8eb53063ac2e4c7580a031d6089820340779ed7d9fa3ae98f51d65ee3931d60bba031d615cc75c6bae644c1bd5732263ac3932263ac2030ae644c2030714cb733c703065de97e2991396f6e6007b802b8018322610c1a030860e8980060c55a4c194458ab222c9abb4f3062e725715621f16711606c00ef004f06eb01ba26d5da79132c722ac8981b4063de445a0303630606c898dd606c899abeeb69ea44ddda97489bbb4c1bbb5306a80d7d9a7501afb306bed306eecafb0299b9832df5ae93d23bbb21741e57cabafb5132265132260039c011c0a26009831162ac88b0260c15604581b0c1b932260a60c559130364060a183037bac0037c00fc030606e358460c0d9130363931569116172622d4a06ce4c8fc559131038a788b0366c3036031dc9800df61801b306a06d4c181b7268fc55a031d7222d0181b044c6c303644c0d9835156a60c558447ee4c55a551a2ad01aa331ea0315639329455811c98ab5467fc51c9f8ab09962ac89932c898ab0e4c00bc265922ac0406528915606c137203036005fea3036080c00d9835036a60c0d913245591303626e20303644c6a303644c0da5cd9835116a60c4591373688b522622c20426e80ca5116e6d288b02203116005b91cc45913239913116001d01823988b49130b932271adc99134a0b489a0b0de9131c9954a44c8e4c899505a4aa557a6102038d6406aa57a6aa1203) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
def s10_x_8 := toC16 s10_d_8
set_option maxHeartbeats 0 in
theorem s10_n_8 : 15 = s10_d_8.length := by decide +kernel
def s10_d_9 : List (List Nat) := rdLv WT 10 1 0x9607802004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_9 : LevelN true s10_T 9 s10_d_9 := levelStep_fast (nl := 15) (nx := s10_x_8) (rdH 232 8 4 44 0 0 0x97269406e4d01a552b932a030081046b) s10_cfg s10_l_8 s10_n_8 rfl (by decide +kernel)
def s10_x_9 := toC16 s10_d_9
set_option maxHeartbeats 0 in
theorem s10_n_9 : 1 = s10_d_9.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 10 := lowSearch s10_B s10_l_9 (by decide +kernel)

def stop_T : Nat := 1229782865755189350
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (1085102592571150095,10,[4,5,3,0,1],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
def stop_Z : List SliceD := [(1085102592571150095,10,[4,5,3,0,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(0,0,3)]),(0,[(0,0,4)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(0,[(0,1,4)]),(0,[(0,2,3)]),(0,[(0,2,4)]),(0,[(0,3,4)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(1,0,3)]),(0,[(1,0,4)]),(0,[(1,1,2)]),(0,[(1,1,3)]),(0,[(1,1,4)]),(0,[(1,2,3)]),(0,[(1,2,4)]),(0,[(1,3,4)]),(0,[(2,0,1)]),(0,[(2,0,2)]),(0,[(2,0,3)]),(0,[(2,0,4)]),(0,[(2,1,0)]),(0,[(2,1,2)]),(0,[(2,1,3)]),(0,[(2,1,4)]),(0,[(2,2,0)]),(0,[(2,2,1)]),(0,[(2,2,3)]),(0,[(2,2,4)]),(0,[(2,3,0)]),(0,[(2,3,1)]),(0,[(2,3,2)]),(0,[(2,3,4)]),(0,[(2,4,0)]),(0,[(2,4,1)]),(0,[(2,4,2)]),(0,[(2,4,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,5,6,12,13,16,17,20,21,28,29,40,44,48,52,56,60],[0,3,4,7,8,9,10,11,14,15,18,19,22,23,24,25,26,27,30,31,32,33,34,35,36,37,38,39,41,42,43,45,46,47,49,50,51,53,54,55,57,58,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 41 41 70368744177663 18 46 (ofL [70368744177665,4294967296,262144,1125899906842640,68719476736,4194304,18014398509482240,1099511627776,67108864,288230376151715840,17592186044416,1073741824,65536,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_d_10 : List (List Nat) := rdLv WT 10 1 0xd809607802004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (rdH 41 6 1 70 0 0 0x196ab2d82da6f33d8acb3758c61300000371ccd163b61cace62381ced364b000db713418ccbb858d61b7dc6d2643003a1c8d4653) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1229782865755189350
def wit : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 17]⟩], 18⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 9) (p2 := 13) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127038__k13

theorem PEqualNP.Outside.V_meta_127038__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782865755189350 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782865755189350 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127038__k13.upper, PEqualNP.Outside.V_meta_127038__k13.lower⟩
