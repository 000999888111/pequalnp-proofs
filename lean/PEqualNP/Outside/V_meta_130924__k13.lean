import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130924__k13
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

def w0 : Nat := 18374966859414961920
def w1 : Nat := 18446462603027742720
def w2 : Nat := 12297829382473034410
def w3 : Nat := 17361641481138401520
def w4 : Nat := 14757395258967641292
def w5 : Nat := 225176545447116
def w6 : Nat := 17361376567555522560
def w7 : Nat := 3674993371882992384
def w8 : Nat := 6148820867675914240
def w9 : Nat := 12297641735351828480
def w10 : Nat := 9838263505978427528
def w11 : Nat := 47851476196393130
def w12 : Nat := 14699973487531969536
def w13 : Nat := 18442520853841248000
def w14 : Nat := 11574427654092267680
def w15 : Nat := 67555025218437360
def w16 : Nat := 18446742978492890880
def w17 : Nat := 3526372316402430192
def w18 : Nat := 264913582878960
def w19 : Nat := 9838338564826909900
def w20 : Nat := 868294004923223244
def w21 : Nat := 12297679264776069666
def w22 : Nat := 18446612720724707464
def w23 : Nat := 18432388630850633676
def w24 : Nat := 13889313184910721216
def w25 : Nat := 18413248040372076424
def w26 : Nat := 17361517854799724672
def w27 : Nat := 18374967735588290508
def w28 : Nat := 57421771435671756
def w29 : Nat := 187647121205930
def w30 : Nat := 18446463333172183210
def w31 : Nat := 12297642465496268970
def w32 : Nat := 17361553176610775200
def w33 : Nat := 5787213827046133840
def w34 : Nat := 280375465148160
def w35 : Nat := 18446650250148948650
def w36 : Nat := 17361377254750290080
def w37 : Nat := 17361377598347673840
def w38 : Nat := 71776119077928960
def w39 : Nat := 12297791853048793224
def w40 : Nat := 2497847057451721386
def w41 : Nat := 12297828652328593920
def w42 : Nat := 18422817605466914560
def w43 : Nat := 17294086455919964160
def w44 : Nat := 14699974363705298124
def w45 : Nat := 18446686903399861248
def w46 : Nat := 3472328296227680304
def w47 : Nat := 17361588498421825728
def w48 : Nat := 18446687779573189836
def w49 : Nat := 18229670572478745804
def w50 : Nat := 14719114078010526788
def w51 : Nat := 18422818335611355050
def w52 : Nat := 281251638476748
def w53 : Nat := 2459565876494606882
def w54 : Nat := 18446518678120772352
def w55 : Nat := 8102099357864587376
def w56 : Nat := 12249977906276641280
def w57 : Nat := 18374742559042843392
def w58 : Nat := 14757394382794312704
def w59 : Nat := 14738254668489084040
def w60 : Nat := 17316604797659443280
def w61 : Nat := 9847833801217706154
def w62 : Nat := 14757170082422194176
def w63 : Nat := 71776849222369450
def w64 : Nat := 12153113714985830536
def w65 : Nat := 12288259087233755784
def w66 : Nat := 17361429550272098352
def w67 : Nat := 211930866303168
def w68 : Nat := 45036683478958240
def w69 : Nat := 150117696964744
def w70 : Nat := 1081144286285725440
def w71 : Nat := 18398611856975790080
def w72 : Nat := 4919281870686178508
def w73 : Nat := 5787390436101386480
def w74 : Nat := 1030792151280
def w75 : Nat := 8574984534393648896
def w76 : Nat := 18226291996584102912
def w77 : Nat := 876173328588
def w78 : Nat := 14766965554206919918
def w79 : Nat := 18397485201154441040
def w80 : Nat := 18429010879589711808
def w81 : Nat := 9259542123273814144
def w82 : Nat := 17348130476094714048
def w83 : Nat := 12297904441321516782
def w84 : Nat := 38281180957114504
def w85 : Nat := 13902824189954408688
def w86 : Nat := 14754016683072998400
def w87 : Nat := 8574909767602942720
def w88 : Nat := 17361640450346250240
def w89 : Nat := 18398892232440938240
def w90 : Nat := 4919131752989213764
def w91 : Nat := 11574392332281217152
def w92 : Nat := 14757320200119158920
def w93 : Nat := 6125175870115086080
def w94 : Nat := 15948877959487933440
def w95 : Nat := 6872211557990727680
def w96 : Nat := 730144440490
def w97 : Nat := 71776703193481352
def w98 : Nat := 12659337080509235200
def w99 : Nat := 8608349214746279936
def w100 : Nat := 18374910784321932288
def w101 : Nat := 18226345803934399728
def w102 : Nat := 11574515958619894000
def w103 : Nat := 72056494543077120
def w104 : Nat := 9982943851654580874
def w105 : Nat := 4539697694678990592
def w106 : Nat := 768438411859724970
def w107 : Nat := 17940239237504338056
def w108 : Nat := 11574251045037015040
def w109 : Nat := 18413248332429852620
def w110 : Nat := 17197782431443897344
def w111 : Nat := 17197820544983690922
def w112 : Nat := 17361464872083148880
def w113 : Nat := 12297828798357482018
def w114 : Nat := 12297922840961417130
def w115 : Nat := 18374686483949813760
def w116 : Nat := 14703351238792891404
def w117 : Nat := 2350914877601620128
def w118 : Nat := 18410996206198128512
def w119 : Nat := 17577605424812667648
def w120 : Nat := 11596770073971261680
def w121 : Nat := 6148914326164296960
def w122 : Nat := 3378575894642892
def w123 : Nat := 18374967443530514312
def w124 : Nat := 8102028714242486320
def w125 : Nat := 3472329120861401328
def w126 : Nat := 3688504170768249600
def w127 : Nat := 11574251732231782560
def w128 : Nat := 18422537230001766400
def w129 : Nat := 12297652773417781770
def w130 : Nat := 18432387754677305088
def w131 : Nat := 18446649520004508160
def w132 : Nat := 18446500132451983906
def w133 : Nat := 5787355114290335952
def w134 : Nat := 17361430374905819376
def w135 : Nat := 3508357643010846896
def w136 : Nat := 3746713415867891712
def w137 : Nat := 10127624197330734220
def w138 : Nat := 14916149568230969088
def w139 : Nat := 6124988953138320640
def w140 : Nat := 12295013902560832000
def w141 : Nat := 280959580700552
def w142 : Nat := 71776995251257548
def w143 : Nat := 17330115802703130752
def w144 : Nat := 8598835140628919040
def w145 : Nat := 12297688095228832298
def w146 : Nat := 47850746051952640
def w147 : Nat := 6144317044709195724
def w148 : Nat := 723578337436019370
def w149 : Nat := 18413247456256524032
def w150 : Nat := 12249978490392193672
def w151 : Nat := 18394107449893519172
def w152 : Nat := 17361377117311336576
def w153 : Nat := 18420002855699152640
def w154 : Nat := 18406492537850232688
def w155 : Nat := 18388477864458649392
def w156 : Nat := 17361376773713952816
def w157 : Nat := 17361587673788104704
def w158 : Nat := 18446687195457637444
def w159 : Nat := 17364192047467724970
def w160 : Nat := 15924971278159633664
def w161 : Nat := 18422817751495802658
def w162 : Nat := 18374967684048682944
def w163 : Nat := 48076068626287854
def w164 : Nat := 1084522862180368332
def w165 : Nat := 12297791268933240832
def w166 : Nat := 8102240645108789488
def w167 : Nat := 17216923606038006988
def w168 : Nat := 12297679848891622058
def w169 : Nat := 224300372118528
def w170 : Nat := 15987159432502824140
def w171 : Nat := 2373433219341099248
def w172 : Nat := 6196672343872307370
def w173 : Nat := 6148821597820354730
def w174 : Nat := 17361641274979971264
def w175 : Nat := 3526318509052133376
def w176 : Nat := 12297866911897275596
def w177 : Nat := 14703352063426612428
def w178 : Nat := 18446463187143295112
def w179 : Nat := 3713274552840106888
def w180 : Nat := 6172840429334713770
def w181 : Nat := 12288352837779914700
def w182 : Nat := 14771749606609898496
def w183 : Nat := 17510051430386381568
def w184 : Nat := 2459566460610159274
def w185 : Nat := 6149101243141062400
def w186 : Nat := 17294087280553685184
def w187 : Nat := 31525678435270768
def w188 : Nat := 18446463290222510240
def w189 : Nat := 12297828695278266890
def w190 : Nat := 11718966712524218914
def w191 : Nat := 18378345435309604812
def w192 : Nat := 5787214514240901360
def w193 : Nat := 12249978636421081770
def w194 : Nat := 14719114662126079180
def w195 : Nat := 17316605484854210800
def w196 : Nat := 17307597460963651632
def w197 : Nat := 18229669747845024780
def w198 : Nat := 2495595223277773474
def w199 : Nat := 8093092021168795728
def w200 : Nat := 12297266286490593928
def w201 : Nat := 6149046044221361356
def w202 : Nat := 18442521059999678256
def w203 : Nat := 3732415143318664140
def w204 : Nat := 17908837185407744136
def w205 : Nat := 9259612766895915200
def w206 : Nat := 18446612866753595562
def w207 : Nat := 18374967151472738116
def w208 : Nat := 9570295239278626
def w209 : Nat := 12297922110816976640
def w210 : Nat := 54044020174749888
def w211 : Nat := 67554681621053600
def w212 : Nat := 11574286366848065568
def w213 : Nat := 14738254084373531648
def w214 : Nat := 5497994422938029260
def w215 : Nat := 12297641881380716578
def w216 : Nat := 13522676909374845696
def w217 : Nat := 18422818189582466952
def w218 : Nat := 9800057967985347788
def w219 : Nat := 14771750482783227084
def w220 : Nat := 9838113388281462784
def w221 : Nat := 18442521884633399280
def w222 : Nat := 14757394434333920268
def w223 : Nat := 53807350296816
def w224 : Nat := 5787125522518507520
def w225 : Nat := 6193857551154872480
def w226 : Nat := 6196671613727866880
def w227 : Nat := 6148970985372878984
def w228 : Nat := 3722844848079385514
def w229 : Nat := 14747824963728362666
def w230 : Nat := 17361570837516300464
def w231 : Nat := 3674994248056320972
def w232 : Nat := 14771675569963632810
def w233 : Nat := 18432294880304474760
def w234 : Nat := 38281473014890700
def w235 : Nat := 38505773387009228
def w236 : Nat := 17352634144442609872
def w237 : Nat := 18446462749056630818
def w238 : Nat := 3490342969619263600
def w239 : Nat := 3526371491768709168
def w240 : Nat := 578862669948815496
def w241 : Nat := 17361429344113668096
def w242 : Nat := 1175457438800810064
def w243 : Nat := 2459715994191571626
def w244 : Nat := 2497846473336168994
def w245 : Nat := 3689348595698578176
def w246 : Nat := 18446612136609155072
def w247 : Nat := 18398836449405684804
def w248 : Nat := 12297829236444146312
def w249 : Nat := 9838338272769133704
def w250 : Nat := 14721365912184474700
def w251 : Nat := 75058848482372
def w252 : Nat := 3689292520605548544
def w253 : Nat := 18446515585744318512
def w254 : Nat := 4957412933946328268
def w255 : Nat := 17361517992238678176
def w256 : Nat := 281200098869184
def w257 : Nat := 3490343519375077616
def w258 : Nat := 6149008514797120170
def w259 : Nat := 18374836017531226112
def w260 : Nat := 17361553039171821696
def w261 : Nat := 9268549459969605792
def w262 : Nat := 11565420317396476032
def w263 : Nat := 12286007253059807872
def w264 : Nat := 8606509731792582400
def w265 : Nat := 18442521403597062016
def w266 : Nat := 18398612587120230570
def w267 : Nat := 3675217672255110912
def w268 : Nat := 15875430926332779600
def w269 : Nat := 3689517697150995660
def w270 : Nat := 12321567108377804800
def w271 : Nat := 48001009777805482
def w272 : Nat := 67554200584716336
def w273 : Nat := 3472310635322155040
def w274 : Nat := 14739380585576057996
def w275 : Nat := 11574426966897500160
def w276 : Nat := 17361500193894199408
def w277 : Nat := 864915429028580352
def w278 : Nat := 18445899429735890892
def w279 : Nat := 3511172435728281786
def w280 : Nat := 3526354380618997920
def w281 : Nat := 15948653659115814912
def w282 : Nat := 18374967589559402410
def w283 : Nat := 5787368359969479900
def w284 : Nat := 9871759028214794376
def w285 : Nat := 13889242541288620160
def w286 : Nat := 14757170666537746568
def w287 : Nat := 18422593451123684130
def w288 : Nat := 12297679118747181568
def w289 : Nat := 5796221163741925488
def w290 : Nat := 18394108034009071564
def w291 : Nat := 8138128704647753968
def w292 : Nat := 15010726603536781392
def w293 : Nat := 18413810998915563402
def w294 : Nat := 12250053549240676044
def w295 : Nat := 13474826163322893056
def w296 : Nat := 18384537154654240546
def w297 : Nat := 922126094231669964
def w298 : Nat := 9799982325021313024
def w299 : Nat := 11596945995831746800
def w300 : Nat := 14757170958595522764
def w301 : Nat := 281105609588650
def w302 : Nat := 18446743854666219468
def w303 : Nat := 17361657973812822000
def w304 : Nat := 723401728380766730
def w305 : Nat := 824633721024
def w306 : Nat := 18442296553469129472
def w307 : Nat := 3675205302749295552
def w308 : Nat := 17316605347415257296
def w309 : Nat := 17197819960868138530
def w310 : Nat := 18388477795739172640
def w311 : Nat := 17361588223543918720
def w312 : Nat := 17330116077581037760
def w313 : Nat := 6125176454230638472
def w314 : Nat := 17216923021922454596
def w315 : Nat := 9291138170453278960
def w316 : Nat := 12295576998543272482
def w317 : Nat := 14717988160923552832
def w318 : Nat := 15987084373654341768
def w319 : Nat := 18446463633819894000
def w320 : Nat := 123626338676848
def w321 : Nat := 3675143489579957128
def w322 : Nat := 224592429894724
def w323 : Nat := 224884487670920
def w324 : Nat := 3675218548428439500
def w325 : Nat := 8309268101867795280
def w326 : Nat := 15987177248027172096
def w327 : Nat := 280719062531920
def w328 : Nat := 18084954904991541930
def w329 : Nat := 22519028934246640
def w330 : Nat := 47851330167505032
def w331 : Nat := 1085086078421893130
def w332 : Nat := 723543015624968842
def w333 : Nat := 3472398939849781360
def w334 : Nat := 12731729132257292336
def w335 : Nat := 17361412439122387104
def w336 : Nat := 14736002834315136128
def w337 : Nat := 14699974312165690560
def w338 : Nat := 17197558131071778816
def w339 : Nat := 4919132337104766156
def w340 : Nat := 9799982909136865416
def w341 : Nat := 14699974071647521928
def w342 : Nat := 14747824233583922176
def w343 : Nat := 18446687487515413640
def w344 : Nat := 8608480056630015744
def w345 : Nat := 12297642319467380872
def w346 : Nat := 12297866035723947008
def w347 : Nat := 17361377392189243584
def w348 : Nat := 17325612134355234928
def w349 : Nat := 13513256877861419912
def w350 : Nat := 17149931685391944704
def w351 : Nat := 12659529495044140800
def w352 : Nat := 18414373957459050380
def w353 : Nat := 18432388338792857480
def w354 : Nat := 12297642422546596000
def w355 : Nat := 12297677057162879008
def w356 : Nat := 12297783022596030592
def w357 : Nat := 14757394674852088900
def w358 : Nat := 14974414888423640832
def w359 : Nat := 18446500716567536298
def w360 : Nat := 18446650104120060552
def w361 : Nat := 18432107379212156928
def w362 : Nat := 176609055252640
def w363 : Nat := 264226388111440
def w364 : Nat := 12297653460612549290
def w365 : Nat := 13853283838127554624
def w366 : Nat := 1152640029898506240
def w367 : Nat := 3472540227093983472
def w368 : Nat := 12731870419501494448
def w369 : Nat := 18446474328288463530
def w370 : Nat := 18446550907555369040
def w371 : Nat := 18446639212082995360
def w372 : Nat := 4919281286570626116
def w373 : Nat := 5787249148857184368
def w374 : Nat := 5787389748906618960
def w375 : Nat := 5832250510525092080
def w376 : Nat := 13835269164735971328
def w377 : Nat := 18446463479201071308
def w378 : Nat := 15046755950319947984
def w379 : Nat := 12297817657212313600
def w380 : Nat := 18446726485818470400
def w381 : Nat := 18429010054955990784
def w382 : Nat := 5497853135693827148
def w383 : Nat := 18420003542893920160
def w384 : Nat := 12153113852424784040
def w385 : Nat := 12297866327781723204
def w386 : Nat := 18229670709917699308
def w387 : Nat := 17940802333486778538
def w388 : Nat := 31525403557363760
def w389 : Nat := 67554544182100096
def w390 : Nat := 1081003548797337344
def w391 : Nat := 1081145110919446464
def w392 : Nat := 1083396670215487368
def w393 : Nat := 14771525306237779968
def w394 : Nat := 4921384136918975692
def w395 : Nat := 17361377048591859824
def w396 : Nat := 17361587948666011712
def w397 : Nat := 18227418188548983876
def w398 : Nat := 6148876942768943872
def w399 : Nat := 6149102119314390988
def w400 : Nat := 8102099907620401392
def w401 : Nat := 8613191240617833420
def w402 : Nat := 9836011122048665600
def w403 : Nat := 16095807897365105664
def w404 : Nat := 9869863968384273660
def w405 : Nat := 18410996481076035520
def w406 : Nat := 9838826601960868010
def w407 : Nat := 11574427516653314176
def w408 : Nat := 12286100986426097600
def w409 : Nat := 12295014452316646016
def w410 : Nat := 18397485132434964288
def w411 : Nat := 17316341258466099360
def w412 : Nat := 18428917146223422080
def w413 : Nat := 18374687214094254250
def w414 : Nat := 18374836601646778504
def w415 : Nat := 14770906264011328764
def w416 : Nat := 18420565951681593122
def w417 : Nat := 141287244202112
def w418 : Nat := 154532923346060
def w419 : Nat := 8598779065535889408
def w420 : Nat := 225322574335214
def w421 : Nat := 264707424448704
def w422 : Nat := 12297917687000660730
def w423 : Nat := 12321754755499010730
def w424 : Nat := 19365474966228172
def w425 : Nat := 38844139500601482
def w426 : Nat := 17361430100027912368
def w427 : Nat := 12321567838522245290
def w428 : Nat := 47851768254169326
def w429 : Nat := 47888859591746218
def w430 : Nat := 17293998494989721600
def w431 : Nat := 8463724059399893040
def w432 : Nat := 14974339614826793610
def w433 : Nat := 71776806272696480
def w434 : Nat := 3526372041524523184
def w435 : Nat := 759431075163933322
def w436 : Nat := 868082898690641100
def w437 : Nat := 868223361301122188
def w438 : Nat := 913893097189854446
def w439 : Nat := 1085094865924982792
def w440 : Nat := 1175493310367674608
def w441 : Nat := 2350932813385052400
def w442 : Nat := 2353729670319055018
def w443 : Nat := 2497808943911927808
def w444 : Nat := 3074316605982386858
def w445 : Nat := 3458817291183992832
def w446 : Nat := 6148895634466620416
def w447 : Nat := 17216886076613765802
def w448 : Nat := 4629912348881109184
def w449 : Nat := 4629925594560253132
def w450 : Nat := 4919273040233415876
def w451 : Nat := 6125138486719732992
def w452 : Nat := 9259626012575059148
def w453 : Nat := 14757311369666396288
def w454 : Nat := 18422817648416587530
def w455 : Nat := 18442521197438631760
def w456 : Nat := 18446586229366419568
def w457 : Nat := 18446603890271944832
def w458 : Nat := 18446617135951088780
def w459 : Nat := 3732414267145335552
def w460 : Nat := 18216212550151634124
def w461 : Nat := 5787406241581039440
def w462 : Nat := 9271364252687040682
def w463 : Nat := 18446673709260324864
def w464 : Nat := 18446686954939468812
def w465 : Nat := 18446690201934745344
def w466 : Nat := 18446705595097537792
def w467 : Nat := 18412967080791375872
def w468 : Nat := 6148915056308737450
def w469 : Nat := 6148951709559650048
def w470 : Nat := 6149007784652679680
def w471 : Nat := 8613265715350763400
def w472 : Nat := 12934535495156806528
def w473 : Nat := 9800057091812019200
def w474 : Nat := 18413023155884405504
def w475 : Nat := 12659491613432581260
def w476 : Nat := 17361640656504680496
def w477 : Nat := 12649678472152395660
def w478 : Nat := 17361640793943634000
def w479 : Nat := 12297754323624552038
def w480 : Nat := 14757394966909865096
def w481 : Nat := 17361641137541017760
def w482 : Nat := 17316604454062059520
def w483 : Nat := 13902753477612830880
def w484 : Nat := 14728684373249805414
def w485 : Nat := 17348042240286564480
def w486 : Nat := 18446508962904746538
def w487 : Nat := 18446649562954181130
def w488 : Nat := 17361377323469766832
def w489 : Nat := 18374743435216171980
def w490 : Nat := 18374817325833549568
def w491 : Nat := 17361465559277916400
def w492 : Nat := 47850892080840738
def w493 : Nat := 6125139362893061580
def w494 : Nat := 9857404096456984780
def w495 : Nat := 13527405908887011328
def w496 : Nat := 14700029562624999168
def w497 : Nat := 17294100526232829132
def w498 : Nat := 18374911660495260876
def w499 : Nat := 18446537661876225092
def w500 : Nat := 18446556061516125440
def w501 : Nat := 262705969688302
def w502 : Nat := 280667522924356
def w503 : Nat := 2815479912202410
def w504 : Nat := 19141174594109644
def w505 : Nat := 3727573847591551146
def w506 : Nat := 14766740961777025194
def w507 : Nat := 18422537960146206890
def w508 : Nat := 57646071807790284
def w509 : Nat := 14974187289516638208
def w510 : Nat := 17294087486712115440
def w511 : Nat := 17339123139398922400
def w512 : Nat := 3746769490960921344
def w513 : Nat := 71776265106817058
def w514 : Nat := 71776325236359216
def w515 : Nat := 14699973779589745732
def w516 : Nat := 14142644529479861316
def w517 : Nat := 11577066524949217450
def w518 : Nat := 3038287259199220266
def w519 : Nat := 3684563667122271010
def w520 : Nat := 6148895926524396612
def w521 : Nat := 8575134067975061248
def w522 : Nat := 8646629811587842048
def w523 : Nat := 9838113972397015176
def w524 : Nat := 18413117198488340616
def w525 : Nat := 18446614928337898122
def w526 : Nat := 12252792698994076170
def w527 : Nat := 12288258503118203392
def w528 : Nat := 18446743708637331370
def w529 : Nat := 12321754025354570240
def w530 : Nat := 12610271374108307200
def w531 : Nat := 13835269989369692352
def w532 : Nat := 13871298511519137920
def w533 : Nat := 13889312360277000192
def w534 : Nat := 14719113785952750592
def w535 : Nat := 17216698429492559872
def w536 : Nat := 17216960113260031488
def w537 : Nat := 18446674533894045888
def w538 : Nat := 17361411889366573088
def w539 : Nat := 17361552489416007680
def w540 : Nat := 18374873400926579200
def w541 : Nat := 186916976765440
def w542 : Nat := 263882790727680
def w543 : Nat := 57420895262343168
def w544 : Nat := 67553994426286080
def w545 : Nat := 11529390970613309440
def w546 : Nat := 13889101254044418048
def w547 : Nat := 17216961135462248174
def w548 : Nat := 17365019232399323388
def w549 : Nat := 14754017507706719424
def w550 : Nat := 70369817935872250
def w551 : Nat := 14468034567615334600
def w552 : Nat := 18085043209519168250
def w553 : Nat := 1083695196212432650
def w554 : Nat := 18082228416801733360
def w555 : Nat := 5787350699063954636
def w556 : Nat := 17316552502137635008
def w557 : Nat := 11596945652234363040
def w558 : Nat := 17316429562993725680
def w559 : Nat := 216228857257145088
def w560 : Nat := 2314886080574267552
def w561 : Nat := 2314886424171651312
def w562 : Nat := 2337404422313746672
def w563 : Nat := 2373432875743715488
def w564 : Nat := 2488295745967895500
def w565 : Nat := 3472328845983494320
def w566 : Nat := 3481336320118239472
def w567 : Nat := 18397484857557057280
def w568 : Nat := 14747824379612810274
def w569 : Nat := 6149101827256614792
def w570 : Nat := 17361465215680532640
def w571 : Nat := 15914820363471342796
def w572 : Nat := 9982943301898766858
def w573 : Nat := 11596769730373877920
def w574 : Nat := 11596910330423312512
def w575 : Nat := 11596945514795409536
def w576 : Nat := 17352369918054498432
def w577 : Nat := 17577746712056869760
def w578 : Nat := 18158738002157816832
def w579 : Nat := 94188632823210
def w580 : Nat := 2450145698952293000
def w581 : Nat := 2459566752667935470
def w582 : Nat := 2497847349509497582
def w583 : Nat := 3675068430731474756
def w584 : Nat := 8574984826451425092
def w585 : Nat := 8575134944148389836
def w586 : Nat := 9847683683520741410
def w587 : Nat := 9847908860066188526
def w588 : Nat := 18398837033521237196
def w589 : Nat := 13510936324210720
def w590 : Nat := 13511005043687472
def w591 : Nat := 13599240851837040
def w592 : Nat := 14356099988914380
def w593 : Nat := 23925373025976320
def w594 : Nat := 45248064589447392
def w595 : Nat := 45261310268591340
def w596 : Nat := 45599092266631202
def w597 : Nat := 4587549170875383722
def w598 : Nat := 6158391162915192866
def w599 : Nat := 6187102048633028744
def w600 : Nat := 18422594035239236522
def w601 : Nat := 48037663028718080
def w602 : Nat := 48062857306882282
def w603 : Nat := 67766131451019504
def w604 : Nat := 71814232617722538
def w605 : Nat := 71926382803781802
def w606 : Nat := 12249791719444316330
def w607 : Nat := 624461762215446698
def w608 : Nat := 723437050191817258
def w609 : Nat := 723577650241251850
def w610 : Nat := 6917259279535639210
def w611 : Nat := 768654208196595438
def w612 : Nat := 4543287376806215628
def w613 : Nat := 11721219096453980842
def w614 : Nat := 12252230290206403208
def w615 : Nat := 12541661625180810956
def w616 : Nat := 17564094625927410432
def w617 : Nat := 18377219243344723848
def w618 : Nat := 1084434626372218764
def w619 : Nat := 1175439503017377792
def w620 : Nat := 1248904471955963904
def w621 : Nat := 2314973835346079856
def w622 : Nat := 2350879006034755584
def w623 : Nat := 2461818260424368810
def w624 : Nat := 3458799698997944320
def w625 : Nat := 3458888003525570640
def w626 : Nat := 3472275450950058016
def w627 : Nat := 3526336444835565648
def w628 : Nat := 9946950376438278826
def w629 : Nat := 12297793510906169866
def w630 : Nat := 12297847318256466682
def w631 : Nat := 13473268885490412202
def w632 : Nat := 16095583596992987136
def w633 : Nat := 17271023100010364928
def w634 : Nat := 3530576548220313770
def w635 : Nat := 3530593410261921792
def w636 : Nat := 3674994102027432874
def w637 : Nat := 3675218256370663304
def w638 : Nat := 3684000571139830528
def w639 : Nat := 3684564251237823402
def w640 : Nat := 3689349471871906764
def w641 : Nat := 3722844117934945024
def w642 : Nat := 3742547366309278464
def w643 : Nat := 4539768063423184640
def w644 : Nat := 4634416154667958512
def w645 : Nat := 8594275242569170892
def w646 : Nat := 12898365410885251840
def w647 : Nat := 18396359833823281100
def w648 : Nat := 5782886630314537152
def w649 : Nat := 5782903174528565196
def w650 : Nat := 5787126553310658800
def w651 : Nat := 5787214376801947856
def w652 : Nat := 5787214428341555420
def w653 : Nat := 5787249698612998384
def w654 : Nat := 5787337453384810688
def w655 : Nat := 5787355251729289456
def w656 : Nat := 5787390298662432976
def w657 : Nat := 5787406842876461020
def w658 : Nat := 5796132927933775920
def w659 : Nat := 5832249960769278064
def w660 : Nat := 6124989683282761130
def w661 : Nat := 6124989829311649228
def w662 : Nat := 6125139070835285384
def w663 : Nat := 6143191093262483392
def w664 : Nat := 6144130127732430284
def w665 : Nat := 6144306015233177028
def w666 : Nat := 6148821743849242828
def w667 : Nat := 6148896510639949004
def w668 : Nat := 6148915202337625548
def w669 : Nat := 6149045168048032768
def w670 : Nat := 6149063859745709312
def w671 : Nat := 6163270134095435144
def w672 : Nat := 18446556791660565930
def w673 : Nat := 6196672197843419272
def w674 : Nat := 6867144785070456780
def w675 : Nat := 8070503310685122560
def w676 : Nat := 8093021308827217920
def w677 : Nat := 8102098876828250112
def w678 : Nat := 8138058335903559920
def w679 : Nat := 8463799719543796992
def w680 : Nat := 8575134652090613640
def w681 : Nat := 8608499332443244680
def w682 : Nat := 9151383714180120320
def w683 : Nat := 9175309087206096640
def w684 : Nat := 9178110642834322176
def w685 : Nat := 9268620172311183600
def w686 : Nat := 13513106760164455168
def w687 : Nat := 15046667645792321664
def w688 : Nat := 17908841875512032460
def w689 : Nat := 10127694566074928268
def w690 : Nat := 11565508553204625600
def w691 : Nat := 11565525097418653644
def w692 : Nat := 11574252075829166320
def w693 : Nat := 11574462975903318208
def w694 : Nat := 11578754850823864368
def w695 : Nat := 11596805258343358704
def w696 : Nat := 11596945720953839792
def w697 : Nat := 12749744355404689648
def w698 : Nat := 15963289842512101256
def w699 : Nat := 17169072275870501956
def w700 : Nat := 12297867057926163694
def w701 : Nat := 17216699159637000362
def w702 : Nat := 18084767988014776490
def w703 : Nat := 12297642611525157068
def w704 : Nat := 17216811017765283430
def w705 : Nat := 12297680140949398254
def w706 : Nat := 12321717226074769544
def w707 : Nat := 18084917375567300744
def w708 : Nat := 17216960405317807684
def w709 : Nat := 12297829528501922508
def w710 : Nat := 12297903565148188194
def w711 : Nat := 12297922256845864738
def w712 : Nat := 12321754609470122632
def w713 : Nat := 12610271975403728780
def w714 : Nat := 12659375563416216320
def w715 : Nat := 12659491012137159680
def w716 : Nat := 12727225326470443008
def w717 : Nat := 12943401407169442560
def w718 : Nat := 13474976281019857800
def w719 : Nat := 13522685748417542922
def w720 : Nat := 13810920479733202688
def w721 : Nat := 13812314660477547264
def w722 : Nat := 13889313391069151472
def w723 : Nat := 13906975645214146730
def w724 : Nat := 17197595660496020002
def w725 : Nat := 14747825255786138862
def w726 : Nat := 17149969944960626380
def w727 : Nat := 17178679954505133670
def w728 : Nat := 14736002284559322112
def w729 : Nat := 14755142875037879364
def w730 : Nat := 17216960259288919586
def w731 : Nat := 14766964824062479428
def w732 : Nat := 14767527481958255616
def w733 : Nat := 14770906195291852012
def w734 : Nat := 14771666730920935584
def w735 : Nat := 14771749898667674692
def w736 : Nat := 14916167160417017600
def w737 : Nat := 15010708667753349120
def w738 : Nat := 15046755400564133968
def w739 : Nat := 15372404012910755840
def w740 : Nat := 15914837423081446480
def w741 : Nat := 15951129810841750540
def w742 : Nat := 15963251875001195776
def w743 : Nat := 15983518073329081600
def w744 : Nat := 15986934840072929416
def w745 : Nat := 16092996446132227840
def w746 : Nat := 16186148170770726912
def w747 : Nat := 16909538861085540352
def w748 : Nat := 17050852493566725120
def w749 : Nat := 17169110243381407436
def w750 : Nat := 17197784673416826378
def w751 : Nat := 17198908382890609676
def w752 : Nat := 17207390840222969548
def w753 : Nat := 17216736543032353450
def w754 : Nat := 17269843324033486592
def w755 : Nat := 17271247400382483456
def w756 : Nat := 17293963310617624576
def w757 : Nat := 17307509431313932320
def w758 : Nat := 17316393416548954128
def w759 : Nat := 18442521678474969024
def w760 : Nat := 17361465009522102384
def w761 : Nat := 17361500056455245904
def w762 : Nat := 18216194957965585612
def w763 : Nat := 18429010604711804800
def w764 : Nat := 17361605609571536976
def w765 : Nat := 17361641000102064256
def w766 : Nat := 17363628951485284488
def w767 : Nat := 17508344618972488362
def w768 : Nat := 17577676137154245456
def w769 : Nat := 18084391809009101448
def w770 : Nat := 18226309932367535184
def w771 : Nat := 18374687360123142348
def w772 : Nat := 18374817617891325764
def w773 : Nat := 18374873985042131592
def w774 : Nat := 18374892676739808136
def w775 : Nat := 18374911076379708484
def w776 : Nat := 18393882857463624448
def w777 : Nat := 18397260625904415504
def w778 : Nat := 18398649240371143168
def w779 : Nat := 18398664702253412368
def w780 : Nat := 18398667932068819712
def w781 : Nat := 18398761390557202432
def w782 : Nat := 18398836157347908608
def w783 : Nat := 18413097922675111680
def w784 : Nat := 18422537376030654498
def w785 : Nat := 18422593305094796032
def w786 : Nat := 18422668071885502208
def w787 : Nat := 18422761530373884928
def w788 : Nat := 18422780222071561472
def w789 : Nat := 18432107963327709320
def w790 : Nat := 18432283850828456064
def w791 : Nat := 18436893037932904584
def w792 : Nat := 18412967664906928264
def w793 : Nat := 18442464778748218368
def w794 : Nat := 584115552392
def w795 : Nat := 687194767520
def w796 : Nat := 12297829674530810606
def w797 : Nat := 1022202216686
def w798 : Nat := 11725260720810
def w799 : Nat := 14070312864972
def w800 : Nat := 38113539793578
def w801 : Nat := 75642964034764
def w802 : Nat := 88991722393840
def w803 : Nat := 150263725852842
def w804 : Nat := 150409754740940
def w805 : Nat := 152325310155402
def w806 : Nat := 187501092317832
def w807 : Nat := 17361606159327350992
def w808 : Nat := 18374929476019608832
def w809 : Nat := 18374967005443850018
def w810 : Nat := 212137024733424
def w811 : Nat := 18374892092624255744
def w812 : Nat := 12297904149263740586
def w813 : Nat := 229591771828432
def w814 : Nat := 12297794060661983882
def w815 : Nat := 12297923133019193326
def w816 : Nat := 9570879354831018
def w817 : Nat := 13511829677408496
def w818 : Nat := 36029346783166592
def w819 : Nat := 38281326986002602
def w820 : Nat := 38430714538526856
def w821 : Nat := 39407098044088460
def w822 : Nat := 45037027076342000
def w823 : Nat := 18436892453817352192
def w824 : Nat := 14766965408178031820
def w825 : Nat := 49540351826854064
def w826 : Nat := 57421479377895560
def w827 : Nat := 12259548785631472298
def w828 : Nat := 66991920646062284
def w829 : Nat := 14771750628812115182
def w830 : Nat := 614750729487779976
def w831 : Nat := 723402415575534250
def w832 : Nat := 904111420840086668
def w833 : Nat := 922337200464252108
def w834 : Nat := 1152651755159227050
def w835 : Nat := 2497809674056368298
def w836 : Nat := 2521771846362145314
def w837 : Nat := 3526319539844284656
def w838 : Nat := 3526583422635012336
def w839 : Nat := 3530593616420352048
def w840 : Nat := 3675068138673698560
def w841 : Nat := 3679778446488187648
def w842 : Nat := 3684563521093382912
def w843 : Nat := 3689348741727466274
def w844 : Nat := 3746751529407685290
def w845 : Nat := 4539908800911572736
def w846 : Nat := 4900140696092068864
def w847 : Nat := 4900141572265397452
def w848 : Nat := 4919337361663655748
def w849 : Nat := 5787125866115891280
def w850 : Nat := 5787196166140608576
def w851 : Nat := 6124989245196096836
def w852 : Nat := 6148839559373590784
def w853 : Nat := 6148914618222073156
def w854 : Nat := 6158391016886304768
def w855 : Nat := 6845751810662137600
def w856 : Nat := 9838262921862875136
def w857 : Nat := 9838394347862163336
def w858 : Nat := 9847684267636293802
def w859 : Nat := 9857254562875572428
def w860 : Nat := 12316782909945938124
def w861 : Nat := 17216960989433360076
def w862 : Nat := 13455119822572105776
def w863 : Nat := 13527611517561453312
def w864 : Nat := 13835283235048836300
def w865 : Nat := 18392981532806545216
def w866 : Nat := 14757319616003606528
def w867 : Nat := 14757381188654776320
def w868 : Nat := 17216960843404471978
def w869 : Nat := 14757450457887342336
def w870 : Nat := 14954993707731570570
def w871 : Nat := 17207315197258934784
def w872 : Nat := 17294086799517347920
def w873 : Nat := 17312101129311547456
def w874 : Nat := 17339122452204154880
def w875 : Nat := 17348129651460993024
def w876 : Nat := 17506092235042726434
def w877 : Nat := 17601461820663854148
def w878 : Nat := 17678299799219466240
def w879 : Nat := 18062513142518968320
def w880 : Nat := 18082139425079339520
def w881 : Nat := 18216198479838769152
def w882 : Nat := 18396359284067467084
def w883 : Nat := 18401706982208700160
def w884 : Nat := 18408462381651328768
def w885 : Nat := 18422762114489437320
def w886 : Nat := 18424224980350795520
def w887 : Nat := 18427602680072109824
def w888 : Nat := 18432387806216912652
def w889 : Nat := 18432388046735081284
def w890 : Nat := 18433232179607633664
def w891 : Nat := 18437172829282500352
def w892 : Nat := 18441957903887695616
def w893 : Nat := 18446531872260308736
def w894 : Nat := 18446593444911478528
def w895 : Nat := 18446638524888227840
def w896 : Nat := 18446649666033396258
def w897 : Nat := 18446655017562648320
def w898 : Nat := 18446668211702184704
def w899 : Nat := 18446724286795214336
def w900 : Nat := 18446726691976900656
def w901 : Nat := 18446726829415854160
def w902 : Nat := 18446743124521778978
def w903 : Nat := 18446743184651321136
def w904 : Nat := 18446743270550667076
def w905 : Nat := 18446743322090274640
def w906 : Nat := 18446743562608443272
def w907 : Nat := 37529424241186
def w908 : Nat := 52982716575792
def w909 : Nat := 19140590478557252
def w910 : Nat := 22518341739479120
def w911 : Nat := 48038393173158570
def w912 : Nat := 66992066674950382
def w913 : Nat := 67818908009165040
def w914 : Nat := 2314885530818453536
def w915 : Nat := 4557361348983324672
def w916 : Nat := 4629771061636907072
def w917 : Nat := 6845575888801652480
def w918 : Nat := 9838301035402668714
def w919 : Nat := 12249790989299875840
def w920 : Nat := 12250071364765024000
def w921 : Nat := 12259548201515919906
def w922 : Nat := 13474975696904305408
def w923 : Nat := 13889366167627297008
def w924 : Nat := 14699749187159851008
def w925 : Nat := 14757183328101338124
def w926 : Nat := 14757245141270676548
def w927 : Nat := 15986934255957377024
def w928 : Nat := 16204198715729174752
def w929 : Nat := 17149969068787297792
def w930 : Nat := 17293822573129236480
def w931 : Nat := 18062524867779689130
def w932 : Nat := 18374702976624234240
def w933 : Nat := 18374779942438196480
def w934 : Nat := 18374967890207113200
def w935 : Nat := 18378908608601456640
def w936 : Nat := 18389041707765399552
def w937 : Nat := 18389322083230547712
def w938 : Nat := 18446744069414584320

def s0_T : Nat := 6655295901103053916
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 4369 65535 s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0]]
def s0_d_0 : List (List Nat) := []
theorem s0_l_0 : LevelN true s0_T 0 s0_d_0 := LevelN_nil true s0_T 0
def s0_d_1 : List (List Nat) := []
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := LevelN_nil true s0_T 1
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 0 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := s0_x_1) (decHints s0_P 0 []) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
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
def s1_P : List (List Nat) := [[0]]
def s1_d_0 : List (List Nat) := []
theorem s1_l_0 : LevelN true s1_T 0 s1_d_0 := LevelN_nil true s1_T 0
def s1_d_1 : List (List Nat) := []
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := LevelN_nil true s1_T 1
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 0 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := s1_x_1) (decHints s1_P 0 []) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 7378697629483820646
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 2 2 5 15 s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_0 : List (List Nat) := []
theorem s2_l_0 : LevelN true s2_T 0 s2_d_0 := LevelN_nil true s2_T 0
def s2_d_1 : List (List Nat) := []
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := LevelN_nil true s2_T 1
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 0 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := s2_x_1) (decHints s2_P 0 []) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 6140751792355956024
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (61680,3,[0,1,3],true) := mkSlice (w := 4) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (170,3,[1,2],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (3084,3,[0,3],false) := mkSlice (w := 2) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(13107,3,[0,2,3],false),(61680,3,[0,1,3],true),(170,3,[1,2],false),(3084,3,[0,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_3
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,5,8,10,12,14],[0,1,2,6,7,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 4 4 511 7 9 18049651735527937 9223372036854775807 s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,4,5,2,3,6,7,8,9,10,11]]
def s3_d_0 : List (List Nat) := []
theorem s3_l_0 : LevelN true s3_T 0 s3_d_0 := LevelN_nil true s3_T 0
def s3_d_1 : List (List Nat) := []
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := LevelN_nil true s3_T 1
def s3_d_2 : List (List Nat) := []
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := LevelN_nil true s3_T 2
def s3_d_3 : List (List Nat) := []
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := LevelN_nil true s3_T 3
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 0 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w28,w2,w3,w548,w0],[w2,w549,w4,w0,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := s3_x_3) (decHints s3_P 0 []) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 2 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w28,w2,w4,w3,w0],[w28,w2,w3,w0],[w15,w2,w4,w0],[w304,w2,w4,w3,w0],[w10,w2,w4,w3,w0],[w2,w4,w3,w0,w221],[w2,w4,w0,w221],[w2,w3,w0,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 2) (nx := s3_x_4) (decHints s3_P 74 [207449124218593614,5625013390105911614,1014119242082950368,16146495508775506144,16171881102105906704,3316304439443185681,1111878403297]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 8 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 8) (nx := s3_x_5) (decHints s3_P 23 [12754723207492206856,26215449376]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 1177709272974757976
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (204,3,[0,2],false) := mkSlice (w := 2) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(204,3,[0,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,6,12],[0,1,2,5,7,8,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 4095 4 12 68736258049 281474976710655 s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,1,3,4,5]]
def s4_d_0 : List (List Nat) := []
theorem s4_l_0 : LevelN true s4_T 0 s4_d_0 := LevelN_nil true s4_T 0
def s4_d_1 : List (List Nat) := []
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := LevelN_nil true s4_T 1
def s4_d_2 : List (List Nat) := []
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := LevelN_nil true s4_T 2
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 0 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w550,w2,w4,w3],[w304,w33,w4,w0],[w382,w2,w3,w0],[w2,w551,w3,w0],[w2,w4,w3,w383]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := s4_x_2) (decHints s4_P 0 []) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 5 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w304,w2,w4,w3,w0],[w33,w2,w4,w3,w0],[w14,w2,w4,w3,w0],[w2,w4,w3,w552,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 5) (nx := s4_x_3) (decHints s4_P 10 [137506402321]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 4 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 4) (nx := s4_x_4) (decHints s4_P 7 [68183802670]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 6055182093745935368
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3084,3,[0,3],false) := mkSlice (w := 2) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(3084,3,[0,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,10,12,14],[0,1,2,4,5,6,7,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 4095 4 12 68736258049 281474976710655 s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4,5]]
def s5_d_0 : List (List Nat) := []
theorem s5_l_0 : LevelN true s5_T 0 s5_d_0 := LevelN_nil true s5_T 0
def s5_d_1 : List (List Nat) := []
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := LevelN_nil true s5_T 1
def s5_d_2 : List (List Nat) := []
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := LevelN_nil true s5_T 2
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 0 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w11,w139,w4,w3],[w553,w2,w4,w0],[w254,w2,w3,w0],[w2,w59,w3,w0],[w2,w4,w554,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := s5_x_2) (decHints s5_P 0 []) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 5 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w11,w2,w4,w3,w0],[w139,w2,w4,w3,w0],[w56,w2,w4,w3,w0],[w2,w4,w3,w0,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 5) (nx := s5_x_3) (decHints s5_P 10 [137506402321]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 4 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 4) (nx := s5_x_4) (decHints s5_P 7 [51004916590]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 18181309120455441488
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,6,10,11,12,13,14,15],[0,1,2,3,5,7,8,9])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 255 8 8 72340172838076673 18446744073709551615 s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_0 : List (List Nat) := []
theorem s6_l_0 : LevelN true s6_T 0 s6_d_0 := LevelN_nil true s6_T 0
def s6_d_1 : List (List Nat) := []
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := LevelN_nil true s6_T 1
def s6_d_2 : List (List Nat) := []
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := LevelN_nil true s6_T 2
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 0 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := s6_x_2) (decHints s6_P 0 []) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 8391460049216894068
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 4369 65535 s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_0 : List (List Nat) := []
theorem s7_l_0 : LevelN true s7_T 0 s7_d_0 := LevelN_nil true s7_T 0
def s7_d_1 : List (List Nat) := []
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := LevelN_nil true s7_T 1
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 0 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := s7_x_1) (decHints s7_P 0 []) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 6291585305750287232
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (4042322160,7,[0,1,3,4],false) := mkSlice (w := 4) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (858980352,3,[0,2,3],false) := mkSlice (w := 16) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (4026593280,3,[0,1,4],true) := mkSlice (w := 12) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_7 : SliceProp true s8_R s8_T (41120,3,[1,3],false) := mkSlice (w := 5) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_8 : SliceProp true s8_R s8_T (12583104,3,[0,4],false) := mkSlice (w := 6) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(4042322160,7,[0,1,3,4],false),(2863311530,6,[1,2,3,4],false),(3435973836,6,[0,2,3,4],false),(1431655765,4,[1,2,3,4],false),(808464432,3,[0,3,4],false),(858980352,3,[0,2,3],false),(4026593280,3,[0,1,4],true),(41120,3,[1,3],false),(12583104,3,[0,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_8
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(8,[]),(5,[]),(6,[]),(3,[]),(2,[]),(1,[]),(4,[]),(0,[(1,2,3)]),(1,[(2,2,0)]),(2,[(0,0,3)]),(1,[(0,0,2)]),(1,[(1,0,2)]),(0,[(2,1,3)]),(2,[(2,3,0)]),(2,[(1,0,3)]),(0,[(2,0,2)]),(2,[(2,0,3)]),(0,[]),(0,[(0,0,1)]),(1,[(2,0,2)]),(0,[(1,2,3),(0,1,4)]),(0,[(2,2,3)]),(0,[(2,1,3),(1,2,4)]),(0,[(1,1,3)]),(1,[(2,0,2),(2,2,0)]),(2,[(2,0,3),(2,3,0)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[7,8,9,12,13,20,22,24,25,26,28,30],[0,1,2,3,4,5,6,10,11,14,15,16,17,18,19,21,23,27,29,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 27 27 1048575 12 20 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4,5,7,6,10,9,8,11,12,14,13,17],[15,20,19,16,18,40,107,62,534,27,21,63,28,30,159,41],[35,42,57,73,99,29,182,44,45,46,60,64,70,78,97,216],[373,23,48,52,53,87,139,183,184,251,298,702,1682,31,32,37],[50,51,86,98,115,116,121,129,136,152,170,172,176,199,204,213],[219,232,280,282,283,294,521,837,1022,1351,1592,38,47,49,59,67],[75,81,83,91,92,93,101,110,117,128,130,135,137,141,148,153],[164,185,188,189,193,194,202,226,227,250,268,273,278,284,291,297],[312,403,423,439,529,687,1391,1655,22,33,36,54,66,69,71,72],[74,82,84,88,94,95,100,102,108,112,113,123,124,125,133,138],[140,145,150,168,171,173,175,177,186,192,196,198,205,206,209,210],[211,215,218,223,224,225,231,235,236,240,242,248,253,254,260,267],[271,272,286,287,295,314,336,354,393,1750,34,43,55,56,61,76],[79,80,89,96,105,111,114,120,122,127,131,132,134,142,143,144],[146,149,158,187,191,195,200,203,212,217,228,233,234,238,249,262],[266,269,274,289,290,296,302,304,308,313,331,374,391,392,402,418],[419,422,440,456,513,544,548,976,1030,24,39]]
def s8_d_0 : List (List Nat) := []
theorem s8_l_0 : LevelN true s8_T 0 s8_d_0 := LevelN_nil true s8_T 0
def s8_d_1 : List (List Nat) := []
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := LevelN_nil true s8_T 1
def s8_d_2 : List (List Nat) := []
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := LevelN_nil true s8_T 2
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 0 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w74,w5,w64,w13],[w67,w5,w64,w13],[w5,w91,w64,w13],[w5,w64,w26,w0],[w5,w384,w36,w0],[w5,w2,w197,w13],[w555,w10,w26,w0],[w64,w222,w13,w1],[w64,w197,w13,w1],[w385,w170,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := s8_x_2) (decHints s8_P 2 [1]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 10 = s8_d_3.length := rfl
def s8_d_4_0 : List (List Nat) := [[w305,w2,w49,w13,w1],[w74,w5,w2,w49,w13],[w74,w64,w4,w13,w1],[w74,w64,w49,w13,w1],[w74,w2,w4,w6,w306],[w223,w2,w49,w13,w1],[w29,w171,w8,w4,w0],[w67,w5,w64,w6,w0],[w67,w5,w2,w49,w13],[w5,w15,w2,w107,w0],[w5,w70,w2,w4,w36],[w5,w53,w2,w36,w0],[w5,w53,w2,w26,w0],[w5,w198,w2,w6,w0],[w5,w7,w2,w36,w0],[w5,w7,w2,w26,w0],[w5,w307,w2,w6,w0],[w5,w224,w10,w26,w0],[w5,w133,w2,w49,w0],[w5,w75,w2,w26,w0],[w5,w10,w91,w26,w0],[w5,w61,w14,w6,w0],[w5,w61,w2,w255,w0],[w5,w91,w64,w6,w0],[w5,w14,w2,w76,w0],[w5,w64,w3,w107,w0],[w5,w64,w3,w13],[w5,w2,w116,w6,w13],[w5,w2,w222,w6,w13],[w5,w2,w4,w556,w0],[w5,w2,w78,w36,w0],[w5,w2,w6,w197,w0],[w5,w2,w36,w386,w0],[w5,w2,w26,w107,w0],[w5,w2,w26,w49,w0],[w5,w2,w3,w387,w0],[w5,w2,w3,w76,w13],[w18,w7,w8,w55,w0],[w18,w8,w199,w4,w0],[w18,w172,w4,w60,w0],[w18,w124,w87,w2,w0],[w34,w14,w140,w4,w13],[w141,w7,w8,w3,w0],[w141,w8,w170,w3,w0],[w256,w2,w4,w6,w13],[w52,w20,w2,w3,w13],[w52,w7,w2,w32,w0],[w52,w8,w4,w3,w79]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_0 : LevelN true s8_T 4 s8_d_4_0 := levelStep_fast (nl := 10) (nx := s8_x_3) (decHints s8_P 34 [2212902114071089935,14033265800706530318,16933723787956847306,330043019551503]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_1 : List (List Nat) := [[w52,w14,w2,w4,w13],[w52,w557,w2,w4,w0],[w52,w2,w94,w3,w0],[w388,w19,w14,w0,w1],[w68,w225,w4,w6,w0],[w68,w172,w4,w6,w0],[w11,w8,w4,w6,w80],[w11,w173,w4,w36,w0],[w11,w225,w4,w6,w0],[w11,w226,w4,w36,w0],[w389,w2,w49,w0,w1],[w15,w8,w4,w6,w25],[w15,w124,w87,w2,w1],[w15,w87,w19,w14,w1],[w15,w87,w19,w2,w6],[w15,w19,w14,w109,w1],[w15,w19,w2,w6,w109],[w97,w7,w8,w3,w1],[w97,w7,w9,w3,w1],[w97,w7,w39,w3,w1],[w97,w7,w2,w26,w1],[w63,w7,w21,w3,w1],[w63,w7,w39,w3,w1],[w63,w7,w2,w47,w1],[w142,w7,w2,w32,w1],[w103,w2,w4,w558,w0],[w559,w2,w26,w0,w1],[w20,w64,w3,w0,w22],[w20,w200,w3,w13,w1],[w20,w2,w308,w0,w1],[w20,w2,w134,w13,w1],[w20,w2,w174,w13,w1],[w390,w2,w12,w26,w1],[w70,w31,w4,w36,w1],[w70,w2,w4,w152,w1],[w391,w2,w4,w13,w1],[w392,w8,w4,w3,w0],[w560,w2,w4,w13,w1],[w561,w2,w4,w13,w1],[w562,w2,w4,w0,w1],[w117,w175,w8,w4,w0],[w117,w8,w4,w6,w0],[w117,w2,w4,w13,w1],[w563,w2,w4,w0,w1],[w171,w19,w2,w0,w1],[w564,w2,w3,w0,w1],[w198,w8,w4,w6,w0],[w40,w201,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_1 : LevelN true s8_T 4 s8_d_4_1 := levelStep_fast (nl := 10) (nx := s8_x_3) (decHints s8_P 4 [942562]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_2 : List (List Nat) := [[w40,w21,w3,w57,w1],[w40,w176,w3,w0,w1],[w565,w2,w4,w13,w1],[w125,w2,w4,w13,w1],[w125,w2,w49,w13,w1],[w566,w2,w4,w0,w1],[w257,w2,w4,w153,w1],[w135,w8,w4,w6,w0],[w135,w2,w4,w13,w1],[w17,w258,w2,w4,w0],[w17,w2,w177,w13,w1],[w17,w2,w4,w567,w1],[w17,w2,w4,w153,w1],[w7,w8,w81,w6,w0],[w7,w8,w26,w0,w1],[w7,w8,w3,w154,w1],[w7,w227,w3,w0,w1],[w7,w10,w14,w13,w1],[w7,w19,w14,w6,w0],[w7,w14,w2,w154,w1],[w7,w14,w2,w202,w1],[w7,w9,w26,w0,w1],[w7,w9,w3,w0,w178],[w7,w9,w3,w154,w1],[w7,w21,w32,w0,w1],[w7,w21,w3,w0,w30],[w7,w21,w3,w79,w1],[w7,w39,w26,w0,w1],[w7,w39,w32,w0,w1],[w7,w39,w3,w42,w1],[w7,w41,w3,w0,w22],[w7,w2,w568,w3,w1],[w7,w2,w393,w26,w0],[w7,w2,w309,w3,w1],[w7,w2,w152,w0,w1],[w7,w2,w26,w259,w1],[w7,w2,w26,w0,w1],[w7,w2,w26,w0,w54],[w7,w2,w260,w0,w1],[w7,w2,w32,w310,w1],[w7,w2,w32,w155,w1],[w7,w2,w311,w0,w1],[w7,w2,w47,w42,w1],[w7,w2,w3,w42,w22],[w7,w2,w3,w13,w22],[w126,w10,w14,w13,w1],[w126,w2,w26,w0,w1],[w126,w2,w3,w13,w22]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_2 : LevelN true s8_T 4 s8_d_4_2 := levelStep_fast (nl := 10) (nx := s8_x_3) (decHints s8_P 1 [1]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_3 : List (List Nat) := [[w179,w8,w3,w0,w1],[w179,w9,w3,w0,w1],[w228,w21,w3,w0,w1],[w203,w2,w32,w0,w1],[w394,w14,w4,w13,w1],[w33,w19,w312,w0,w1],[w33,w19,w82,w0,w1],[w73,w10,w3,w0,w54],[w73,w4,w204,w0,w1],[w313,w8,w4,w3,w0],[w8,w569,w4,w3,w0],[w8,w261,w4,w6,w0],[w8,w10,w3,w76,w0],[w8,w262,w4,w6,w0],[w8,w14,w4,w156,w0],[w8,w14,w4,w157,w0],[w8,w14,w4,w76,w0],[w8,w263,w4,w6,w0],[w8,w2,w24,w76,w0],[w8,w385,w4,w3,w0],[w8,w4,w314,w3,w0],[w8,w4,w143,w6,w0],[w8,w4,w6,w0,w118],[w8,w4,w395,w3,w0],[w8,w4,w396,w3,w0],[w8,w4,w3,w397,w0],[w8,w170,w3,w0,w158],[w173,w2,w4,w36,w0],[w398,w10,w9,w3,w0],[w227,w2,w4,w26,w0],[w399,w19,w2,w3,w0],[w180,w4,w36,w0,w1],[w180,w4,w570,w0,w1],[w225,w4,w60,w0,w1],[w95,w10,w3,w0,w45],[w124,w87,w14,w0,w1],[w400,w2,w4,w13,w1],[w87,w401,w2,w3,w1],[w87,w205,w2,w6,w0],[w87,w19,w14,w6,w0],[w144,w14,w4,w6,w0],[w144,w2,w24,w6,w0],[w264,w14,w4,w0,w1],[w264,w14,w4,w13,w1],[w401,w2,w3,w0,w1],[w315,w19,w14,w0,w1],[w315,w19,w2,w6,w0],[w402,w14,w4,w13,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_3 : LevelN true s8_T 4 s8_d_4_3 := levelStep_fast (nl := 10) (nx := s8_x_3) (decHints s8_P 16 [2374789188536133154,57446]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_4 : List (List Nat) := [[w10,w108,w3,w0,w54],[w10,w14,w12,w13,w1],[w10,w14,w86,w13,w1],[w10,w14,w4,w13,w22],[w10,w14,w6,w0,w54],[w10,w14,w119,w0,w1],[w10,w14,w76,w0,w1],[w10,w98,w4,w26,w0],[w10,w98,w3,w0,w54],[w10,w571,w26,w0,w1],[w10,w403,w3,w0,w1],[w19,w404,w14,w0,w1],[w19,w127,w37,w0,w1],[w19,w91,w47,w0,w1],[w19,w14,w85,w0,w1],[w19,w14,w6,w0,w109],[w19,w14,w6,w0,w23],[w19,w2,w85,w6,w0],[w19,w2,w312,w6,w0],[w19,w2,w82,w6,w0],[w19,w2,w6,w0,w405],[w19,w2,w6,w0,w80],[w406,w14,w4,w13,w1],[w61,w14,w4,w13,w1],[w572,w2,w4,w13,w1],[w104,w94,w3,w0,w1],[w127,w31,w4,w13,w1],[w91,w64,w4,w13,w1],[w91,w64,w49,w13,w1],[w91,w39,w4,w13,w1],[w407,w200,w4,w13,w1],[w407,w2,w4,w13,w1],[w14,w65,w4,w13,w1],[w14,w181,w4,w6,w0],[w14,w316,w4,w13,w1],[w14,w200,w4,w13,w1],[w573,w31,w4,w0,w1],[w120,w9,w4,w25,w1],[w574,w39,w4,w0,w1],[w575,w2,w4,w0,w1],[w64,w86,w3,w13,w1],[w64,w4,w26,w0,w1],[w64,w4,w3,w13,w22],[w64,w26,w49,w0,w1],[w64,w3,w76,w13,w1],[w64,w3,w49,w13,w22],[w384,w4,w36,w0,w1],[w408,w2,w4,w6,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_4 : LevelN true s8_T 4 s8_d_4_4 := levelStep_fast (nl := 10) (nx := s8_x_3) (decHints s8_P 17 [198440597326687745,34537772]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_5 : List (List Nat) := [[w65,w94,w3,w0,w1],[w140,w4,w3,w13,w22],[w409,w4,w6,w13,w1],[w409,w4,w26,w0,w1],[w9,w4,w3,w79,w54],[w31,w4,w3,w13,w30],[w21,w229,w3,w0,w1],[w39,w86,w3,w13,w1],[w39,w4,w3,w13,w22],[w39,w94,w3,w0,w1],[w39,w26,w49,w0,w1],[w2,w24,w76,w13,w1],[w2,w12,w26,w265,w1],[w2,w12,w3,w13,w22],[w2,w317,w47,w410,w1],[w2,w86,w47,w13,w1],[w2,w86,w3,w13,w22],[w2,w222,w49,w13,w1],[w2,w4,w411,w0,w266],[w2,w4,w411,w0,w30],[w2,w4,w576,w0,w1],[w2,w4,w6,w0,w412],[w2,w4,w152,w265,w1],[w2,w4,w36,w413,w0],[w2,w4,w36,w0,w266],[w2,w4,w36,w310,w1],[w2,w4,w36,w13,w30],[w2,w4,w26,w414,w0],[w2,w4,w26,w13,w22],[w2,w4,w3,w13,w206],[w2,w4,w159,w80,w1],[w2,w4,w197,w13,w1],[w2,w78,w152,w0,w1],[w2,w78,w26,w0,w1],[w2,w415,w26,w0,w1],[w2,w182,w3,w0,w22],[w2,w94,w47,w0,w1],[w2,w318,w3,w0,w45],[w2,w152,w49,w0,w1],[w2,w26,w577,w0,w1],[w2,w26,w578,w0,w1],[w2,w47,w76,w13,w1],[w2,w3,w183,w416,w1],[w2,w3,w119,w0,w22],[w2,w3,w107,w0,w54],[w2,w3,w76,w0,w22],[w2,w197,w49,w13,w1],[w2,w49,w0,w265,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_5 : LevelN true s8_T 4 s8_d_4_5 := levelStep_fast (nl := 10) (nx := s8_x_3) (decHints s8_P 12 [13907169464739754465,12533]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4 : List (List Nat) := (s8_d_4_0 ++ (s8_d_4_1 ++ (s8_d_4_2 ++ (s8_d_4_3 ++ (s8_d_4_4 ++ s8_d_4_5)))))
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := (LevelN_append s8_l_4_0 (LevelN_append s8_l_4_1 (LevelN_append s8_l_4_2 (LevelN_append s8_l_4_3 (LevelN_append s8_l_4_4 s8_l_4_5)))))
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 288 = s8_d_4.length := by decide +kernel
def s8_d_5_0 : List (List Nat) := [[w305,w2,w4,w6,w13,w1],[w74,w5,w2,w4,w6,w13],[w74,w34,w2,w4,w6,w13],[w74,w70,w2,w4,w13,w1],[w74,w8,w2,w4,w37,w0],[w74,w2,w4,w6,w13,w319],[w74,w2,w4,w37,w13,w1],[w74,w2,w4,w49,w13,w1],[w74,w2,w49,w0,w13,w1],[w74,w2,w49,w13,w1],[w223,w17,w8,w2,w4,w0],[w223,w8,w2,w4,w3,w0],[w579,w180,w4,w3,w0,w1],[w320,w7,w2,w3,w0,w1],[w417,w7,w2,w3,w0,w1],[w69,w7,w8,w3,w0,w1],[w69,w7,w99,w2,w3,w0],[w69,w7,w9,w3,w0,w1],[w69,w7,w21,w3,w0,w1],[w69,w7,w2,w3,w0,w22],[w69,w7,w83,w3,w0,w1],[w69,w321,w2,w3,w0,w1],[w418,w7,w2,w3,w0,w1],[w29,w171,w2,w4,w0,w1],[w29,w17,w8,w2,w4,w0],[w29,w7,w21,w3,w0,w1],[w29,w7,w2,w3,w0,w22],[w29,w203,w2,w3,w0,w1],[w29,w8,w4,w37,w0],[w29,w8,w4,w47,w0],[w29,w8,w4,w3,w100,w0],[w67,w5,w70,w2,w4,w6],[w67,w5,w53,w2,w6,w0],[w67,w5,w7,w2,w6,w0],[w67,w5,w2,w4,w6,w13],[w67,w5,w2,w6,w49,w0],[w67,w7,w2,w6,w0,w1],[w67,w7,w2,w66,w0,w1],[w67,w307,w2,w3,w0,w1],[w67,w8,w2,w4,w47,w0],[w67,w2,w4,w60,w0,w1],[w67,w2,w6,w183,w0,w1],[w322,w53,w2,w3,w0,w1],[w323,w7,w2,w3,w0,w1],[w5,w18,w53,w2,w66,w0],[w5,w18,w40,w2,w3,w0],[w5,w18,w7,w2,w6,w0],[w5,w18,w7,w2,w66,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_0 : LevelN true s8_T 5 s8_d_5_0 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 87 [1157456032043761329,15154589716756701408,13829147154020682447,2454492712137723918,2306036407056806849,16149909235453526030,74855855594463009,86168026070652353]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_1 : List (List Nat) := [[w5,w18,w324,w2,w3,w0],[w5,w18,w61,w2,w3,w0],[w5,w18,w2,w4,w60,w0],[w5,w68,w2,w4,w6,w0],[w5,w11,w75,w2,w3,w1],[w5,w11,w2,w4,w36,w0],[w5,w11,w2,w160,w3,w1],[w5,w15,w10,w14,w0,w1],[w5,w15,w10,w2,w6,w0],[w5,w15,w2,w4,w6,w27],[w5,w15,w2,w4,w6,w13],[w5,w63,w7,w2,w3,w1],[w5,w580,w2,w3,w0,w1],[w5,w53,w2,w3,w0,w30],[w5,w184,w2,w3,w0,w1],[w5,w581,w2,w3,w0,w1],[w5,w198,w2,w3,w0,w1],[w5,w40,w17,w2,w0,w1],[w5,w40,w136,w2,w3,w0],[w5,w40,w8,w3,w0,w1],[w5,w40,w9,w3,w0,w1],[w5,w40,w21,w3,w0,w1],[w5,w40,w2,w6,w3,w0],[w5,w40,w2,w3,w57,w1],[w5,w40,w2,w3,w0,w1],[w5,w40,w2,w3,w0,w45],[w5,w40,w2,w3,w27,w1],[w5,w40,w2,w101,w0,w1],[w5,w40,w83,w3,w0,w1],[w5,w582,w2,w3,w0,w1],[w5,w7,w14,w2,w6,w0],[w5,w7,w2,w6,w3,w13],[w5,w7,w2,w32,w0,w1],[w5,w7,w2,w230,w0,w1],[w5,w7,w2,w3,w0,w71],[w5,w7,w2,w3,w0,w30],[w5,w7,w2,w3,w207,w1],[w5,w7,w2,w3,w79,w1],[w5,w7,w2,w3,w42,w1],[w5,w7,w2,w3,w161,w1],[w5,w7,w2,w3,w13,w1],[w5,w231,w2,w3,w0,w1],[w5,w231,w2,w3,w27,w1],[w5,w583,w2,w3,w0,w1],[w5,w321,w2,w3,w0,w1],[w5,w307,w2,w3,w0,w1],[w5,w267,w2,w3,w27,w1],[w5,w324,w2,w6,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_1 : LevelN true s8_T 5 s8_d_5_1 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 44 [1013330240180650254,1179680465422184720,17397363556276472305,17550772945347964678,174897157685555]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_2 : List (List Nat) := [[w5,w126,w2,w6,w3,w13],[w5,w126,w2,w3,w13,w1],[w5,w228,w2,w3,w0,w1],[w5,w33,w61,w3,w0,w1],[w5,w133,w2,w4,w6,w0],[w5,w8,w61,w3,w0,w1],[w5,w8,w31,w4,w3,w0],[w5,w8,w2,w4,w37,w0],[w5,w185,w2,w4,w3,w0],[w5,w325,w2,w3,w0,w1],[w5,w75,w99,w2,w3,w0],[w5,w75,w2,w3,w0,w22],[w5,w584,w2,w3,w0,w1],[w5,w585,w2,w3,w0,w1],[w5,w419,w61,w2,w3,w0],[w5,w144,w2,w3,w0,w1],[w5,w10,w14,w6,w0],[w5,w10,w2,w26,w0],[w5,w586,w2,w3,w0,w1],[w5,w61,w14,w3,w0,w1],[w5,w61,w9,w3,w0,w1],[w5,w61,w21,w3,w0,w1],[w5,w61,w2,w6,w3,w0],[w5,w61,w2,w3,w0,w206],[w5,w61,w83,w3,w0,w1],[w5,w587,w2,w3,w0,w1],[w5,w14,w21,w4,w6,w0],[w5,w14,w2,w12,w6,w0],[w5,w64,w6,w3,w0],[w5,w145,w2,w4,w6,w0],[w5,w2,w24,w4,w6,w13],[w5,w2,w12,w6,w3,w13],[w5,w2,w12,w3,w0,w71],[w5,w2,w12,w3,w13,w1],[w5,w2,w116,w6,w0],[w5,w2,w50,w3,w0,w71],[w5,w2,w229,w3,w0,w1],[w5,w2,w86,w6,w3,w13],[w5,w2,w86,w3,w13,w1],[w5,w2,w4,w186,w6,w0],[w5,w2,w4,w308,w0,w1],[w5,w2,w4,w6,w0,w162],[w5,w2,w4,w36,w3,w0],[w5,w2,w4,w36,w0],[w5,w2,w4,w26,w0],[w5,w2,w4,w3,w159,w0],[w5,w2,w4,w3,w0,w588],[w5,w2,w78,w3,w0,w71]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_2 : LevelN true s8_T 5 s8_d_5_2 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 115 [2455052081663766529,1228926345893241068,3453171285233951232,17856995910166121665,17938136409002074146,707379623549784336,1233424177145319694,428152236780728546,16285335239805390593,2598300741876515572,17442560242473750318,41]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_3 : List (List Nat) := [[w5,w2,w78,w3,w0,w30],[w5,w2,w232,w3,w0,w1],[w5,w2,w182,w3,w0,w1],[w5,w2,w268,w3,w0,w1],[w5,w2,w160,w3,w27,w1],[w5,w2,w94,w3,w0,w1],[w5,w2,w326,w3,w0,w1],[w5,w2,w6,w3,w119,w0],[w5,w2,w6,w3,w76,w0],[w5,w2,w3,w119,w0,w1],[w5,w2,w3,w204,w0,w1],[w5,w2,w3,w107,w0],[w5,w2,w3,w76,w0],[w5,w2,w3,w76,w0,w1],[w5,w2,w3,w49,w13],[w5,w2,w101,w0,w45],[w420,w2,w4,w3,w0,w71],[w421,w8,w2,w4,w3,w0],[w18,w11,w8,w4,w60,w0],[w18,w11,w172,w4,w3,w0],[w18,w163,w2,w4,w3,w0],[w18,w40,w8,w4,w3,w0],[w18,w17,w8,w2,w4,w0],[w18,w7,w8,w10,w3,w0],[w18,w7,w55,w2,w0,w1],[w18,w7,w19,w2,w3,w0],[w18,w7,w2,w92,w3,w0],[w18,w7,w2,w66,w0,w1],[w18,w7,w2,w3,w0,w22],[w18,w8,w55,w4,w0],[w18,w8,w61,w4,w3,w0],[w18,w8,w65,w4,w3,w0],[w18,w8,w4,w60,w0],[w18,w8,w4,w3,w0,w25],[w18,w199,w2,w4,w0,w1],[w18,w124,w19,w2,w0],[w18,w87,w19,w2,w3,w0],[w18,w144,w2,w4,w3,w0],[w18,w19,w2,w3,w0,w109],[w18,w19,w2,w3,w0,w23],[w18,w181,w2,w4,w3,w0],[w18,w2,w4,w232,w3,w0],[w18,w2,w4,w60,w0,w30],[w18,w2,w4,w3,w0,w233],[w34,w20,w2,w3,w13],[w34,w14,w2,w4,w13],[w34,w140,w2,w4,w3,w13],[w327,w9,w4,w3,w0,w79]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_3 : LevelN true s8_T 5 s8_d_5_3 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 103 [6922245992936930372,3408944525422485550,1207266040962506754,76807879641927682,16216367204978512142,15141487970053332512,16146545891998564560,3396804920705294866,2162256815094645492,16070040697172787681,1088]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_4 : List (List Nat) := [[w141,w7,w2,w3,w0,w1],[w141,w8,w2,w4,w3,w0],[w141,w8,w4,w3,w0],[w141,w8,w4,w3,w0,w25],[w141,w2,w4,w6,w3,w0],[w256,w8,w2,w4,w3,w0],[w256,w2,w4,w6,w0],[w52,w11,w8,w4,w3,w0],[w52,w20,w2,w6,w3,w0],[w52,w224,w2,w4,w3,w0],[w52,w33,w8,w4,w3,w0],[w52,w8,w19,w2,w3,w0],[w52,w8,w14,w4,w3,w0],[w52,w8,w2,w12,w3,w0],[w52,w8,w4,w3,w0,w51],[w52,w121,w2,w4,w3,w0],[w52,w95,w2,w4,w3,w0],[w52,w14,w2,w4,w6,w0],[w52,w102,w2,w4,w3,w0],[w52,w2,w422,w4,w3,w0],[w52,w2,w423,w4,w3,w0],[w52,w2,w4,w6,w3,w13],[w52,w2,w4,w32,w3,w0],[w52,w2,w4,w32,w0],[w52,w2,w4,w32,w0,w23],[w52,w2,w4,w3,w328,w0],[w52,w2,w4,w3,w0,w71],[w52,w2,w4,w3,w79,w1],[w52,w2,w4,w3,w13],[w52,w2,w4,w3,w13,w1],[w52,w2,w4,w3,w202,w1],[w122,w20,w70,w2,w3,w1],[w122,w20,w2,w3,w13,w1],[w122,w164,w2,w4,w3,w1],[w122,w14,w2,w4,w13,w1],[w122,w2,w3,w76,w0,w1],[w122,w2,w3,w49,w13,w1],[w208,w2,w4,w36,w0,w1],[w589,w2,w4,w32,w0,w1],[w590,w2,w4,w32,w0,w1],[w591,w2,w4,w3,w0,w1],[w592,w269,w2,w3,w0,w1],[w424,w7,w2,w3,w0,w1],[w329,w46,w2,w4,w0,w1],[w329,w120,w2,w4,w0,w1],[w593,w17,w2,w4,w0,w1],[w388,w19,w2,w3,w0,w1],[w187,w8,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_4 : LevelN true s8_T 5 s8_d_5_4 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 83 [2439331579288298079,1307135913778882034,16093036112298251103,2315646314852850112,630752737860646191,1382977751415194252,1058629591145439246,9042392259293201,2108705]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_5 : List (List Nat) := [[w187,w10,w14,w4,w0,w1],[w187,w14,w2,w4,w0,w1],[w187,w9,w4,w3,w0,w1],[w84,w7,w8,w3,w0,w1],[w84,w7,w9,w3,w0,w1],[w84,w8,w4,w6,w3,w0],[w84,w8,w78,w3,w0,w1],[w234,w87,w2,w3,w0,w1],[w234,w87,w2,w3,w1],[w234,w2,w94,w3,w0,w1],[w235,w40,w2,w3,w0,w1],[w235,w7,w2,w3,w0,w1],[w235,w2,w78,w3,w0,w1],[w425,w8,w4,w3,w0,w1],[w68,w11,w8,w4,w6,w0],[w68,w15,w8,w4,w6,w0],[w68,w8,w4,w60,w0,w1],[w68,w8,w4,w6,w0],[w68,w225,w4,w3,w0,w1],[w68,w172,w4,w3,w0,w1],[w68,w2,w4,w6,w0,w188],[w68,w2,w4,w6,w0,w30],[w68,w2,w4,w36,w0,w1],[w68,w2,w4,w66,w0,w1],[w68,w2,w4,w159,w0,w1],[w594,w2,w4,w3,w0,w1],[w595,w2,w4,w3,w0,w1],[w596,w20,w2,w3,w0,w1],[w146,w17,w2,w4,w0,w1],[w146,w2,w4,w36,w0,w30],[w330,w8,w4,w3,w0,w1],[w11,w15,w8,w4,w6,w0],[w11,w20,w2,w3,w0,w30],[w11,w70,w2,w4,w36,w1],[w11,w331,w9,w4,w0,w30],[w11,w17,w8,w4,w0,w1],[w11,w17,w9,w4,w0,w1],[w11,w17,w2,w4,w51,w1],[w11,w7,w21,w3,w0,w1],[w11,w7,w2,w44,w3,w1],[w11,w105,w8,w4,w3,w1],[w11,w105,w9,w4,w3,w1],[w11,w597,w2,w4,w3,w1],[w11,w139,w4,w36,w0,w1],[w11,w93,w120,w9,w4,w1],[w11,w93,w4,w3,w42,w1],[w11,w147,w4,w3,w0,w1],[w11,w8,w24,w4,w6,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_5 : LevelN true s8_T 5 s8_d_5_5 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 65 [7490162315576831758,136815951571914226,6481558446702266159,6481558502447645216,1756649105932551839,14908892913741584,2500607423667966209,1583]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_6 : List (List Nat) := [[w11,w8,w4,w236,w0,w1],[w11,w8,w4,w36,w0,w1],[w11,w8,w4,w37,w0,w1],[w11,w8,w4,w47,w0,w1],[w11,w8,w4,w3,w57,w1],[w11,w8,w4,w3,w0,w237],[w11,w8,w4,w3,w0,w45],[w11,w8,w4,w3,w0,w158],[w11,w8,w4,w3,w27,w1],[w11,w8,w4,w3,w80,w1],[w11,w173,w4,w3,w0,w1],[w11,w173,w4,w3,w0,w30],[w11,w201,w4,w3,w0,w1],[w11,w185,w4,w3,w0,w1],[w11,w598,w4,w3,w0,w1],[w11,w599,w4,w3,w0,w1],[w11,w225,w4,w3,w0,w1],[w11,w226,w4,w3,w0,w30],[w11,w172,w4,w6,w3,w0],[w11,w10,w2,w3,w57,w1],[w11,w120,w9,w4,w0,w1],[w11,w56,w4,w36,w0,w1],[w11,w181,w4,w3,w0,w1],[w11,w9,w4,w36,w0,w1],[w11,w9,w4,w36,w0,w30],[w11,w9,w4,w37,w0,w1],[w11,w9,w4,w47,w0,w1],[w11,w9,w4,w3,w57,w1],[w11,w9,w4,w3,w0,w54],[w11,w9,w4,w3,w27,w1],[w11,w9,w4,w3,w80,w1],[w11,w31,w4,w36,w0,w1],[w11,w21,w12,w3,w0,w1],[w11,w21,w4,w3,w57,w1],[w11,w21,w4,w3,w27,w1],[w11,w2,w50,w47,w0,w1],[w11,w2,w62,w4,w36,w0],[w11,w2,w4,w6,w80,w1],[w11,w2,w4,w152,w0,w1],[w11,w2,w4,w36,w0,w1],[w11,w2,w4,w426,w0,w1],[w11,w2,w4,w26,w0,w1],[w11,w2,w4,w3,w600,w1],[w11,w176,w4,w3,w0,w1],[w11,w83,w4,w3,w57,w1],[w11,w83,w4,w3,w27,w1],[w11,w209,w4,w3,w0,w1],[w11,w270,w4,w3,w0,w30]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_6 : LevelN true s8_T 5 s8_d_5_6 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 37 [17447338512980332064,8498317370982870833,16286413603293491202,17488073246225265170,31638045]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_7 : List (List Nat) := [[w11,w427,w4,w3,w0,w1],[w428,w2,w4,w3,w57,w1],[w429,w8,w4,w3,w0,w1],[w271,w8,w4,w3,w0,w1],[w271,w83,w4,w3,w0,w1],[w601,w103,w2,w4,w3,w0],[w602,w2,w4,w3,w0,w1],[w163,w53,w2,w3,w0,w1],[w163,w10,w2,w3,w0,w1],[w163,w2,w4,w6,w3,w0],[w163,w2,w4,w3,w0,w1],[w210,w8,w2,w4,w6,w0],[w210,w2,w4,w6,w13,w1],[w28,w20,w2,w3,w13,w1],[w28,w7,w9,w3,w51,w1],[w28,w7,w2,w32,w0,w1],[w28,w7,w2,w3,w128,w1],[w28,w8,w14,w4,w6,w0],[w28,w144,w2,w3,w0,w1],[w28,w14,w2,w4,w13,w1],[w28,w2,w94,w3,w0,w1],[w272,w14,w2,w4,w0,w1],[w389,w2,w4,w26,w0,w1],[w211,w273,w2,w4,w0,w1],[w211,w46,w2,w4,w0,w1],[w211,w2,w4,w430,w0,w1],[w211,w2,w4,w36,w0,w1],[w15,w332,w2,w4,w0,w1],[w15,w106,w8,w4,w0,w1],[w15,w106,w9,w4,w0,w1],[w15,w46,w19,w2,w0,w1],[w15,w333,w2,w4,w0,w1],[w15,w238,w2,w59,w0,w1],[w15,w238,w2,w274,w0,w1],[w15,w239,w2,w44,w0,w1],[w15,w239,w2,w177,w0,w1],[w15,w72,w14,w4,w0,w1],[w15,w8,w55,w4,w0,w1],[w15,w8,w10,w4,w6,w0],[w15,w8,w104,w4,w0,w1],[w15,w8,w4,w60,w0,w1],[w15,w8,w4,w3,w25,w1],[w15,w95,w10,w4,w0,w1],[w15,w124,w19,w2,w0,w1],[w15,w124,w2,w4,w0,w1],[w15,w55,w9,w4,w0,w1],[w15,w55,w2,w4,w25,w1],[w15,w431,w2,w4,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_7 : LevelN true s8_T 5 s8_d_5_7 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 39 [2207009275096708592,2688894306120458785,1256770531951181838,969272291570]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_8 : List (List Nat) := [[w15,w87,w19,w2,w3,w1],[w15,w10,w108,w4,w0,w1],[w15,w10,w14,w4,w25,w1],[w15,w10,w102,w4,w0,w1],[w15,w19,w14,w4,w0,w1],[w15,w19,w14,w0,w1],[w15,w19,w2,w4,w6,w0],[w15,w19,w2,w43,w0,w1],[w15,w19,w2,w6,w0],[w15,w19,w2,w3,w109,w1],[w15,w104,w9,w4,w0,w1],[w15,w212,w2,w4,w0,w1],[w15,w275,w2,w4,w0,w1],[w15,w14,w21,w4,w0,w1],[w15,w14,w41,w4,w0,w1],[w15,w14,w189,w4,w0,w1],[w15,w14,w2,w4,w27,w1],[w15,w14,w2,w4,w118,w1],[w15,w14,w2,w4,w25,w1],[w15,w9,w4,w60,w0,w1],[w15,w9,w4,w3,w25,w1],[w15,w2,w334,w4,w0,w1],[w15,w2,w92,w4,w6,w0],[w15,w2,w4,w432,w0,w1],[w15,w2,w4,w6,w0,w188],[w15,w2,w4,w6,w0,w30],[w15,w2,w4,w6,w0,w22],[w15,w2,w4,w6,w27,w1],[w15,w2,w4,w6,w25,w1],[w15,w2,w4,w36,w0,w1],[w15,w2,w4,w66,w27,w1],[w15,w2,w4,w276,w0,w1],[w15,w2,w4,w26,w0,w1],[w15,w2,w4,w159,w0,w1],[w15,w2,w4,w107,w0,w1],[w15,w2,w49,w13,w1],[w603,w20,w2,w6,w0,w1],[w38,w17,w2,w44,w0,w1],[w38,w7,w2,w3,w0,w22],[w38,w31,w4,w3,w0,w30],[w38,w39,w4,w3,w0,w22],[w38,w2,w12,w3,w0,w22],[w38,w2,w4,w36,w0,w30],[w38,w2,w4,w26,w0,w22],[w38,w2,w4,w3,w0,w206],[w97,w7,w10,w2,w3,w1],[w97,w7,w2,w4,w3,w1],[w97,w7,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_8 : LevelN true s8_T 5 s8_d_5_8 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 78 [16203703071111772882,37711397152228054,8788826753622610465,16288983495157346528,16081816672815669506,16213227974760213793,2585363058813636609,2351426604140052238,2465869582]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_9 : List (List Nat) := [[w97,w7,w2,w3,w1,w22],[w97,w8,w4,w3,w0,w1],[w97,w75,w2,w4,w3,w1],[w97,w9,w4,w3,w0,w1],[w97,w39,w4,w3,w0,w1],[w97,w2,w4,w26,w0,w1],[w433,w7,w2,w4,w3,w1],[w63,w46,w7,w2,w3,w1],[w63,w434,w2,w4,w0,w1],[w63,w17,w2,w4,w0,w1],[w63,w7,w9,w4,w3,w1],[w63,w7,w2,w24,w3,w1],[w63,w7,w2,w3,w1,w48],[w63,w105,w2,w4,w3,w1],[w63,w9,w4,w3,w23,w1],[w63,w31,w4,w3,w0,w1],[w63,w21,w4,w3,w0,w1],[w63,w39,w4,w3,w0,w1],[w63,w2,w4,w36,w0,w1],[w63,w2,w4,w37,w0,w1],[w63,w2,w4,w47,w0,w1],[w63,w2,w4,w3,w57,w1],[w142,w19,w2,w3,w0,w1],[w142,w2,w4,w32,w0,w1],[w604,w2,w4,w3,w0,w1],[w605,w2,w4,w3,w0,w1],[w103,w606,w2,w4,w3,w0],[w103,w31,w4,w3,w1],[w103,w41,w2,w4,w3,w0],[w103,w2,w44,w3,w0],[w103,w2,w4,w37,w1],[w240,w7,w2,w3,w0,w1],[w240,w64,w3,w49,w0,w1],[w240,w2,w3,w183,w0,w1],[w607,w20,w2,w3,w0,w1],[w608,w2,w4,w26,w0,w1],[w332,w7,w2,w3,w0,w1],[w609,w2,w4,w36,w0,w1],[w148,w17,w2,w4,w0,w1],[w148,w2,w85,w4,w0,w1],[w148,w2,w4,w3,w0,w54],[w435,w8,w4,w3,w0,w1],[w106,w73,w4,w43,w0,w1],[w106,w610,w4,w3,w0,w1],[w106,w2,w4,w36,w0,w1],[w611,w2,w4,w3,w0,w1],[w277,w20,w2,w3,w13,w1],[w277,w190,w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_9 : LevelN true s8_T 5 s8_d_5_9 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 46 [17454033758609144159,15214186425145565346,17443516784926818547,144680603504087168,661171215888]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_10 : List (List Nat) := [[w436,w2,w157,w3,w0,w1],[w437,w7,w2,w3,w0,w1],[w20,w438,w2,w3,w0,w1],[w20,w70,w164,w2,w3,w1],[w20,w70,w2,w37,w1],[w20,w70,w2,w3,w191,w1],[w20,w164,w2,w3,w0,w1],[w20,w40,w2,w3,w0,w1],[w20,w17,w2,w6,w0,w1],[w20,w7,w2,w3,w13,w1],[w20,w126,w2,w3,w13,w1],[w20,w612,w2,w3,w0,w1],[w20,w61,w2,w3,w0,w1],[w20,w613,w2,w3,w0,w1],[w20,w64,w3,w0,w1],[w20,w614,w2,w3,w0,w1],[w20,w65,w2,w3,w0,w1],[w20,w316,w2,w3,w0,w1],[w20,w31,w3,w0,w1],[w20,w39,w3,w0,w1],[w20,w2,w615,w3,w0,w1],[w20,w2,w85,w6,w0,w1],[w20,w2,w12,w3,w13,w1],[w20,w2,w86,w3,w13,w1],[w20,w2,w186,w6,w0,w1],[w20,w2,w82,w6,w0,w1],[w20,w2,w6,w134,w0,w1],[w20,w2,w6,w3,w0,w54],[w20,w2,w6,w0,w162,w1],[w20,w2,w6,w0,w80,w1],[w20,w2,w156,w3,w0,w1],[w20,w2,w37,w0,w1],[w20,w2,w241,w3,w0,w1],[w20,w2,w134,w0,w1],[w20,w2,w47,w0,w1],[w20,w2,w3,w183,w13,w1],[w20,w2,w3,w616,w0,w1],[w20,w2,w3,w119,w0,w1],[w20,w2,w3,w119,w13,w1],[w20,w2,w3,w76,w0,w1],[w20,w2,w3,w0,w617,w1],[w20,w2,w3,w0,w25,w1],[w20,w2,w3,w0,w416,w1],[w20,w2,w3,w0,w30],[w20,w2,w3,w0,w22],[w20,w2,w3,w191,w13,w1],[w20,w2,w3,w23,w13,w1],[w20,w2,w3,w13,w278,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_10 : LevelN true s8_T 5 s8_d_5_10 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 66 [2166233680201125392,16145688411172244575,16144876959101292049,76596386107235861,5039534451335487262,11965484174824201984,286464]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_11 : List (List Nat) := [[w438,w2,w4,w3,w0,w1],[w390,w2,w4,w26,w0,w1],[w70,w2,w4,w36,w0,w1],[w70,w2,w4,w36,w1],[w70,w2,w4,w36,w1,w30],[w391,w2,w4,w6,w0,w1],[w392,w2,w4,w3,w0,w1],[w618,w2,w4,w3,w0,w1],[w164,w8,w2,w4,w3,w0],[w164,w2,w4,w3,w0,w35],[w164,w2,w4,w3,w13,w1],[w439,w7,w2,w0,w1,w22],[w619,w17,w2,w4,w0,w1],[w242,w117,w2,w4,w0,w1],[w242,w17,w8,w4,w0,w1],[w242,w17,w9,w4,w0,w1],[w242,w17,w2,w274,w0,w1],[w440,w17,w2,w4,w0,w1],[w440,w2,w4,w3,w0,w1],[w620,w17,w2,w4,w0,w1],[w621,w10,w4,w3,w0,w1],[w622,w17,w2,w4,w0,w1],[w117,w175,w2,w4,w0,w1],[w117,w17,w8,w4,w0,w1],[w117,w17,w9,w4,w0,w1],[w117,w8,w4,w3,w0,w1],[w117,w2,w4,w268,w0,w1],[w117,w2,w4,w6,w0,w1],[w441,w17,w2,w4,w0,w1],[w441,w2,w4,w3,w0,w1],[w442,w8,w4,w3,w0,w1],[w171,w8,w2,w4,w0,w1],[w171,w9,w2,w4,w0,w1],[w171,w2,w4,w0,w1,w35],[w53,w7,w2,w3,w42,w1],[w53,w8,w2,w3,w0,w45],[w53,w2,w213,w3,w0,w1],[w53,w2,w86,w3,w13,w1],[w53,w2,w4,w36,w0,w1],[w53,w2,w4,w26,w0,w1],[w53,w2,w110,w3,w0,w1],[w53,w2,w3,w0,w1,w158],[w53,w2,w3,w0,w35,w45],[w184,w8,w4,w3,w0,w1],[w184,w121,w4,w3,w0,w1],[w184,w2,w3,w0,w1,w48],[w243,w17,w2,w4,w0,w1],[w623,w2,w4,w3,w13,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_11 : LevelN true s8_T 5 s8_d_5_11 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 65 [15416964183555256078,1216158747851690208,1324636709515768124,17946794977191207201,3432009069289858704,7425870977857089901,14699695316306764337,58866]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_12 : List (List Nat) := [[w198,w8,w4,w3,w0,w1],[w198,w2,w4,w6,w0,w1],[w443,w17,w2,w4,w0,w1],[w244,w7,w2,w3,w0,w1],[w244,w2,w12,w3,w0,w1],[w40,w17,w8,w4,w0,w1],[w40,w17,w9,w4,w0,w1],[w40,w136,w8,w4,w3,w0],[w40,w8,w4,w6,w3,w0],[w40,w8,w4,w3,w0,w45],[w40,w8,w4,w101,w0,w1],[w40,w8,w3,w0,w1,w48],[w40,w19,w3,w0,w1],[w40,w9,w4,w101,w0,w1],[w40,w9,w3,w0,w1,w48],[w40,w21,w12,w3,w0,w1],[w40,w2,w44,w3,w0,w1],[w40,w2,w4,w335,w0,w1],[w40,w2,w4,w3,w27,w1],[w40,w2,w4,w3,w13,w1],[w444,w8,w4,w3,w0,w1],[w624,w2,w4,w32,w0,w1],[w445,w73,w2,w4,w0,w1],[w445,w2,w4,w32,w0,w1],[w625,w2,w4,w3,w0,w1],[w626,w2,w4,w36,w0,w1],[w273,w7,w2,w32,w0,w1],[w273,w2,w12,w32,w0,w1],[w46,w7,w73,w2,w0,w1],[w46,w7,w2,w32,w0,w1],[w46,w7,w2,w3,w42,w1],[w46,w192,w2,w4,w0,w1],[w46,w133,w2,w4,w0,w1],[w46,w73,w10,w4,w0,w1],[w46,w73,w104,w4,w0,w1],[w46,w73,w2,w12,w0,w1],[w46,w8,w50,w3,w0,w1],[w46,w9,w50,w3,w0,w1],[w46,w2,w12,w32,w0,w1],[w46,w2,w58,w221,w1,w16],[w46,w2,w4,w36,w0,w1],[w46,w2,w4,w26,w0,w1],[w46,w2,w94,w3,w0,w1],[w125,w33,w2,w4,w0,w1],[w125,w2,w86,w4,w13,w1],[w125,w2,w4,w6,w0,w1],[w125,w2,w4,w6,w13,w1],[w125,w2,w4,w88,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_12 : LevelN true s8_T 5 s8_d_5_12 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 51 [17429546467962368242,3448056258793367200,16068878938800128525,16150524239604089504,12754844015948464672,4212039455]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_13 : List (List Nat) := [[w125,w2,w4,w0,w13,w1],[w125,w2,w4,w13,w1],[w333,w7,w2,w3,w0,w1],[w238,w2,w336,w0,w1],[w257,w9,w2,w4,w0,w1],[w257,w2,w4,w0,w42,w1],[w257,w2,w4,w0,w1],[w135,w33,w2,w4,w0,w1],[w135,w8,w4,w3,w0,w1],[w135,w9,w4,w3,w0,w1],[w135,w2,w4,w60,w0,w1],[w135,w2,w4,w6,w0,w1],[w135,w2,w4,w0,w79,w1],[w279,w8,w4,w3,w0,w1],[w279,w9,w4,w3,w0,w1],[w175,w17,w8,w2,w4,w0],[w175,w17,w2,w177,w0,w1],[w175,w17,w2,w4,w0,w35],[w175,w17,w2,w4,w13,w1],[w627,w17,w2,w4,w0,w1],[w280,w17,w2,w4,w0,w1],[w280,w2,w4,w32,w0,w1],[w280,w2,w4,w3,w0,w1],[w280,w2,w4,w0,w1],[w239,w2,w337,w0,w1],[w434,w2,w4,w0,w1],[w17,w136,w8,w2,w4,w0],[w17,w224,w2,w4,w0,w1],[w17,w33,w8,w4,w0,w1],[w17,w33,w137,w2,w0,w1],[w17,w33,w9,w4,w0,w1],[w17,w73,w2,w4,w0,w1],[w17,w8,w19,w2,w0,w1],[w17,w8,w14,w4,w0,w1],[w17,w8,w9,w2,w4,w0],[w17,w8,w2,w4,w6,w0],[w17,w8,w2,w4,w0,w1],[w17,w8,w2,w4,w0,w45],[w17,w8,w2,w170,w0,w1],[w17,w8,w4,w111,w0,w1],[w17,w8,w4,w0,w51,w1],[w17,w446,w2,w4,w0,w1],[w17,w121,w2,w4,w0,w1],[w17,w95,w2,w4,w0,w1],[w17,w10,w2,w111,w0,w1],[w17,w19,w2,w0,w1],[w17,w628,w2,w4,w0,w1],[w17,w108,w2,w4,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_13 : LevelN true s8_T 5 s8_d_5_13 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 60 [1022874838626098961,18014168853066682848,17357214849340215585,17443252925251064118,7395175458790269210,73167406626860577]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_14 : List (List Nat) := [[w17,w14,w9,w4,w0,w1],[w17,w102,w2,w4,w0,w1],[w17,w193,w2,w4,w0,w1],[w17,w9,w2,w4,w0,w1],[w17,w9,w2,w4,w0,w35],[w17,w9,w4,w111,w0,w1],[w17,w9,w4,w0,w51,w1],[w17,w129,w2,w4,w0,w1],[w17,w21,w2,w12,w0,w1],[w17,w21,w2,w4,w0,w1],[w17,w165,w2,w4,w0,w1],[w17,w629,w2,w4,w0,w1],[w17,w41,w2,w4,w0,w1],[w17,w2,w630,w4,w0,w1],[w17,w2,w83,w4,w0,w1],[w17,w2,w422,w4,w0,w1],[w17,w2,w423,w4,w0,w1],[w17,w2,w98,w4,w0,w1],[w17,w2,w631,w4,w0,w1],[w17,w2,w44,w0,w1],[w17,w2,w177,w0,w1],[w17,w2,w59,w111,w0,w1],[w17,w2,w59,w0,w51,w1],[w17,w2,w59,w0,w1],[w17,w2,w274,w0,w1],[w17,w2,w4,w281,w0,w1],[w17,w2,w4,w94,w0,w1],[w17,w2,w4,w632,w0,w1],[w17,w2,w4,w338,w0,w1],[w17,w2,w4,w110,w0,w1],[w17,w2,w4,w447,w0,w1],[w17,w2,w4,w633,w0,w1],[w17,w2,w4,w6,w0,w35],[w17,w2,w4,w6,w13,w1],[w17,w2,w4,w112,w0,w1],[w17,w2,w4,w32,w0,w1],[w17,w2,w4,w328,w0,w1],[w17,w2,w4,w0,w282,w1],[w17,w2,w4,w0,w71,w1],[w17,w2,w4,w0,w89,w1],[w17,w2,w4,w0,w128,w1],[w17,w2,w4,w0,w42,w1],[w17,w2,w4,w27,w1],[w17,w2,w4,w25,w1],[w17,w2,w4,w13,w1],[w634,w2,w4,w3,w0,w1],[w635,w2,w4,w3,w1,w16],[w7,w448,w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_14 : LevelN true s8_T 5 s8_d_5_14 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 31 [16291332806181695249,1288643098528965136,148087925733723666]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_15 : List (List Nat) := [[w7,w449,w2,w3,w0,w1],[w7,w339,w2,w3,w0,w1],[w7,w450,w2,w3,w0,w1],[w7,w72,w33,w3,w0,w1],[w7,w72,w93,w2,w3,w1],[w7,w72,w14,w3,w0,w1],[w7,w72,w2,w3,w42,w1],[w7,w214,w2,w3,w0,w1],[w7,w33,w21,w3,w0,w1],[w7,w133,w2,w3,w0,w1],[w7,w283,w2,w3,w0,w1],[w7,w73,w10,w3,w0,w1],[w7,w451,w21,w2,w3,w1],[w7,w93,w10,w9,w3,w1],[w7,w8,w55,w3,w0,w1],[w7,w8,w81,w3,w0,w1],[w7,w8,w10,w6,w3,w0],[w7,w8,w14,w4,w6,w0],[w7,w8,w2,w24,w6,w0],[w7,w8,w3,w0,w25,w1],[w7,w8,w3,w0,w1,w22],[w7,w258,w4,w3,w0,w1],[w7,w95,w10,w3,w0,w1],[w7,w124,w2,w3,w0,w1],[w7,w55,w81,w2,w0,w1],[w7,w55,w10,w14,w0,w1],[w7,w55,w14,w2,w0,w1],[w7,w55,w9,w3,w0,w1],[w7,w166,w10,w2,w0,w1],[w7,w166,w2,w4,w0,w1],[w7,w99,w10,w9,w3,w0],[w7,w81,w9,w3,w0,w1],[w7,w81,w2,w6,w0,w1],[w7,w205,w2,w3,w0,w1],[w7,w452,w2,w3,w0,w1],[w7,w340,w2,w3,w0,w1],[w7,w10,w108,w3,w0,w1],[w7,w10,w14,w6,w0,w1],[w7,w10,w102,w3,w0,w1],[w7,w10,w9,w3,w0,w22],[w7,w10,w9,w3,w42,w1],[w7,w10,w129,w3,w0,w1],[w7,w10,w41,w3,w0,w1],[w7,w10,w2,w26,w0,w1],[w7,w10,w2,w3,w149,w1],[w7,w10,w2,w3,w42,w1],[w7,w10,w2,w3,w13,w1],[w7,w10,w98,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_15 : LevelN true s8_T 5 s8_d_5_15 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 48 [15307474734094397186,4592546097918890224,17376559517678948594,1322636275681406739,17906197706166832956,1004940369539953238,3728817451491178]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_16 : List (List Nat) := [[w7,w19,w14,w3,w0,w1],[w7,w19,w2,w6,w3,w0],[w7,w284,w2,w3,w0,w1],[w7,w137,w9,w3,w0,w1],[w7,w212,w2,w3,w0,w1],[w7,w14,w21,w3,w0,w1],[w7,w14,w2,w4,w13,w1],[w7,w14,w2,w66,w0,w1],[w7,w190,w2,w3,w0,w1],[w7,w150,w2,w3,w0,w1],[w7,w9,w2,w3,w0,w22],[w7,w9,w59,w3,w0,w1],[w7,w9,w92,w3,w0,w1],[w7,w9,w4,w32,w0,w1],[w7,w9,w4,w3,w79,w1],[w7,w9,w3,w0,w25,w1],[w7,w9,w3,w0,w1,w22],[w7,w21,w2,w3,w161,w1],[w7,w21,w3,w0,w51,w1],[w7,w21,w3,w0,w1,w35],[w7,w145,w2,w3,w0,w1],[w7,w113,w2,w3,w0,w1],[w7,w2,w334,w3,w0,w1],[w7,w2,w285,w32,w0,w1],[w7,w2,w285,w3,w0,w1],[w7,w2,w24,w6,w0,w35],[w7,w2,w24,w6,w13,w1],[w7,w2,w24,w112,w0,w1],[w7,w2,w24,w32,w0,w1],[w7,w2,w24,w3,w42,w1],[w7,w2,w341,w3,w0,w1],[w7,w2,w194,w3,w0,w1],[w7,w2,w342,w4,w3,w1],[w7,w2,w286,w3,w0,w1],[w7,w2,w453,w3,w0,w1],[w7,w2,w92,w6,w3,w0],[w7,w2,w4,w110,w3,w1],[w7,w2,w4,w195,w0,w1],[w7,w2,w4,w36,w0,w1],[w7,w2,w4,w26,w0,w1],[w7,w2,w4,w3,w149,w1],[w7,w2,w4,w3,w153,w1],[w7,w2,w4,w3,w42,w1],[w7,w2,w4,w3,w454,w1],[w7,w2,w4,w3,w161,w1],[w7,w2,w4,w3,w455,w1],[w7,w2,w167,w3,w42,w1],[w7,w2,w6,w3,w0,w22]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_16 : LevelN true s8_T 5 s8_d_5_16 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 50 [2532146137452710896,17511032214034837552,13619264536531069453,4111218906966979759,165509683216595103,11592092946342545090,7]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_17 : List (List Nat) := [[w7,w2,w276,w3,w0,w1],[w7,w2,w26,w3,w0,w1],[w7,w2,w26,w0,w1],[w7,w2,w26,w0,w1,w22],[w7,w2,w32,w0,w23,w1],[w7,w2,w32,w0,w1,w48],[w7,w2,w3,w107,w0,w1],[w7,w2,w3,w259,w1,w22],[w7,w2,w3,w0,w287,w1],[w7,w2,w3,w0,w1,w178],[w7,w2,w3,w0,w1,w456],[w7,w2,w3,w0,w1,w457],[w7,w2,w3,w0,w1,w458],[w7,w2,w3,w0,w1,w343],[w7,w2,w3,w0,w22,w16],[w7,w2,w3,w154,w1],[w7,w2,w3,w42,w1,w48],[w7,w2,w3,w161,w1],[w7,w2,w3,w202,w1],[w636,w2,w4,w3,w0,w1],[w231,w2,w58,w3,w0,w1],[w231,w2,w4,w3,w27,w1],[w231,w2,w3,w0,w1],[w321,w10,w2,w3,w0,w1],[w637,w2,w4,w3,w0,w1],[w638,w2,w4,w3,w153,w1],[w639,w2,w4,w3,w0,w1],[w126,w10,w2,w3,w13,w1],[w126,w14,w2,w4,w13,w1],[w126,w2,w24,w6,w13,w1],[w245,w113,w2,w3,w0,w1],[w640,w2,w3,w0,w1],[w269,w2,w3,w0,w27,w1],[w179,w10,w2,w3,w0,w1],[w179,w10,w2,w3,w25,w1],[w179,w2,w50,w3,w0,w1],[w179,w2,w4,w3,w25,w1],[w179,w2,w3,w0,w1],[w641,w2,w4,w3,w0,w1],[w228,w9,w4,w3,w0,w1],[w459,w2,w44,w3,w0,w1],[w459,w2,w4,w3,w130,w1],[w203,w8,w2,w3,w0,w1],[w203,w9,w2,w3,w0,w1],[w203,w2,w3,w0,w1,w35],[w642,w2,w4,w3,w13,w1],[w105,w19,w2,w3,w0,w1],[w105,w41,w2,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_17 : LevelN true s8_T 5 s8_d_5_17 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 80 [724501382364863987,4573107725784551647,8722892537546636017,8858928012333128764,3729329658866855731,4898719255107941313,17313795949676638001,3547306944859529184,17331820655907050415,7998940761698541325,8621132327485721]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_18 : List (List Nat) := [[w105,w2,w4,w32,w0,w1],[w105,w2,w4,w3,w89,w1],[w105,w2,w4,w3,w42,w1],[w643,w2,w4,w32,w0,w1],[w644,w2,w4,w3,w0,w1],[w72,w75,w2,w3,w0,w1],[w72,w645,w2,w3,w0,w1],[w72,w120,w2,w4,w0,w1],[w72,w2,w160,w3,w0,w1],[w394,w2,w4,w3,w13,w1],[w214,w2,w646,w3,w0,w1],[w214,w2,w3,w0,w647,w1],[w214,w2,w3,w0,w23,w1],[w648,w2,w4,w3,w0,w1],[w649,w2,w4,w3,w0,w1],[w224,w10,w4,w26,w0,w1],[w224,w2,w4,w82,w0,w1],[w650,w2,w4,w37,w0,w1],[w33,w147,w4,w3,w0,w1],[w33,w8,w4,w82,w0,w1],[w33,w8,w4,w3,w0,w45],[w33,w344,w4,w3,w0,w1],[w33,w10,w4,w143,w0,w1],[w33,w10,w4,w26,w0,w1],[w33,w10,w3,w0,w1,w54],[w33,w10,w3,w0,w1,w45],[w33,w150,w4,w3,w0,w1],[w33,w9,w4,w82,w0,w1],[w33,w9,w4,w3,w0,w54],[w33,w215,w4,w3,w0,w1],[w33,w288,w4,w3,w0,w1],[w33,w21,w12,w3,w0,w1],[w33,w165,w4,w3,w0,w1],[w33,w113,w4,w3,w0,w1],[w33,w2,w4,w186,w0,w1],[w33,w2,w4,w143,w0,w1],[w33,w2,w4,w82,w79,w1],[w33,w216,w4,w3,w0,w1],[w651,w2,w4,w3,w0,w1],[w652,w2,w4,w3,w0,w1],[w192,w10,w4,w3,w0,w1],[w192,w2,w4,w43,w0,w1],[w192,w2,w4,w88,w0,w1],[w653,w2,w4,w3,w0,w1],[w654,w2,w4,w47,w0,w1],[w133,w2,w12,w3,w0,w1],[w133,w2,w4,w43,w0,w1],[w133,w2,w4,w66,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_18 : LevelN true s8_T 5 s8_d_5_18 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 23 [224278656627470094,17497600298773671694,219278336856]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_19 : List (List Nat) := [[w655,w2,w4,w3,w0,w1],[w283,w2,w12,w3,w0,w1],[w656,w2,w4,w3,w0,w1],[w73,w55,w10,w4,w0,w1],[w73,w10,w12,w3,w0,w1],[w73,w10,w4,w43,w0,w1],[w73,w10,w4,w3,w0,w22],[w73,w61,w4,w3,w0,w1],[w73,w65,w4,w3,w0,w1],[w73,w2,w4,w138,w0,w1],[w73,w2,w4,w196,w0,w1],[w73,w2,w4,w82,w0,w1],[w73,w2,w4,w3,w0,w54],[w73,w2,w4,w460,w0,w1],[w461,w127,w2,w4,w0,w1],[w657,w2,w4,w3,w0,w1],[w658,w2,w4,w3,w0,w1],[w289,w8,w4,w3,w0,w1],[w289,w9,w4,w3,w0,w1],[w659,w2,w4,w3,w0,w1],[w660,w41,w4,w3,w0,w1],[w661,w2,w4,w3,w27,w1],[w662,w21,w4,w3,w0,w1],[w93,w9,w4,w3,w25,w1],[w93,w2,w4,w3,w290,w1],[w313,w9,w4,w3,w0,w1],[w313,w2,w4,w3,w0,w1],[w663,w2,w4,w3,w0,w1],[w664,w2,w4,w3,w0,w1],[w665,w2,w4,w3,w0,w1],[w147,w8,w2,w4,w3,w0],[w147,w14,w4,w3,w0,w1],[w147,w2,w12,w3,w0,w1],[w147,w2,w4,w3,w0,w35],[w147,w4,w3,w0,w51,w1],[w8,w399,w2,w4,w3,w0],[w8,w199,w4,w3,w0,w1],[w8,w55,w12,w3,w0,w1],[w8,w291,w2,w4,w0,w1],[w8,w81,w4,w6,w0],[w8,w261,w4,w3,w0,w1],[w8,w462,w4,w3,w0,w1],[w8,w10,w2,w3,w0,w45],[w8,w10,w12,w6,w3,w0],[w8,w10,w3,w57,w0,w1],[w8,w10,w3,w100,w0,w1],[w8,w19,w2,w3,w0,w45],[w8,w61,w4,w6,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_19 : LevelN true s8_T 5 s8_d_5_19 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 38 [300349128355548656,16089969418185936897,1302681558550774960,15056096681407676930,3321427272907776]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_20 : List (List Nat) := [[w8,w104,w12,w3,w0,w1],[w8,w262,w4,w3,w0,w1],[w8,w127,w4,w37,w0,w1],[w8,w91,w4,w47,w0,w1],[w8,w14,w85,w4,w0,w1],[w8,w14,w12,w4,w6,w0],[w8,w14,w4,w6,w0,w23],[w8,w14,w4,w3,w0,w45],[w8,w150,w4,w3,w0,w1],[w8,w263,w4,w3,w0,w1],[w8,w65,w12,w3,w0,w1],[w8,w65,w4,w6,w3,w0],[w8,w345,w4,w3,w0,w1],[w8,w31,w4,w37,w0,w1],[w8,w31,w4,w3,w0,w16],[w8,w168,w4,w3,w0,w1],[w8,w39,w12,w3,w0,w1],[w8,w39,w4,w3,w0,w16],[w8,w2,w346,w4,w3,w0],[w8,w2,w24,w12,w6,w0],[w8,w2,w85,w4,w6,w0],[w8,w2,w12,w47,w0,w1],[w8,w2,w116,w4,w6,w0],[w8,w2,w4,w110,w3,w0],[w8,w2,w4,w82,w6,w0],[w8,w2,w4,w6,w0,w80],[w8,w2,w4,w156,w3,w0],[w8,w2,w4,w347,w0,w1],[w8,w2,w4,w37,w0,w16],[w8,w2,w4,w134,w0,w1],[w8,w2,w4,w157,w3,w0],[w8,w2,w4,w47,w0,w16],[w8,w2,w4,w3,w76,w0],[w8,w2,w4,w3,w0,w246],[w8,w2,w4,w3,w0,w463],[w8,w2,w4,w3,w0,w45],[w8,w2,w4,w3,w0,w464],[w8,w2,w4,w3,w0,w158],[w8,w2,w4,w3,w0,w465],[w8,w2,w4,w3,w0,w466],[w8,w2,w4,w101,w0,w45],[w8,w2,w170,w3,w0,w45],[w8,w24,w4,w60,w0,w1],[w8,w12,w3,w0,w25,w1],[w8,w50,w4,w6,w3,w0],[w8,w50,w3,w0,w23,w1],[w8,w4,w292,w3,w0,w1],[w8,w4,w111,w3,w0,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_20 : LevelN true s8_T 5 s8_d_5_20 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 88 [7057176590699262175,12621917424372674592,17730070235119910664,16290115600929518038,9507114349368308240,2378497783553072511,17708127337192565519,7066677875495616354,2415047259149446511,10877023228948737918,9826]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_21 : List (List Nat) := [[w8,w4,w43,w3,w25,w1],[w8,w4,w348,w3,w0,w1],[w8,w4,w143,w3,w0,w1],[w8,w4,w6,w3,w0,w25],[w8,w4,w36,w0,w1],[w8,w4,w26,w0,w1],[w8,w4,w3,w204,w0,w1],[w8,w4,w3,w0,w123,w1],[w8,w4,w3,w0,w247,w1],[w8,w4,w3,w0,w154,w1],[w8,w4,w3,w0,w118,w1],[w8,w4,w3,w0,w467,w25],[w8,w4,w3,w0,w293,w1],[w8,w4,w3,w0,w217,w1],[w8,w4,w3,w0,w51,w45],[w8,w4,w3,w0,w158],[w173,w41,w4,w3,w0,w1],[w173,w2,w4,w3,w0,w30],[w173,w4,w3,w0,w1],[w666,w2,w4,w3,w0,w1],[w398,w9,w2,w4,w3,w0],[w667,w2,w4,w3,w0,w1],[w121,w248,w4,w3,w0,w1],[w121,w2,w4,w174,w0,w1],[w468,w41,w4,w3,w0,w1],[w468,w4,w3,w0,w1],[w668,w2,w4,w3,w0,w1],[w469,w39,w4,w3,w0,w1],[w469,w2,w4,w3,w0,w1],[w227,w21,w4,w3,w0,w1],[w227,w2,w4,w3,w0,w22],[w227,w4,w3,w0,w1],[w470,w31,w4,w3,w0,w1],[w470,w2,w4,w3,w0,w131],[w258,w4,w3,w0,w23,w1],[w669,w2,w4,w3,w0,w1],[w201,w10,w3,w0,w1],[w201,w2,w12,w3,w0,w1],[w670,w2,w4,w3,w0,w1],[w185,w31,w4,w3,w0,w1],[w185,w2,w4,w37,w0,w1],[w671,w2,w4,w3,w25,w1],[w180,w4,w3,w0,w1,w30],[w180,w4,w3,w0,w1,w672],[w673,w2,w4,w3,w0,w1],[w172,w4,w60,w3,w0,w1],[w674,w2,w4,w3,w0,w1],[w95,w10,w12,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_21 : LevelN true s8_T 5 s8_d_5_21 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 80 [1040174260658532130,89831062633316910,10660623327604777474,16937460250795500034,17446384345077164786,13627905319758856225,17429227009499857440,16068867608187433139,1570272]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_22 : List (List Nat) := [[w95,w61,w4,w3,w0,w1],[w95,w65,w4,w3,w0,w1],[w95,w2,w85,w4,w0,w1],[w95,w2,w4,w3,w0,w45],[w675,w19,w2,w3,w0,w1],[w676,w2,w4,w3,w0,w1],[w199,w9,w4,w3,w0,w1],[w124,w87,w2,w3,w0,w1],[w124,w19,w14,w0,w1],[w677,w2,w4,w3,w0,w1],[w55,w10,w14,w0,w1,w48],[w55,w10,w102,w4,w0,w1],[w55,w14,w2,w12,w0,w1],[w55,w9,w12,w3,w0,w1],[w55,w41,w4,w3,w0,w1],[w55,w2,w4,w143,w0,w1],[w55,w2,w4,w26,w0,w1],[w55,w2,w4,w0,w118,w1],[w400,w2,w4,w0,w1],[w166,w75,w2,w4,w0,w1],[w166,w2,w4,w0,w25,w1],[w166,w2,w4,w0,w23,w1],[w166,w2,w4,w0,w22],[w678,w19,w2,w0,w1],[w291,w2,w4,w25,w1],[w325,w9,w4,w3,w0,w1],[w679,w2,w4,w3,w0,w1],[w87,w205,w2,w3,w0,w1],[w87,w19,w14,w3,w0,w1],[w87,w19,w2,w43,w3,w1],[w87,w19,w2,w6,w3,w0],[w87,w2,w3,w0,w109,w1],[w75,w9,w4,w3,w0,w22],[w75,w2,w4,w26,w0,w1],[w75,w2,w4,w3,w149,w1],[w75,w2,w4,w3,w42,w1],[w680,w2,w4,w3,w0,w1],[w144,w14,w4,w3,w0,w1],[w144,w2,w24,w3,w0,w1],[w144,w2,w4,w6,w3,w0],[w264,w2,w4,w3,w0,w1],[w264,w2,w4,w3,w13,w1],[w99,w9,w4,w3,w0,w25],[w99,w2,w4,w3,w0,w123],[w99,w2,w4,w3,w0,w27],[w344,w14,w4,w3,w0,w1],[w681,w2,w4,w3,w0],[w471,w2,w4,w3,w25,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_22 : LevelN true s8_T 5 s8_d_5_22 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 62 [4826401395208886257,6774116847868273120,9172991860578083298,9217443608804220770,17015657261876674403,986103535394717440,3323903283989382175,1]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_23 : List (List Nat) := [[w471,w2,w4,w3,w1],[w682,w19,w2,w3,w0,w1],[w683,w2,w4,w3,w0,w1],[w684,w2,w4,w3,w0,w1],[w81,w2,w472,w3,w0,w1],[w205,w19,w2,w6,w0],[w261,w2,w4,w6,w0,w1],[w685,w2,w4,w3,w0,w1],[w315,w19,w2,w3,w0,w1],[w473,w2,w3,w0,w109,w1],[w218,w56,w2,w3,w27,w1],[w218,w294,w2,w3,w0,w1],[w218,w2,w3,w0,w27,w1],[w402,w2,w4,w3,w13,w1],[w10,w108,w12,w3,w0,w1],[w10,w91,w4,w26,w0,w1],[w10,w14,w349,w3,w0,w1],[w10,w14,w12,w6,w0,w1],[w10,w14,w4,w6,w0,w22],[w10,w14,w4,w26,w0,w1],[w10,w14,w4,w88,w0,w1],[w10,w14,w4,w107,w0,w1],[w10,w14,w4,w0,w13,w1],[w10,w14,w4,w13,w1],[w10,w14,w3,w0,w1,w54],[w10,w14,w3,w0,w1,w45],[w10,w102,w12,w3,w0,w1],[w10,w120,w9,w4,w0,w1],[w10,w294,w2,w3,w0,w1],[w10,w140,w4,w3,w13,w1],[w10,w9,w2,w3,w0,w54],[w10,w9,w295,w3,w0,w1],[w10,w9,w349,w3,w0,w1],[w10,w9,w216,w3,w0,w1],[w10,w9,w350,w3,w0,w1],[w10,w9,w110,w3,w0,w1],[w10,w9,w3,w57,w0,w1],[w10,w9,w3,w100,w0,w1],[w10,w9,w3,w0,w54],[w10,w21,w3,w57,w0,w1],[w10,w2,w472,w3,w0,w1],[w10,w2,w686,w3,w0,w1],[w10,w2,w216,w3,w0,w1],[w10,w2,w12,w3,w13,w1],[w10,w2,w86,w3,w13,w1],[w10,w2,w4,w3,w13,w22],[w10,w2,w182,w3,w0,w1],[w10,w2,w110,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_23 : LevelN true s8_T 5 s8_d_5_23 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 81 [9160324932250624018,17323094520580808707,1365592443101248525,15050763927902165631,15050753011255088654,15050880360425543420,18289363475661643526,107954402938118278,5905876023714520561,1006307135760543967,15050763670450729165,769806]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_24 : List (List Nat) := [[w10,w2,w6,w3,w0,w54],[w10,w2,w26,w49,w0,w1],[w10,w2,w3,w119,w0,w1],[w10,w2,w3,w76,w0,w1],[w10,w2,w3,w100,w25,w1],[w10,w2,w3,w0,w247,w1],[w10,w2,w3,w0,w474,w1],[w10,w176,w3,w0,w1],[w10,w83,w3,w57,w0,w1],[w10,w98,w12,w3,w0,w1],[w10,w98,w4,w3,w0,w22],[w10,w351,w4,w3,w0,w1],[w10,w4,w687,w3,w0,w1],[w10,w4,w318,w6,w3,w0],[w10,w94,w3,w0,w1],[w249,w31,w3,w0,w1],[w249,w2,w37,w0,w1],[w249,w114,w37,w0,w1],[w19,w404,w2,w3,w0,w1],[w19,w14,w4,w6,w0],[w19,w14,w6,w0],[w19,w14,w3,w0,w109,w1],[w19,w14,w3,w0,w23,w1],[w19,w31,w3,w0,w1],[w19,w39,w3,w0,w1],[w19,w2,w24,w6,w0],[w19,w2,w85,w3,w0,w1],[w19,w2,w43,w3,w109,w1],[w19,w2,w312,w3,w0,w1],[w19,w2,w82,w3,w0,w1],[w19,w2,w6,w3,w0,w109],[w19,w2,w6,w3,w0,w23],[w19,w2,w37,w0,w1],[w19,w2,w47,w0,w1],[w19,w2,w3,w688,w0,w1],[w19,w2,w3,w57,w0,w1],[w19,w2,w3,w100,w0,w1],[w19,w2,w3,w0,w27,w1],[w19,w2,w3,w0,w405,w1],[w19,w2,w3,w0,w80,w1],[w19,w2,w3,w0,w45],[w406,w2,w4,w3,w13,w1],[w61,w14,w4,w6,w0,w1],[w61,w102,w4,w3,w0,w1],[w61,w2,w44,w3,w0,w1],[w61,w2,w4,w255,w0,w1],[w61,w2,w4,w3,w13,w1],[w61,w98,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_24 : LevelN true s8_T 5 s8_d_5_24 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 138 [16077877604827738591,15035255600694425137,4468663805244542476,1306854429593575905,1432265687658737153,7629137311589359105,743339945728369087,1162456618826317613,16713386057076448769,16203689764758220802,1006606313800582909,828418251662291166,16168470223628804638,16713137553001284129,14996720611495110178,1116800289270331383]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_25 : List (List Nat) := [[w284,w2,w12,w3,w0,w1],[w104,w9,w12,w3,w0,w1],[w104,w2,w4,w26,w0,w1],[w137,w2,w47,w0,w1],[w689,w2,w37,w0,w1],[w262,w2,w4,w6,w0,w1],[w690,w2,w4,w3,w0,w1],[w691,w2,w4,w3,w0,w1],[w108,w2,w85,w4,w0,w1],[w108,w2,w4,w3,w0,w54],[w127,w120,w9,w4,w0,w1],[w127,w9,w4,w37,w0,w1],[w127,w31,w4,w6,w0,w1],[w127,w2,w4,w36,w0,w1],[w692,w2,w4,w37,w0,w1],[w212,w2,w12,w3,w0,w1],[w91,w64,w4,w6,w0,w1],[w91,w64,w6,w49,w0,w1],[w91,w9,w4,w47,w0,w1],[w91,w39,w4,w6,w0,w1],[w91,w2,w475,w4,w0,w1],[w91,w2,w4,w26,w0,w1],[w14,w56,w4,w13,w1],[w14,w65,w4,w6,w0,w1],[w14,w181,w4,w3,w0,w1],[w14,w140,w4,w0,w13,w1],[w14,w140,w4,w13,w1],[w14,w9,w85,w4,w0,w1],[w14,w9,w4,w3,w0,w54],[w14,w21,w12,w3,w0,w1],[w14,w21,w4,w66,w0,w1],[w14,w41,w4,w88,w0,w1],[w14,w2,w12,w4,w13,w1],[w14,w2,w12,w66,w0,w1],[w14,w2,w12,w3,w118,w1],[w14,w2,w86,w4,w13,w1],[w14,w2,w4,w6,w0,w54],[w14,w2,w4,w156,w0,w1],[w14,w2,w4,w241,w0,w1],[w14,w2,w4,w157,w0,w1],[w14,w2,w4,w476,w0,w1],[w14,w2,w4,w119,w0,w1],[w14,w2,w4,w76,w0,w1],[w14,w2,w4,w0,w154,w1],[w14,w2,w4,w0,w202,w1],[w14,w2,w4,w23,w13,w1],[w14,w2,w4,w13,w278,w1],[w14,w216,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_25 : LevelN true s8_T 5 s8_d_5_25 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 100 [5905030401342058000,17645207853503480065,21382137652506680,644049936739463391,16073012895323919584,8643217217773636848,3408666644634798959,540403299477675805,1010564437905363167,17341095112015351151,265433853915959178,11523860930170576,1327]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_26 : List (List Nat) := [[w693,w2,w4,w47,w0,w1],[w102,w65,w4,w3,w0,w1],[w102,w2,w85,w4,w0,w1],[w694,w2,w4,w3,w0,w1],[w120,w9,w31,w4,w0,w1],[w120,w2,w4,w0,w42,w1],[w695,w21,w2,w4,w0,w1],[w696,w2,w4,w0,w27,w1],[w190,w2,w12,w3,w0,w1],[w190,w2,w3,w183,w0,w1],[w64,w4,w6,w3,w0,w22],[w64,w4,w3,w107,w0,w1],[w64,w4,w3,w13,w1],[w64,w6,w3,w49,w0,w22],[w64,w3,w107,w49,w0,w1],[w64,w3,w49,w13,w1],[w56,w2,w44,w3,w27,w1],[w56,w2,w4,w36,w0,w1],[w56,w2,w4,w26,w0,w1],[w150,w2,w12,w3,w0,w1],[w150,w2,w44,w3,w0,w1],[w150,w83,w4,w3,w0,w1],[w263,w2,w4,w6,w0,w1],[w408,w2,w4,w3,w0,w1],[w65,w9,w12,w3,w0,w1],[w65,w2,w44,w3,w0,w1],[w65,w2,w58,w3,w0,w1],[w65,w2,w4,w260,w0,w1],[w65,w2,w4,w3,w13,w1],[w65,w98,w4,w3,w0,w1],[w65,w4,w3,w0,w71,w1],[w65,w4,w3,w0,w128,w1],[w181,w2,w12,w3,w0,w1],[w181,w2,w4,w6,w3,w0],[w316,w2,w4,w3,w13,w1],[w200,w2,w4,w3,w13,w1],[w200,w4,w6,w3,w13,w1],[w200,w4,w3,w13,w1],[w9,w31,w4,w37,w0,w1],[w9,w39,w12,w3,w0,w1],[w9,w2,w697,w4,w0,w1],[w9,w2,w12,w47,w0,w1],[w9,w2,w12,w3,w0,w132],[w9,w2,w12,w3,w0,w22],[w9,w2,w4,w36,w0,w30],[w9,w2,w4,w347,w0,w1],[w9,w2,w4,w134,w0,w1],[w9,w2,w4,w26,w0,w22]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_26 : LevelN true s8_T 5 s8_d_5_26 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 81 [5773035030371753822,500144750686949600,2167077903270216159,2160706447324482000,9155247191025049728,12400363006980320,2315142472907817439,909706308564841456,1337303278517285087,17302320951927901681,12251143]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_27 : List (List Nat) := [[w9,w477,w4,w3,w0,w1],[w9,w24,w4,w60,w0,w1],[w9,w12,w3,w0,w25,w1],[w9,w50,w4,w3,w0,w71],[w9,w50,w167,w3,w0,w1],[w9,w50,w3,w0,w23,w1],[w9,w59,w3,w0,w25,w1],[w9,w59,w3,w0,w23,w1],[w9,w229,w4,w3,w0,w1],[w9,w4,w78,w3,w0,w30],[w9,w4,w232,w3,w0,w1],[w9,w4,w292,w3,w0,w1],[w9,w4,w268,w3,w0,w1],[w9,w4,w698,w3,w0,w1],[w9,w4,w699,w3,w0,w1],[w9,w4,w314,w3,w0,w1],[w9,w4,w43,w3,w25,w1],[w9,w4,w60,w3,w0,w30],[w9,w4,w348,w3,w0,w1],[w9,w4,w143,w3,w0,w1],[w9,w4,w36,w0,w1],[w9,w4,w26,w0,w1],[w9,w4,w32,w0,w23,w1],[w9,w4,w3,w204,w0,w1],[w9,w4,w3,w0,w123,w1],[w9,w4,w3,w0,w247,w1],[w9,w4,w3,w0,w154,w1],[w9,w4,w3,w0,w118,w1],[w9,w4,w3,w0,w25,w1],[w9,w4,w3,w0,w293,w1],[w9,w4,w3,w0,w352,w1],[w9,w4,w3,w0,w217,w1],[w9,w4,w3,w0,w51,w54],[w9,w4,w3,w0,w233,w1],[w9,w4,w3,w0,w353,w1],[w9,w4,w3,w0,w178],[w9,w4,w3,w79,w23,w1],[w9,w4,w3,w25,w42,w1],[w215,w2,w12,w3,w0,w1],[w215,w4,w3,w0,w25,w1],[w215,w4,w3,w0,w51,w1],[w354,w4,w6,w0,w1],[w31,w2,w4,w36,w0,w1],[w31,w2,w4,w3,w27,w1],[w31,w700,w4,w3,w0,w1],[w31,w209,w4,w3,w0,w1],[w31,w427,w4,w3,w0,w1],[w31,w44,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_27 : LevelN true s8_T 5 s8_d_5_27 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 45 [2729351730037911583,17370448693848835247,1158030312945934938,17356607027565092898,2228751]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_28 : List (List Nat) := [[w31,w59,w3,w0,w1],[w31,w4,w701,w3,w0,w1],[w31,w4,w6,w3,w0,w30],[w31,w4,w36,w3,w0,w1],[w31,w4,w36,w0,w1],[w31,w4,w32,w0,w1],[w31,w4,w478,w3,w0,w1],[w31,w4,w3,w702,w0,w1],[w31,w4,w3,w0,w89,w1],[w31,w4,w3,w0,w42,w1],[w31,w4,w3,w27,w1],[w31,w4,w3,w25,w1],[w31,w4,w3,w13,w1],[w703,w2,w4,w3,w0,w1],[w129,w2,w4,w3,w0,w54],[w129,w4,w3,w0,w25,w1],[w355,w2,w12,w3,w0,w1],[w288,w4,w3,w0,w51,w1],[w21,w479,w4,w3,w0,w1],[w21,w2,w12,w3,w57,w1],[w21,w2,w12,w3,w0,w1],[w21,w2,w12,w101,w0,w1],[w21,w2,w116,w3,w0,w1],[w21,w2,w213,w3,w0,w1],[w21,w2,w58,w3,w0,w1],[w21,w2,w4,w37,w0,w1],[w21,w2,w4,w134,w0,w1],[w21,w12,w111,w3,w0,w1],[w21,w12,w3,w0,w51,w1],[w21,w59,w3,w0,w1],[w21,w4,w704,w3,w0,w1],[w21,w4,w60,w3,w0,w1],[w21,w4,w32,w0,w1],[w21,w4,w230,w0,w1],[w21,w4,w3,w0,w207,w1],[w21,w4,w3,w0,w123,w1],[w21,w4,w3,w0,w151,w1],[w21,w4,w3,w0,w79,w1],[w21,w4,w3,w0,w25,w1],[w21,w4,w3,w0,w30],[w21,w4,w3,w207,w1],[w168,w2,w4,w3,w27,w1],[w168,w83,w4,w3,w0,w1],[w168,w4,w3,w27,w1],[w705,w2,w4,w3,w0,w1],[w145,w2,w12,w3,w0,w1],[w145,w2,w4,w66,w0,w1],[w145,w2,w4,w47,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_28 : LevelN true s8_T 5 s8_d_5_28 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 49 [963491194097693410,428087233306690062,1154875208424752783,16286019965555877616,16230448861354045201,0]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_29 : List (List Nat) := [[w479,w4,w3,w0,w1],[w356,w4,w6,w0,w1],[w165,w2,w4,w101,w0,w1],[w165,w4,w111,w3,w0,w1],[w165,w4,w3,w0,w51,w1],[w39,w2,w58,w3,w0,w1],[w39,w2,w4,w26,w0,w1],[w39,w706,w4,w3,w0,w1],[w39,w44,w3,w0,w1],[w39,w50,w3,w0,w1],[w39,w59,w3,w0,w217,w1],[w39,w59,w3,w0,w1],[w39,w58,w3,w0,w1],[w39,w4,w6,w3,w0,w22],[w39,w4,w276,w3,w0,w1],[w39,w4,w26,w3,w0,w1],[w39,w4,w26,w0,w1],[w39,w4,w32,w0,w1],[w39,w4,w3,w707,w0,w1],[w39,w4,w3,w0,w123,w1],[w39,w4,w3,w0,w89,w1],[w39,w4,w3,w0,w42,w1],[w39,w4,w3,w13,w1],[w41,w2,w4,w37,w0,w1],[w41,w2,w4,w47,w0,w1],[w41,w2,w4,w174,w0,w1],[w41,w2,w4,w3,w57,w1],[w41,w2,w4,w3,w27,w1],[w41,w2,w4,w3,w80,w1],[w41,w59,w3,w0,w1],[w41,w480,w3,w0,w1],[w41,w4,w708,w3,w0,w1],[w41,w4,w32,w0,w1],[w41,w4,w481,w0,w1],[w41,w4,w3,w0,w22],[w189,w2,w4,w37,w0,w1],[w189,w2,w4,w88,w0,w1],[w113,w2,w12,w3,w0,w1],[w113,w2,w44,w3,w0,w1],[w113,w2,w58,w3,w0,w1],[w113,w2,w4,w3,w57,w1],[w113,w2,w4,w3,w27,w1],[w248,w2,w58,w3,w0,w1],[w248,w58,w3,w0,w1],[w2,w709,w4,w3,w0,w1],[w2,w346,w4,w3,w0,w1],[w2,w346,w4,w3,w0,w45],[w2,w176,w12,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_29 : LevelN true s8_T 5 s8_d_5_29 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 64 [1161350503251173633,1287785268705628192,16318496403412168195,17375184400469139457,13763864535659123424,4895661413527342615,25223840535266]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_30 : List (List Nat) := [[w2,w176,w4,w3,w0,w16],[w2,w710,w4,w3,w0,w1],[w2,w83,w4,w134,w0,w1],[w2,w83,w4,w3,w0,w45],[w2,w209,w4,w37,w0,w1],[w2,w711,w4,w3,w0,w1],[w2,w712,w4,w3,w0,w1],[w2,w713,w4,w3,w0,w1],[w2,w98,w4,w82,w0,w1],[w2,w98,w4,w3,w0,w54],[w2,w714,w4,w3,w0,w1],[w2,w715,w4,w3,w0,w1],[w2,w716,w4,w3,w0,w1],[w2,w717,w4,w3,w0,w1],[w2,w295,w4,w3,w42,w1],[w2,w718,w4,w3,w0,w1],[w2,w719,w4,w3,w0,w1],[w2,w720,w4,w3,w0,w1],[w2,w721,w4,w3,w0,w1],[w2,w24,w12,w6,w13,w1],[w2,w24,w50,w60,w0,w1],[w2,w24,w86,w6,w13,w1],[w2,w24,w4,w482,w0,w1],[w2,w24,w4,w159,w0,w1],[w2,w24,w94,w3,w0,w1],[w2,w24,w6,w119,w0,w1],[w2,w24,w6,w76,w0,w1],[w2,w24,w76,w0,w1],[w2,w24,w49,w13,w1],[w2,w722,w4,w6,w13,w1],[w2,w483,w4,w32,w0,w1],[w2,w483,w4,w3,w0,w1],[w2,w85,w4,w6,w0,w35],[w2,w85,w4,w6,w13,w1],[w2,w85,w4,w112,w0,w1],[w2,w85,w4,w32,w0,w1],[w2,w723,w4,w3,w0,w1],[w2,w12,w4,w195,w0,w1],[w2,w12,w4,w3,w153,w1],[w2,w12,w724,w3,w0,w1],[w2,w12,w309,w3,w0,w1],[w2,w12,w6,w3,w0,w22],[w2,w12,w26,w3,w0,w1],[w2,w12,w26,w0,w1],[w2,w12,w32,w0,w23,w1],[w2,w12,w3,w107,w0,w1],[w2,w12,w3,w0,w287,w1],[w2,w12,w3,w0,w233,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_30 : LevelN true s8_T 5 s8_d_5_30 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 79 [954483853086432800,1247358489866858798,2387212299059397711,1509301882983614527,17297957961201615585,1004372047054889236,1009055014229200841,16865412943269805090,8210]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_31 : List (List Nat) := [[w2,w12,w3,w118,w1],[w2,w44,w725,w3,w0,w1],[w2,w44,w182,w3,w0,w1],[w2,w44,w726,w3,w0,w1],[w2,w44,w37,w0,w1],[w2,w44,w47,w0,w1],[w2,w44,w3,w0,w30],[w2,w44,w3,w0,w22],[w2,w116,w4,w6,w13,w1],[w2,w116,w3,w25,w1],[w2,w50,w484,w3,w0,w1],[w2,w50,w4,w195,w0,w1],[w2,w50,w4,w3,w13,w1],[w2,w50,w727,w3,w0,w1],[w2,w50,w236,w0,w1],[w2,w50,w47,w0,w1],[w2,w50,w3,w0,w237],[w2,w50,w3,w80,w1],[w2,w194,w78,w3,w0,w1],[w2,w194,w3,w0,w30],[w2,w250,w4,w60,w0,w1],[w2,w484,w3,w0,w1],[w2,w728,w4,w3,w153,w1],[w2,w213,w167,w3,w0,w1],[w2,w59,w37,w0,w1],[w2,w59,w311,w0,w1],[w2,w59,w47,w0,w1],[w2,w342,w4,w3,w0,w1],[w2,w342,w4,w3,w42,w1],[w2,w86,w4,w3,w13,w1],[w2,w86,w3,w49,w13,w1],[w2,w86,w3,w13,w1,w48],[w2,w729,w4,w3,w13,w1],[w2,w62,w4,w36,w0],[w2,w62,w4,w26,w0],[w2,w286,w78,w3,w0,w1],[w2,w92,w3,w57,w0,w1],[w2,w92,w3,w100,w0,w1],[w2,w58,w4,w3,w0,w71],[w2,w58,w730,w3,w0,w1],[w2,w58,w47,w0,w1],[w2,w58,w174,w0,w1],[w2,w222,w4,w6,w13,w1],[w2,w357,w4,w3,w0,w71],[w2,w4,w731,w3,w0,w1],[w2,w4,w78,w195,w0,w1],[w2,w4,w78,w36,w0,w1],[w2,w4,w78,w3,w42,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_31 : LevelN true s8_T 5 s8_d_5_31 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 86 [16230412447312392930,2464280461287710243,3324748340617411056,16150486618693713441,3395168765061971747,2206485649022455310,2316803499204802591,11467571836670189792,2128897]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_32 : List (List Nat) := [[w2,w4,w732,w3,w13,w1],[w2,w4,w733,w32,w0,w1],[w2,w4,w415,w32,w0,w1],[w2,w4,w734,w3,w0,w1],[w2,w4,w232,w6,w3,w0],[w2,w4,w735,w3,w0,w1],[w2,w4,w138,w32,w0,w1],[w2,w4,w138,w3,w89,w1],[w2,w4,w138,w3,w42,w1],[w2,w4,w736,w32,w0,w1],[w2,w4,w358,w221,w1,w16],[w2,w4,w737,w3,w0,w1],[w2,w4,w738,w3,w0,w1],[w2,w4,w739,w3,w0,w1],[w2,w4,w740,w3,w0,w1],[w2,w4,w281,w3,w0,w45],[w2,w4,w94,w101,w0,w1],[w2,w4,w741,w3,w0,w1],[w2,w4,w742,w3,w0,w1],[w2,w4,w743,w3,w13,w1],[w2,w4,w744,w3,w0,w1],[w2,w4,w745,w3,w0,w1],[w2,w4,w403,w3,w0,w1],[w2,w4,w746,w3,w0,w1],[w2,w4,w747,w3,w0,w1],[w2,w4,w748,w3,w0,w1],[w2,w4,w350,w3,w42,w1],[w2,w4,w749,w3,w0,w1],[w2,w4,w338,w3,w0,w45],[w2,w4,w110,w3,w0,w1],[w2,w4,w110,w3,w0,w35],[w2,w4,w110,w3,w23,w1],[w2,w4,w110,w101,w0,w1],[w2,w4,w750,w3,w0,w1],[w2,w4,w309,w3,w0,w1],[w2,w4,w751,w3,w0,w1],[w2,w4,w752,w3,w42,w1],[w2,w4,w753,w3,w0,w1],[w2,w4,w447,w3,w0,w45],[w2,w4,w314,w3,w0,w1],[w2,w4,w754,w3,w0,w1],[w2,w4,w755,w3,w0,w1],[w2,w4,w756,w26,w0,w1],[w2,w4,w43,w36,w0,w1],[w2,w4,w43,w26,w0,w1],[w2,w4,w186,w6,w0,w1],[w2,w4,w186,w66,w0,w1],[w2,w4,w757,w32,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_32 : LevelN true s8_T 5 s8_d_5_32 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 31 [837388193721492014,16090804982013818352,1162175140657568912,1]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_33 : List (List Nat) := [[w2,w4,w196,w32,w0,w1],[w2,w4,w758,w3,w0,w1],[w2,w4,w60,w36,w0,w1],[w2,w4,w60,w0,w1,w188],[w2,w4,w308,w0,w1],[w2,w4,w195,w0,w30],[w2,w4,w143,w6,w0,w1],[w2,w4,w485,w32,w0,w1],[w2,w4,w485,w3,w0,w1],[w2,w4,w82,w6,w0,w35],[w2,w4,w82,w6,w13,w1],[w2,w4,w82,w112,w0,w1],[w2,w4,w82,w32,w0,w1],[w2,w4,w82,w328,w0,w1],[w2,w4,w236,w0,w71,w1],[w2,w4,w236,w0,w1,w30],[w2,w4,w6,w36,w0,w30],[w2,w4,w6,w26,w0,w22],[w2,w4,w6,w174,w13,w1],[w2,w4,w6,w3,w0,w233],[w2,w4,w6,w3,w0,w178],[w2,w4,w6,w3,w0,w359],[w2,w4,w6,w3,w0,w206],[w2,w4,w6,w3,w0,w360],[w2,w4,w6,w3,w306,w13],[w2,w4,w6,w3,w13,w54],[w2,w4,w6,w197,w0,w1],[w2,w4,w6,w0,w162,w1],[w2,w4,w6,w0,w118,w1],[w2,w4,w6,w0,w80,w35],[w2,w4,w6,w0,w486],[w2,w4,w6,w0,w487],[w2,w4,w6,w80,w13,w1],[w2,w4,w6,w13,w759,w1],[w2,w4,w156,w3,w0,w35],[w2,w4,w156,w3,w202,w1],[w2,w4,w395,w3,w0,w1],[w2,w4,w152,w3,w0,w1],[w2,w4,w152,w0,w1],[w2,w4,w36,w37,w0,w1],[w2,w4,w36,w159,w0,w1],[w2,w4,w36,w386,w0,w1],[w2,w4,w36,w0,w79,w1],[w2,w4,w36,w0,w23,w1],[w2,w4,w36,w0,w1],[w2,w4,w488,w0,w151,w1],[w2,w4,w488,w0,w1],[w2,w4,w37,w0,w89,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_33 : LevelN true s8_T 5 s8_d_5_33 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 106 [16640933596448686382,2440704812913012242,11965485207948231477,1085649723673424401,10660319222759891218,16149362906551488994,18171744193453555984,1240174551474028341,17447281265829874239,16201152071521720589,16285051655728143858,15874]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_34 : List (List Nat) := [[w2,w4,w37,w0,w42,w1],[w2,w4,w37,w27,w1],[w2,w4,w37,w79,w1],[w2,w4,w37,w25,w1],[w2,w4,w37,w13,w1],[w2,w4,w335,w3,w0,w1],[w2,w4,w335,w0,w1],[w2,w4,w241,w3,w13,w1],[w2,w4,w66,w3,w0,w30],[w2,w4,w66,w0,w162,w1],[w2,w4,w426,w0,w1],[w2,w4,w134,w27,w1],[w2,w4,w112,w3,w0,w54],[w2,w4,w112,w0,w80,w1],[w2,w4,w760,w3,w0,w1],[w2,w4,w761,w3,w0,w1],[w2,w4,w26,w47,w0,w1],[w2,w4,w26,w107,w0,w1],[w2,w4,w26,w49,w0,w1],[w2,w4,w26,w259,w0,w1],[w2,w4,w26,w0,w25,w1],[w2,w4,w26,w0,w23,w1],[w2,w4,w26,w0,w265,w1],[w2,w4,w26,w0,w1],[w2,w4,w255,w3,w0,w1],[w2,w4,w255,w0,w1],[w2,w4,w260,w3,w0,w1],[w2,w4,w260,w0,w1],[w2,w4,w32,w762,w0,w1],[w2,w4,w32,w460,w0,w1],[w2,w4,w32,w57,w0,w1],[w2,w4,w32,w100,w0,w1],[w2,w4,w32,w0,w27,w1],[w2,w4,w32,w0,w310,w1],[w2,w4,w32,w0,w155,w1],[w2,w4,w32,w0,w763,w1],[w2,w4,w32,w0,w80,w1],[w2,w4,w32,w0,w361,w23],[w2,w4,w230,w57,w0,w1],[w2,w4,w230,w0,w27,w1],[w2,w4,w157,w3,w0,w35],[w2,w4,w157,w3,w13,w1],[w2,w4,w396,w3,w0,w1],[w2,w4,w311,w0,w1],[w2,w4,w47,w0,w89,w1],[w2,w4,w47,w0,w42,w1],[w2,w4,w47,w410,w1],[w2,w4,w47,w13,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_34 : LevelN true s8_T 5 s8_d_5_34 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 110 [16222267269469573649,1216550251714915840,4107212506703724816,2322769419258011392,2160196261601288252,13979188776544366705,1017848812061188611,2315417147892998367,6048965465118663170,76562454789689888,9364074401388158750,737]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_35 : List (List Nat) := [[w2,w4,w764,w3,w0,w1],[w2,w4,w88,w3,w0,w22],[w2,w4,w765,w0,w1],[w2,w4,w174,w13,w1],[w2,w4,w3,w766,w0,w1],[w2,w4,w3,w767,w0,w1],[w2,w4,w3,w119,w13,w1],[w2,w4,w3,w768,w0,w1],[w2,w4,w3,w387,w0,w1],[w2,w4,w3,w769,w0,w1],[w2,w4,w3,w76,w0,w35],[w2,w4,w3,w76,w13,w1],[w2,w4,w3,w770,w0,w1],[w2,w4,w3,w397,w0,w1],[w2,w4,w3,w413,w0,w30],[w2,w4,w3,w771,w27,w1],[w2,w4,w3,w57,w207,w1],[w2,w4,w3,w57,w89,w1],[w2,w4,w3,w57,w42,w1],[w2,w4,w3,w57,w161,w1],[w2,w4,w3,w489,w27,w1],[w2,w4,w3,w489,w1],[w2,w4,w3,w772,w0,w1],[w2,w4,w3,w414,w0,w22],[w2,w4,w3,w773,w0,w1],[w2,w4,w3,w774,w0,w1],[w2,w4,w3,w100,w89,w1],[w2,w4,w3,w100,w42,w1],[w2,w4,w3,w775,w0,w1],[w2,w4,w3,w0,w123,w22],[w2,w4,w3,w0,w27,w22],[w2,w4,w3,w0,w776,w1],[w2,w4,w3,w0,w777,w1],[w2,w4,w3,w0,w71,w237],[w2,w4,w3,w0,w71,w54],[w2,w4,w3,w0,w71,w45],[w2,w4,w3,w0,w71,w158],[w2,w4,w3,w0,w266],[w2,w4,w3,w0,w266,w30],[w2,w4,w3,w0,w778,w1],[w2,w4,w3,w0,w779,w1],[w2,w4,w3,w0,w780,w1],[w2,w4,w3,w0,w781,w1],[w2,w4,w3,w0,w782,w1],[w2,w4,w3,w0,w474,w1],[w2,w4,w3,w0,w783,w1],[w2,w4,w3,w0,w149,w22],[w2,w4,w3,w0,w128,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_35 : LevelN true s8_T 5 s8_d_5_35 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 55 [2314883408095022624,54066221419776784,1311000423348268862,2157296918296723474,285114843021521]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_36 : List (List Nat) := [[w2,w4,w3,w0,w128,w45],[w2,w4,w3,w0,w784,w1],[w2,w4,w3,w0,w785,w1],[w2,w4,w3,w0,w786,w1],[w2,w4,w3,w0,w787,w1],[w2,w4,w3,w0,w788,w1],[w2,w4,w3,w0,w42,w22],[w2,w4,w3,w0,w412,w1],[w2,w4,w3,w0,w789,w1],[w2,w4,w3,w0,w790,w1],[w2,w4,w3,w0,w130,w22],[w2,w4,w3,w0,w791,w1],[w2,w4,w3,w0,w13,w22],[w2,w4,w3,w79,w1,w54],[w2,w4,w3,w792,w25,w1],[w2,w4,w3,w149,w22],[w2,w4,w3,w25,w246],[w2,w4,w3,w306,w13,w1],[w2,w4,w3,w793,w13,w1],[w2,w4,w3,w13,w1,w54],[w2,w4,w3,w13,w1,w45],[w2,w4,w3,w13,w30],[w2,w4,w3,w13,w22],[w2,w78,w3,w0,w1,w178],[w2,w94,w3,w0,w23,w1],[w2,w94,w3,w0,w1,w48],[w2,w26,w49,w0,w1],[w2,w26,w49,w0,w1,w22],[w2,w47,w49,w13,w1],[w2,w3,w76,w49,w13,w1],[w83,w4,w3,w0,w123,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_36 : LevelN true s8_T 5 s8_d_5_36 := levelStep_fast (nl := 288) (nx := s8_x_4) (decHints s8_P 77 [9868515011190644513,6408929724435919872,17323363354212904481,3539249812725584413,17600367068040892912,18248831748589728285,17501071711118770461,805919062085394344,2162028951245812639,8078880358444043953,829159321840]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5 : List (List Nat) := (s8_d_5_0 ++ (s8_d_5_1 ++ (s8_d_5_2 ++ (s8_d_5_3 ++ (s8_d_5_4 ++ (s8_d_5_5 ++ (s8_d_5_6 ++ (s8_d_5_7 ++ (s8_d_5_8 ++ (s8_d_5_9 ++ (s8_d_5_10 ++ (s8_d_5_11 ++ (s8_d_5_12 ++ (s8_d_5_13 ++ (s8_d_5_14 ++ (s8_d_5_15 ++ (s8_d_5_16 ++ (s8_d_5_17 ++ (s8_d_5_18 ++ (s8_d_5_19 ++ (s8_d_5_20 ++ (s8_d_5_21 ++ (s8_d_5_22 ++ (s8_d_5_23 ++ (s8_d_5_24 ++ (s8_d_5_25 ++ (s8_d_5_26 ++ (s8_d_5_27 ++ (s8_d_5_28 ++ (s8_d_5_29 ++ (s8_d_5_30 ++ (s8_d_5_31 ++ (s8_d_5_32 ++ (s8_d_5_33 ++ (s8_d_5_34 ++ (s8_d_5_35 ++ s8_d_5_36))))))))))))))))))))))))))))))))))))
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := (LevelN_append s8_l_5_0 (LevelN_append s8_l_5_1 (LevelN_append s8_l_5_2 (LevelN_append s8_l_5_3 (LevelN_append s8_l_5_4 (LevelN_append s8_l_5_5 (LevelN_append s8_l_5_6 (LevelN_append s8_l_5_7 (LevelN_append s8_l_5_8 (LevelN_append s8_l_5_9 (LevelN_append s8_l_5_10 (LevelN_append s8_l_5_11 (LevelN_append s8_l_5_12 (LevelN_append s8_l_5_13 (LevelN_append s8_l_5_14 (LevelN_append s8_l_5_15 (LevelN_append s8_l_5_16 (LevelN_append s8_l_5_17 (LevelN_append s8_l_5_18 (LevelN_append s8_l_5_19 (LevelN_append s8_l_5_20 (LevelN_append s8_l_5_21 (LevelN_append s8_l_5_22 (LevelN_append s8_l_5_23 (LevelN_append s8_l_5_24 (LevelN_append s8_l_5_25 (LevelN_append s8_l_5_26 (LevelN_append s8_l_5_27 (LevelN_append s8_l_5_28 (LevelN_append s8_l_5_29 (LevelN_append s8_l_5_30 (LevelN_append s8_l_5_31 (LevelN_append s8_l_5_32 (LevelN_append s8_l_5_33 (LevelN_append s8_l_5_34 (LevelN_append s8_l_5_35 s8_l_5_36))))))))))))))))))))))))))))))))))))
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 1759 = s8_d_5.length := by decide +kernel
def s8_d_6_0 : List (List Nat) := [[w794,w2,w4,w3,w0,w1],[w795,w2,w4,w3,w0,w1],[w96,w11,w8,w4,w3,w0,w1],[w96,w46,w2,w4,w3,w0,w1],[w96,w7,w2,w4,w3,w0,w1],[w96,w8,w4,w3,w0,w1],[w96,w121,w4,w3,w0,w1],[w96,w9,w4,w3,w0,w42,w1],[w96,w9,w4,w3,w0,w1],[w96,w31,w4,w3,w0,w1],[w96,w41,w4,w3,w0,w1],[w96,w2,w4,w78,w3,w0,w1],[w96,w2,w4,w3,w0,w71],[w96,w2,w4,w3,w0,w1],[w96,w2,w4,w3,w0,w30],[w305,w2,w4,w3,w0,w1],[w77,w5,w53,w2,w3,w0,w1],[w77,w5,w7,w2,w3,w0,w1],[w77,w7,w2,w3,w0,w1],[w77,w245,w2,w3,w0,w1],[w77,w33,w2,w4,w3,w0,w1],[w77,w8,w2,w4,w3,w0,w1],[w77,w121,w2,w4,w3,w0,w1],[w77,w14,w2,w4,w3,w0,w1],[w77,w9,w2,w4,w3,w0,w1],[w77,w21,w2,w4,w3,w0,w1],[w77,w41,w2,w4,w3,w0,w1],[w77,w113,w2,w4,w3,w0,w1],[w77,w2,w796,w4,w3,w0,w1],[w77,w2,w83,w4,w3,w0,w1],[w77,w2,w12,w3,w0,w1],[w77,w2,w44,w3,w0,w1],[w77,w2,w58,w3,w0,w1],[w77,w2,w4,w6,w3,w0,w1],[w77,w2,w4,w3,w57,w1],[w77,w2,w4,w3,w0,w1],[w77,w2,w4,w3,w27,w1],[w797,w2,w4,w3,w0,w1],[w74,w15,w14,w2,w4,w0,w1],[w74,w15,w2,w4,w6,w0,w1],[w74,w41,w2,w4,w3,w0,w1],[w74,w189,w2,w4,w3,w0,w1],[w74,w2,w4,w6,w0,w13,w1],[w74,w2,w4,w6,w0,w1],[w74,w2,w4,w6,w13,w1],[w74,w2,w4,w37,w0,w1],[w74,w2,w4,w88,w0,w1],[w798,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_0 : LevelN true s8_T 6 s8_d_6_0 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 414 [230213675254948930,2329519840564216546,158722466172200464,2162326917773858015,1018979955924590626,2307080918111494368,3324184436844585488,16159445487762923264,1648092124431978017,16069720906890424375,2513059307583647958,12983041406420014,5827396383855939108,1602702236002087194,1373053503823625715,10826075875086250782,9750327957787153,16078170495760765919,17644826280288199972,17449062474673708531,7664548393223403357,4766134275774738976,2453157716746952482,1276171261141131536,16078169588514357281,1306572886719206069,1301789036917166881,2383005503150147295,16078661151517189120,230265226456343733,17326737553755595022,63333038274161181,14249391395829850146,1153203950247259138,7925965913332002305,3526335511453912913,126348132185862880,2208416384105373740,1161385610096861214,1233424322809164334,16306974470475677747,1]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_1 : List (List Nat) := [[w799,w2,w4,w3,w0,w1],[w800,w2,w4,w3,w0,w1],[w223,w17,w2,w4,w0,w1],[w223,w2,w4,w3,w0,w1],[w251,w5,w7,w2,w3,w0,w1],[w251,w21,w4,w3,w0,w1],[w251,w2,w4,w3,w57,w0,w1],[w251,w2,w4,w3,w0,w27,w1],[w801,w2,w4,w3,w0,w1],[w802,w2,w4,w3,w0,w1],[w320,w55,w2,w4,w3,w0,w1],[w320,w2,w4,w3,w0,w1],[w417,w2,w4,w3,w0,w1],[w69,w29,w7,w2,w3,w0,w1],[w69,w5,w53,w2,w3,w0,w1],[w69,w5,w7,w2,w3,w0,w1],[w69,w15,w2,w4,w3,w0,w1],[w69,w7,w10,w2,w3,w0,w1],[w69,w7,w2,w3,w0,w1],[w69,w8,w4,w3,w0,w1],[w69,w75,w2,w4,w3,w0,w1],[w69,w99,w2,w4,w3,w0],[w69,w9,w4,w3,w0,w1],[w69,w21,w4,w3,w0,w1],[w69,w39,w4,w3,w0,w1],[w69,w2,w12,w3,w0,w1],[w69,w2,w4,w43,w3,w0,w1],[w69,w2,w4,w3,w57,w0,w1],[w69,w2,w4,w3,w490,w0,w1],[w69,w2,w4,w3,w0,w123,w1],[w69,w2,w4,w3,w0,w27,w1],[w69,w2,w4,w3,w0,w25,w1],[w69,w2,w4,w3,w0,w1],[w69,w2,w4,w3,w0,w22],[w69,w83,w4,w3,w0,w1],[w803,w2,w4,w3,w0,w1],[w804,w2,w4,w3,w0,w1],[w805,w2,w4,w3,w0,w1],[w418,w2,w4,w3,w0,w1],[w362,w7,w2,w4,w3,w0,w1],[w362,w2,w4,w3,w0,w23,w1],[w806,w2,w4,w3,w0,w1],[w29,w5,w7,w2,w3,w0,w1],[w29,w34,w8,w4,w3,w0],[w29,w28,w7,w2,w3,w0,w1],[w29,w15,w46,w2,w4,w0,w1],[w29,w15,w2,w4,w43,w0,w1],[w29,w142,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_1 : LevelN true s8_T 6 s8_d_6_1 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 481 [2945671983895035906,7783301081333828,17477394771627744801,1445410367271431213,3397087554573435422,17394887430335766800,16129182402107580373,16072350770848205701,17324771485908073845,13505716694002855409,2327355990148046609,1319011605090804736,16145736725729239118,157066010429554704,3323994148335394305,16290418162023932075,57421571925476546,15858007406146420827,17459070006094672146,15873918793480152637,2475832126981665992,16077298873235827916,16150590106452763156,16072824467580313376,351956205861611876,3773438007451885344,6770637438690787554,6768912636760548071,2324387453552423321,3703663274709283403,5507323112956671458,8493547769723767585,17443763144917717550,9646511432214191213,1504242616247382545,16096432700951241011,63872890148104390,2173539733325186527,1244154590579859680,3323938113908047904,16290418625685100256,1382972331579978930,2399294904802144994,16068878728987414560,16479273698309900678,63614315903111168,4468027140058702350,1162175131911394067,19200]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_2 : List (List Nat) := [[w29,w53,w2,w12,w3,w0,w1],[w29,w46,w2,w12,w3,w0,w1],[w29,w17,w2,w4,w3,w0,w1],[w29,w17,w2,w4,w0,w1],[w29,w7,w8,w4,w3,w0,w1],[w29,w7,w10,w2,w3,w0,w1],[w29,w7,w9,w4,w3,w0,w1],[w29,w7,w2,w24,w3,w0,w1],[w29,w105,w2,w4,w3,w0,w1],[w29,w8,w4,w3,w0,w23,w1],[w29,w8,w4,w3,w0,w48],[w29,w75,w2,w4,w3,w0,w1],[w29,w9,w4,w3,w0,w23,w1],[w29,w31,w4,w3,w0,w1],[w29,w21,w4,w3,w0,w1],[w29,w39,w4,w3,w0,w1],[w29,w41,w4,w3,w0,w1],[w29,w2,w85,w4,w3,w0,w1],[w29,w2,w12,w3,w0,w23,w1],[w29,w2,w4,w138,w3,w0,w1],[w29,w2,w4,w160,w3,w0,w1],[w29,w2,w4,w196,w3,w0,w1],[w29,w2,w4,w82,w3,w0,w1],[w29,w2,w4,w37,w0,w1],[w29,w2,w4,w491,w0,w1],[w29,w2,w4,w47,w0,w1],[w29,w2,w4,w807,w0,w1],[w29,w2,w4,w3,w57,w0,w1],[w29,w2,w4,w3,w490,w0,w1],[w29,w2,w4,w3,w100,w0,w1],[w29,w2,w4,w3,w808,w0,w1],[w29,w2,w4,w3,w0,w809,w1],[w29,w2,w4,w3,w0,w123,w1],[w29,w2,w4,w3,w0,w27,w1],[w29,w2,w4,w3,w0,w296,w1],[w29,w2,w4,w3,w0,w155,w1],[w29,w2,w4,w3,w0,w25,w1],[w29,w2,w4,w3,w0,w80,w1],[w29,w2,w4,w3,w0,w30],[w29,w2,w4,w3,w0,w132],[w29,w2,w4,w3,w0,w54],[w29,w2,w4,w3,w0,w22],[w29,w2,w4,w3,w0,w131],[w67,w5,w53,w2,w3,w0,w1],[w67,w5,w7,w2,w3,w0,w1],[w67,w5,w2,w4,w6,w0],[w67,w18,w7,w2,w3,w0,w1],[w67,w11,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_2 : LevelN true s8_T 6 s8_d_6_2 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 446 [2310381935133721163,3355989937220673297,2171052654148329487,17439837729899685391,2350078884403257613,99991722376834241,2315413352313987330,16077852997633310766,2484861274555476496,2306124630254030880,152561777598586926,2941413704732041774,144447257264001026,207728856195400222,15411054111327773198,12691181141932503597,16073364800248549120,16149925925429970518,2310364399163939316,17645138593400628960,1165904541744496681,1162011489974886416,106962699317018850,6770234808390787330,4541052027462196,5425432380679324161,9830778544192626207,16288957873411654177,1009103188462150147,16727690629603000545,12831036873879510816,3323659694920303140,4504572926100000,3391456956546878977,16209019091410864627,2166759346318217440,1005323047098069746,8205313055115440547,10184785086645025]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_3 : List (List Nat) := [[w67,w20,w2,w6,w0,w1],[w67,w7,w2,w3,w0,w1],[w67,w21,w2,w4,w3,w0,w1],[w67,w145,w2,w4,w3,w0,w1],[w67,w2,w12,w3,w0,w1],[w67,w2,w4,w6,w0,w1],[w67,w2,w4,w66,w0,w1],[w67,w2,w4,w47,w0,w1],[w67,w2,w4,w3,w0,w162,w1],[w67,w2,w4,w3,w0,w27,w1],[w810,w2,w4,w3,w0,w1],[w169,w8,w2,w4,w3,w0,w1],[w169,w10,w2,w3,w0,w1],[w169,w9,w2,w4,w3,w0,w1],[w169,w21,w2,w4,w3,w0,w1],[w169,w2,w83,w4,w3,w0,w1],[w169,w2,w4,w3,w27,w1],[w322,w11,w2,w4,w3,w0,w1],[w322,w2,w4,w3,w0,w1],[w323,w2,w59,w3,w0,w1],[w323,w2,w4,w3,w0,w1],[w5,w18,w11,w2,w4,w3,w0],[w5,w18,w53,w2,w3,w0],[w5,w18,w7,w2,w3,w0],[w5,w18,w7,w2,w3,w0,w1],[w5,w18,w10,w2,w3,w0],[w5,w18,w21,w2,w4,w3,w0],[w5,w18,w2,w12,w3,w0],[w5,w18,w2,w4,w6,w0],[w5,w18,w2,w4,w66,w0],[w5,w18,w2,w4,w3,w0,w27],[w5,w34,w8,w2,w4,w3,w0],[w5,w68,w2,w4,w3,w0,w1],[w5,w492,w2,w4,w3,w0,w1],[w5,w11,w53,w2,w3,w0,w1],[w5,w11,w7,w2,w3,w0,w1],[w5,w11,w8,w4,w3,w0,w1],[w5,w11,w10,w2,w3,w0,w1],[w5,w11,w9,w4,w3,w0,w1],[w5,w11,w21,w4,w3,w0,w1],[w5,w11,w2,w12,w3,w0,w1],[w5,w11,w2,w50,w3,w0,w1],[w5,w11,w2,w4,w6,w3,w0],[w5,w11,w2,w4,w3,w57,w1],[w5,w11,w2,w4,w3,w0,w71],[w5,w11,w2,w4,w3,w0,w1],[w5,w11,w2,w4,w3,w0,w30],[w5,w11,w2,w4,w3,w27,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_3 : LevelN true s8_T 6 s8_d_6_3 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 503 [16316873489906598446,17455391543338594817,16216884181144245261,2992042864615100614,10237264767207638495,16313847581531570402,16078182730826911233,2309823820576196997,3317611268338090194,16081809178152084449,148638652498580614,16073666263767715904,17938926978612530724,2585347734103794129,627652987767038482,291808045944921860,6770464807680570847,1310184514674094200,17573441973720047390,1208899820969879661,1225931134266102050,16096443419426103298,2733933540986197382,609638524496504354,131217920474951998,16290418488245092578,1164654590785891840,17501006654914699552,3395169723642548533,333004190447431957,16145558655888989712,2162027086406032933,1244665974099935522,8463903577137408,16180343708252504546,6193047853655261463,3441031174257975825,13764129819168023071,16068867465637138745,13907783220884149152,1377524475088101145,16078648975219959539,17451221915805808449,17303214880341505821,16106312586401620569,2160973414442079825,2576258127092392389,8859164600609509599,3244965994197971423,4346500813790781456,6711061630625788706,17524687034731675698,16106594043204403862,14818641]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_4 : List (List Nat) := [[w5,w11,w2,w78,w3,w0,w1],[w5,w11,w83,w4,w3,w0,w1],[w5,w428,w2,w4,w3,w0,w1],[w5,w271,w2,w4,w3,w0,w1],[w5,w163,w2,w4,w3,w0,w1],[w5,w272,w2,w4,w3,w0,w1],[w5,w15,w10,w2,w3,w0,w1],[w5,w15,w14,w2,w4,w0,w1],[w5,w15,w2,w4,w6,w0],[w5,w15,w2,w4,w6,w0,w1],[w5,w15,w2,w4,w66,w0,w1],[w5,w15,w2,w4,w3,w27,w1],[w5,w38,w7,w2,w3,w0,w1],[w5,w38,w2,w12,w3,w0,w1],[w5,w63,w2,w4,w3,w0,w1],[w5,w106,w2,w4,w3,w0,w1],[w5,w297,w2,w3,w0,w1],[w5,w70,w2,w4,w6,w3],[w5,w70,w2,w4,w3,w1],[w5,w53,w21,w2,w3,w0,w1],[w5,w53,w2,w6,w3,w0],[w5,w53,w2,w66,w3,w0,w1],[w5,w53,w2,w3,w0,w27,w1],[w5,w53,w2,w3,w0,w1,w16],[w5,w40,w2,w12,w3,w0,w1],[w5,w40,w2,w4,w3,w0,w1],[w5,w40,w2,w3,w0,w1],[w5,w17,w2,w12,w0,w1],[w5,w17,w2,w4,w0,w1],[w5,w7,w33,w2,w3,w0,w1],[w5,w7,w8,w2,w3,w0,w1],[w5,w7,w14,w2,w3,w0,w1],[w5,w7,w9,w2,w3,w0,w1],[w5,w7,w21,w2,w3,w0,w1],[w5,w7,w2,w83,w3,w0,w1],[w5,w7,w2,w6,w3,w0],[w5,w7,w2,w6,w3,w0,w1],[w5,w7,w2,w66,w3,w0,w1],[w5,w7,w2,w3,w0,w27,w1],[w5,w7,w2,w3,w0,w51,w1],[w5,w7,w2,w3,w0,w1,w35],[w5,w7,w2,w3,w0,w1,w16],[w5,w267,w2,w3,w0,w1],[w5,w324,w2,w3,w0,w1],[w5,w252,w2,w3,w0,w27,w1],[w5,w269,w2,w3,w0,w1],[w5,w136,w2,w12,w3,w0],[w5,w136,w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_4 : LevelN true s8_T 6 s8_d_6_4 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 445 [16087472562924303411,3681077941508110433,16082456524493709791,76578867489361761,2157632098971553809,11664193421105229832,16221403874846510619,10439113119616824816,1014349922942583325,2408051347255808223,153574415192424734,6876189699818328609,17298908954704814871,8138603821127679261,149202904103722482,16222494869146308112,734332003872465154,3962502736044302,423758386485395937,3391524988560531790,94013609897681155,17429213918143050014,3313069189915079366,3039848355351359926,1306357677403713568,9294074525616496384,17571180587481302497,14041979805028716869,16254318854373712158,3310880397219205666,1332526603897528908,3310760761909961230,9360167161291648831,17383319303110291308,193373456068256735,17721729336383551903,3394481888394419649,16274306180716748673,1014067339663056832,6980325167238013184,1080886660457831962,6850368718537015577,4463581605636743957,139863093745237045,6132335949462311355,4588391889100479247,3126588113860640258,16225171892311432736,2170736188655214080,207480059855040737,4398]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_5 : List (List Nat) := [[w5,w33,w10,w3,w0,w1],[w5,w33,w21,w4,w3,w0,w1],[w5,w33,w2,w12,w3,w0,w1],[w5,w133,w2,w4,w3,w0,w1],[w5,w283,w2,w4,w3,w0,w1],[w5,w493,w2,w4,w3,w0,w1],[w5,w8,w10,w3,w0,w1],[w5,w8,w2,w12,w3,w0,w1],[w5,w201,w2,w4,w3,w0,w1],[w5,w75,w10,w2,w3,w0,w1],[w5,w75,w2,w3,w0,w1],[w5,w99,w10,w2,w3,w0],[w5,w99,w2,w4,w3,w0],[w5,w298,w2,w3,w0,w1],[w5,w10,w14,w3,w0,w1],[w5,w10,w56,w2,w3,w0,w1],[w5,w10,w9,w3,w0,w1],[w5,w10,w21,w2,w3,w0,w1],[w5,w10,w21,w3,w0,w1],[w5,w10,w2,w43,w3,w0,w1],[w5,w10,w2,w6,w3,w0],[w5,w10,w2,w3,w57,w0,w1],[w5,w10,w2,w3,w0,w27,w1],[w5,w10,w2,w3,w0,w25,w1],[w5,w10,w2,w3,w0,w1],[w5,w10,w2,w3,w0,w22],[w5,w10,w83,w3,w0,w1],[w5,w19,w2,w3,w0,w1],[w5,w61,w2,w3,w0,w1],[w5,w494,w2,w3,w0,w1],[w5,w137,w2,w3,w0,w1],[w5,w212,w2,w4,w3,w0,w1],[w5,w14,w21,w4,w3,w0,w1],[w5,w14,w2,w12,w3,w0,w1],[w5,w14,w2,w4,w6,w0],[w5,w14,w2,w4,w66,w0,w1],[w5,w299,w2,w4,w0,w1],[w5,w56,w2,w4,w3,w27,w1],[w5,w150,w2,w4,w3,w0,w1],[w5,w294,w2,w4,w3,w0,w1],[w5,w9,w2,w12,w3,w0,w1],[w5,w9,w2,w4,w3,w0,w16],[w5,w31,w2,w4,w3,w0,w1],[w5,w31,w4,w3,w0,w1],[w5,w21,w2,w12,w3,w0,w1],[w5,w21,w2,w4,w6,w3,w0],[w5,w21,w2,w4,w3,w0,w1],[w5,w21,w4,w3,w0,w51,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_5 : LevelN true s8_T 6 s8_d_6_5 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 488 [6922382288626778598,16081408547639926278,16086296150073608851,16168169957624908451,4463631221367251216,17441880751369888381,2308480811143398221,17415174675627056642,16213047586387201846,44510298080600320,16081792290052829698,1157472537319188324,16214050473875615265,16145932490134412801,14989773129748846176,8462011220299275,4480946248150736642,10727328082540110816,12744923500761202210,440809743894577445,851708168672247996,17556403449115389774,2381364000758769997,16145867417356796914,5630590310421500453,2747870873287524443,1018839218940421487,5616565214211080736,16144876971791278827,1490472733744509937,1005058086749794398,5329570229581189607,351563422197748960,16285317381823144542,16185459804018716162,640882982423522032,5621186058345309407,6930281173131200175,693403640820523197,10233882638903345696,1306362617183340513,16073362533042741008,13105194153382259381,17582127861063458699,17492247112386176349,6769230064681907549,76574452785340758,621216263018915041,63613923205488430,57858]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_6 : List (List Nat) := [[w5,w168,w2,w4,w3,w0,w1],[w5,w168,w4,w3,w0,w1],[w5,w145,w2,w4,w3,w0,w1],[w5,w41,w2,w4,w3,w0,w1],[w5,w113,w2,w4,w3,w0,w1],[w5,w2,w176,w4,w3,w0,w1],[w5,w2,w83,w12,w3,w0,w1],[w5,w2,w270,w4,w3,w0],[w5,w2,w495,w4,w3,w0],[w5,w2,w24,w4,w6,w0],[w5,w2,w12,w111,w3,w0,w1],[w5,w2,w12,w6,w3,w0],[w5,w2,w12,w6,w3,w0,w1],[w5,w2,w12,w3,w57,w1],[w5,w2,w12,w3,w0,w27,w1],[w5,w2,w12,w3,w0,w51,w1],[w5,w2,w12,w3,w0,w1],[w5,w2,w12,w3,w0,w45],[w5,w2,w12,w3,w27,w1],[w5,w2,w12,w101,w0,w1],[w5,w2,w44,w3,w0,w27,w1],[w5,w2,w44,w3,w0,w1],[w5,w2,w496,w3,w0,w1],[w5,w2,w116,w3,w0,w1],[w5,w2,w50,w3,w0,w1],[w5,w2,w59,w3,w0,w1],[w5,w2,w62,w3,w57,w0,w1],[w5,w2,w62,w3,w0,w27,w1],[w5,w2,w300,w3,w0,w1],[w5,w2,w92,w3,w0,w1],[w5,w2,w58,w3,w0,w1],[w5,w2,w4,w43,w3,w27,w1],[w5,w2,w4,w186,w3,w0,w1],[w5,w2,w4,w497,w3,w0,w1],[w5,w2,w4,w60,w3,w0,w1],[w5,w2,w4,w6,w3,w0,w27],[w5,w2,w4,w6,w3,w0,w13],[w5,w2,w4,w6,w3,w0,w16],[w5,w2,w4,w6,w3,w13],[w5,w2,w4,w37,w0,w1],[w5,w2,w4,w134,w0,w1],[w5,w2,w4,w32,w0,w1],[w5,w2,w4,w230,w0,w1],[w5,w2,w4,w88,w3,w0,w1],[w5,w2,w4,w3,w811,w1],[w5,w2,w4,w3,w498,w0,w1],[w5,w2,w4,w3,w0,w207,w1],[w5,w2,w4,w3,w0,w123,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_6 : LevelN true s8_T 6 s8_d_6_6 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 632 [9646501874151588354,16303690761551086100,1314512905467731472,16069442567092167214,306573657740675461,1162511833147811295,2315894604045349408,16072026698389979150,4800503751841632,135671411490611217,1302118725119246608,17369858063637286926,14043876343290917187,8571424202648784393,16078517097569771281,16068876258507627152,2441485764180122768,1111565805167899105,8001178959485558266,14114599957424721698,6867462835431014681,1216553690858975515,16583048709968949774,1302070261226888688,1285481229483110462,16227340133489320208,3316023844159954432,1157450796496716257,1183910343228920350,2314921548174659058,1153530367260714510,6768946386892284417,1242431514425745543,796871130093719072,3319748938537427285,16078097020998397456,63614525316673286,3918380238512709408,6981143540736663075,17300937367616626974,3686888845595453965,2306424858147047135,17824990481006543071,16116428066738153997,16222059376139135584,4175137983856449025,4539978083697889504,8001223020477935622,5142530241377406464,2585566936098332928,6769594205395169057,1305499506298450651,1288643099267335903,17455401806615162369,5620741483560876397,1009054866303224754,3057366070365380354,15416435055770889714,2454798392983817760,77089225918390784,3687733270543205089,17377877076801730271,2378197670937206637,18]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_7 : List (List Nat) := [[w5,w2,w4,w3,w0,w162,w1],[w5,w2,w4,w3,w0,w27,w1],[w5,w2,w4,w3,w0,w151,w1],[w5,w2,w4,w3,w0,w79,w1],[w5,w2,w4,w3,w0,w71],[w5,w2,w4,w3,w0,w89,w1],[w5,w2,w4,w3,w0,w25,w1],[w5,w2,w4,w3,w0,w287,w1],[w5,w2,w4,w3,w0,w42,w1],[w5,w2,w4,w3,w0,w161,w1],[w5,w2,w4,w3,w0,w130,w1],[w5,w2,w4,w3,w0,w13,w1],[w5,w2,w4,w3,w0,w30],[w5,w2,w4,w3,w0,w499],[w5,w2,w4,w3,w0,w500],[w5,w2,w4,w3,w0,w22],[w5,w2,w4,w3,w0,w45],[w5,w2,w4,w3,w207,w1],[w5,w2,w4,w3,w13,w1],[w5,w2,w160,w3,w0,w1],[w5,w2,w6,w3,w49,w0],[w5,w812,w4,w3,w0,w1],[w5,w114,w4,w3,w0,w1],[w420,w11,w2,w4,w3,w0,w1],[w813,w2,w4,w3,w0,w1],[w501,w2,w4,w3,w0,w16],[w363,w11,w2,w4,w3,w0,w1],[w363,w2,w4,w60,w3,w0,w1],[w363,w2,w4,w3,w0,w1],[w421,w2,w4,w3,w0,w1],[w18,w34,w2,w4,w6,w0],[w18,w52,w2,w4,w3,w0],[w18,w11,w8,w4,w3,w0],[w18,w11,w2,w4,w60,w0,w1],[w18,w11,w2,w4,w3,w0,w30],[w18,w28,w8,w2,w4,w3,w0],[w18,w40,w2,w4,w3,w0,w1],[w18,w17,w2,w4,w0,w1],[w18,w7,w8,w2,w4,w3,w0],[w18,w7,w10,w2,w3,w0,w1],[w18,w7,w2,w4,w6,w0,w1],[w18,w7,w2,w4,w3,w0,w35],[w18,w8,w10,w4,w3,w0],[w18,w8,w2,w12,w4,w3,w0],[w18,w8,w2,w4,w3,w0,w23],[w18,w55,w2,w4,w0,w1],[w18,w19,w2,w4,w3,w0],[w18,w19,w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_7 : LevelN true s8_T 6 s8_d_6_7 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 555 [17375465783379389937,1438721891645858131,602901888130478898,1361759154438615571,17501157536667263008,3521833657761249549,82426947323082463,15483150265338945307,17524028890352058631,2213201669240380781,3535939316624257040,1014032280548486675,9718521716096844002,9717423953556259,1004964682796286706,12848212155878662762,77089294604308740,11271936059745641185,2716233687219962594,16959978023763781150,77091356144440290,17524137284903830062,2353678559675071341,80192739661701134,2162026986843725662,1598524713246060545,914529796086435841,3316778938383995182,16213026897078980625,3319171745983856128,207448234123991008,2729334146445869661,207462455576649232,17298547106377949470,17306806711276983405,2369179278330945732,76594321138066657,135404860735495696,16144861377267360094,12744973644768349713,3318219475416785422,181252576033129265,144645225699209284,1165891755664483339,567783603881913842,58792115521396961,12343420996200173040,11813539591615495673,16130469004474125344,13470305931063465408,148622020269187871,323985667840290415,153173110369285503,147122540001493730,17458189103523876353,17453685134249156854,199293965]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_8 : List (List Nat) := [[w18,w61,w2,w4,w3,w0,w1],[w18,w65,w2,w4,w3,w0,w1],[w18,w31,w4,w3,w0,w1],[w18,w364,w4,w3,w0,w1],[w18,w39,w4,w3,w0,w1],[w18,w814,w4,w3,w0,w1],[w18,w2,w92,w4,w3,w0],[w18,w2,w4,w60,w0,w1],[w18,w2,w4,w6,w0,w23,w1],[w18,w2,w4,w37,w0,w1],[w18,w2,w4,w66,w0,w1],[w18,w2,w4,w47,w0,w1],[w18,w2,w4,w88,w0,w1],[w18,w2,w4,w3,w0,w162,w1],[w18,w2,w4,w3,w0,w27,w1],[w18,w2,w4,w3,w0,w25,w1],[w18,w2,w4,w3,w0,w23,w35],[w18,w2,w4,w3,w0,w30],[w18,w2,w4,w3,w0,w132],[w18,w2,w4,w3,w0,w54],[w18,w2,w4,w3,w0,w22],[w18,w2,w4,w3,w0,w131],[w18,w114,w4,w3,w0],[w34,w11,w8,w4,w3,w0,w1],[w34,w11,w9,w4,w3,w0,w1],[w34,w38,w31,w4,w3,w1],[w34,w38,w2,w44,w3,w0],[w34,w38,w2,w4,w37,w1],[w34,w38,w2,w4,w3,w16],[w34,w63,w2,w4,w3,w0,w1],[w34,w63,w2,w4,w3,w1],[w34,w103,w2,w4,w3,w1],[w34,w20,w2,w6,w3,w0],[w34,w20,w2,w3,w0,w1],[w34,w8,w31,w4,w3,w0,w1],[w34,w8,w2,w4,w37,w0,w1],[w34,w8,w2,w4,w3,w0,w16],[w34,w121,w2,w4,w3,w0,w16],[w34,w185,w2,w4,w3,w0,w1],[w34,w249,w2,w3,w0,w1],[w34,w249,w114,w3,w0,w1],[w34,w19,w2,w3,w0,w1],[w34,w14,w2,w4,w6,w0],[w34,w9,w31,w4,w3,w0,w1],[w34,w9,w2,w4,w37,w0,w1],[w34,w9,w2,w4,w3,w0,w16],[w34,w21,w2,w4,w3,w0,w1],[w34,w41,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_8 : LevelN true s8_T 6 s8_d_6_8 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 596 [13897829276927459842,12965903025616079353,1153552693032190466,4472076495891862240,135391671727689730,2315182269050011152,16149363060081958416,2163347260587106322,16145701738473456687,1153819616862063345,72178612796784673,207448024438464782,2368926527355104800,16221404067491086463,1288097731916664321,1017814486451359774,17369823072000945696,2458420111827101293,2457388555590172944,16073630881795928096,2318826046309140176,351562335571025922,10835082433353883152,16213558854751752721,153173102319246848,1009105392820690720,4602716275587551233,15212579566556044817,77777111949106946,17299698557078921695,1156880709312351773,16216903573276057345,15122806159097860098,5630308921048686346,1154295267578616544,16168451656229199345,17387837560154095889,76001413633794151,725887754840113887,2543953321648001040,17447400420415889152,9168748910111372109,2380139069846712865,3696874903563141634,12271728514927829264,1153203779755119328,5616021862432038946,72280030143766698,1009899235767755281,13033138243270663938,77652067578945547,2166759260132860174,6187664744011325696,16073265564799070216,4629995489529299237,16070002364861865456,4773]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_9 : List (List Nat) := [[w34,w41,w2,w4,w3,w0,w16],[w34,w2,w209,w4,w3,w0,w1],[w34,w2,w44,w3,w0,w1],[w34,w2,w59,w3,w0,w1],[w34,w2,w4,w6,w3,w13],[w34,w2,w4,w32,w0,w1],[w34,w2,w4,w3,w0,w89,w1],[w34,w2,w4,w3,w0,w42,w1],[w34,w2,w4,w3,w27,w1],[w34,w2,w4,w3,w79,w1],[w34,w2,w4,w3,w25,w1],[w34,w2,w4,w3,w13],[w34,w2,w4,w3,w13,w1],[w502,w2,w4,w3,w0,w151,w1],[w502,w2,w4,w3,w0,w1],[w327,w2,w4,w3,w0,w79,w1],[w327,w2,w4,w3,w0,w1],[w141,w2,w4,w3,w0,w25,w1],[w141,w2,w4,w3,w0,w1],[w301,w7,w2,w4,w3,w0,w1],[w301,w2,w4,w3,w0,w23,w1],[w301,w2,w4,w3,w0,w16],[w256,w2,w4,w3,w0,w1],[w52,w11,w2,w4,w3,w0,w1],[w52,w38,w2,w4,w3,w0],[w52,w38,w2,w4,w3,w0,w1],[w52,w33,w2,w4,w3,w0,w1],[w52,w8,w2,w4,w3,w0],[w52,w8,w2,w4,w3,w0,w1],[w52,w14,w2,w4,w3,w0,w1],[w52,w9,w2,w4,w3,w0,w1],[w52,w215,w2,w4,w3,w0,w1],[w52,w2,w815,w4,w3,w0,w1],[w52,w2,w12,w3,w0,w1],[w52,w2,w4,w6,w3,w0],[w52,w2,w4,w6,w3,w0,w1],[w52,w2,w4,w156,w3,w0,w1],[w52,w2,w4,w3,w0,w27,w1],[w52,w2,w4,w3,w0,w51,w1],[w52,w2,w4,w3,w0,w35],[w52,w2,w4,w3,w0,w16],[w503,w2,w4,w3,w0,w1],[w503,w2,w4,w3,w13,w1],[w122,w20,w2,w6,w3,w0,w1],[w122,w20,w2,w3,w0,w1],[w122,w2,w4,w6,w3,w0,w1],[w122,w2,w4,w6,w3,w13,w1],[w122,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_9 : LevelN true s8_T 6 s8_d_6_9 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 619 [70753504667754254,16292429018249953505,16145422144087592450,16069193119767207456,495133235909630805,16145736725776306179,135492822502481426,16189330226131568255,148060107054116899,157065433631951951,1011751766504890126,1012033241498377985,4473593815015223777,16222558180471502559,72294461297724931,7376320106036465934,2422494535309194209,3319154016562372894,855968765778657357,1225064961045102862,1210929401895548639,1162738089920523761,5623156309933032418,8565583768145756642,1162456530503540229,2458415980067292130,2388418467091981024,154004547624046064,17757112797190177294,1005091126633431856,144451812568724189,7600932892316113,10942486251900417,3321825996535357700,2392540601143896050,16203703090973445618,17357451396710798143,17356742388021898045,14114146958066036502,12836934453938103342,16000726180048007650,17347687703801438771,8480681406898115,13257611182595834884,3102455344192994687,1539652914415550690,2382932509997344225,2125693479062281744,16077427504538533662,2382561575349131248,2309819810633093664,7921834172777239073,16078992113661951949,17358476200839621990,135725789666746125,2513323194429940449,247138594410533379,7921889884182016275,81648831589244943,13847988320914898641,63628835993051138,16938374709532234273,2594110691435474960,42431741966]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_10 : List (List Nat) := [[w122,w2,w4,w3,w13,w1],[w208,w11,w8,w4,w3,w0,w1],[w208,w2,w50,w3,w0,w1],[w208,w2,w4,w3,w0,w71,w1],[w208,w2,w4,w3,w0,w1,w30],[w816,w2,w4,w3,w0,w1],[w817,w2,w4,w3,w0,w1],[w504,w9,w2,w4,w3,w0,w1],[w504,w2,w4,w3,w0,w1],[w424,w2,w4,w3,w0,w1],[w329,w2,w4,w3,w0,w1],[w187,w55,w2,w4,w3,w0,w1],[w187,w10,w2,w4,w3,w0,w1],[w187,w2,w4,w3,w0,w1],[w818,w2,w4,w3,w0,w1],[w84,w11,w8,w4,w3,w0,w1],[w84,w40,w2,w12,w3,w0,w1],[w84,w7,w10,w2,w3,w0,w1],[w84,w7,w2,w3,w0,w1],[w84,w8,w4,w3,w0,w1],[w84,w75,w2,w4,w3,w1],[w84,w9,w4,w3,w0,w1],[w84,w2,w12,w3,w0,w1],[w84,w2,w50,w3,w0,w1],[w84,w2,w59,w3,w0,w1],[w84,w2,w4,w6,w3,w0,w1],[w84,w2,w4,w3,w0,w71,w1],[w84,w2,w4,w3,w0,w1],[w84,w2,w4,w3,w25,w1],[w84,w2,w78,w3,w0,w1],[w819,w2,w4,w3,w0,w1],[w234,w19,w2,w3,w0,w1],[w234,w2,w4,w3,w0,w1],[w820,w2,w4,w3,w0,w1],[w235,w11,w2,w4,w3,w0,w1],[w235,w2,w4,w3,w0,w1],[w425,w2,w4,w3,w0,w1],[w821,w2,w4,w3,w0,w1],[w68,w11,w8,w4,w3,w0,w1],[w68,w11,w2,w4,w6,w0,w1],[w68,w15,w8,w4,w3,w0,w1],[w68,w15,w14,w2,w4,w0,w1],[w68,w15,w9,w4,w3,w0,w1],[w68,w15,w2,w4,w6,w0,w1],[w68,w8,w4,w3,w0,w1],[w68,w9,w4,w3,w0,w1],[w68,w2,w50,w4,w3,w0,w1],[w68,w2,w250,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_10 : LevelN true s8_T 6 s8_d_6_10 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 480 [1251507787999866883,17441932343883268147,4746630949317415965,1154855955158286592,13789443776457334558,17479998408706879969,7921878297141628013,2382970520118183022,5621305003351225568,1288873979091619361,6773751492180500993,3328741928955026930,16069142545729057760,242654034352224836,13793384313760394800,2395387313772437013,797454133159534066,1185536399946572767,10309602888424305438,1019698288663731701,2454016641192428767,13136420818202264031,16289837683571745297,3323424759423574338,1250015133613448690,16367173196474028066,6782952103538142752,17685057531806146305,2523958486960793840,2369243186438476260,16074212604276433678,4698150985555578886,7710178117903323215,16103733044610228226,16357089381509391121,16149367166879269137,1287768978199744019,5703210876172894759,2453954789799697921,1301541264819691328,10516038106324491808,238427760497332703,454592059748131295,11664060114457337617,16639940386296078,17447174882969383393,72098215303176337,16145932708344897537,280778942517777]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_11 : List (List Nat) := [[w68,w2,w4,w60,w0,w1],[w68,w2,w4,w6,w0,w1],[w68,w2,w4,w3,w0,w1,w188],[w68,w2,w4,w3,w0,w1,w30],[w822,w2,w4,w3,w0,w1],[w146,w7,w2,w4,w3,w0,w1],[w146,w2,w12,w4,w3,w0,w1],[w146,w2,w50,w4,w3,w0,w1],[w146,w2,w4,w78,w3,w0,w1],[w146,w2,w4,w3,w0,w30],[w492,w2,w4,w3,w0,w1],[w330,w39,w4,w3,w0,w1],[w330,w2,w4,w3,w0,w1],[w11,w163,w2,w4,w3,w0,w1],[w11,w28,w8,w4,w3,w0,w1],[w11,w28,w9,w4,w3,w0,w1],[w11,w15,w8,w4,w3,w0,w1],[w11,w15,w14,w2,w4,w0,w1],[w11,w15,w9,w4,w3,w0,w1],[w11,w15,w2,w4,w6,w0,w1],[w11,w38,w7,w2,w4,w3,w1],[w11,w20,w2,w4,w3,w0,w1],[w11,w20,w2,w3,w0,w1],[w11,w70,w2,w4,w3,w1],[w11,w331,w2,w4,w0,w1,w30],[w11,w46,w8,w4,w3,w0,w1],[w11,w46,w9,w4,w3,w0,w1],[w11,w46,w2,w50,w3,w0,w1],[w11,w135,w2,w4,w3,w0,w1],[w11,w279,w2,w4,w3,w0,w1],[w11,w17,w2,w4,w0,w1],[w11,w7,w8,w4,w3,w0,w1],[w11,w7,w10,w2,w3,w0,w1],[w11,w7,w9,w4,w3,w0,w1],[w11,w228,w2,w4,w3,w0,w1],[w11,w505,w2,w4,w3,w0,w1],[w11,w105,w2,w4,w3,w1],[w11,w72,w9,w4,w3,w0,w1],[w11,w72,w2,w4,w3,w0,w1],[w11,w139,w4,w3,w0,w1,w30],[w11,w93,w9,w4,w3,w0,w1],[w11,w93,w9,w4,w3,w1],[w11,w93,w2,w4,w3,w1],[w11,w8,w24,w4,w3,w0,w1],[w11,w8,w12,w4,w3,w0,w1],[w11,w8,w50,w4,w3,w0,w1],[w11,w8,w4,w78,w3,w0,w1],[w11,w8,w4,w43,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_11 : LevelN true s8_T 6 s8_d_6_11 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 356 [16460079261279974161,10084158868392198371,76808072443512048,16074156504151904030,10085968613914709574,10083596807415275744,4464439619644105440,2234979423117766935,17297866509005123068,1654473706918305688,1648178297838630367,7922360538199371274,4672166980935168005,16357127795227274224,1013842030091251712,16233609622657774339,1463460164502946113,17586840360132154222,16289816862089417028,1216250150539755793,16068863167680282670,10519583016469073073,1307084227273235955,1236836090807190049,16168536124017210592,2368916358417408017,9884820765061138672,17386589327062857503,16238060456939423789,1288837783069248504,17346669436352928959,1329651587987791901,17302320765158159759,16130750382356910877,16086895807238644529,16120104835635606836,6120660303015314993,8295049994281685248,16285031726806077920,3683368634015567344,2311505475826522767,138764501471]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_12 : List (List Nat) := [[w11,w8,w4,w60,w3,w0,w1],[w11,w8,w4,w6,w3,w0],[w11,w8,w4,w3,w0,w23,w1],[w11,w8,w4,w3,w0,w1,w30],[w11,w8,w4,w3,w0,w1,w48],[w11,w8,w4,w3,w0,w1,w16],[w11,w180,w4,w3,w0,w1],[w11,w226,w4,w3,w0,w1],[w11,w172,w4,w3,w0,w1],[w11,w55,w2,w4,w3,w0,w1],[w11,w75,w2,w4,w3,w1],[w11,w10,w2,w12,w3,w0,w1],[w11,w10,w2,w3,w0,w1,w48],[w11,w56,w4,w3,w0,w71,w1],[w11,w56,w4,w3,w0,w1,w30],[w11,w193,w4,w3,w0,w1],[w11,w65,w4,w3,w0,w1],[w11,w9,w24,w4,w3,w0,w1],[w11,w9,w12,w4,w3,w0,w1],[w11,w9,w50,w4,w3,w0,w1],[w11,w9,w4,w78,w3,w0,w1],[w11,w9,w4,w167,w3,w0,w1],[w11,w9,w4,w43,w3,w0,w1],[w11,w9,w4,w60,w3,w0,w1],[w11,w9,w4,w3,w0,w71],[w11,w9,w4,w3,w0,w42,w1],[w11,w9,w4,w3,w0,w23,w1],[w11,w9,w4,w3,w0,w1],[w11,w9,w4,w3,w0,w1,w30],[w11,w9,w4,w3,w0,w1,w48],[w11,w9,w4,w3,w0,w1,w16],[w11,w9,w4,w3,w0,w30],[w11,w9,w4,w3,w42,w1],[w11,w31,w4,w3,w0,w1],[w11,w31,w4,w3,w0,w1,w30],[w11,w129,w4,w3,w0,w1],[w11,w21,w4,w3,w0,w1],[w11,w39,w4,w3,w0,w1],[w11,w41,w4,w3,w0,w1],[w11,w2,w365,w4,w3,w0,w1],[w11,w2,w24,w50,w3,w0,w1],[w11,w2,w24,w4,w60,w0,w1],[w11,w2,w24,w4,w6,w0,w1],[w11,w2,w44,w4,w3,w0,w1],[w11,w2,w44,w3,w0,w1],[w11,w2,w50,w4,w3,w0,w1],[w11,w2,w50,w3,w0,w1,w48],[w11,w2,w194,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_12 : LevelN true s8_T 6 s8_d_6_12 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 408 [15284645662280922335,10456777822761347312,4470542810698753264,95102258915893245,17447159489852738623,3593703306483261252,6778164374544638478,4800482049388768,7931367551696756855,1014119720665190144,16456964388033479135,6481124139500457488,4684877548198161,1277042126376345091,1432162287428309216,4839575020364622,10745021525562106081,17446364565521505727,1456315400741838625,4688274931263153631,16204617712021550559,6120638486425034817,1161575761169473297,2449980051188359680,4765092431397133808,383333133114951135,4854304564555222561,2157475039215476548,17646460266022559588,1009405414507405396,1271455387509587985,4468712140603260944,16087495728003366401,2180349553562094197,11389939769482801153,153368807129603860,3612203564274816065,16222248561140769326,14258136047274450416,144913292338540815,1234612059096685199,16563994316521812002,2162279634296504892,3679758805248454145,16095286807027326452,547]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_13 : List (List Nat) := [[w11,w2,w194,w3,w0,w1],[w11,w2,w250,w4,w3,w0,w1],[w11,w2,w229,w4,w3,w0,w1],[w11,w2,w62,w4,w3,w0,w30],[w11,w2,w286,w4,w3,w0,w1],[w11,w2,w58,w4,w3,w0,w1],[w11,w2,w357,w4,w3,w0,w1],[w11,w2,w4,w506,w3,w0,w1],[w11,w2,w4,w160,w3,w1],[w11,w2,w4,w195,w0,w1],[w11,w2,w4,w236,w0,w1],[w11,w2,w4,w6,w3,w0,w30],[w11,w2,w4,w36,w3,w0,w1],[w11,w2,w4,w36,w0,w1],[w11,w2,w4,w36,w0,w1,w30],[w11,w2,w4,w37,w0,w1],[w11,w2,w4,w66,w3,w0,w1],[w11,w2,w4,w47,w0,w1],[w11,w2,w4,w3,w159,w0,w1],[w11,w2,w4,w3,w57,w1],[w11,w2,w4,w3,w0,w247,w1],[w11,w2,w4,w3,w0,w507,w1],[w11,w2,w4,w3,w0,w823],[w11,w2,w4,w3,w0,w1,w237],[w11,w2,w4,w3,w0,w1,w178],[w11,w2,w4,w3,w0,w1,w188],[w11,w2,w4,w3,w0,w1,w30],[w11,w2,w4,w3,w0,w1,w132],[w11,w2,w4,w3,w0,w1,w253],[w11,w2,w4,w3,w0,w1,w54],[w11,w2,w4,w3,w0,w1,w22],[w11,w2,w4,w3,w0,w1,w131],[w11,w2,w4,w3,w0,w1,w45],[w11,w2,w4,w3,w0,w1,w158],[w11,w2,w4,w3,w0,w237],[w11,w2,w4,w3,w27,w1],[w11,w2,w4,w3,w296,w1],[w11,w2,w4,w3,w25,w1],[w11,w2,w4,w3,w42,w1],[w11,w2,w4,w3,w80,w1],[w11,w2,w4,w3,w13,w1],[w11,w2,w824,w3,w0,w1],[w11,w2,w219,w3,w0,w1],[w11,w2,w3,w49,w0,w1],[w11,w270,w4,w3,w0,w1],[w429,w2,w4,w3,w0,w1],[w271,w2,w4,w3,w0,w1],[w163,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_13 : LevelN true s8_T 6 s8_d_6_13 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 526 [17308705712567611907,2369225470230196061,2157292602220994321,2346988962859516405,17452029167212032530,3391211901869384045,17716941129983734038,3683381918344367622,2169035034006000096,3572882772608282851,2440722375635760145,17356888611020017152,16120898805986951307,17437970712846347269,13326188878411259787,3593631838279687936,18168047591335730684,16115319772503016107,4541043284446257,3895909660502597105,4066170591328526182,12636522095823872256,2157505765777998305,1009738007113228117,2455976783247314063,17749212866275066335,89517705675272989,145184385591877934,16366915433523322356,16068867788298780928,2362402179907718726,17447791722331309120,16078466542526016877,16078428767464211414,2316452216054871254,315778645848093217,17447204913389186562,1136841285584412648,17380764269831647489,14330209983677972317,3611341826302219036,16082369877838652195,16370040263556331601,2536122623022072066,3580841160406598627,3473120073614810883,1283347709329219075,17965385648657531875,3522103109262328861,17788941030410018577,1432300893225823744,9084569774335070944,7052423792274838496,287685062976024075,856200828314255904,72090999744172066,2037561073633980433,8205337647813558528,41595379186]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_14 : List (List Nat) := [[w825,w2,w4,w3,w0,w1],[w210,w8,w2,w4,w3,w0,w1],[w210,w9,w2,w4,w3,w0,w1],[w210,w2,w4,w6,w0,w1],[w826,w2,w4,w3,w0,w1],[w28,w38,w7,w2,w3,w1],[w28,w148,w2,w4,w3,w0,w1],[w28,w20,w2,w6,w3,w0,w1],[w28,w20,w2,w3,w0,w1],[w28,w243,w2,w4,w3,w0,w1],[w28,w7,w8,w2,w3,w0,w1],[w28,w7,w9,w2,w3,w0,w1],[w28,w7,w2,w3,w0,w1,w35],[w28,w7,w2,w3,w51,w1],[w28,w33,w9,w4,w3,w0,w1],[w28,w73,w2,w4,w3,w0,w1],[w28,w8,w14,w4,w3,w0,w1],[w28,w8,w2,w12,w3,w0,w1],[w28,w8,w2,w4,w6,w3,w0],[w28,w95,w2,w4,w3,w0,w1],[w28,w19,w2,w3,w0,w1],[w28,w108,w2,w4,w3,w0,w1],[w28,w14,w9,w4,w3,w0,w1],[w28,w14,w2,w4,w6,w0,w1],[w28,w102,w2,w4,w3,w0,w1],[w28,w193,w2,w4,w3,w0,w1],[w28,w827,w2,w4,w3,w0,w1],[w28,w9,w2,w12,w3,w0,w1],[w28,w9,w2,w4,w3,w0,w1],[w28,w9,w4,w3,w0,w51,w1],[w28,w129,w2,w4,w3,w0,w1],[w28,w21,w2,w4,w3,w0,w1],[w28,w41,w2,w4,w3,w0,w1],[w28,w113,w2,w4,w3,w0,w1],[w28,w2,w98,w4,w3,w0,w1],[w28,w2,w44,w3,w0,w1],[w28,w2,w50,w3,w0,w1],[w28,w2,w59,w3,w0,w1],[w28,w2,w58,w3,w0,w1],[w28,w2,w4,w6,w3,w0,w35],[w28,w2,w4,w6,w3,w13,w1],[w28,w2,w4,w112,w3,w0,w1],[w28,w2,w4,w32,w3,w0,w1],[w28,w2,w4,w32,w0,w1],[w28,w2,w4,w3,w0,w71,w1],[w28,w2,w4,w3,w0,w128,w1],[w28,w2,w4,w3,w27,w1],[w28,w2,w4,w3,w151,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_14 : LevelN true s8_T 6 s8_d_6_14 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 411 [2450547398858105134,2585363192242818849,1018113472243753230,16289524119100059873,1022614214979497984,16109672671057469745,148634249621018896,3977513880576290,1432723094649176593,16149331112284327938,4465619056302322143,16111379113764139367,3545196741130270579,17371249151940026638,17406709398144784157,16069125087470794525,2457964700875429299,932360506658201072,63615615819970144,123391603300639248,2391992086785233890,14347890130086399506,9288815968416223,2383002478940656161,2386380179239280114,1297285191180808736,2377935929369550626,2395388202646044686,2395389302296142094,1179397748396265474,16297982664853558498,8583280558099931666,2315133363279683840,12181347592372238,122340931977405035,1382607356149233122,16216937658699603714,135392629203480097,77344]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_15 : List (List Nat) := [[w28,w2,w4,w3,w25,w1],[w28,w2,w4,w3,w130,w1],[w28,w2,w4,w3,w13,w1],[w508,w10,w2,w3,w0,w1],[w828,w9,w2,w4,w3,w0,w1],[w272,w2,w4,w66,w3,w0,w1],[w272,w2,w4,w3,w0,w1],[w211,w2,w4,w32,w0,w1],[w211,w2,w4,w3,w0,w1],[w15,w148,w2,w4,w0,w1],[w15,w106,w2,w4,w0,w1],[w15,w20,w2,w4,w6,w0,w1],[w15,w20,w2,w6,w0,w1],[w15,w70,w2,w4,w6,w1],[w15,w366,w2,w4,w0,w1],[w15,w46,w8,w2,w4,w0,w1],[w15,w46,w9,w2,w4,w0,w1],[w15,w46,w2,w4,w0,w1,w35],[w15,w367,w2,w4,w0,w1],[w15,w90,w14,w4,w0,w1],[w15,w72,w2,w4,w3,w0,w1],[w15,w8,w10,w4,w3,w0,w1],[w15,w8,w14,w4,w0,w1],[w15,w8,w2,w4,w43,w0,w1],[w15,w8,w2,w4,w6,w0],[w15,w95,w2,w4,w0,w1],[w15,w55,w10,w2,w4,w0,w1],[w15,w55,w2,w4,w0,w1],[w15,w81,w14,w2,w4,w0,w1],[w15,w10,w14,w2,w4,w0,w1],[w15,w10,w14,w4,w0,w1],[w15,w10,w9,w4,w3,w0,w1],[w15,w10,w2,w4,w6,w0,w1],[w15,w10,w2,w4,w3,w25,w1],[w15,w19,w2,w4,w3,w0,w1],[w15,w19,w2,w3,w0,w1],[w15,w104,w2,w4,w0,w1],[w15,w108,w2,w4,w0,w1],[w15,w14,w9,w4,w0,w1],[w15,w14,w2,w4,w0,w1,w16],[w15,w102,w2,w4,w0,w1],[w15,w9,w2,w4,w43,w0,w1],[w15,w21,w2,w4,w3,w0,w1],[w15,w41,w2,w4,w3,w0,w1],[w15,w189,w2,w4,w3,w0,w1],[w15,w2,w368,w4,w0,w1],[w15,w2,w44,w3,w0,w1],[w15,w2,w177,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_15 : LevelN true s8_T 6 s8_d_6_15 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 542 [1432723097134174434,1018060913971945729,1153171166842650673,5625895228225368846,150554194726490848,3952268071855534084,1360931722329587761,16078378495700492046,16161200188308716566,1328003895962115577,230670802280964897,2162024697350193422,3324165791906007521,1359806712575099361,5621532340049223178,72076286508401889,11886654183477403664,71370484349571551,9358239927860481009,16213259788004225299,1576275343811096065,180479481634414606,13096222491442983391,2157384612385255714,2160003859946266441,5544298382482333689,5694835813940055827,16099807864826949634,2157505769507713441,1288048314240196633,1018110407847378974,16232118877437419280,17911342384497746212,2157524336391555357,15716983317280526794,8461915725565969,16144874226519638753,6421566347142889744,2157550140580557025,17429714638557273993,17319469715138075421,2172757097737865501,1374399558932045297,16074324664505250482,5616580401394814865,16162559107788824538,13339086647416397301,17501072745648217856,6493611288925634652,16144864666744394703,16146214768471965969,17326744009107316219,3314955952366590493,1381744031382278623,16070760019585926163,11664049596654291105,766138634116210185,3541764521901351230,207514685842260705,16725793834806743614,481]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_16 : List (List Nat) := [[w15,w2,w59,w3,w0,w1],[w15,w2,w274,w3,w0,w1],[w15,w2,w62,w4,w6,w0],[w15,w2,w92,w4,w3,w0,w1],[w15,w2,w4,w509,w0,w1],[w15,w2,w4,w43,w0,w1,w35],[w15,w2,w4,w510,w0,w1],[w15,w2,w4,w60,w0,w1],[w15,w2,w4,w511,w0,w1],[w15,w2,w4,w6,w0,w13,w1],[w15,w2,w4,w6,w0,w1,w16],[w15,w2,w4,w6,w0,w35],[w15,w2,w4,w6,w13,w1],[w15,w2,w4,w66,w0,w1],[w15,w2,w4,w112,w0,w1],[w15,w2,w4,w32,w0,w1],[w15,w2,w4,w88,w0,w1],[w15,w2,w4,w3,w0,w1,w188],[w15,w2,w4,w3,w0,w1,w30],[w15,w2,w4,w3,w0,w1,w22],[w15,w2,w4,w3,w27,w1],[w15,w2,w4,w3,w25,w1],[w15,w2,w6,w49,w0,w1],[w15,w2,w49,w0,w1],[w38,w103,w2,w4,w3,w0],[w38,w40,w2,w4,w3,w0,w1],[w38,w17,w2,w4,w0,w1],[w38,w7,w10,w2,w3,w0,w1],[w38,w7,w2,w44,w3,w0,w1],[w38,w7,w2,w4,w3,w1,w16],[w38,w512,w2,w4,w3,w0,w1],[w38,w10,w2,w12,w3,w0,w1],[w38,w10,w2,w4,w3,w0,w22],[w38,w61,w2,w4,w3,w0,w1],[w38,w65,w2,w4,w3,w0,w1],[w38,w31,w4,w3,w0,w1],[w38,w39,w4,w3,w0,w1],[w38,w2,w12,w44,w3,w0,w1],[w38,w2,w50,w4,w3,w0,w1],[w38,w2,w58,w4,w3,w0,w1],[w38,w2,w4,w182,w3,w0,w1],[w38,w2,w4,w37,w0,w1],[w38,w2,w4,w47,w0,w1],[w38,w2,w4,w3,w0,w1,w54],[w38,w2,w4,w3,w0,w1,w45],[w38,w2,w4,w3,w0,w30],[w38,w2,w4,w3,w0,w22],[w513,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_16 : LevelN true s8_T 6 s8_d_6_16 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 563 [13267031520009458222,7927145895297035795,1153222633859088863,12768023666643689486,4472551479111970853,1014400842465665280,1022666764688821776,16869905728693744609,135440045142054479,3314949355267293409,3958314989850113,1953985957016625186,17717010429563179744,1504224132486524947,1176862205844069872,17446402201848057870,1014351909693284204,1864507915763769702,15090984137066086414,79340840130052575,3985424184330031918,1288064750815424787,17374326613561553375,2391976942083459869,16226675194766417681,1016584120603574308,6769720792258048995,15716984416804933967,4481385720970878449,279504781005822031,16941962360118055230,4471477524031856896,77371044611031265,13127413749055687454,9231811625572954593,16073560234380866271,1431899568493178562,3607977166448377341,3153890967617082130,9575379925308639,8943576859955991193,1575999577411411712,1156879763803332356,2157225188650538463,186300155265159212,3315658535954419716,17370434410030952673,2800958325917867613,6769194043055411712,6769192682590888414,495677494386364670,69206629342765073,16213769127467221217,17455390172655968544,16112592969959219037,6769576568711742145,13969933419818311727,13969915484112543491,1153781392493187334,1178667590174]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_17 : List (List Nat) := [[w513,w2,w4,w3,w0,w1,w132],[w514,w2,w4,w3,w0,w1],[w514,w2,w4,w3,w0,w1,w253],[w97,w10,w2,w4,w3,w0,w1],[w97,w2,w4,w3,w0,w1],[w97,w2,w4,w3,w0,w1,w22],[w433,w2,w4,w3,w0,w1],[w63,w46,w2,w4,w3,w0,w1],[w63,w7,w2,w4,w3,w0,w1],[w63,w7,w2,w4,w3,w1],[w63,w9,w4,w3,w0,w1],[w63,w2,w24,w4,w3,w0,w1],[w63,w2,w12,w4,w3,w0,w1],[w63,w2,w515,w4,w3,w0,w1],[w63,w2,w4,w829,w3,w0,w1],[w63,w2,w4,w3,w0,w1,w30],[w63,w2,w4,w3,w0,w1,w48],[w63,w2,w4,w3,w23,w1],[w63,w2,w4,w3,w1,w16],[w142,w8,w2,w4,w3,w0,w1],[w142,w9,w2,w4,w3,w0,w1],[w142,w2,w4,w3,w0,w1,w35],[w142,w2,w4,w3,w1,w16],[w103,w2,w4,w3,w0],[w103,w2,w4,w3,w0,w1],[w103,w2,w4,w3,w0,w1,w16],[w103,w2,w4,w3,w0,w16],[w103,w2,w4,w3,w1],[w103,w2,w4,w3,w1,w16],[w240,w20,w2,w3,w0,w1],[w240,w2,w4,w3,w0,w1],[w830,w2,w4,w3,w0,w1],[w831,w2,w4,w3,w0,w1],[w332,w2,w4,w3,w0,w1],[w148,w7,w2,w4,w3,w0,w1],[w148,w2,w12,w4,w3,w0,w1],[w148,w2,w4,w3,w0,w23,w1],[w435,w2,w4,w3,w0,w1],[w106,w8,w4,w43,w3,w0,w1],[w106,w8,w4,w3,w0,w1],[w106,w9,w4,w43,w3,w0,w1],[w106,w9,w4,w3,w0,w1],[w106,w2,w516,w4,w3,w0,w1],[w106,w2,w4,w3,w0,w1,w369],[w277,w20,w2,w6,w3,w0,w1],[w277,w20,w2,w3,w0,w1],[w436,w2,w4,w3,w0,w1],[w437,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_17 : LevelN true s8_T 6 s8_d_6_17 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 527 [3522100782468030721,1158026403986399488,14977879390796382434,2658006748167733272,16083423123470409474,1297602025300638145,18141026841794691551,148937508873506077,1253709200528110494,2175851176580881910,16111946744335639330,16081542790330160593,2159440982988355537,3607965080711454621,16069170494065660383,4108358041658299601,17342550657249522190,7922134252213296413,2159425302270435196,1009651712980295933,2368930665283047903,5693412075498514144,3531579885612896260,16094475298545008704,16293478154460074721,6781840498590944785,16239425969797017569,1009053707182099972,9087685567714427361,18303210677078986800,85007513644294418,2454781904572047392,928268336646005471,16153885279739839038,3977002459717412,1216553601710559761,9080204636946826017,7927480155170147907,288626328934948342,2158053111562428895,2242212145846554687,16087157082375127300,17428680904361776369,8146144628580870,72388503851175937,14919864118832661024,572483837001470482,1301827345895793375,9236302302742704607,2369387282035638497,9817681510391582,3561786742778367524,227727528296723]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_18 : List (List Nat) := [[w20,w70,w2,w4,w3,w1],[w20,w70,w2,w3,w0,w1],[w20,w70,w2,w3,w1],[w20,w53,w2,w3,w0,w1],[w20,w7,w2,w6,w3,w0,w1],[w20,w7,w2,w3,w0,w1],[w20,w10,w2,w3,w0,w1],[w20,w190,w2,w4,w3,w0,w1],[w20,w190,w2,w3,w0,w1],[w20,w56,w2,w3,w0,w1],[w20,w2,w24,w6,w0,w1],[w20,w2,w12,w6,w3,w0,w1],[w20,w2,w12,w3,w0,w1],[w20,w2,w4,w3,w0,w191,w1],[w20,w2,w4,w3,w0,w13,w1],[w20,w2,w4,w3,w13,w1],[w20,w2,w6,w3,w183,w0,w1],[w20,w2,w6,w3,w0,w191,w1],[w20,w2,w6,w3,w0,w23,w1],[w20,w2,w3,w183,w0,w1],[w20,w2,w3,w49,w0,w1],[w20,w2,w3,w0,w191,w1],[w20,w2,w3,w0,w23,w1],[w20,w2,w3,w0,w13,w1],[w20,w2,w3,w0,w1,w48],[w20,w2,w3,w0,w1,w16],[w20,w2,w3,w13,w1],[w832,w2,w4,w3,w0,w1],[w297,w8,w2,w4,w3,w0,w1],[w297,w9,w2,w4,w3,w0,w1],[w833,w2,w3,w0,w1],[w70,w10,w2,w4,w3,w1],[w70,w517,w2,w4,w3,w1],[w70,w2,w24,w4,w6,w1],[w70,w2,w4,w6,w37,w1],[w70,w2,w4,w37,w1],[w70,w2,w4,w3,w13,w1],[w70,w2,w4,w3,w1,w16],[w70,w2,w3,w49,w1],[w164,w2,w4,w6,w3,w0,w1],[w164,w2,w4,w3,w0,w1],[w331,w2,w4,w0,w1,w30],[w439,w2,w4,w0,w1,w22],[w834,w2,w4,w3,w0,w1],[w242,w17,w2,w4,w0,w1],[w117,w17,w2,w4,w0,w1],[w117,w2,w4,w3,w0,w1],[w442,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_18 : LevelN true s8_T 6 s8_d_6_18 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 656 [11309029063185531361,5620807065869873426,1009054729018466065,17311801913161752049,1360137735060389661,7546021518303278,16074476127022748383,16227100555109930498,2657528597727797537,17374325580960534018,2729306915847803580,2157470649589751822,17374326748971655087,206903762090938925,2513323057177694511,3310160100819275266,16073664834012635777,10732362697866744354,2386380105963659041,1153168903361201121,1382904225277862446,17902335812703964974,3537542383360163885,3310729428245526239,16073679144119954850,2167039633432581184,17880098734117428720,221485196830048301,14920708767802840048,14852305593166802425,2166809861878449631,2513046310758522352,6776544221656389088,16212974132777790961,17357190864715189762,153657646051794989,3310692380715323425,17428651351731081392,2386365605524680185,3316477817977178831,3310477795290644705,16230424481793171680,80503621491417346,16135731358288961374,2441239615760105762,2458424308022706190,2455060073547964449,1864664096895276256,2166759796531795680,3964701759430912,7921864802372222993,2157257305107783927,6908803501201953023,7924049519809994240,3219535935181086967,16147654367464265440,18000624987485031954,16213131230324020013,16087752819386289657,3318114028084925234,2306445405189234706,3665685867964268815,2440986397709165062,3665664267734888977,1428449339740479000,16117589159491854110,10605407793929132082,17447018484362392287,16072810726901771565,2607007227855114562,4903874782516298721,16241156669655146305,1266687921697595916]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_19 : List (List Nat) := [[w171,w2,w4,w0,w1],[w53,w72,w2,w3,w0,w1],[w53,w9,w2,w12,w3,w0,w1],[w53,w2,w44,w3,w0,w1],[w53,w2,w50,w3,w0,w1],[w53,w2,w58,w3,w0,w1],[w53,w2,w58,w3,w0,w1,w16],[w53,w2,w4,w3,w0,w42,w1],[w53,w2,w4,w3,w0,w1,w30],[w53,w2,w4,w3,w13,w1],[w53,w2,w3,w0,w1,w45],[w184,w2,w58,w4,w3,w0,w1],[w184,w2,w4,w3,w0,w1],[w184,w2,w4,w3,w0,w1,w16],[w243,w10,w4,w3,w0,w1],[w243,w2,w12,w4,w3,w0,w1],[w198,w2,w4,w3,w0,w1],[w443,w2,w12,w4,w3,w0,w1],[w835,w2,w4,w3,w0,w1],[w244,w2,w44,w4,w3,w0,w1],[w244,w2,w44,w3,w0,w1],[w244,w2,w4,w3,w0,w1],[w40,w17,w2,w4,w0,w1],[w40,w136,w2,w4,w3,w0,w1],[w40,w90,w4,w3,w0,w1],[w40,w8,w12,w4,w3,w0,w1],[w40,w8,w4,w3,w0,w1],[w40,w10,w2,w12,w3,w0,w1],[w40,w10,w12,w3,w0,w1],[w40,w10,w4,w3,w0,w1],[w40,w9,w12,w4,w3,w0,w1],[w40,w9,w4,w3,w0,w1],[w40,w2,w50,w4,w3,w0,w1],[w40,w2,w62,w4,w3,w0,w1],[w40,w2,w4,w292,w3,w0,w1],[w40,w2,w4,w281,w3,w0,w1],[w40,w2,w4,w6,w3,w0,w1],[w40,w2,w4,w3,w0,w1],[w40,w2,w4,w3,w0,w1,w359],[w40,w2,w4,w3,w0,w1,w45],[w40,w2,w4,w3,w0,w1,w16],[w40,w2,w4,w101,w0,w1],[w40,w2,w3,w0,w1,w48],[w836,w2,w4,w3,w0,w1],[w518,w2,w4,w6,w0,w1],[w444,w2,w4,w3,w0,w1],[w273,w2,w4,w32,w0,w1],[w46,w73,w2,w4,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_19 : LevelN true s8_T 6 s8_d_6_19 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 528 [18177337010978582497,9570828253585232,1967824624309255668,16145425910778191346,17716899448193297940,17605379157454364184,153651396001997093,2801013629563051536,2378497925288570365,17464704677423771122,2801013657999250733,1226436990397914638,3311644219236552960,2306936001146192100,153421460708126724,8788865792242218018,16145651458009993217,1174114728908546064,856129428711874624,9435521903291666466,3310183243178595039,16315980566393250261,17356910210164276739,16144876960061846829,5971507033172685591,15361210847831862783,17393710168588607266,2450523486170449453,16258824111234887153,3310675699866411011,7124490298643898198,40618108135611938,1685154542086399012,3904050640131585089,1202655843099680367,2306144679430811169,16077323050446364974,17590533757984438370,4688843431466787677,2369210776199290635,4904873139093401074,16070270495153144834,463290649747144886,16086048825729756656,811176807159963234,2045442420258392513,3310720908307914529,12973463433796170822,9668652122763214352,26489842931426015,2168028983062295009,1153168924281274780,1155567887375740417,2453583484726353409,17448036729300991504,16073380040785463085,17758501531935441958,9535137137055533,4463475008039908063,14352396689179017291,2096630818795744]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_20 : List (List Nat) := [[w46,w8,w2,w12,w3,w0,w1],[w46,w19,w2,w3,w0,w1],[w46,w9,w2,w12,w3,w0,w1],[w46,w41,w2,w4,w3,w0,w1],[w46,w2,w12,w3,w0,w1,w35],[w46,w2,w44,w3,w0,w1],[w46,w2,w50,w3,w0,w1],[w46,w2,w59,w3,w0,w1],[w46,w2,w58,w3,w0,w1],[w46,w2,w58,w3,w0,w1,w16],[w46,w2,w4,w32,w0,w1],[w46,w2,w4,w3,w0,w89,w1],[w46,w2,w4,w3,w0,w42,w1],[w46,w2,w4,w3,w0,w1,w30],[w125,w2,w4,w3,w0,w1],[w125,w2,w4,w3,w0,w1,w16],[w333,w2,w4,w3,w0,w1],[w367,w2,w24,w4,w0,w1],[w238,w2,w59,w3,w0,w1],[w238,w2,w4,w3,w0,w1],[w135,w2,w4,w3,w0,w1],[w279,w2,w4,w3,w0,w1],[w175,w17,w2,w4,w0,w1],[w837,w2,w4,w0,w1],[w239,w2,w44,w3,w0,w1],[w239,w2,w4,w3,w0,w1],[w17,w136,w2,w4,w0,w1],[w17,w90,w2,w4,w0,w1],[w17,w33,w2,w4,w0,w1],[w17,w8,w2,w12,w4,w0,w1],[w17,w8,w2,w4,w3,w0,w1],[w17,w8,w2,w4,w0,w1],[w17,w10,w2,w12,w0,w1],[w17,w10,w2,w4,w0,w1],[w17,w14,w2,w4,w0,w1],[w17,w9,w2,w12,w4,w0,w1],[w17,w9,w2,w4,w3,w0,w1],[w17,w9,w2,w4,w0,w1],[w17,w2,w62,w4,w0,w1],[w17,w2,w4,w111,w0,w1],[w17,w2,w4,w6,w0,w1],[w17,w2,w4,w3,w0,w1,w35],[w17,w2,w4,w0,w51,w1],[w17,w2,w4,w0,w1],[w17,w2,w4,w0,w1,w35],[w17,w2,w4,w0,w1,w45],[w17,w2,w4,w0,w1,w16],[w838,w2,w4,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_20 : LevelN true s8_T 6 s8_d_6_20 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 645 [5620870764456828694,1009109645957409570,3310651836228177295,1905830800672559335,351612828035243782,3310745927148560686,1360137733979430664,9592028544688206,16078569817712243169,7922396755435319922,16075649382474833938,1307978154112911474,7147549531423467059,2378547047392965343,2167357596492493154,3310675038658027810,1272317470973165960,7071460729400992992,76009796621140703,2441036828951576846,17298623047036646162,1576292932957288477,1162493720270868590,1410435138716865247,16069442627364380446,3310745928623585682,12889147299925778180,2288636870178844185,16086321182187295455,3313684912620310850,4470351624120820137,76807638353129762,1154576418555658719,3665698455658827886,3310776977910091310,2369190443417264474,17861629352628851006,16078530365247031853,8803967324502498498,17442972618319912720,17344170445147941677,4818579209612974637,17372251692917256196,16103233980704213805,4818595633576541858,10583339474891235095,17357184322991440122,3327581279770294829,2450237073258971615,1093709366335615711,2383199008627495462,1018061434953801953,7939266829927648801,1301854893851419105,17861557657526997038,16077312677262830381,17929638329719847858,7124426526997730605,12889025113292214305,3313438624563720474,16076780703437741978,17375187402958435138,11888837670418206253,12889286868981702434,15194903120706400815,16222614646464785913,16072271699956674035,16225675544839000754,3314142309728988663,3310463553733255524,11736133367657324459,16081825004273872374,16347816864390189826,16073348869125066263,13784975433023826898,16229616198539480604,13780472606695960048,18309386342938586620,3312927099460783878,2389773073859343049,16331443006419628321,2513305618352120338,16078514972047630113,17449129544353977522,12673144886936034093,40464]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_21 : List (List Nat) := [[w839,w2,w4,w3,w0,w1],[w7,w72,w9,w2,w3,w0,w1],[w7,w72,w2,w3,w0,w1],[w7,w33,w10,w3,w0,w1],[w7,w33,w9,w4,w3,w0,w1],[w7,w73,w2,w4,w3,w0,w1],[w7,w93,w9,w2,w4,w3,w1],[w7,w8,w10,w3,w0,w1],[w7,w8,w14,w4,w3,w0,w1],[w7,w8,w2,w24,w3,w0,w1],[w7,w8,w2,w4,w6,w3,w0],[w7,w95,w2,w4,w3,w0,w1],[w7,w55,w10,w2,w3,w0,w1],[w7,w55,w2,w3,w0,w1],[w7,w99,w10,w2,w3,w0,w1],[w7,w81,w10,w2,w3,w0,w1],[w7,w81,w14,w2,w3,w0,w1],[w7,w81,w2,w3,w0,w1],[w7,w220,w10,w2,w3,w0,w1],[w7,w10,w14,w2,w3,w0,w1],[w7,w10,w14,w3,w0,w1],[w7,w10,w9,w2,w3,w0,w1],[w7,w10,w9,w3,w0,w1],[w7,w10,w2,w6,w3,w0,w1],[w7,w10,w2,w3,w0,w25,w1],[w7,w10,w2,w3,w0,w1,w22],[w7,w10,w2,w3,w0,w1,w16],[w7,w19,w2,w3,w0,w1],[w7,w137,w2,w3,w0,w1],[w7,w108,w2,w4,w3,w0,w1],[w7,w14,w9,w4,w3,w0,w1],[w7,w14,w2,w4,w6,w0,w1],[w7,w102,w2,w4,w3,w0,w1],[w7,w193,w2,w4,w3,w0,w1],[w7,w9,w2,w24,w3,w0,w1],[w7,w9,w2,w4,w3,w42,w1],[w7,w9,w4,w3,w0,w51,w1],[w7,w9,w4,w3,w0,w1,w35],[w7,w129,w2,w4,w3,w0,w1],[w7,w21,w2,w3,w0,w1],[w7,w41,w2,w4,w3,w0,w1],[w7,w2,w98,w4,w3,w0,w1],[w7,w2,w24,w6,w0,w1],[w7,w2,w24,w3,w0,w1,w35],[w7,w2,w44,w3,w0,w1],[w7,w2,w59,w3,w0,w1],[w7,w2,w92,w3,w0,w1],[w7,w2,w4,w6,w3,w0,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_21 : LevelN true s8_T 6 s8_d_6_21 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 575 [3313735649265967582,306671245852860191,4466131430122979872,3310412765997445651,10439688349421777390,17313330078966288017,16230393035633986109,16068863185129120735,17300347013990125427,8011325042559318845,16076758872081527519,16292664015475048418,17500857384132238225,16149344157907758586,18032341637150012127,15266925470323574349,14928864260845026815,17500918049255023839,4463069863000092154,16076746622569935021,16072769688222694386,3809776131486260836,7354677524896669469,4464722271641207775,6043568626361000240,16095933174864804533,6582870856820464114,1241108904224426489,17388466266842530783,17357207481471858253,12623020225127540029,1492015928057725919,1228921334201254879,16213160203927225311,11042894395387432433,1431881967984378847,12797064034722832144,16107432015897443828,5616695209272146820,16113947575452598809,2395340574082070019,279100297828836319,10317169588054207999,4466327141462892441,4890821500596248341,17500708042682940922,17009571403404492283,14920813959254774751,16083362787582627320,17294581133797463315,278960402746989389,11174520365401521660,2166479575234384863,17451295989983076642,288257614281302333,17500724601191388383,16087122017798864370,568825117802498804,5616007370650959345,16070238610528268311,17299416450538082276,17294124101469720365,16090781391619368781,144133965121061855,4466131428196761076,4890632121082573187,3881875545924775417,4465725708386459123,17294912543184126562,17320032693527736893,17368525447456996445,4701178663974985261,18380280021147513576,4347063514735529773,17500709142046175967,16302451422661852659,2291819774566465933,6769099690682170876,1879090681136218588,17501354692810891999,2158032651358941245,1527809961690729486,4464250163823894318,14186057449250689395,16131961966818104087,3319748938820427346,16213562158104969506,4463385958471163792,16292716133072575877,16083266835842986257,16374512881420676482,1648049001838526687,314683114601983]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_22 : List (List Nat) := [[w7,w2,w4,w6,w3,w13,w1],[w7,w2,w4,w112,w3,w0,w1],[w7,w2,w4,w32,w3,w0,w1],[w7,w2,w4,w32,w0,w1],[w7,w2,w4,w3,w0,w282,w1],[w7,w2,w4,w3,w0,w71,w1],[w7,w2,w4,w3,w0,w89,w1],[w7,w2,w4,w3,w0,w128,w1],[w7,w2,w4,w3,w0,w42,w1],[w7,w2,w4,w3,w0,w1,w30],[w7,w2,w4,w3,w0,w1,w370],[w7,w2,w4,w3,w0,w1,w371],[w7,w2,w4,w3,w79,w1],[w7,w2,w4,w3,w42,w1],[w7,w2,w4,w3,w51,w1,w16],[w7,w2,w4,w3,w13,w1],[w7,w2,w66,w3,w0,w1],[w7,w2,w3,w0,w27,w1],[w7,w2,w3,w0,w25,w1],[w7,w2,w3,w0,w1,w22],[w840,w2,w92,w4,w3,w0,w1],[w841,w2,w4,w3,w0,w89,w1],[w842,w2,w4,w3,w0,w42,w1],[w519,w2,w3,w0,w1,w16],[w126,w2,w4,w6,w3,w13,w1],[w126,w2,w4,w3,w13,w1],[w245,w121,w2,w4,w3,w0,w1],[w245,w41,w2,w4,w3,w0,w1],[w843,w2,w3,w0,w1,w16],[w269,w2,w3,w0,w1],[w228,w2,w4,w3,w0,w1],[w505,w2,w4,w3,w0,w1],[w203,w2,w3,w0,w1],[w136,w8,w2,w12,w4,w3,w0],[w844,w2,w4,w3,w0,w1],[w512,w2,w4,w3,w0,w1],[w105,w8,w2,w4,w3,w0,w1],[w105,w9,w2,w4,w3,w0,w1],[w105,w2,w4,w3,w0,w1,w35],[w105,w2,w4,w3,w1,w16],[w845,w2,w4,w3,w1],[w448,w2,w4,w3,w0,w1],[w449,w2,w4,w3,w0,w1],[w846,w9,w2,w4,w3,w0,w1],[w847,w2,w4,w3,w0,w1],[w90,w31,w4,w3,w0,w1],[w90,w21,w4,w3,w0,w1],[w90,w41,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_22 : LevelN true s8_T 6 s8_d_6_22 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 528 [16126649126075723249,17668711229846258790,16068864047093753357,18226594428778053077,6768911443667411773,16135656325352972205,16827469072443577139,17293948871674969585,2584952945542077789,4463726035526213528,3148108359578546932,17299688322197831155,852884509498072173,781056784498290737,16123437529349976543,14047011049243031046,11559457248785375,16243903318667104290,8195697695473137,1233583388861969121,4964639365081408479,17295800451794334179,16105784850364989757,3413646320246925682,17645556673567375859,1431865330085441901,1805683132895321881,2161468195969490958,4463455414467682302,17514552693903122901,1238774937693667901,1383416452940964831,17664207484948206067,1034455667405861437,4463664970952864479,16117209054199406532,4463561871726605874,5452766215965455141,2360434933557167084,17370911639483584739,7412798946273205101,502261169225855236,17364558639366340625,7196495347760361069,5082017621556759,16158388857602122258,16228987432997085209,711865823492898304,803679164085350434,1576433669191955169,8592294641616223760,1212025620477636703,97440851334192898,189959437836018192,2307089997402021890,16072804177941499982,8349415134380170596,6768966443641290233,2143464331155603916,16073830021975105280,1020755667723356369,1382888781044035553,3682221209051866336,17433962739947167233,6779852726531387456,2163664065644270560,17303403120168927713,153309707897993053,8054177843]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_23 : List (List Nat) := [[w90,w2,w4,w37,w0,w1],[w90,w2,w4,w3,w0,w27,w1],[w339,w41,w2,w4,w3,w0,w1],[w339,w2,w4,w3,w0,w1],[w450,w2,w4,w3,w0,w1],[w372,w31,w2,w4,w3,w0,w1],[w372,w31,w4,w3,w0,w1],[w372,w2,w4,w3,w0,w1],[w72,w33,w4,w3,w0,w1],[w72,w93,w2,w4,w3,w0,w1],[w72,w10,w9,w3,w0,w1],[w72,w10,w2,w3,w0,w1],[w72,w14,w4,w3,w0,w1],[w72,w56,w2,w4,w3,w0,w1],[w72,w9,w2,w12,w3,w0,w1],[w72,w21,w2,w4,w3,w0,w1],[w72,w2,w295,w4,w3,w0,w1],[w72,w2,w12,w3,w0,w1],[w72,w2,w4,w43,w3,w0,w1],[w72,w2,w4,w3,w0,w290,w1],[w72,w2,w4,w3,w0,w42,w1],[w72,w2,w4,w3,w0,w1],[w848,w2,w4,w3,w0,w1],[w254,w10,w2,w3,w0,w1],[w254,w9,w2,w4,w3,w0,w1],[w214,w2,w4,w3,w0,w1],[w214,w2,w3,w0,w1],[w849,w2,w4,w37,w0,w1],[w850,w2,w4,w47,w0,w1],[w33,w10,w12,w3,w0,w1],[w33,w10,w4,w3,w0,w25,w1],[w33,w10,w4,w3,w0,w1,w22],[w33,w10,w4,w3,w0,w1,w16],[w33,w10,w3,w0,w1,w48],[w33,w61,w4,w3,w0,w1],[w33,w65,w4,w3,w0,w1],[w33,w9,w12,w4,w3,w0,w1],[w33,w9,w4,w3,w0,w23,w1],[w33,w31,w4,w3,w0,w1],[w33,w21,w4,w3,w0,w1],[w33,w39,w4,w3,w0,w1],[w33,w41,w4,w3,w0,w1],[w33,w41,w4,w3,w0,w1,w16],[w33,w2,w58,w4,w3,w0,w1],[w33,w2,w4,w82,w0,w1],[w33,w2,w4,w37,w0,w1],[w33,w2,w4,w47,w0,w1],[w33,w2,w4,w3,w0,w27,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_23 : LevelN true s8_T 6 s8_d_6_23 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 571 [1377539503698665758,1027069276279665456,1225035611826611200,3566302123468416032,3319168193429757971,2318808454121001490,1018060906407518510,16150504280154104064,9295691512066998547,9502316496475643666,12127615461999128050,16149927104128082432,1260445916381568800,9358213947936695776,149781135623131151,2891894939122140174,16299483687238546674,3679449837685596738,1857135853542892161,3681658069872146465,1360313672232238593,2166246882883657742,2315147222118961442,4463803908666875934,9502359781615989368,63348353936908070,15523328477498199537,63347267517550848,76821013165302110,77089032271195633,797337112520220942,5277639519829796063,6507121027824313873,5615991569455800336,16144865943119855978,4912881964842757650,1153222636244695313,16076462279089877215,16073628674183661589,16112241127314294581,15581874285161942853,1013556404600345567,16068859301174776288,18056020522441769093,16144860269201342253,144960781254975555,3995488325993264,3310161540489488095,16072818840098431336,16081813383646411651,1157718544591222419,1009107445547366111,1064220672070123745,1009107446050852368,16083200008012038369,15653931786556084933,0]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_24 : List (List Nat) := [[w33,w2,w4,w3,w0,w1,w54],[w33,w2,w4,w3,w0,w1,w45],[w192,w41,w2,w4,w3,w0,w1],[w192,w2,w4,w3,w0,w1],[w192,w2,w4,w3,w0,w1,w16],[w373,w39,w2,w4,w3,w0,w1],[w373,w39,w4,w3,w0,w1],[w373,w2,w4,w3,w0,w1],[w133,w21,w2,w4,w3,w0,w1],[w133,w2,w4,w3,w0,w1],[w283,w2,w4,w3,w0,w1],[w374,w31,w2,w4,w3,w0,w1],[w374,w31,w4,w3,w0,w1],[w374,w2,w4,w3,w0,w1],[w73,w10,w4,w3,w0,w1],[w73,w2,w12,w4,w3,w0,w1],[w73,w2,w4,w43,w0,w1],[w73,w2,w4,w3,w0,w23,w1],[w461,w2,w4,w3,w0,w1],[w289,w65,w2,w4,w3,w0,w1],[w289,w2,w4,w3,w0,w1],[w375,w14,w2,w4,w0,w1],[w375,w2,w4,w6,w0,w1],[w851,w2,w4,w3,w0,w27,w1],[w451,w21,w2,w4,w3,w0,w1],[w493,w2,w4,w3,w0,w1],[w93,w10,w9,w4,w3,w0,w1],[w93,w120,w9,w2,w4,w0,w1],[w93,w9,w31,w4,w3,w0,w1],[w93,w9,w2,w4,w3,w23,w1],[w93,w2,w4,w3,w0,w42,w1],[w147,w9,w2,w4,w3,w0,w1],[w147,w2,w4,w3,w0,w1],[w8,w55,w10,w4,w3,w0,w1],[w8,w55,w4,w3,w0,w1],[w8,w75,w10,w4,w3,w0,w1],[w8,w81,w4,w3,w0,w1],[w8,w10,w12,w3,w0,w1],[w8,w10,w4,w43,w3,w0,w1],[w8,w10,w4,w6,w3,w0],[w8,w10,w4,w3,w0,w25,w1],[w8,w10,w3,w0,w1,w48],[w8,w61,w4,w3,w0,w1],[w8,w104,w4,w3,w0,w1],[w8,w14,w12,w4,w3,w0,w1],[w8,w14,w4,w6,w0],[w8,w14,w4,w3,w0,w23,w1],[w8,w65,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_24 : LevelN true s8_T 6 s8_d_6_24 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 595 [2327338401824956193,8736406668601744882,7808663548737459167,834256613277995999,306826557511319584,18046731976830082910,16213057880731961917,2314309528220343873,4948910640782905602,1153222633641083361,1382961662409310734,4466289757806551520,2080832618738409354,18204639311567913267,1153453797366849325,1171235116339512350,78215152521175070,4464439481648288030,16124907499667316714,50629213789487011,11808176595886080270,3522069093268250383,2157752035375591648,16147425535153078367,17310497694007442929,699148237187083069,16433967097381392750,153137850356731905,207670524945620804,1360105976746803425,4467871959871512606,6770283530247078113,6768980815078757152,11392383569246830864,5616131844545121808,16071362310605500776,8295050040009752581,3522095618808112607,103286554096640,11755836624864591,17644822450215588100,16117325267738833678,14717199257303907715,3665658226289525727,16078552167363174175,3313751170779706388,12806814434909352095,5616028180849791409,15266922014199374417,2493391045667106818,1017829049432858379,16077333135511989455,12704076280018052819,3260025759347658224,16078414070604422912,1809869672366864083,5616602271443389985,13334640437137375274,4904820551338484117,2450235540303503104,702807477032202027,2265677810260381787,16158053633747709959,14568564408144823824,16104310296222557151,4463094585275317924,1026245533640679469,933054119112991711,4464163302111764286,6565043123750039757,3733288316577046811,2002762615391977540,16419890450182324802,46070]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_25 : List (List Nat) := [[w8,w31,w4,w3,w0,w1],[w8,w39,w4,w3,w0,w1],[w8,w2,w376,w4,w3,w0,w1],[w8,w2,w24,w12,w3,w0,w1],[w8,w2,w24,w4,w6,w0],[w8,w2,w85,w4,w3,w0,w1],[w8,w2,w12,w4,w6,w3,w0],[w8,w2,w12,w4,w3,w0,w45],[w8,w2,w12,w4,w101,w0,w1],[w8,w2,w12,w3,w0,w23,w1],[w8,w2,w12,w3,w0,w1,w48],[w8,w2,w116,w4,w3,w0,w1],[w8,w2,w300,w4,w3,w0,w1],[w8,w2,w58,w4,w3,w0,w1],[w8,w2,w4,w138,w3,w0,w1],[w8,w2,w4,w196,w3,w0,w1],[w8,w2,w4,w82,w3,w0,w1],[w8,w2,w4,w6,w3,w0,w23],[w8,w2,w4,w37,w0,w1],[w8,w2,w4,w47,w0,w1],[w8,w2,w4,w3,w57,w0,w1],[w8,w2,w4,w3,w100,w0,w1],[w8,w2,w4,w3,w0,w27,w1],[w8,w2,w4,w3,w0,w155,w1],[w8,w2,w4,w3,w0,w80,w1],[w8,w2,w4,w3,w0,w1,w377],[w8,w2,w4,w3,w0,w1,w54],[w8,w2,w4,w3,w0,w1,w45],[w8,w2,w4,w3,w0,w45],[w8,w2,w4,w3,w0,w48,w16],[w8,w50,w4,w3,w0,w1],[w8,w4,w60,w3,w0,w1],[w8,w4,w3,w0,w25,w1],[w8,w4,w3,w0,w1,w30],[w8,w4,w3,w0,w1,w22],[w852,w2,w4,w3,w0,w1,w54],[w446,w2,w4,w3,w0,w1,w45],[w520,w4,w3,w0,w1,w16],[w121,w2,w58,w4,w3,w0,w1],[w121,w2,w4,w3,w0,w1,w302],[w853,w4,w3,w0,w1,w16],[w258,w4,w3,w0,w1],[w201,w2,w4,w3,w0,w1],[w185,w2,w4,w3,w0,w1],[w185,w2,w4,w3,w0,w1,w16],[w854,w65,w2,w4,w3,w0,w1],[w180,w4,w3,w0,w1],[w855,w2,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_25 : LevelN true s8_T 6 s8_d_6_25 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 631 [16153090190286586400,4890946578991701490,2450132186147065600,16081795394759036432,4969745137853861781,17294071865712509952,148909225723088445,2381827919820317407,1012997513157006815,76003418596040721,12173476229418925554,4463068121111851488,8421468580267352046,4466995644400459538,6994059297495576637,16419962879259893510,4467186959072050672,2621903812678521326,2800957541263279327,18036676139220603147,1575997358728032333,16096416421216402939,17466698759619417334,2800958540666158653,18036682667570893068,2387207003852308285,2244572582056694046,2480903952973915677,73429393594310401,5616357200308154465,1982673577927839883,17815974610446635999,13933556819648528189,3665649095188538335,16077866143947111923,8565575826162125748,16069086728582856970,1013080125192670513,2309804414304383503,16072208934102676703,66777679608743846,4463070113151463903,789219645034736399,16073432204674026993,18330177183087008950,1218488661338878749,7052365247559354079,3536183661325055949,3098544979426008851,12877795749501417003,1575997091447365394,4463072607474032114,16080214478542073935,16323333163149363171,4633629944983712272,4463370441979450335,3310811196834570206,5620355854558425828,11474593791986491281,17495989753678340143,16077326068400238397,17357613269986050962,351014861001455405,361659207219732519,13596118812502919455,17234698379798377697,18087828221787693488,351100438224783645,1004972654255550974,16285336076725121773,2162291803191119360,1018094088585620994,16077885854434926816,17442971906097679553,2164790227340771793,16079912112315568385,17303478411805456309,3449776971256553499,15996790133489983264,16078659992710676706,16077295699257855780,1301579110021103668,595001877048451105,1297599716154908430,3809774672891982107,3905607003340022]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_26 : List (List Nat) := [[w95,w10,w4,w3,w0,w1],[w95,w2,w12,w4,w3,w0,w1],[w95,w2,w4,w3,w0,w23,w1],[w199,w61,w2,w4,w3,w0,w1],[w199,w2,w4,w3,w0,w1],[w124,w19,w2,w3,w0,w1],[w124,w2,w4,w3,w0,w1],[w55,w81,w2,w4,w0,w1],[w55,w10,w14,w4,w0,w1],[w55,w10,w9,w4,w3,w0,w1],[w55,w10,w2,w3,w0,w1,w48],[w55,w14,w2,w4,w0,w1],[w55,w9,w4,w3,w0,w1],[w55,w2,w24,w4,w0,w1],[w55,w2,w12,w3,w0,w1],[w55,w2,w4,w3,w0,w25,w1],[w55,w2,w4,w3,w0,w1,w22],[w55,w2,w4,w3,w0,w1,w16],[w166,w10,w2,w4,w0,w1],[w166,w2,w4,w0,w1],[w291,w10,w2,w4,w0,w1],[w291,w2,w4,w0,w1],[w325,w2,w4,w3,w0,w1],[w431,w2,w4,w3,w0,w1],[w87,w19,w2,w4,w3,w0,w1],[w87,w19,w2,w3,w0,w1],[w75,w99,w2,w4,w3,w0,w1],[w75,w220,w2,w4,w3,w0,w1],[w75,w10,w9,w4,w3,w0,w1],[w75,w10,w2,w12,w3,w1],[w75,w9,w2,w4,w3,w0,w1],[w75,w2,w4,w3,w0,w1,w22],[w75,w2,w4,w3,w1,w16],[w521,w10,w2,w4,w3,w1],[w521,w2,w4,w3,w1],[w419,w61,w2,w4,w3,w0,w1],[w144,w2,w4,w3,w0,w1],[w99,w10,w9,w4,w3,w0],[w99,w2,w4,w3,w0,w25,w1],[w99,w2,w4,w3,w0,w16],[w344,w2,w4,w3,w0,w1],[w522,w10,w2,w4,w3,w0],[w522,w2,w4,w3,w0],[w81,w14,w2,w12,w3,w0,w1],[w81,w9,w4,w3,w0,w1],[w81,w2,w12,w3,w0,w1],[w81,w2,w4,w6,w0,w1],[w81,w2,w4,w3,w0,w118,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_26 : LevelN true s8_T 6 s8_d_6_26 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 626 [18029280734386126939,17356970949016031293,16071716353162089325,15338997551358408370,16433930254864829938,4621258234658689025,3323590412908491028,16100145325829652863,4962791830142871809,7574474994047905794,86432784618877408,2157259672003674686,16340271041212637305,4468854380794232307,6074779769862479889,16073644642045923590,8020334852420011332,1170940430047383359,2163139454285246465,17448036135644552994,617519840854246477,1288611333201207598,5616588047062737422,3624866427683336564,739962087520928481,17379589208888389122,99242254364984397,17603992660441170464,16146897741336038898,17441594762982272547,6779571655475856717,1288625511758500322,2468095608512176654,11025410069340738527,16143980665909862161,10511123037590467356,5616237334777311242,16069110986554547109,7299755622629778292,17852033991929119967,16072950510907371805,1006929311554205780,8008122525229785852,5616279272568577827,17444708683418492900,1288643097723581773,17383896680913452577,10612616504215613,16073821104372576290,1013325042480716884,16185392674004603408,2310311445911887897,12686641335516565905,5615989031131058402,7268696553442771239,2157983646435184272,15050790595950750679,2162385663945613824,1161966203683487218,2310348679049209055,76578791186637280,76578790683460831,5622992664094336223,9084094562788312289,1157440380886863344,2306654879867740640,1301822871362470879,1018180894871379730,2839201806480842976,278976898436890702,2387405116520923659,18]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_27 : List (List Nat) := [[w81,w2,w4,w3,w0,w25,w1],[w205,w19,w2,w3,w0,w1],[w205,w2,w4,w3,w0,w1],[w452,w2,w4,w3,w0,w1],[w261,w2,w4,w3,w0,w1],[w462,w2,w4,w3,w0,w1],[w298,w2,w4,w3,w25,w1],[w340,w2,w44,w3,w0,w1],[w340,w2,w4,w3,w0,w1],[w473,w19,w2,w3,w0,w1],[w218,w56,w2,w3,w0,w1],[w218,w2,w4,w3,w0,w1],[w218,w2,w3,w0,w1],[w220,w2,w4,w3,w0,w25,w1],[w220,w2,w4,w3,w0,w22],[w523,w31,w4,w3,w0,w1],[w523,w2,w4,w3,w0,w1],[w856,w2,w4,w3,w0,w1],[w10,w284,w2,w4,w3,w0,w1],[w10,w108,w4,w3,w0,w1],[w10,w14,w2,w12,w3,w0,w1],[w10,w14,w12,w3,w0,w1],[w10,w14,w4,w6,w0,w1],[w10,w14,w4,w3,w0,w25,w1],[w10,w14,w4,w3,w0,w1,w22],[w10,w14,w4,w3,w0,w1,w16],[w10,w14,w3,w0,w1,w48],[w10,w102,w4,w3,w0,w1],[w10,w9,w2,w12,w3,w0,w1],[w10,w9,w12,w3,w0,w1],[w10,w9,w4,w43,w3,w0,w1],[w10,w9,w4,w3,w0,w25,w1],[w10,w9,w4,w3,w0,w42,w1],[w10,w9,w4,w3,w0,w1],[w10,w9,w4,w3,w0,w22],[w10,w9,w167,w3,w0,w1],[w10,w9,w3,w0,w1,w48],[w10,w31,w4,w3,w0,w1],[w10,w129,w4,w3,w0,w1],[w10,w21,w4,w3,w0,w1],[w10,w41,w4,w3,w0,w1],[w10,w2,w349,w3,w0,w1],[w10,w2,w12,w6,w3,w0,w1],[w10,w2,w12,w3,w0,w25,w1],[w10,w2,w12,w3,w0,w1],[w10,w2,w12,w3,w25,w1],[w10,w2,w12,w101,w0,w1],[w10,w2,w44,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_27 : LevelN true s8_T 6 s8_d_6_27 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 712 [2039552297712812321,7299756811241278962,3679482539687145952,3682221286629719553,4472603089952726529,4412951563780238868,17586840359777957087,1392983573765639485,16636052615405921503,2454799436646261019,16078378582363272671,16289857491928354307,135671901886500354,2368931294969115150,4345395437187190262,16305086696520745186,6290949401978285665,639931168611762657,5616461529105949054,4962703868109394551,17302304068475941183,785561052270040397,63634109130207758,16285545557327421712,2387489504841829904,1237962329817153550,2368908952887955682,2450275819278585334,16145424318470562321,16111431906067811905,16069156358272716547,1036109462471837508,5618650511433207312,5616236435992600995,1228920318997692871,16124942722142785008,17403280101900025875,2157617907119433805,16068949315636752601,5617115738630126964,1360359001578407046,16145789497844752158,1095182854823936017,9574404322561941262,65616589962165749,12689618587218735137,17357437984318021392,5617082553408324685,13809126723388760808,2469625239757004976,7268564655767500255,16070354133497905701,4468107542683134533,613103081377115679,17357999642489520356,1288628993320557373,10197520776250146817,17459877609799291144,1153732042791640866,1017846597332963886,72656694732202209,76611953297916478,17739156527844815438,2307604495609239645,3644623704019968648,4760659044931145251,1307473115856741343,13280536663607410750,16078570153777958427,18191410035732378853,7587986060838137149,16213241354956772145,2390886801979007265,17501663398634594574,1305498603172845117,2453917410584961550,6769508456699134433,247519001174063]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_28 : List (List Nat) := [[w10,w2,w116,w3,w0,w1],[w10,w2,w50,w3,w0,w1],[w10,w2,w59,w3,w0,w25,w1],[w10,w2,w58,w3,w0,w1],[w10,w2,w4,w43,w3,w25,w1],[w10,w2,w4,w60,w3,w0,w1],[w10,w2,w4,w143,w3,w0,w1],[w10,w2,w4,w6,w3,w0,w22],[w10,w2,w4,w37,w0,w1],[w10,w2,w4,w26,w3,w0,w1],[w10,w2,w4,w26,w0,w1],[w10,w2,w4,w88,w3,w0,w1],[w10,w2,w4,w3,w204,w0,w1],[w10,w2,w4,w3,w107,w0,w1],[w10,w2,w4,w3,w0,w123,w1],[w10,w2,w4,w3,w0,w27,w1],[w10,w2,w4,w3,w0,w118,w1],[w10,w2,w4,w3,w0,w524,w1],[w10,w2,w4,w3,w0,w149,w1],[w10,w2,w4,w3,w0,w25,w1],[w10,w2,w4,w3,w0,w42,w1],[w10,w2,w4,w3,w0,w130,w1],[w10,w2,w4,w3,w0,w13,w1],[w10,w2,w4,w3,w0,w246],[w10,w2,w4,w3,w149,w1],[w10,w2,w4,w3,w13,w1],[w10,w2,w3,w57,w0,w1],[w10,w2,w3,w100,w0,w1],[w10,w2,w3,w0,w25,w1,w48],[w10,w2,w3,w0,w1,w54],[w10,w2,w3,w0,w1,w45],[w10,w98,w4,w3,w0,w1],[w10,w12,w111,w3,w0,w1],[w10,w4,w318,w3,w0,w1],[w19,w14,w4,w3,w0,w1],[w19,w14,w3,w0,w1],[w19,w2,w24,w3,w0,w1],[w19,w2,w12,w3,w0,w1],[w19,w2,w4,w43,w3,w0,w1],[w19,w2,w4,w6,w3,w0],[w19,w2,w4,w3,w0,w109,w1],[w19,w2,w43,w3,w0,w1],[w19,w2,w6,w3,w0],[w19,w2,w3,w0,w109,w1],[w19,w2,w3,w0,w23,w1],[w19,w2,w3,w0,w1,w48],[w19,w2,w3,w0,w1,w16],[w857,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_28 : LevelN true s8_T 6 s8_d_6_28 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 705 [17716899328121901073,3323988727314915604,2378149313635033569,63368283047208514,1017864244556784130,1388285239479034470,1818884998235558977,16069421216024235552,7922151569285515412,2382422898368438759,16068879617188048402,185738194190342980,14442465662484738656,2361379285571072512,12123121151816638478,16312387435115110178,1378739537512126193,76408219883054815,2172439267849924642,1307843653094207745,8524744302232023585,2453918783200162064,1302337773032833249,2383091663700088543,16073930796103307809,3608248072753250790,3608281679932088211,9574380020981714419,16224520982844272705,16266559786531753506,2382652766072938017,17447179487202659842,4463663175218277997,3713022127621865585,17788946488626537695,17294531612603661825,7196604105222031437,4821434469780998,9024650174477377009,2275688903109125089,1264735173860065294,2369192011046261218,9574434271054323486,10727328151204323113,4464339224986247467,1161944259492782665,3314948417148354654,2383495610942923999,16650054311163792142,3665783096900016929,100853814479679503,16190790262602987166,10236300280760704498,6115713148950627551,16077288414990433799,161567882205859748,17573212038311464434,7053200937363458893,8515728600024884022,659974017901407840,3678983559454187298,1009437447784440113,17303921490222374929,16098878689518832461,16290119781270293523,5616792813113029040,17573192315897700339,526353672254709836,672407889484145120,418558779599413070,5618703764317228530,7732105385434472357,10384720728165753311,153155525144169968,16081821123472439569,2630009058637842612,16149380502780912130,14649631648509124386,16275766041079980768,2368930791654089217,16287796926623047694,33062944383250]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_29 : List (List Nat) := [[w858,w2,w4,w3,w0,w1],[w61,w14,w4,w3,w0,w1],[w61,w9,w4,w3,w0,w1],[w61,w2,w4,w6,w3,w0,w1],[w61,w2,w4,w3,w0,w1,w206],[w61,w2,w4,w3,w0,w1,w16],[w859,w9,w2,w4,w3,w0,w1],[w284,w2,w4,w3,w0,w1],[w104,w9,w4,w3,w0,w1],[w104,w2,w12,w3,w0,w1],[w104,w2,w4,w3,w0,w293,w1],[w104,w2,w4,w3,w0,w1,w525],[w104,w2,w4,w3,w0,w1,w16],[w137,w9,w4,w3,w0,w1],[w137,w2,w12,w3,w0,w1],[w137,w2,w4,w3,w0,w352,w1],[w137,w2,w3,w0,w1,w48],[w262,w2,w4,w3,w0,w1],[w108,w2,w12,w4,w3,w0,w1],[w108,w2,w4,w3,w0,w23,w1],[w127,w31,w4,w3,w0,w1],[w127,w2,w4,w37,w0,w1],[w127,w2,w4,w3,w0,w1],[w212,w2,w4,w66,w3,w0,w1],[w212,w2,w4,w3,w0,w1],[w91,w39,w4,w3,w0,w1],[w91,w2,w4,w47,w0,w1],[w91,w2,w4,w3,w0,w1],[w275,w2,w4,w88,w3,w0,w1],[w275,w2,w4,w3,w0,w1],[w275,w2,w4,w3,w0,w1,w16],[w14,w56,w4,w6,w0,w1],[w14,w65,w4,w3,w0,w1],[w14,w9,w12,w4,w3,w0,w1],[w14,w9,w4,w3,w0,w23,w1],[w14,w31,w4,w3,w0,w1],[w14,w21,w4,w3,w0,w1],[w14,w39,w4,w3,w0,w1],[w14,w41,w4,w3,w0,w1],[w14,w41,w4,w3,w0,w1,w16],[w14,w2,w85,w4,w0,w1],[w14,w2,w12,w4,w6,w0,w1],[w14,w2,w50,w4,w3,w0,w1],[w14,w2,w250,w4,w3,w0,w1],[w14,w2,w58,w4,w3,w0,w1],[w14,w2,w4,w378,w0,w1],[w14,w2,w4,w60,w0,w1],[w14,w2,w4,w6,w0,w23,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_29 : LevelN true s8_T 6 s8_d_6_29 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 659 [5179506816438896865,12920251247299198996,2396220412038032113,4909556917981888513,9890261103800173585,1679262409700606895,16094824901232717296,14186170562331482835,10110006872971953177,2450539377500357137,16099806899579257360,16145424321404074948,4467870860736486899,2729561933799539935,16266225584976109074,15874608436432929076,99155422625284128,16078941446069411662,16222494727194283539,2386381004066521632,5616303200284986898,2318813183651938540,5616518481931682050,6769491899689406733,17414062895512023326,329692895480346685,2314305813063262478,15338997547884798210,16213556922041781783,62274100195692802,1165897804537724945,291225304863673857,4746815108492952036,490627462438145520,1162494820294340112,2221645836411028526,207449394802516062,423880690456911633,16221404973781503504,11808172149221363970,11386262119948422661,1233424537122828292,1158234418846949632,4675094721629119711,1216046726579500255,436888750885494558,1928630260901589727,16221403874437693582,4468136176915448898,16108898610359586308,16180888140450299939,135389550886264338,450606467555394094,2513178045475472398,17429216297985826560,2166250169184501069,3310956054341674207,1026253868999189092,13712888496795284703,1013891576077820385,16145932843114053700,1153220769606602769,16154658368198402078,16076511469116645440,17430020186376700116,3622866765]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_30 : List (List Nat) := [[w14,w2,w4,w37,w0,w1],[w14,w2,w4,w66,w0,w1],[w14,w2,w4,w47,w0,w1],[w14,w2,w4,w88,w0,w1],[w14,w2,w4,w88,w0,w1,w16],[w14,w2,w4,w3,w0,w27,w1],[w14,w2,w4,w3,w0,w118,w1],[w14,w2,w4,w3,w0,w25,w1],[w14,w2,w4,w3,w0,w1,w54],[w14,w2,w4,w3,w0,w1,w45],[w14,w2,w4,w0,w13,w1],[w14,w2,w4,w13,w1],[w102,w2,w12,w4,w3,w0,w1],[w102,w2,w4,w3,w0,w23,w1],[w517,w2,w4,w3,w0,w1],[w120,w9,w2,w4,w0,w1],[w120,w2,w4,w0,w1],[w299,w2,w4,w0,w1,w16],[w190,w2,w4,w3,w0,w1],[w64,w4,w6,w3,w0,w1],[w64,w6,w3,w49,w0,w1],[w56,w2,w44,w3,w0,w1],[w56,w2,w4,w3,w0,w42,w1],[w56,w2,w4,w3,w0,w1,w30],[w56,w2,w4,w3,w0,w1,w22],[w56,w2,w4,w3,w27,w1],[w56,w2,w4,w3,w25,w1],[w56,w2,w4,w3,w42,w1],[w56,w2,w4,w3,w13,w1],[w150,w2,w4,w3,w0,w27,w1],[w150,w2,w4,w3,w0,w1],[w193,w2,w12,w4,w3,w0,w1],[w193,w2,w4,w3,w0,w23,w1],[w294,w2,w4,w3,w0,w1],[w526,w2,w4,w6,w0,w1],[w263,w2,w4,w3,w0,w1],[w527,w2,w4,w3,w0,w130,w1],[w527,w2,w4,w3,w0,w1],[w65,w9,w4,w3,w0,w1],[w65,w2,w12,w3,w0,w1],[w65,w2,w4,w6,w3,w0,w1],[w65,w2,w4,w3,w0,w25,w1],[w65,w2,w4,w3,w0,w1,w360],[w65,w2,w4,w3,w0,w1,w16],[w65,w4,w3,w0,w51,w1],[w181,w2,w4,w3,w0,w1],[w140,w2,w4,w3,w0,w13,w1],[w140,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_30 : LevelN true s8_T 6 s8_d_6_30 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 635 [16144860268697411854,161569376838888977,16145692737881021424,9173254251916185073,16216901374590353887,76611847974686722,16150154700887679262,1166679656258134064,16189963412455915009,11664041839136354576,16491986204242337547,4472953210564370189,2653992319238938096,323781931518853636,3809799128603419871,4819941527854784590,6841122159545840,16162941813921828337,16653740727695461875,1288114160890094559,16491950948808121857,10349076225877573125,16069130262075031025,12889026726793971778,58351013636951548,16153875166648983775,420205886441459731,1652576778916158,1099404976898043905,4469643625357598,1720390593055875358,17511647977358098739,16070075326987776573,17302284432163408852,1288162594201145521,17298572863330518495,924609065644953693,50086182163701518,3319161588331601393,17176149540734569968,3675412688434618401,2454497807498817026,1373826988296844511,6768911417308602158,154306420392792496,1576346966671167920,1360120407635553808,4773251580764762145,3524979234416169011,17596506291688316931,90703103730335293,73424484295512580,16131348535204327428,16069157935357237124,16225907804560296550,1247002266050765324,2382982764502783455,17582072822634651616,17586910743018593085,3557265037216463677,3557267428960243944,309461877469340639,17416548299799844063,18087264342878662221,4904895958221943133,153159089402262592,3535328874241847732,12754215728500129299,16068875691049005537,4489508359366708147,3148400905550764827,5642432953527834079,16150209749226294832,3761430604]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_31 : List (List Nat) := [[w140,w2,w4,w3,w13,w1],[w9,w31,w4,w3,w0,w1],[w9,w39,w4,w3,w0,w1],[w9,w2,w860,w4,w3,w0,w1],[w9,w2,w295,w4,w3,w0,w1],[w9,w2,w216,w4,w3,w0,w1],[w9,w2,w376,w4,w3,w0,w1],[w9,w2,w24,w12,w3,w0,w1],[w9,w2,w85,w4,w3,w0,w1],[w9,w2,w12,w4,w3,w0,w1],[w9,w2,w12,w4,w101,w0,w1],[w9,w2,w12,w167,w3,w0,w1],[w9,w2,w12,w3,w0,w23,w1],[w9,w2,w12,w3,w0,w1,w48],[w9,w2,w116,w4,w3,w0,w1],[w9,w2,w50,w4,w3,w0,w1],[w9,w2,w213,w4,w3,w0,w1],[w9,w2,w300,w4,w3,w0,w1],[w9,w2,w58,w4,w3,w0,w1],[w9,w2,w4,w138,w3,w0,w1],[w9,w2,w4,w160,w3,w0,w1],[w9,w2,w4,w350,w3,w0,w1],[w9,w2,w4,w110,w3,w0,w1],[w9,w2,w4,w196,w3,w0,w1],[w9,w2,w4,w82,w3,w0,w1],[w9,w2,w4,w37,w0,w1],[w9,w2,w4,w47,w0,w1],[w9,w2,w4,w3,w57,w0,w1],[w9,w2,w4,w3,w100,w0,w1],[w9,w2,w4,w3,w0,w27,w1],[w9,w2,w4,w3,w0,w296,w1],[w9,w2,w4,w3,w0,w155,w1],[w9,w2,w4,w3,w0,w290,w1],[w9,w2,w4,w3,w0,w25,w1],[w9,w2,w4,w3,w0,w80,w1],[w9,w2,w4,w3,w0,w1,w377],[w9,w2,w4,w3,w0,w1,w54],[w9,w2,w4,w3,w0,w1,w45],[w9,w2,w4,w3,w0,w30],[w9,w2,w4,w3,w0,w132],[w9,w2,w4,w3,w0,w54],[w9,w2,w4,w3,w0,w22],[w9,w2,w4,w3,w0,w131],[w9,w2,w4,w3,w42,w23,w1],[w9,w12,w4,w111,w3,w0,w1],[w9,w12,w4,w3,w0,w51,w1],[w9,w50,w4,w3,w0,w1],[w9,w59,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_31 : LevelN true s8_T 6 s8_d_6_31 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 502 [16161235368525750067,16167445409261178359,16150209671317282865,4746831390916894194,747020157654802912,17356948436627480592,14258133087289877085,16077868856833425433,17582337954435599492,16138435895270449408,1089597214910845908,12929253992070119953,266658110251280,16121828871411982146,17308704460716765973,298890150608344621,4261715945338591,17296954261971814111,16069476935299698929,1301854894924238722,4463366523069670402,16073363837958938443,16069970473749775235,17389363468315855682,9574423275900033101,4901521540110287374,17313723588242824977,4463366439903979837,16078413691463004360,2384339640198891220,1191885931003375888,6133322209745117696,15483095041468920800,4681577513815503117,16073625718713897439,3679779547640698566,2324195017998278129,4464061464435561352,16073629850807570492,17370404769906312643,1503921115471244349,17501598415910274094,17308178128696565713,6768943500235948365,16153005648153469042,16073666500323380800,13768875226953544916,16107151889863822834,2160397272368412644,2192672485483356277,17297833871678955264,16186603318173196893,156540627265126672,877621668938514448,6769516336893845250,1018007798402642595,17330659567834796767,2174710433546634077,442442526438138080,30]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_32 : List (List Nat) := [[w9,w59,w3,w0,w1],[w9,w92,w4,w3,w0,w1],[w9,w4,w60,w3,w0,w1],[w9,w4,w32,w0,w1],[w9,w4,w3,w0,w151,w1],[w9,w4,w3,w0,w79,w1],[w9,w4,w3,w0,w25,w1],[w9,w4,w3,w0,w51,w23,w1],[w9,w4,w3,w0,w23,w1,w35],[w9,w4,w3,w0,w1,w30],[w9,w4,w3,w0,w1,w22],[w215,w2,w4,w3,w0,w1],[w345,w2,w4,w3,w0,w1],[w345,w4,w3,w0,w1],[w354,w2,w4,w3,w0,w1],[w354,w4,w3,w0,w1],[w31,w2,w4,w37,w0,w1],[w31,w2,w4,w3,w0,w1],[w31,w2,w4,w3,w0,w1,w30],[w31,w2,w4,w3,w0,w1,w16],[w31,w2,w4,w303,w0,w1],[w31,w114,w4,w3,w0,w1],[w31,w62,w4,w3,w0,w1],[w31,w4,w6,w3,w0,w1],[w31,w4,w37,w0,w1],[w31,w4,w3,w0,w51,w1],[w31,w4,w3,w0,w1],[w31,w4,w3,w0,w1,w30],[w31,w4,w3,w0,w1,w35],[w31,w4,w3,w0,w1,w16],[w31,w4,w303,w0,w1],[w129,w2,w12,w4,w3,w0,w1],[w129,w2,w4,w3,w0,w23,w1],[w364,w2,w4,w3,w0,w1],[w364,w4,w3,w0,w1],[w355,w2,w4,w3,w0,w1],[w355,w2,w4,w3,w0,w1,w253],[w288,w2,w4,w3,w0,w1],[w288,w2,w4,w3,w0,w1,w54],[w21,w2,w24,w4,w3,w0,w1],[w21,w2,w12,w4,w3,w0,w1],[w21,w2,w12,w3,w0,w1],[w21,w2,w4,w43,w3,w0,w1],[w21,w2,w4,w66,w3,w0,w1],[w21,w2,w4,w3,w57,w0,w1],[w21,w2,w4,w3,w0,w27,w1],[w21,w2,w4,w3,w0,w161,w1],[w21,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_32 : LevelN true s8_T 6 s8_d_6_32 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 571 [7079080354290729726,4463598107437862880,875351039716679794,2323823228875890756,359733970396595679,16068862162452218338,8644624448848002885,11843889518128487920,3253251641653380063,4463068561611039711,3882096410492264354,16130836066669325310,5034974140619158069,17446395500723772913,17536438666025685325,11695269949330031104,5034778153473687026,1288608669216411136,4612584157257663489,6771324626847940833,13697721759919391797,1721464820947026464,103549248774218942,1162502516828135710,8973174596558830,4463666627226767394,2513182391695970446,2162296637463004224,1288238469898429407,11880235098497605790,6768911437706170378,77089706839508165,6769048013634692575,16216620990063509717,423620348331761153,16419880228697596174,63331942775062040,11390976189566506463,2306441420294128160,16081885736413290302,12417824496684885,50188247139950065,77088986592445154,44541155923009008,855980852656688626,1228417129938554914,1225316386167996450,16221415968899384287,503857946692754953,153650235343503586,2170744599745659918,72087984672882705,14293855205844983825,17357451319384244772,14041944637620409197,16137855365308949124,8493526335304366804,12195177027877613046,8493545583531226591,4463369809160842736,17585047873698152602,2213201470894939725,6771378772190074079,21763591476679654,8493720993553192008,2440972100517814786,9573213933058]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_33 : List (List Nat) := [[w21,w2,w4,w3,w0,w1,w132],[w21,w2,w4,w3,w0,w1,w16],[w21,w4,w3,w0,w51,w1],[w21,w4,w3,w0,w1,w35],[w168,w2,w4,w3,w0,w1],[w168,w4,w3,w0,w1],[w145,w2,w24,w4,w3,w0,w1],[w145,w2,w4,w3,w0,w1],[w356,w2,w4,w3,w0,w1],[w356,w4,w3,w0,w1],[w165,w2,w12,w4,w3,w0,w1],[w165,w2,w4,w3,w0,w1],[w165,w2,w4,w3,w0,w1,w45],[w39,w2,w12,w3,w0,w1],[w39,w2,w4,w3,w0,w217,w1],[w39,w2,w4,w3,w0,w1,w22],[w39,w2,w4,w3,w0,w1,w16],[w39,w12,w3,w0,w1],[w39,w4,w6,w3,w0,w1],[w39,w4,w3,w0,w217,w1],[w39,w4,w3,w0,w51,w1],[w39,w4,w3,w0,w1,w22],[w39,w4,w3,w0,w1,w35],[w39,w4,w3,w0,w1,w16],[w379,w2,w4,w43,w3,w0,w1],[w379,w2,w4,w3,w0,w1],[w379,w2,w4,w3,w0,w1,w380],[w41,w2,w24,w4,w3,w0,w1],[w41,w2,w12,w4,w3,w0,w1],[w41,w2,w58,w4,w3,w0,w1],[w41,w2,w4,w861,w3,w0,w1],[w41,w2,w4,w43,w3,w0,w1],[w41,w2,w4,w88,w3,w0,w1],[w41,w2,w4,w3,w115,w0,w16],[w41,w2,w4,w3,w0,w42,w1],[w41,w2,w4,w3,w0,w23,w1],[w41,w2,w4,w3,w0,w1],[w41,w2,w4,w3,w0,w1,w131],[w41,w2,w4,w3,w0,w1,w48],[w41,w2,w4,w3,w0,w1,w16],[w41,w2,w4,w3,w0,w1,w302],[w41,w4,w3,w0,w51,w1],[w41,w4,w3,w0,w1,w35],[w41,w4,w3,w0,w1,w528],[w189,w2,w4,w3,w0,w1],[w189,w2,w4,w3,w0,w1,w16],[w113,w2,w4,w3,w0,w1],[w113,w2,w4,w3,w0,w1,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_33 : LevelN true s8_T 6 s8_d_6_33 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 536 [2311276731590123656,1009303154346653151,8493510524250060255,17330500017320107528,16068881825555194445,1156248485629922165,16419880467119087806,8061916389048622618,16146303300178943488,16107227352732140065,16185393767775211299,2297119624049721617,1089657877058575856,15590883904093889040,16068916038462718687,2451099576275310243,4766021742067531252,16216938758524686833,3322499697605762552,306280028038250771,2656879972061667073,674959540695064359,2009695196435839713,15338984187477624830,3310178780329664270,118746233064788192,16072806170777116176,6439567893537356357,2166268823455831519,6777924679953867008,16090898711674110688,834818679943145621,2157823713548046850,2162543323803411196,16068861204882036191,16078498161250798801,856098848579130916,16358379925192892686,16154658302662414624,4465219932994474529,14041944637619569063,306882646058733607,11808207338486357822,16176399831115100933,16286278757957770800,1009666143916400912,2316221373574406657,2656878452595880002,18103890923210272837,1022845475275940064,16343930218866405600,2162587689258262017,6769512930670224607,14356092971770010,220115810664911074,4755816741305447022,2310628302888623872,819076940405399362,3124919936003093471,615391]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_34 : List (List Nat) := [[w248,w2,w4,w3,w0,w1,w16],[w248,w4,w3,w0,w1,w16],[w2,w176,w4,w3,w0,w1],[w2,w83,w4,w3,w57,w0,w1],[w2,w83,w4,w3,w0,w27,w1],[w2,w209,w4,w3,w0,w1],[w2,w209,w4,w3,w0,w1,w16],[w2,w114,w4,w37,w0,w1],[w2,w529,w4,w3,w0,w1],[w2,w529,w4,w3,w0,w1,w16],[w2,w530,w4,w3,w1,w16],[w2,w477,w4,w3,w0,w1],[w2,w98,w12,w4,w3,w0,w1],[w2,w98,w4,w3,w0,w23,w1],[w2,w475,w4,w3,w0,w1],[w2,w351,w4,w3,w0,w1],[w2,w351,w4,w3,w0,w1,w16],[w2,w334,w4,w3,w0,w1],[w2,w368,w24,w4,w0,w1],[w2,w862,w4,w3,w0,w1],[w2,w216,w4,w3,w0,w1],[w2,w863,w4,w3,w0,w1],[w2,w531,w44,w3,w0,w1],[w2,w531,w4,w3,w0,w1],[w2,w864,w4,w3,w0,w1],[w2,w365,w4,w60,w3,w0,w1],[w2,w365,w4,w3,w0,w1],[w2,w532,w59,w3,w0,w1],[w2,w532,w4,w3,w0,w1],[w2,w285,w4,w32,w0,w1],[w2,w285,w4,w3,w0,w1],[w2,w533,w4,w88,w3,w0,w1],[w2,w533,w4,w3,w0,w1],[w2,w24,w12,w6,w0,w1],[w2,w24,w44,w3,w0,w1],[w2,w24,w50,w3,w0,w1],[w2,w24,w59,w3,w0,w1],[w2,w24,w62,w4,w6,w0],[w2,w24,w58,w3,w0,w1],[w2,w24,w4,w60,w0,w1],[w2,w24,w4,w6,w0,w13,w1],[w2,w24,w4,w6,w0,w35],[w2,w24,w4,w6,w13,w1],[w2,w24,w4,w66,w0,w1],[w2,w24,w4,w112,w0,w1],[w2,w24,w4,w32,w0,w1],[w2,w24,w4,w88,w0,w1],[w2,w24,w4,w3,w0,w89,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_34 : LevelN true s8_T 6 s8_d_6_34 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 602 [13105213566655660576,16078098138446046229,2173832216113452725,7052406130376384736,12348293897040014854,4201278714932224043,16955480171861122544,7052573373385527313,85863396775386616,676066670336429571,1288066889674789152,10236694755758235806,1123790541952224,1016602257562623489,17314737415132415969,16126314875077018733,14258282337083066389,16086296095304323075,16145719132522680276,18303210668488805873,6980616668702646792,16145405428073837535,76562374245539859,17303085284016206270,46126365224229197,2266400230677016593,5755633476096295168,81678324559188000,2164509302254010974,16289803668207250929,5621022304141058322,2873316511849853186,17438639250225503760,17448318140121540973,16145742283581432637,12118607155485864481,2382652709736751376,1219980658961420512,6769158927417486864,2217423849313918813,5107095113883694,17716894924772860434,16144878144084643356,77651987128139289,1155139224123531550,154214263074922497,18169173536946655776,4824447225893507149,16120192798074737425,5998230404531885937,1360797844253982226,77089106403652096,14298348320511164766,17296028047711797739,16214153863708478813,63646407996809472,16068861156597305570,446946120331831430,13203976835625517518,4472637874892838112,2207060827857359074,16073929891900158737,469]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_35 : List (List Nat) := [[w2,w24,w4,w3,w0,w42,w1],[w2,w24,w4,w3,w865,w1],[w2,w24,w4,w3,w381,w1],[w2,w24,w6,w49,w0,w1],[w2,w85,w4,w6,w0,w1],[w2,w85,w4,w3,w0,w1,w35],[w2,w516,w4,w3,w0,w1],[w2,w12,w44,w3,w0,w1],[w2,w12,w59,w3,w0,w1],[w2,w12,w92,w3,w0,w1],[w2,w12,w4,w281,w3,w0,w1],[w2,w12,w4,w94,w3,w0,w1],[w2,w12,w4,w338,w3,w0,w1],[w2,w12,w4,w110,w3,w0,w1],[w2,w12,w4,w6,w3,w0,w35],[w2,w12,w4,w6,w3,w13,w1],[w2,w12,w4,w112,w3,w0,w1],[w2,w12,w4,w32,w3,w0,w1],[w2,w12,w4,w32,w0,w1],[w2,w12,w4,w3,w0,w282,w1],[w2,w12,w4,w3,w0,w71,w1],[w2,w12,w4,w3,w0,w89,w1],[w2,w12,w4,w3,w0,w128,w1],[w2,w12,w4,w3,w0,w42,w1],[w2,w12,w4,w3,w27,w1],[w2,w12,w4,w3,w151,w1],[w2,w12,w4,w3,w25,w1],[w2,w12,w4,w3,w130,w1],[w2,w12,w4,w3,w13,w1],[w2,w12,w66,w3,w0,w1],[w2,w12,w47,w0,w1],[w2,w12,w3,w0,w27,w1],[w2,w12,w3,w0,w25,w1],[w2,w12,w3,w0,w23,w1,w35],[w2,w12,w3,w0,w1,w132],[w2,w12,w3,w0,w1,w253],[w2,w12,w3,w0,w1,w22],[w2,w515,w4,w3,w0,w1],[w2,w341,w4,w3,w0,w1],[w2,w341,w3,w0,w1],[w2,w337,w4,w3,w0,w1],[w2,w337,w3,w0,w1],[w2,w44,w4,w3,w0,w27,w1],[w2,w44,w4,w3,w0,w1],[w2,w44,w219,w3,w0,w1],[w2,w44,w43,w3,w0,w1],[w2,w44,w3,w0,w27,w1],[w2,w44,w3,w0,w23,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_35 : LevelN true s8_T 6 s8_d_6_35 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 600 [2896904254047862259,1302912560434077185,81432035027129824,135422452921536830,4472602734007222542,3395137789708301535,2369175970935199199,17429213329743749857,17366070782175858013,1013923576083889501,3310178849677902562,1009054940693209270,1302070317560291089,17370630320228970558,2369211292257955117,16326078614328119298,75191640500942434,17447237593481424368,1572565177347405597,16104078351394795746,3313302282302457654,25735109553676173,7741107655952552671,16110766821475217409,1708798375577386693,3310146697280282368,3310729485957988890,17441882676554039832,17429503552243305005,16069373977804564269,2174658159035936994,16078148391997139184,3310182640872524688,853114379073089598,1674771847837511713,6786348364803732001,16285052617556901361,2388049164447583746,2519269148705288526,17370385828648378897,1036636059116521277,17482118365353183,16071222672287260433,14487500640731799526,6997719569248083729,16222614647509942318,2166499560443239928,1386552190746631887,3543806107900048158,16083165558549634833,16102407097482612851,5935165615146932197,3127151592435004658,1216643005157543426,5646935462286074130,17357557263616597490,2355946658374765597,16150271299990642750,16149384030274588960,3737762449211863836,16182346000798121481,3310321514264404191,2455057595016360250,16213237994109141249,1374496247492197901,6769948582390980670,175131178995560688,4463366367703068705,553967927]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_36 : List (List Nat) := [[w2,w44,w3,w0,w1],[w2,w44,w3,w0,w1,w48],[w2,w44,w3,w0,w1,w16],[w2,w116,w4,w6,w0,w1],[w2,w177,w4,w3,w0,w1],[w2,w177,w3,w0,w1],[w2,w317,w4,w3,w0,w79,w1],[w2,w317,w4,w3,w0,w1],[w2,w534,w4,w3,w0,w89,w1],[w2,w534,w4,w3,w0,w1],[w2,w50,w4,w60,w3,w0,w1],[w2,w50,w4,w6,w3,w0,w1],[w2,w50,w4,w3,w0,w151,w1],[w2,w50,w4,w3,w0,w71,w1],[w2,w50,w4,w3,w0,w1],[w2,w50,w3,w0,w23,w1],[w2,w50,w3,w0,w1,w48],[w2,w194,w4,w3,w0,w1],[w2,w194,w3,w0,w1],[w2,w250,w4,w3,w0,w1],[w2,w336,w4,w3,w0,w1],[w2,w336,w3,w0,w1],[w2,w213,w4,w3,w0,w42,w1],[w2,w213,w4,w3,w0,w1],[w2,w59,w4,w3,w0,w25,w1],[w2,w59,w43,w3,w0,w1],[w2,w59,w3,w0,w25,w1],[w2,w59,w3,w0,w23,w1],[w2,w59,w3,w0,w1,w343],[w2,w59,w3,w0,w1,w48],[w2,w59,w3,w0,w1,w16],[w2,w229,w4,w3,w0,w1],[w2,w86,w4,w6,w3,w0,w1],[w2,w86,w4,w6,w3,w13,w1],[w2,w86,w4,w3,w0,w13,w1],[w2,w86,w4,w3,w0,w1],[w2,w86,w4,w3,w13,w1],[w2,w62,w4,w37,w0,w1],[w2,w62,w4,w3,w0,w27,w1],[w2,w62,w4,w3,w0,w25,w1],[w2,w62,w4,w3,w0,w30],[w2,w62,w4,w3,w0,w22],[w2,w62,w4,w3,w0,w45],[w2,w286,w4,w3,w0,w1],[w2,w453,w4,w3,w0,w1],[w2,w866,w4,w3,w0,w1],[w2,w92,w4,w43,w3,w0,w1],[w2,w92,w4,w6,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_36 : LevelN true s8_T 6 s8_d_6_36 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 634 [1161893579941020670,17369825079025964511,2440968788122799965,14208277458500051006,6227898709405725202,16078661156098417377,16266442070562831760,2008620909396950541,2441248076904082929,1228922020907990561,2310367710617345568,76578813231817227,6426057294364160866,7921955224850652961,7071038894806925963,6769509615527261663,12619384977688236258,2318808462711201303,5616047968368058654,1185536448546148736,16233609622611632718,2441425291022835715,17524172459297398798,3737762430149763901,16213009378371034634,206604703584346626,16072218979231203809,10583179839797403266,16077921179706072832,1814376845959638850,3703683000964276257,3680250209153192674,16086324679614390577,175131178995659061,1232617809412993058,7592490894953041433,2314322478653973728,153177505417922271,3314953754794389790,16145437730544840177,6774506951836819232,3701379560909118977,271026326848017129,13124070958093431265,10965684625324503071,15411072931220348688,7743718946377200,2171051955174105873,16080912869760245984,17840129259354392692,17272219085012141357,80082791894101490,17380270295123748575,1504237123310428269,85619052295413934,3675748795702042419,16293473725525790240,16077866200413429506,6778447491540978950,16285072765754417168,3570792542977080817,2585298449118134547,1013921111480344640,2449977017878053171,7632753363467766]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_37 : List (List Nat) := [[w2,w92,w4,w3,w0,w353,w1],[w2,w92,w3,w0,w1,w48],[w2,w867,w4,w3,w0,w1],[w2,w58,w4,w868,w3,w0,w1],[w2,w58,w4,w6,w3,w0,w1],[w2,w58,w4,w88,w3,w0,w1],[w2,w58,w4,w3,w0,w51,w1],[w2,w58,w4,w3,w0,w130,w1],[w2,w58,w4,w3,w0,w1],[w2,w58,w3,w0,w23,w1],[w2,w58,w3,w0,w1,w48],[w2,w58,w3,w0,w1,w302],[w2,w222,w4,w3,w0,w1],[w2,w357,w4,w3,w0,w1],[w2,w480,w3,w0,w1,w16],[w2,w4,w869,w3,w0,w1],[w2,w4,w506,w3,w0,w1],[w2,w4,w78,w3,w0,w71,w1],[w2,w4,w78,w3,w0,w1,w30],[w2,w4,w232,w3,w0,w1],[w2,w4,w182,w3,w0,w1],[w2,w4,w182,w3,w0,w1,w16],[w2,w4,w138,w3,w0,w1,w35],[w2,w4,w138,w3,w1,w16],[w2,w4,w870,w3,w0,w1],[w2,w4,w432,w3,w0,w1],[w2,w4,w358,w3,w0,w1],[w2,w4,w358,w3,w0,w1,w16],[w2,w4,w292,w3,w0,w1],[w2,w4,w378,w6,w0,w1],[w2,w4,w268,w3,w0,w1],[w2,w4,w94,w3,w0,w1],[w2,w4,w326,w3,w0,w1],[w2,w4,w326,w3,w0,w1,w16],[w2,w4,w110,w3,w0,w1],[w2,w4,w111,w3,w0,w1,w45],[w2,w4,w871,w3,w0,w1],[w2,w4,w535,w3,w0,w16],[w2,w4,w167,w3,w0,w42,w1],[w2,w4,w536,w3,w0,w1],[w2,w4,w536,w3,w0,w1,w16],[w2,w4,w430,w32,w0,w1],[w2,w4,w43,w32,w0,w1],[w2,w4,w43,w3,w0,w1,w30],[w2,w4,w43,w3,w0,w1,w369],[w2,w4,w43,w3,w0,w1,w22],[w2,w4,w43,w3,w27,w1],[w2,w4,w43,w3,w25,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_37 : LevelN true s8_T 6 s8_d_6_37 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 517 [16225908851987325218,288760346895851521,2598050398347460834,18114077006125462497,148533170351764449,153440150793633264,6769682165834846724,1602703078022242641,1195107039231222497,1648054827946055135,13105217311548251667,7922142235769052694,1018130450249539905,3324817884662456576,16299479099959698944,16149383661855044097,16153869667277865509,8150936836414447743,3881974167311027983,2378465616634408724,3881979802505276912,780775309928640149,16069442773034937840,289384403260079894,3737453805580792545,7924332991765029393,423793760103948562,7072586629223276942,2162030397792248411,287685294336160223,7160144051929479952,2450487354945242335,21972644150509840,17370578088046232033,16865405427012825949,12691709866686673633,1287791864591998752,17789034007524400900,16073897886218657267,1157426771452233254,16268957752173400321,2324478829137579517,17302868199180824050,9972567039255405,5616007431325561567,2825691084867624864,1153009333701840671,7924439644565794958,81612295648440608,17455389342655447265,324785870076017005,9902837572554579822,1168367662462873074,17501024462804299266,5106855619811370093,6769787739925721351,63417842573565875]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_38 : List (List Nat) := [[w2,w4,w872,w3,w0,w1],[w2,w4,w186,w3,w0,w1],[w2,w4,w497,w3,w0,w1],[w2,w4,w196,w3,w0,w1,w35],[w2,w4,w873,w3,w0,w1],[w2,w4,w482,w3,w0,w1],[w2,w4,w60,w3,w0,w1,w30],[w2,w4,w195,w0,w1],[w2,w4,w348,w3,w0,w1],[w2,w4,w143,w3,w0,w1],[w2,w4,w874,w3,w0,w1],[w2,w4,w875,w3,w0,w1],[w2,w4,w82,w6,w0,w1],[w2,w4,w82,w3,w0,w1,w35],[w2,w4,w6,w37,w0,w1],[w2,w4,w6,w47,w0,w1],[w2,w4,w6,w3,w119,w0,w1],[w2,w4,w6,w3,w76,w0,w1],[w2,w4,w6,w3,w0,w27,w1],[w2,w4,w6,w3,w0,w191,w1],[w2,w4,w6,w3,w0,w25,w1],[w2,w4,w6,w3,w0,w23,w35],[w2,w4,w6,w3,w0,w1,w54],[w2,w4,w6,w3,w0,w1,w45],[w2,w4,w6,w3,w0,w30],[w2,w4,w6,w3,w0,w132],[w2,w4,w6,w3,w0,w54],[w2,w4,w6,w3,w0,w22],[w2,w4,w6,w3,w0,w131],[w2,w4,w6,w3,w23,w13,w1],[w2,w4,w6,w3,w13,w278,w1],[w2,w4,w6,w0,w80,w1],[w2,w4,w6,w0,w1,w319],[w2,w4,w6,w0,w1,w537],[w2,w4,w156,w3,w0,w1],[w2,w4,w36,w3,w0,w1],[w2,w4,w36,w3,w0,w1,w30],[w2,w4,w36,w0,w1],[w2,w4,w36,w0,w1,w30],[w2,w4,w347,w0,w1],[w2,w4,w37,w0,w51,w1],[w2,w4,w37,w0,w1],[w2,w4,w37,w0,w1,w35],[w2,w4,w37,w0,w1,w16],[w2,w4,w538,w3,w0,w1],[w2,w4,w538,w3,w0,w1,w132],[w2,w4,w241,w3,w0,w1],[w2,w4,w241,w3,w0,w1,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_38 : LevelN true s8_T 6 s8_d_6_38 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 711 [4840810923265502721,4481892027618758704,1153770431851736592,207645442157053182,3314897257075252752,9080069395754979858,17501023457496727779,16563962344171298625,4908393491861467952,154777978272560607,16081811170996125921,16216623192869830291,1249431210784996914,231900394830242272,5616296461922853150,7925072965328040205,4696675037505380165,16237004913993917921,5002919744277180932,3310178809715054303,17829171486697328801,135510414607245568,1157708645862806239,17370630457368684255,16074104491944042412,17447753157879861686,13177288671741631837,17501322871933247766,491191462094924573,351016923693002259,1382028048476131102,17332085642828314703,6259740717403292461,1216550375228645646,16077288960501378546,7072378606041566549,17307579724858592774,63505641299200797,16073631148128878096,16086609331371318164,2462938691744571364,2162027055288839665,2820061517142595039,16081802606012161522,2157330737226708966,1432163502257528667,16151563226350419982,1527528487892737808,17392337157624256223,7923295053225844496,6769017850855096533,17371777804033454353,7412658973639278893,2513328416865775899,1360163357244394111,16073364791557808142,1418965951795039365,7922130046939054337,10461282358709706710,3017946585169538576,253009720734984160,452294613611684063,152575199356520399,1526139869215807199,6768926861202116080,1013087673088798912,8277374733099402463,16069199571136732964,2157752442592308230,153371074478923608,6187679974332236320,17315762232970567461,195183101429613538,15933157140066071054,4463674323807113442,16069091126879969647,16185394866213094150,2368944139909266961,148636432754439903,9168750502188281857,1228936107882882527,76570956698360544,1293904201303073040,16073946170964238126,16078098226813469318,3793624806]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_39 : List (List Nat) := [[w2,w4,w66,w3,w0,w27,w1],[w2,w4,w66,w3,w0,w1,w16],[w2,w4,w134,w0,w1],[w2,w4,w112,w3,w0,w23,w1],[w2,w4,w491,w0,w1],[w2,w4,w276,w3,w0,w1],[w2,w4,w26,w3,w0,w1],[w2,w4,w26,w3,w0,w1,w22],[w2,w4,w26,w0,w1],[w2,w4,w26,w0,w1,w22],[w2,w4,w539,w3,w0,w1],[w2,w4,w539,w3,w0,w1,w131],[w2,w4,w32,w3,w0,w23,w1],[w2,w4,w32,w0,w23,w1],[w2,w4,w32,w0,w1,w48],[w2,w4,w32,w0,w1,w16],[w2,w4,w157,w3,w0,w1],[w2,w4,w157,w3,w0,w1,w45],[w2,w4,w47,w0,w51,w1],[w2,w4,w47,w0,w1,w35],[w2,w4,w47,w0,w1,w16],[w2,w4,w476,w3,w0,w1],[w2,w4,w478,w3,w0,w1],[w2,w4,w481,w0,w1,w16],[w2,w4,w174,w0,w1,w16],[w2,w4,w3,w159,w0,w1],[w2,w4,w3,w876,w0,w1],[w2,w4,w3,w119,w0,w1],[w2,w4,w3,w877,w0,w1],[w2,w4,w3,w878,w0,w1],[w2,w4,w3,w204,w0,w1],[w2,w4,w3,w107,w0,w1],[w2,w4,w3,w879,w0,w1],[w2,w4,w3,w880,w0,w1],[w2,w4,w3,w881,w0,w1],[w2,w4,w3,w76,w0,w1],[w2,w4,w3,w49,w13,w1],[w2,w4,w3,w57,w0,w1,w35],[w2,w4,w3,w57,w1,w16],[w2,w4,w3,w259,w0,w1,w22],[w2,w4,w3,w540,w1,w16],[w2,w4,w3,w100,w0,w1,w35],[w2,w4,w3,w100,w1,w16],[w2,w4,w3,w498,w0,w1],[w2,w4,w3,w0,w123,w1],[w2,w4,w3,w0,w162,w1],[w2,w4,w3,w0,w27,w1],[w2,w4,w3,w0,w27,w1,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_39 : LevelN true s8_T 6 s8_d_6_39 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 724 [7924560591443923053,16222529005630652564,18309652424758025720,6259760687293141766,11385222870654902534,77459643718039074,17294387709668876062,6972766249409267757,524351657875812642,2164707356687708639,3310180971362836226,17360846530429186085,5034743209573535837,18268534267357105664,7923773340897009517,16072577270819975689,6083783078658059526,874506572337878751,17357614438183731234,16077886650229856605,3333753479585722388,13969920716315221822,153353143624166902,72076964376338750,17298384915039129870,17356591626850432365,6769502964180705713,16137591508529181310,12024366917824217686,4471932747343929344,23607772550094322,10871458607579274784,16077866201088127530,16150574575886666661,12024350373025416224,1206716154163183091,7931085554076164638,16222214340671049234,1154336434352643584,9718522041797894270,17294106312090652427,11952464616652602653,13696316039416054275,16230777276063617248,2387230922155033126,14582077379212402718,17441880768549626592,17441898356424198749,17861291657784279405,16071217320913022301,16198073413758415734,10727431456953340079,17573331636554358557,16081814069278806188,16203406152532099510,16221409381391081767,17573328410131062259,6770564051587128077,16564026128008610144,7922038478501920248,1156776251411730376,503841450209841459,5621302803903153889,4710569436649486817,17373748128149008448,15946701098658655581,13177270886352478669,8096893022540729862,7923204473503159520,4539909976659718544,1121165455522729990,16145651028571418096,79260353498111760,16073925541803990512,1018098156154267045,2522612305899109873,1159359221963034654,2585592852484101855,4467886252986794977,3773436151994516961,3531106885180724447,3319205989963661950,63632476365906179,10236737895012774369,3538587816766275810,4298927602]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_40 : List (List Nat) := [[w2,w4,w3,w0,w191,w1],[w2,w4,w3,w0,w155,w1,w35],[w2,w4,w3,w0,w290,w1],[w2,w4,w3,w0,w882,w1],[w2,w4,w3,w0,w71,w23,w1],[w2,w4,w3,w0,w71,w16],[w2,w4,w3,w0,w247,w1],[w2,w4,w3,w0,w89,w1,w48],[w2,w4,w3,w0,w883,w1],[w2,w4,w3,w0,w154,w1],[w2,w4,w3,w0,w884,w1],[w2,w4,w3,w0,w118,w1],[w2,w4,w3,w0,w467,w25,w1],[w2,w4,w3,w0,w524,w1],[w2,w4,w3,w0,w149,w1],[w2,w4,w3,w0,w25,w1],[w2,w4,w3,w0,w25,w1,w22],[w2,w4,w3,w0,w109,w1],[w2,w4,w3,w0,w293,w1],[w2,w4,w3,w0,w352,w1],[w2,w4,w3,w0,w153,w1],[w2,w4,w3,w0,w128,w23,w1],[w2,w4,w3,w0,w128,w16],[w2,w4,w3,w0,w507,w1],[w2,w4,w3,w0,w287,w1],[w2,w4,w3,w0,w885,w1],[w2,w4,w3,w0,w42,w1],[w2,w4,w3,w0,w42,w1,w48],[w2,w4,w3,w0,w454,w1],[w2,w4,w3,w0,w161,w1],[w2,w4,w3,w0,w217,w1],[w2,w4,w3,w0,w51,w1,w54],[w2,w4,w3,w0,w51,w1,w45],[w2,w4,w3,w0,w886,w1],[w2,w4,w3,w0,w887,w1],[w2,w4,w3,w0,w381,w1],[w2,w4,w3,w0,w80,w1,w35],[w2,w4,w3,w0,w361,w16],[w2,w4,w3,w0,w233,w1],[w2,w4,w3,w0,w130,w1],[w2,w4,w3,w0,w888,w1],[w2,w4,w3,w0,w889,w1],[w2,w4,w3,w0,w353,w1],[w2,w4,w3,w0,w23,w1,w30],[w2,w4,w3,w0,w23,w1,w370],[w2,w4,w3,w0,w23,w1,w371],[w2,w4,w3,w0,w890,w1],[w2,w4,w3,w0,w891,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_40 : LevelN true s8_T 6 s8_d_6_40 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 530 [16213642624339346180,4827878426091566512,5634285721228615728,1576116975504851216,16068947983925841929,9083941726901383446,2453302023910868447,17328283398669164016,1305484317441612909,6770565482987380754,1897105188332035924,3315247542595289315,7232202526131356130,3522305694266365151,2309820043281530384,16155294852921483010,2541120025656356371,16281041728507347233,2450207297074553115,3540383933247003408,3462760405816975392,16226752101292904464,220138810204511729,10690967039153026785,16150473885445447963,2388108328327601654,1225834612626882049,16213079686652177922,3836497223286128655,2163664327453908192,13975652615206076641,4463078629498163730,3947087351689188021,4890684758337509087,3675501228328034598,63943558452167647,5625894304590586627,1166680248964236767,7340784233190916974,997229742595707404,17375160444889915138,2657160052992032109,359729289450357025,17973294808625450721,1153203178996630289,2000827420102426702,17308861632872113631,491138535868346397,1936739244452217347,13691260686734188702,63931916518097153,7922115557295456515,76565483786088807,353214950150967329,16180900062947303440,236118032]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_41 : List (List Nat) := [[w2,w4,w3,w0,w892,w1],[w2,w4,w3,w0,w202,w1],[w2,w4,w3,w0,w455,w1],[w2,w4,w3,w0,w1,w178],[w2,w4,w3,w0,w1,w188],[w2,w4,w3,w0,w1,w30],[w2,w4,w3,w0,w1,w369],[w2,w4,w3,w0,w1,w359],[w2,w4,w3,w0,w1,w486],[w2,w4,w3,w0,w1,w893],[w2,w4,w3,w0,w1,w456],[w2,w4,w3,w0,w1,w894],[w2,w4,w3,w0,w1,w457],[w2,w4,w3,w0,w1,w246],[w2,w4,w3,w0,w1,w22],[w2,w4,w3,w0,w1,w206],[w2,w4,w3,w0,w1,w525],[w2,w4,w3,w0,w1,w458],[w2,w4,w3,w0,w1,w895],[w2,w4,w3,w0,w1,w131],[w2,w4,w3,w0,w1,w487],[w2,w4,w3,w0,w1,w896],[w2,w4,w3,w0,w1,w360],[w2,w4,w3,w0,w1,w897],[w2,w4,w3,w0,w1,w898],[w2,w4,w3,w0,w1,w463],[w2,w4,w3,w0,w1,w45],[w2,w4,w3,w0,w1,w464],[w2,w4,w3,w0,w1,w158],[w2,w4,w3,w0,w1,w343],[w2,w4,w3,w0,w1,w465],[w2,w4,w3,w0,w1,w466],[w2,w4,w3,w0,w1,w899],[w2,w4,w3,w0,w1,w900],[w2,w4,w3,w0,w1,w901],[w2,w4,w3,w0,w1,w902],[w2,w4,w3,w0,w1,w903],[w2,w4,w3,w0,w1,w904],[w2,w4,w3,w0,w1,w905],[w2,w4,w3,w0,w1,w906],[w2,w4,w3,w0,w30,w16],[w2,w4,w3,w0,w246],[w2,w4,w3,w0,w22,w16],[w2,w4,w3,w0,w35,w45],[w2,w4,w3,w27,w1,w16],[w2,w4,w3,w155,w1,w16],[w2,w4,w3,w79,w23,w1],[w2,w4,w3,w79,w1,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_41 : LevelN true s8_T 6 s8_d_6_41 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 730 [294973540540145966,1156916946217853187,3314899112551330670,16853391850618355,2310366478136106788,17507020020713340402,2314885493469349741,2513028580865417731,4468166818521079854,2368944131319934466,1309987006959193167,3318114028083880672,2310366472565833218,16077998962592112430,16150472317544300934,1018060452479921683,16198902510546457056,9080756441456840224,16198902510543450657,3323767841728889122,3612170704017892064,16213526896631227424,5646143804100444303,3612170772737368288,17645667394352194592,5291151465701840493,2310372730280615968,16162956313730625026,2319953051294699296,2338843691583610894,2319953239519207470,215631685004170208,2369076395110175712,16213522589049544718,12835276607784632399,17463109916900061925,154004196195068269,2408879211798192414,1297878987851035615,2386925261582291442,2387538991442293727,16078489683310284814,144363995881480196,2310364339983217634,9601096328744656910,16170858299217011200,2324144239094735378,145276607127420432,1162014333664759777,2170981371678294270,1165905504309094624,207743995235852878,2170981371666637537,2170981371664541920,225744035683116256,147957840338813186,3611890071942345474,2634061395678859278,17456550770543377906,135835032041478749,2306091579547185696,2606774210020827666,17447263888417939310,63894949151795805,567791176638325026,17366409144651809249,73149470037767261,3678879046983086352,80503918311891200]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_42 : List (List Nat) := [[w2,w4,w3,w149,w1],[w2,w4,w3,w25,w1,w16],[w2,w4,w3,w153,w1],[w2,w4,w3,w42,w23,w1],[w2,w4,w3,w381,w1],[w2,w4,w3,w80,w1,w16],[w2,w4,w3,w23,w13,w1],[w2,w4,w3,w13,w278,w1],[w2,w4,w3,w13,w1,w48],[w2,w4,w101,w0,w1,w45],[w2,w219,w3,w0,w1,w16],[w2,w170,w3,w0,w1,w16],[w2,w6,w47,w49,w0,w1],[w2,w3,w49,w0,w13,w1],[w2,w3,w49,w0,w1,w16],[w2,w3,w49,w13,w1],[w114,w4,w6,w3,w0],[w114,w4,w37,w0,w1],[w114,w4,w3,w0,w1,w16],[w114,w4,w303,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_42 : LevelN true s8_T 6 s8_d_6_42 := levelStep_fast (nl := 1759) (nx := s8_x_5) (decHints s8_P 296 [3305699567167734782,2309836443535663682,495117774010581810,2369823454573490993,5755635520562655459,2172887726150459680,1157673671708434961,6769349279847874574,1153210551846834289,572202382173146673,16077311767716618001,17429227636533559333,1225029882574072429,11952295990013063311,17573328432272461313,3539238727968664173,9646482038182515216,2462938409449095693,63364910427278305,16145754313619857694,17788954701473976336,1013314181069148167,16207080604950206176,63364893244261827,928025065134678318,16126838335997870366,17789022880799786998,16169033032101060376,1864628855329787410,16221412670507900686,16145719188359348431,83759167]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6 : List (List Nat) := (s8_d_6_0 ++ (s8_d_6_1 ++ (s8_d_6_2 ++ (s8_d_6_3 ++ (s8_d_6_4 ++ (s8_d_6_5 ++ (s8_d_6_6 ++ (s8_d_6_7 ++ (s8_d_6_8 ++ (s8_d_6_9 ++ (s8_d_6_10 ++ (s8_d_6_11 ++ (s8_d_6_12 ++ (s8_d_6_13 ++ (s8_d_6_14 ++ (s8_d_6_15 ++ (s8_d_6_16 ++ (s8_d_6_17 ++ (s8_d_6_18 ++ (s8_d_6_19 ++ (s8_d_6_20 ++ (s8_d_6_21 ++ (s8_d_6_22 ++ (s8_d_6_23 ++ (s8_d_6_24 ++ (s8_d_6_25 ++ (s8_d_6_26 ++ (s8_d_6_27 ++ (s8_d_6_28 ++ (s8_d_6_29 ++ (s8_d_6_30 ++ (s8_d_6_31 ++ (s8_d_6_32 ++ (s8_d_6_33 ++ (s8_d_6_34 ++ (s8_d_6_35 ++ (s8_d_6_36 ++ (s8_d_6_37 ++ (s8_d_6_38 ++ (s8_d_6_39 ++ (s8_d_6_40 ++ (s8_d_6_41 ++ s8_d_6_42))))))))))))))))))))))))))))))))))))))))))
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := (LevelN_append s8_l_6_0 (LevelN_append s8_l_6_1 (LevelN_append s8_l_6_2 (LevelN_append s8_l_6_3 (LevelN_append s8_l_6_4 (LevelN_append s8_l_6_5 (LevelN_append s8_l_6_6 (LevelN_append s8_l_6_7 (LevelN_append s8_l_6_8 (LevelN_append s8_l_6_9 (LevelN_append s8_l_6_10 (LevelN_append s8_l_6_11 (LevelN_append s8_l_6_12 (LevelN_append s8_l_6_13 (LevelN_append s8_l_6_14 (LevelN_append s8_l_6_15 (LevelN_append s8_l_6_16 (LevelN_append s8_l_6_17 (LevelN_append s8_l_6_18 (LevelN_append s8_l_6_19 (LevelN_append s8_l_6_20 (LevelN_append s8_l_6_21 (LevelN_append s8_l_6_22 (LevelN_append s8_l_6_23 (LevelN_append s8_l_6_24 (LevelN_append s8_l_6_25 (LevelN_append s8_l_6_26 (LevelN_append s8_l_6_27 (LevelN_append s8_l_6_28 (LevelN_append s8_l_6_29 (LevelN_append s8_l_6_30 (LevelN_append s8_l_6_31 (LevelN_append s8_l_6_32 (LevelN_append s8_l_6_33 (LevelN_append s8_l_6_34 (LevelN_append s8_l_6_35 (LevelN_append s8_l_6_36 (LevelN_append s8_l_6_37 (LevelN_append s8_l_6_38 (LevelN_append s8_l_6_39 (LevelN_append s8_l_6_40 (LevelN_append s8_l_6_41 s8_l_6_42))))))))))))))))))))))))))))))))))))))))))
def s8_x_6 := toC16 s8_d_6
theorem s8_n_6 : 2036 = s8_d_6.length := by decide +kernel
def s8_d_7_0 : List (List Nat) := [[w96,w29,w2,w4,w3,w0,w1],[w96,w11,w2,w4,w3,w0,w1],[w96,w2,w4,w3,w0,w1],[w96,w2,w4,w3,w0,w1,w16],[w77,w5,w2,w4,w3,w0,w1],[w77,w28,w2,w4,w3,w0,w1],[w77,w2,w4,w3,w0,w1],[w77,w2,w4,w3,w0,w1,w16],[w74,w18,w2,w4,w3,w0,w1],[w74,w15,w2,w4,w3,w0,w1],[w74,w2,w4,w3,w0,w1],[w74,w2,w4,w3,w0,w1,w16],[w907,w29,w2,w4,w3,w0,w1],[w908,w18,w2,w4,w3,w0,w1],[w251,w5,w2,w4,w3,w0,w1],[w69,w29,w2,w4,w3,w0,w1],[w69,w5,w2,w4,w3,w0,w1],[w69,w10,w2,w4,w3,w0,w1],[w69,w2,w4,w3,w0,w1],[w362,w2,w4,w3,w0,w1],[w541,w29,w2,w4,w3,w0,w1],[w541,w2,w4,w3,w0,w1],[w29,w5,w2,w4,w3,w0,w1],[w29,w34,w2,w4,w3,w0,w1],[w29,w11,w2,w4,w3,w0,w1],[w29,w28,w2,w4,w3,w0,w1],[w29,w15,w2,w4,w3,w0,w1],[w29,w53,w2,w4,w3,w0,w1],[w29,w46,w2,w4,w3,w0,w1],[w29,w7,w2,w4,w3,w0,w1],[w29,w8,w4,w3,w0,w1],[w29,w10,w2,w4,w3,w0,w1],[w29,w56,w2,w4,w3,w0,w1],[w29,w9,w4,w3,w0,w1],[w29,w2,w24,w4,w3,w0,w1],[w29,w2,w12,w4,w3,w0,w1],[w29,w2,w4,w43,w3,w0,w1],[w29,w2,w4,w3,w0,w23,w1],[w29,w2,w4,w3,w0,w1],[w29,w2,w4,w3,w0,w1,w48],[w29,w2,w4,w3,w0,w1,w16],[w67,w5,w2,w4,w3,w0,w1],[w67,w18,w2,w4,w3,w0,w1],[w67,w2,w24,w4,w3,w0,w1],[w67,w2,w4,w3,w0,w1],[w169,w5,w2,w4,w3,w0,w1],[w169,w2,w4,w3,w0,w1],[w5,w18,w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_0 : LevelN true s8_T 7 s8_d_7_0 := levelStep_fast (nl := 2036) (nx := s8_x_6) (decHints s8_P 1803 [17447754395294900514,2453902018192873997,3310448195665148896,17601010922091176729,4597897370156606210,3415662837482930947,126806117451961067,16090271715543610142,6629351715277643991,1095257342446989536,17438539053106520578,17446960555802896237,18280764342812541,153173171055551730,17451221914933599776,16268723647932437789,1036127954488434464,16576046059314290883,17777592300317060288,1305500608087903533,1711615390806303455,2313159925667258942,9075649529216173552,14053621120344965681,5832743300319772144,9016875993009303313,2166762330499039969,8565565235896852988,16248844454130093610,1382361209356036563,207503193677229089,16144859337746211358,1504247218378386977,3683406919348793568,7930842315584381919,1582136845363568896,5711705559910850785,10103570536142564396,3464077423277051402,76580031666459360,9027132366651856,17573328196708366047,10102455773022920770,12835506388268589568,17468038145882124331,189396522611419405,5414699080416759328,2847666713148161,16221406963057479441,3315178319751753217,16178370161853313537,16068938157038744496,8511223856443029857,477102413538516736,3314898240346124862,17303148626966501874,10439110362487054355,1018060068388860455,1011162728328340192,7052467692223130610,6980300864232759594,11485868037229199885,2306449523258187561,17591093545967177951,7340698068374791517,16097554056663146793,17450708730938075744,2491318399021228169,779701122790031604,17897550187698451998,6854889910314367357,289406870817177085,6874182058916053968,12894054266532734139,16189646822193529584,864130106406461456,12835276395872686322,16069421830264385578,16285115268514972560,14010119092076428802,16072801758188222175,11393781460357746535,1288235239658623456,144482429269323265,14487501924443554398,2365219171159144178,770711476146143246,16150486611396846126,12610657316443844646,3316462278686941189,17501006972687945218,220114728884922157,17313209315773965358,12836068239798704653,9020131719115837710,16290418488977199842,338415316673642496,14053325265818792674,16145548643776142849,5621338487504503057,18203477173562815666,3317943591448600752,2453903250613665860,289267548759737312,501955654475489503,1035654054304303947,2801287351802857006,170576787795539122,12686970686769557262,17924591571227161092,1990342868231736197,1301526333427502577,2697374763210245273,17295144431421377282,13776487043424013282,1012517492394684900,220603854222587103,7998650163984992254,16193572097176366595,1156910832889495825,4333835173241033952,154213463409826546,12978812348132422206,4903858341350223370,310187946740171232,209139087549243615,284296315054841917,1288219846913343730,12024329603182104065,2351124334738677783,16077867364826091423,1173735397697660149,16073666006332338721,4615663152621624246,2368944121959182112,17429498674304381551,1203287941340983830,94018548638159104,7929448384328535555,1805695285221853967,11598090735897181681,295859907470631184,2590144768875970308,2315418314109674674,16147902827031375362,16162052034856356528,16149931216325189647,247537455402629921,2170817806505887474,15704665493325692704,2453900006653035040,15158565155899511520,2368931191167532555,7065599373236772878,12029116932892794358,16076847237497029120,2307708739263734960,16323000393867436255,2157604781116612625,1293342423272788618,1017982900476183041,2585089748032950496,1288047239719710193,16077299612030734398,13578177917362241184,7793646140188913939,16208719022765646561,2237756228691165458,12745206668452831488,9358199773457293827,17373816299341082880,2157527358974817565,3273883222196412726,16252067328836904511,2168206011010310435,16259649443127576287,15086634283862228466,2346342129038368284,13897859969312641106,17373672600605167109,1013347428420721677,17794287282004553952,1229041799176732432,16259103929029169376,1]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_1 : List (List Nat) := [[w5,w18,w2,w4,w3,w0,w1],[w5,w34,w2,w4,w3,w0,w1],[w5,w11,w2,w4,w3,w0,w1],[w5,w28,w2,w4,w3,w0,w1],[w5,w15,w2,w4,w3,w0,w1],[w5,w38,w2,w4,w3,w0,w1],[w5,w53,w2,w3,w0,w1],[w5,w7,w2,w3,w0,w1],[w5,w252,w2,w3,w0,w1],[w5,w90,w2,w4,w3,w0,w1],[w5,w33,w2,w4,w3,w0,w1],[w5,w139,w2,w4,w3,w0,w1],[w5,w8,w2,w4,w3,w0,w1],[w5,w10,w2,w4,w3,w0,w1],[w5,w10,w2,w3,w0,w1],[w5,w14,w2,w4,w3,w0,w1],[w5,w56,w2,w4,w3,w0,w1],[w5,w9,w2,w4,w3,w0,w1],[w5,w21,w2,w4,w3,w0,w1],[w5,w2,w83,w4,w3,w0,w1],[w5,w2,w24,w4,w3,w0,w1],[w5,w2,w12,w4,w3,w0,w1],[w5,w2,w12,w3,w0,w1],[w5,w2,w62,w4,w3,w0,w1],[w5,w2,w62,w3,w0,w1],[w5,w2,w4,w43,w3,w0,w1],[w5,w2,w4,w6,w3,w0],[w5,w2,w4,w6,w3,w0,w1],[w5,w2,w4,w66,w3,w0,w1],[w5,w2,w4,w3,w115,w0,w1],[w5,w2,w4,w3,w57,w0,w1],[w5,w2,w4,w3,w0,w27,w1],[w5,w2,w4,w3,w0,w51,w1],[w5,w2,w4,w3,w0,w1],[w5,w2,w4,w3,w0,w1,w35],[w5,w2,w4,w3,w0,w1,w16],[w501,w2,w4,w3,w0,w1],[w542,w18,w2,w4,w3,w0,w1],[w542,w2,w4,w3,w0,w1],[w18,w34,w2,w4,w3,w0],[w18,w34,w2,w4,w3,w0,w1],[w18,w11,w2,w4,w3,w0,w1],[w18,w28,w2,w4,w3,w0,w1],[w18,w53,w2,w4,w3,w0,w1],[w18,w7,w2,w4,w3,w0,w1],[w18,w8,w2,w4,w3,w0],[w18,w10,w2,w4,w3,w0,w1],[w18,w56,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_1 : LevelN true s8_T 7 s8_d_7_1 := levelStep_fast (nl := 2036) (nx := s8_x_6) (decHints s8_P 2170 [16069562554842495778,2161975390063498657,17477909407961514210,2162324916099145898,1016883488433770530,17375697705084252162,17366304432993680669,1248919960153969437,10309086146853294559,76573559432024076,9452484421210998753,3683808118152278751,9184824056284000991,16069108384299933508,16086473998606474130,5904815178098087632,914007652124259665,2158045491749002736,15051019088143315575,18162440599309981680,17590779838433951488,13164585776942097126,16073943077910031862,2287562597647391202,16306991164476493886,16076020249522151697,1154350727997616626,16075638310950723374,914017552846231264,2166884389228977680,4255369755264746000,2107679084581544251,5854117532853067822,7058794431376847365,8787050719649794943,16712865505180643808,17677438920212668177,8205310379616637236,16147638952819314702,666252361029656082,11893431897537247216,16127124139224398383,2157523423864943156,5616272268054552320,1841724113943317700,64459951326691585,9160354563145932351,1423087948422704402,4587744328825233182,9231799483996107034,2810772927510040048,936187223699489505,170586695564320546,1352854436594672863,964297183951003694,4746527961704762881,4467870250741861891,16210126478260503951,16074437963021349877,2329785986786196116,3314946614238250063,17779962843859273974,13033143058923851784,1216057776735383588,16671955121803349,680570213578514911,16213769333648776974,6846139171903446514,5618189841104408073,2242886149694237693,17441879508274589194,8931729859176226820,2500608163219964863,17593153761717985979,11988008675340985693,1665758329407811090,2157473428900290578,5764856450763788401,11669361058674397778,17356963252422172791,13820814982412099364,3337826334807285544,2157958657149902338,2603607388213862209,10308186569458062578,657244126687822324,10304420598686699278,779158065952256008,2158033712752688446,17346727636857909426,3320576846045760349,4471140949673709058,16077288904642862582,55151507827588129,1311074218033357279,18262282298250719,1501351365357473796,6779340306544414030,16214331952340267042,4396313053445234162,7923537638680549600,17501024298723215456,3317216826593654557,9804005649984390015,2342140232576266464,7236704103856892400,9747724242395199039,71253931553849896,86118637808517599,2503949844388048930,2470218416816595423,612717208211152640,964015521484633423,8015855686272335646,3163618152084368893,16081796962422153259,16163701233160162512,1449583901701697554,16068879617626931599,2513340665584296518,16221983604080274929,351577780288479488,795766130049229281,12839356964107667167,14330192459657777420,16289836851084152339,2168466586459650818,6260386043669192178,2396442449282994402,18126743602975945183,17438355759885658989,10672952277380501942,16075531440757752287,16092520315717818433,1279618166645715952,2157602428845758143,12746345766688072243,17438312789174063123,17429221936543679517,1227215600890115101,1301678767928123170,5917169026388910110,16078378496847531602,13826144337364198993,16069040278212713968,16076814788261315910,11897936138690702647,17298740632563711473,207666896090042395,5701000973204465121,4255347972371451397,9869094798946668814,946282854371876624,16073628828262708144,306771513807626097,17357264518624721678,16137837757373476904,4556300395838767457,1360106810507349517,5772172223696422879,16101527492440898306,16072488214351187952,12614034865777544561,2157226553739816975,2513119015413874950,7739399760311797494,7763930947837190369,7183276743366942750,10949959472931406303,6777343623302459489,604009557499257062,1161395304324831199,7925313958016835841,1536254639064100839,2168931680065281838,17298609971328687890,1161390840259603725,5899453296014333214,8565734281482255893,16097305395283846655,3127713731598741767,16108236640118541041,17299203542498406896,2159829922985988145,10372948767230784212,1608312080964718619,7930269748417273329,18325673590626406879,12174320650082753549,17303167403803569648,4286846471123493018,16115038308501872657,360569742021370369,2165019956600954897,5637135507787742911,2067883945300713233,14993011290441839150,16283873932469153284,3331258415281407312,4471589403654750752,12817817925996609010,3467193911211081227,16163436690552073760,5070612087578097,2309298632527970495,2880015893044649728,2507135404979248914,2369770757837258533,2157822428910133472,17439659523752993173,76807553259955741,16144575638496666990,9358425054391439551,10511121352553991684,16185954672851238430,1013556473367633425,3953897691434324704,16160742820759694844,49505640055415056,16274024302188290465,18307134348723609856,8466104948219934,10511121215045832193,1154225383948701213,77652840943588320,130419799852325936,1220755268338480958,148936619044376800,16072789407446458158,5620806849539280257,13988512557116916191,3312035451614978310,495677592383381917,4476157874968338657,16156696584619614498,279590434735398420,3319680764472041951,17374905083747144688,3809932833671109389,7274123746621394417,16080069179737114081,5268632383120285345,5738705981573009887,16111942062548463126,13692510629079681681,2159073459106972127,2513036208687406969,33563722268139693,1216007153255536095,11664068574703668737,89526230501687594,17446949144656731982,531162935327908086,17338313542885040462,3314946198546156317,1]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_2 : List (List Nat) := [[w18,w2,w12,w4,w3,w0,w1],[w18,w2,w62,w4,w3,w0],[w18,w2,w4,w6,w0,w1],[w18,w2,w4,w3,w115,w0],[w18,w2,w4,w3,w0,w23,w1],[w18,w2,w4,w3,w0,w1,w48],[w18,w2,w4,w3,w0,w1,w16],[w18,w2,w4,w3,w0,w35],[w34,w11,w2,w4,w3,w0,w1],[w34,w38,w2,w4,w3,w0],[w34,w38,w2,w4,w3,w0,w1],[w34,w38,w2,w4,w3,w1],[w34,w90,w2,w4,w3,w0,w1],[w34,w33,w2,w4,w3,w0,w1],[w34,w8,w2,w4,w3,w0,w1],[w34,w10,w2,w4,w3,w0,w1],[w34,w14,w2,w4,w3,w0,w1],[w34,w9,w2,w4,w3,w0,w1],[w34,w31,w2,w4,w3,w0,w1],[w34,w31,w4,w3,w0,w1],[w34,w2,w114,w4,w3,w0,w1],[w34,w2,w62,w4,w3,w0,w1],[w34,w2,w4,w6,w3,w0],[w34,w2,w4,w6,w3,w0,w1],[w34,w2,w4,w37,w0,w1],[w34,w2,w4,w3,w115,w1],[w34,w2,w4,w3,w0,w51,w1],[w34,w2,w4,w3,w0,w1],[w34,w2,w4,w3,w0,w1,w35],[w34,w2,w4,w3,w0,w1,w16],[w34,w2,w4,w3,w0,w16],[w34,w2,w4,w303,w0,w1],[w34,w114,w4,w3,w0,w1],[w301,w2,w4,w3,w0,w1],[w52,w2,w4,w3,w0,w1],[w208,w11,w2,w4,w3,w0,w1],[w909,w28,w2,w4,w3,w0,w1],[w910,w15,w2,w4,w3,w0,w1],[w84,w11,w2,w4,w3,w0,w1],[w84,w28,w2,w4,w3,w0,w1],[w84,w10,w2,w4,w3,w0,w1],[w84,w2,w4,w3,w0,w1],[w68,w11,w2,w4,w3,w0,w1],[w68,w15,w2,w4,w3,w0,w1],[w68,w14,w2,w4,w3,w0,w1],[w68,w2,w4,w3,w0,w1],[w146,w11,w2,w4,w3,w0,w1],[w146,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_2 : LevelN true s8_T 7 s8_d_7_2 := levelStep_fast (nl := 2036) (nx := s8_x_6) (decHints s8_P 1596 [72305686078337202,2513491218102496546,2157807029276575201,16215524854517129577,1306183696897871394,10233217047741390878,2163220962748533473,454623658924564509,143567149141729054,1986351455394466273,3320788028468158235,16073629656938630930,8727408325563583633,16078149762131229153,279555241776384641,16075000808823042993,3315178194617634705,16157525878209801457,16225908847683841569,2657174516062396930,11520226667382310735,16081124874145226912,5621035500713215121,13033917796769558545,16226751659012855992,4259825805135318535,4463366495724024287,1360089278207745843,16250381503248326430,16069175537529979023,307334463703883315,991318653046939664,5692602573719200046,3316447985213234952,7718590182287782367,1751319789678134512,5627358643361808865,1288047134550987008,2162032248656027758,17299698488587902721,9893829007506479437,2157538685612851456,1233424524231376973,17644823797242598624,14683105935046422022,2158034000247173819,1130930176252571883,17501071843459653934,2157470658145033501,16191549410733318187,9646466177118707186,1688869322336902682,16235724927540747764,2377960380356343729,16239168752877371410,1228956101207187969,17299135538408591362,16278927088774290013,1009088596242665476,1288062551255417313,13969885536266031150,7922056173498469893,14870305891796836360,13969935202326120669,1288184455915560711,2449975983251578913,16180579004160274656,7924049474227281426,7922113985870106866,13970058361254437346,1225789442390618662,16254456404401731295,18005938810666577394,936218422329633821,73022897837617631,9718505213896959711,16074156989531295746,4467877459040142017,16258414599818632961,6773695316654886916,10227690215930989281,16213136649090039984,16104326934436982278,2157472543515151281,1216163284963422716,1237937955056872944,17302295268536436703,15122825728545049373,16201963740097024007,639274124784501009,16227434807802404380,2160005326616846760,16072500577965122172,18437754861260768945,17370389128313434129,5268718003172989,1157075317817425409,31558263809048734,12313214588054593297,11606022833099038976,161567529466989025,9074789396639069919,9075355644384641110,945179640990064653,9002696758922318304,15027931487420489200,1919907770634002192,16078568585850945009,359742752748863409,16260813794314323184,18307345649365687801,63206457219763976,17933777291807481617,2164509177817351805,7921892076235575265,17357155403317305683,17424583024806248589,936205428693416989,1216142258732954592,506652804973074656,16207643563442172446,2160055605149965821,2749130561475846334,18438263669689099493,11060261181512078717,1792959459802094770,16275761791804251633,16078679560448761618,14852294196166784993,16135867439619395809,2157806585218473441,12903905706551144767,1781370335118881821,3310438535803776497,1270823240757075754,17357750502776836926,17586892922927972125,16078433252533194525,4479642227082924258,626283258254516480,16069055942238462238,4470070424154211107,16083446085159280657,11736099922200377474,17451872065357418547,3553672098996232493,2454745349050201108,3162335157275316959,2585511427672510766,6918308984879636846,1228956161603427830,17306754093177319654,206899665362305506,16636052029748154924,17524770533141061417,14402265500931289389,1635110271980858158,3312030426802897203,15000910785498243552,2382989224117670370,14424450245680172594,3522100000713605603,17525961029809528593,73150705910723117,1022918406844576784,16077290072851037712,220832581347720227,3615815605968313295,16073704279867519969,1172590235900462773,1009108545995542752,17429407690371632079,13484585695555068461,14122301057692282376,72903199548260353,6779926105438036703,874506476826963728,16069031693124668174,3310150892410374754,39277914201710504,216202666278425311,3738026370978229747,5876638076515855856,3318562349357330912,6592689322126683658,3665704779170996192,56832]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_3 : List (List Nat) := [[w11,w28,w2,w4,w3,w0,w1],[w11,w15,w2,w4,w3,w0,w1],[w11,w38,w2,w4,w3,w0,w1],[w11,w53,w2,w4,w3,w0,w1],[w11,w46,w2,w4,w3,w0,w1],[w11,w7,w2,w4,w3,w0,w1],[w11,w252,w2,w4,w3,w0,w1],[w11,w139,w4,w3,w0,w1],[w11,w8,w4,w3,w0,w1],[w11,w10,w2,w4,w3,w0,w1],[w11,w14,w2,w4,w3,w0,w1],[w11,w56,w2,w4,w3,w0,w1],[w11,w56,w4,w3,w0,w1],[w11,w9,w2,w4,w3,w0,w1],[w11,w9,w4,w3,w0,w1],[w11,w2,w24,w4,w3,w0,w1],[w11,w2,w12,w4,w3,w0,w1],[w11,w2,w50,w4,w3,w0,w1],[w11,w2,w62,w4,w3,w0,w1],[w11,w2,w4,w78,w3,w0,w1],[w11,w2,w4,w43,w3,w0,w1],[w11,w2,w4,w60,w3,w0,w1],[w11,w2,w4,w6,w3,w0,w1],[w11,w2,w4,w3,w115,w0,w1],[w11,w2,w4,w3,w0,w71,w1],[w11,w2,w4,w3,w0,w23,w1],[w11,w2,w4,w3,w0,w1],[w11,w2,w4,w3,w0,w1,w30],[w11,w2,w4,w3,w0,w1,w48],[w11,w2,w4,w3,w0,w1,w16],[w911,w2,w4,w3,w0,w1],[w210,w2,w4,w3,w0,w1],[w543,w28,w2,w4,w3,w0,w1],[w543,w2,w4,w3,w0,w1],[w28,w38,w2,w4,w3,w0,w1],[w28,w7,w2,w3,w0,w1],[w28,w90,w2,w4,w3,w0,w1],[w28,w33,w2,w4,w3,w0,w1],[w28,w8,w2,w4,w3,w0,w1],[w28,w10,w2,w4,w3,w0,w1],[w28,w14,w2,w4,w3,w0,w1],[w28,w9,w2,w4,w3,w0,w1],[w28,w2,w12,w3,w0,w1],[w28,w2,w62,w4,w3,w0,w1],[w28,w2,w4,w6,w3,w0,w1],[w28,w2,w4,w3,w0,w51,w1],[w28,w2,w4,w3,w0,w1],[w28,w2,w4,w3,w0,w1,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_3 : LevelN true s8_T 7 s8_d_7_3 := levelStep_fast (nl := 2036) (nx := s8_x_6) (decHints s8_P 1885 [17380764256405936947,16347822616739970349,1373651800552440631,3683409251526716913,2584841396395462283,72955058121018882,4999676674771169,16086324824331464177,16189089855347629618,238129221314097424,7124413647933686751,7506920061162950666,3665947908681204447,14935077726419104479,2279911115487818044,306530902126682142,17309917155376297185,8363185676543420973,17403085372658282721,16104343483435913021,17356906026072217154,5625000332903616061,6065769255710204639,16077079771906065119,10872199871187720532,16078119246349151737,1775226867012341828,14136220445115166192,16072804458112369375,6115622499365293874,16176385468255825978,7124430817367981592,3310392627042770705,18309299484939518757,16113930006520788742,3313789368420662786,2512747105771380613,2164794220373471239,220584908836197087,5971605078031842928,3312207169829335046,3310326243478659029,16071749338220519413,9358199397578443570,2522774312720396299,17457448876059739355,2368900404525450589,4703497369717575938,17318079931334995443,1153330527496084013,7124611245023616884,4891277029259677175,13105198036382244625,220114591445966345,879010334691427406,16214134439953849872,8144162898435764231,16084457502719374366,7124657331842791778,14010122575293120018,17717029053898205955,1246935344570715658,7650347111764703,4912868658739752433,14870319114949261024,84992319094601439,10479311608567784159,7922520996609928692,18046732359791927505,16069814197588083309,3310477780019249266,3311081268970708807,3310159344912761157,3665744476739133268,252068735538703866,16086309431154930399,12822083559881570674,16238130813989680097,17501526285346156018,153368860168374317,3313632136023572740,17357201915210956901,3311237605840974893,12641025639884841304,3665660765422571283,7124417542083179041,3313913611011797270,10677455380045554037,6337937973151920353,2157559715061707489,819213064504270815,1265069432060960523,18330458696128218116,3310148487231014189,522358380448395636,9430312650097787615,17305413555722509049,1300977354688147837,3494213765903474721,16227364480615454176,2168503969885793793,11033284616480391903,9074805825959310047,7124441246101202113,423709952148057599,2166477977928867313,72903133033787616,3954623564550954768,16167480594484039681,1011255138073834288,5700079003453407,2895246468818873841,2158074020655657265,3310458545212633176,10583193072149926209,16163170505166675725,17717374436633619952,16147621509310998829,16099011802062728692,397124913671897154,1153962601221210608,3318645909012759263,16153142958410823905,75401475203915797,9076181373162807054,17573202349079519169,17307861191513627181,512848704787636220,942060535648038384,4472886974253918192,986819511810711315,9075716962292806369,75262529035645433,4387021905403764593,16274655421407551248,5659681020476665329,12335596733658428128,17298854008097670144,347065112103773997,16111115226101711329,17509746849104208597,17307334776180498989,10821571425293517613,3312242354170289920,16129411120290985127,9430395039130913906,16075386799494523646,3312277541055493778,16070393640263016345,5625245592498778946,16149375992196596447,16086320426272358944,1258243661823418258,17388207806299894016,1156879776801097773,2168677701203975998,9075419768233713997,12912910892268532287,3312805303279514426,16101216397805171718,1009090965489782930,10232475273381479137,16266440012177280513,711851185454308865,17450800805167153377,2729463881027144493,17448584188338580658,1283013457525992749,9079785717673889794,3205991054380498575,16212991506948055008,16214894899330403121,1500507278320599856,16222561925477634862,13064365142807686643,359757794625203697,3312048839247577823,18221946919812390780,1017164933042867245,16289768412929908770,16293490063580470800,12817526104984264211,1192911733319118070,2480126694839615791,16072802703131923167,2408036027040446914,3312030289501544299,17346954129552974048,194423157367556909,1015193250859115743,15194882823261385323,16078551256031900435,1039085964661013442,17708962061285600754,2170086439560141869,6769720584338202880,16216935652774895989,16221440161277145377,1954353473120244000,639793589519450142,17429330141247459569,7723144233303018797,17573534126493064977,2444994937379433773,17591061450950050527,16099574768916758829,9369421269561111797,1228955349269536520,3682469908648373746,14041974246337853105,12837152515527880185,5698956643806293494,3313208401497247257,146364912394773101,1192922502633881872,16306458888373330446,16536686642481733137,135389743741473312,16262249734505176592,13898390891427528946,2030550246326472223,3310958123792129899,1423945813044945372,16009717499733025390,4170630136789542881,1225841176159052251,16077312702826877235,16084572045193713858,17154226501377468642,2485193129226604048,63730993028129131,3310957172994833904,1019697120973685243,17429630044633983851,7939268204435746349,2349918658849]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_4 : List (List Nat) := [[w28,w2,w4,w3,w0,w1,w16],[w508,w2,w4,w3,w0,w1],[w912,w2,w4,w3,w0,w1],[w544,w15,w2,w4,w3,w0,w1],[w544,w2,w4,w3,w0,w1],[w15,w38,w2,w4,w3,w0,w1],[w15,w46,w2,w4,w0,w1],[w15,w90,w2,w4,w3,w0,w1],[w15,w8,w2,w4,w3,w0,w1],[w15,w10,w2,w4,w3,w0,w1],[w15,w14,w2,w4,w0,w1],[w15,w9,w2,w4,w3,w0,w1],[w15,w2,w62,w4,w3,w0,w1],[w15,w2,w4,w43,w0,w1],[w15,w2,w4,w6,w0,w1],[w15,w2,w4,w3,w0,w51,w1],[w15,w2,w4,w3,w0,w1,w35],[w15,w2,w4,w3,w0,w1,w16],[w913,w2,w4,w3,w0,w1],[w38,w53,w2,w4,w3,w0,w1],[w38,w46,w2,w4,w3,w0,w1],[w38,w7,w2,w4,w3,w0,w1],[w38,w10,w2,w4,w3,w0,w1],[w38,w56,w2,w4,w3,w0,w1],[w38,w2,w24,w4,w3,w0,w1],[w38,w2,w12,w4,w3,w0,w1],[w38,w2,w44,w4,w3,w0,w1],[w38,w2,w44,w3,w0,w1],[w38,w2,w4,w219,w3,w0,w1],[w38,w2,w4,w43,w3,w0,w1],[w38,w2,w4,w3,w115,w0],[w38,w2,w4,w3,w0,w23,w1],[w38,w2,w4,w3,w0,w1],[w38,w2,w4,w3,w0,w1,w48],[w38,w2,w4,w3,w0,w1,w16],[w38,w2,w4,w3,w1,w16],[w38,w2,w219,w3,w0,w1],[w63,w2,w4,w3,w0,w1],[w142,w2,w4,w3,w0,w1],[w148,w2,w4,w3,w0,w1],[w106,w2,w4,w43,w3,w0,w1],[w106,w2,w4,w3,w0,w1],[w20,w2,w4,w6,w3,w0,w1],[w20,w2,w4,w3,w0,w1],[w20,w2,w6,w3,w0,w1],[w20,w2,w3,w0,w1],[w297,w2,w4,w3,w0,w1],[w70,w2,w4,w6,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_4 : LevelN true s8_T 7 s8_d_7_4 := levelStep_fast (nl := 2036) (nx := s8_x_6) (decHints s8_P 1589 [76809743698366466,3157831540444110352,3161841596076267186,5755914835961257505,1219963062179651840,16645865045331402894,16212973012583120404,11601430837140185351,17296659167637804000,5622991791345111613,17429020296988197601,16188802391944985965,2166759314660659327,9079504264148945568,76808108079382753,5625242285589544432,16071937624209494496,16095336288489447171,12623023093895265266,16193587394460519649,1431863473165327892,17234695237411070216,16069705568644633312,2512730565402038050,5616748208808996359,16069091470493343597,17294122602100292867,1089616345051453,806952534492307214,17501023602537062190,16077317540270846013,16213029995796100866,2378430247309743441,16074758702054244624,1167522039836120579,76570195417493534,4463376210119361503,2169186006346227616,1154892979674743775,1288115327813598449,505492847538028767,17298339152417325281,279012336698655037,1292302127171911160,16145754240382610928,55152610831777264,16069705564347831263,2512732764425291010,11483607912339680776,1149226121154532319,86412890327825904,16145754243869982192,16122655712186936816,1011567198308533267,16081773743869658593,942341950508396048,3320827343304756752,4466179957771736031,17429387052554641696,15411054094195843629,1229156001820708637,130990620536293343,15086976829234405393,1431863278203433217,16370004173400174592,217262399785136352,17500745425931722513,15077471208142220790,17592149829474056945,16086322350417539645,10055141456047314211,2167603700935037664,2584791175071350256,6582898024115150339,4552558908228648434,16127159328981390304,16081791473452846611,1233434497129514531,1013317479598916352,1431896887977319954,4465284958664253202,16162874470408851794,14978974551434595856,2163649626180214288,1054931997783482385,1228922915018367278,5616273375933554944,17366127819562803376,5625805304309485117,17407325090289160416,14001121214288880973,16245413980271407841,14068664701844405745,1599867489716401889,17369308388352273905,17428949813301404087,6769506186344518493,744746643358998579,17299224736035766830,16146496016352326461,80508663204363762,17366127819604025104,16180888232540507485,17366690906955066900,16202102016311361552,1014682373291249170,16071951872204804576,16280932602838121173,2441280224206536178,11762821973354221074,17357245964365071329,1234375477251109949,16176206318942622432,16086295886239227941,16146495874618568771,997230099860123128,8304060676563731966,15483122495315115744,2008620908052803847,4467874158626594846,3317482275132735713,63382485430305249,3562313221733867537,16074242192102595355,17524597973250349782,75773802425981309,5628920160322796769,16785443927603012063,16214645354435172063,7922114187197804033,475093545759465677,1156885110666948910,4467856571540184894,16203227920503705073,4465376064266690579,1227317766554464548,135678626944270304,7924038324762201982,1179908263978197181,12889078826107068446,16106347748488723967,9075630676390129878,3519527534615257267,8133594651755479211,6043590172904674271,4464003873909235511,135953237130735685,11177362322211337006,16523161735573724944,4466411717698567697,2185336371338797045,1013701202679096734,1792451208472818144,10367473123072012512,2030559811437215216,7927728285248480223,3978894012148745185,16084392711838240272,1373041477080191347,16077316736008052992,3460709219637785971,3591584862365024535,1238079779962357087,4463313827310604336,13308436086050382119,16234915029036510712,18322858881141829664,14844906366897852189,9502315998188134145,16129710194411122181,265819996863460034,17366065147273273134,1360209330571360061,16080170578590711282,4463371673878269381,4475155120557383560,4463348809819357266,1360091682813763815,1818875323265142331,17365889225273912817,2513041646203058493,679767632951328258,17428869251417235230,18303670887124581878,17429028680521473805,17500792496670623549,604572016319634951,17902898264663408112,17359192898823719229,16070114365209786685,5277638625858552130,63514654727254495,18149879167800332257,9213827811517827389,1360263207177993756,2008620912342236657,1432248107659030558,16181202501390799839,3606]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_5 : List (List Nat) := [[w70,w2,w4,w6,w3,w1],[w70,w2,w4,w3,w0,w1],[w70,w2,w4,w3,w1],[w366,w2,w4,w43,w3,w0,w1],[w366,w2,w4,w3,w0,w1],[w914,w14,w2,w4,w3,w0,w1],[w53,w14,w2,w4,w3,w0,w1],[w53,w9,w2,w4,w3,w0,w1],[w53,w2,w12,w3,w0,w1],[w53,w2,w4,w6,w3,w0,w1],[w53,w2,w4,w3,w0,w1,w16],[w243,w2,w4,w3,w0,w1],[w40,w2,w12,w4,w3,w0,w1],[w40,w2,w4,w3,w0,w1],[w518,w2,w4,w3,w0,w1],[w46,w8,w2,w4,w3,w0,w1],[w46,w9,w2,w4,w3,w0,w1],[w46,w2,w12,w3,w0,w1],[w46,w2,w4,w3,w0,w51,w1],[w46,w2,w4,w3,w0,w1,w35],[w46,w2,w4,w3,w0,w1,w16],[w367,w2,w4,w3,w0,w1],[w17,w2,w12,w4,w0,w1],[w17,w2,w4,w3,w0,w1],[w17,w2,w4,w0,w1],[w7,w33,w2,w4,w3,w0,w1],[w7,w8,w2,w4,w3,w0,w1],[w7,w10,w2,w3,w0,w1],[w7,w14,w2,w4,w3,w0,w1],[w7,w9,w2,w4,w3,w0,w1],[w7,w2,w24,w3,w0,w1],[w7,w2,w4,w6,w3,w0,w1],[w7,w2,w4,w3,w0,w51,w1],[w7,w2,w4,w3,w0,w1,w35],[w7,w2,w4,w3,w0,w1,w16],[w267,w2,w62,w4,w3,w0,w1],[w267,w2,w4,w3,w0,w1],[w519,w2,w3,w0,w1],[w252,w2,w4,w3,w0,w1,w16],[w245,w2,w4,w3,w0,w1,w16],[w136,w2,w12,w4,w3,w0,w1],[w136,w2,w4,w3,w0,w1],[w105,w2,w4,w3,w0,w1],[w915,w2,w4,w3,w0,w1],[w916,w2,w24,w4,w3,w0,w1],[w90,w14,w4,w3,w0,w1],[w90,w9,w4,w3,w0,w1],[w90,w2,w24,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_5 : LevelN true s8_T 7 s8_d_7_5 := levelStep_fast (nl := 2036) (nx := s8_x_6) (decHints s8_P 1651 [3317481203287843118,75151624557663199,8349404826458760159,972599452648803853,16256972044804088254,1016145420390101007,16230412593323347472,738018459947167807,17573530896647127265,1199047179514089172,1161390905516178928,16186219504228753631,716880748369427986,10871408994246254910,215611898275204611,112037979465056737,13105212134432799489,2167040790488952344,8461846053786080,16175524114443665889,16225909675191562516,1432163502082043394,16088034350705020929,14149734163742202438,1150070784603931616,17870531115284356868,4551144695188029,15725990319853797604,7926020288422154376,854063218476376540,16002894623673462895,5621021580121347040,5007422510189764369,8349394302429893088,17374341870930682126,148915681092455229,17185157964049313296,79701260403339745,12961112883152830529,16145701583282978289,16072785829546560433,359735688390639618,16162095448012272607,17415470271626809359,13177289291022918036,1640399953585704469,4465815868564554719,4463314952592220492,3187969287863197980,16274673014603117793,11808238003933691377,1257205774856166937,17425516591792261899,17586208958714228093,1244053284815211581,13457845582115311883,14114103204775922496,17356678410286653212,2270341014694604309,8867943074588605937,1014391693966709216,15266923452542541328,2404342071258320391,30484991399821569,15339026333723439147,16198671561507560969,16153051767770070514,16069092724057583088,445305451396119507,6769057437327460063,6771338433924694073,17294122599966892271,9799850923549306173,17297906019261608160,16081822049324555581,16126861155166459029,13636320710040092115,567785607974199777,4467902896416948526,16176384516160423137,2873116008245473832,2873021950660255233,16555183710203428356,424428110062214914,4506158874235166,1799151965088224735,17446399744730980110,2873123380354219645,4464440532573961717,16171892234577502030,1432163236759601424,14861299052290306272,16203720518352638432,16073915379857640984,2260274797219811779,9245317058692772397,8002325759756464353,5755882767711597537,2158314172856721664,18443330219356184366,9214821400985944141,16215524853731577328,17789634409554132467,14933357832499699517,3311558457210167057,1006278397569921428,1226350318945820647,4463507370132631775,8463034944184659,17789737832492883985,8236504915262945613,16109905231721107737,16162840256547099972,16257718535890987281,2239942210797766900,16336179687874488601,5616001014865719296,16081106191011294046,4962715159560820260,17983459210785493393,11461267713714368845,13097275987014536702,6131965306096008178,6770287932387644895,5616803578503975285,16100735840779820961,16128601872211580948,16127757441565588482,16114716400774149156,10457099811567827220,5616468319853741279,1504094727700799234,17371455864533098002,1153450795940794957,17586802912567096350,4277840272141961309,1503939497570463969,17429380456219205403,1504125267933626957,10584005916370226678,17645439025976499985,16104873479276270051,9511618364388012277,17294078585089589472,495255562401365853,9564536203587448319,5619653268201594670,18313007244957913474,16069738439718679629,5618243069067464980,16136483197329311762,1081794070632595236,9710569068874227612,18005885325691314669,1504187939827995213,1528091631236918804,5178926397315285102,3958249936682491,17390613806587502353,16073950560236164477,1883876411226167332,4463877919994426591,1528091425085054967,17372159650139529070,7275531818838897485,790064623772500449,16077447211492489183,16109811471074041636,17964315762877143092,17086086495635346509,2453175299607999209,9077386848230244896,5616526410709527009,2158833643988867939,17406854096618085168,18001817848344716109,16111936705142055757,17294267546301600595,179564551709198685,10686462826618230751,10326218625017662961,1743983213480717843,9074771803646735327,16163451985671545132,16144865766491217940,1016130155355430672,16122343370039262736,16189965675918329089,6115657404601233425,11636723096124383250,2306144140881040864,17375758034644951310,16297987555765413197,16072820571014701329,16239555779882593459,14114009520391713314,1153732692092785154,2873593580211879409,17294070637842203103,16216910913407999976,414100276346420737,242614804120928702,16213206381475418081,7268535255440829945,16071374680793020913,16142587809289343588,8867722975093067839,911661234628517632,16158372167114686736,9079694487506128404,17500810039147953665,1648139395445808654,16177635760831303183,17469569294536783,16145807089154754271,1014682373257694737,0]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_6 : List (List Nat) := [[w90,w2,w12,w4,w3,w0,w1],[w90,w2,w4,w43,w3,w0,w1],[w90,w2,w4,w3,w0,w1,w16],[w72,w9,w2,w4,w3,w0,w1],[w72,w2,w4,w3,w0,w1],[w254,w2,w4,w3,w0,w1],[w382,w2,w4,w3,w0,w1],[w33,w10,w4,w3,w0,w1],[w33,w56,w4,w3,w0,w1],[w33,w9,w4,w3,w0,w1],[w33,w2,w12,w4,w3,w0,w1],[w33,w2,w4,w3,w0,w23,w1],[w33,w2,w4,w3,w0,w1,w48],[w33,w2,w4,w3,w0,w1,w16],[w73,w2,w4,w3,w0,w1],[w375,w2,w4,w3,w0,w1],[w139,w14,w4,w3,w0,w1],[w139,w2,w4,w3,w0,w1,w16],[w93,w9,w2,w4,w3,w0,w1],[w93,w2,w4,w3,w0,w1],[w8,w10,w4,w3,w0,w1],[w8,w14,w4,w3,w0,w1],[w8,w2,w24,w4,w3,w0,w1],[w8,w2,w12,w4,w3,w0,w1],[w8,w2,w4,w43,w3,w0,w1],[w8,w2,w4,w6,w3,w0],[w8,w2,w4,w3,w0,w23,w1],[w8,w2,w4,w3,w0,w1,w48],[w8,w2,w4,w3,w0,w1,w16],[w520,w4,w3,w0,w1],[w121,w2,w4,w3,w0,w1,w16],[w226,w56,w2,w4,w3,w0,w1],[w226,w2,w4,w3,w0,w1],[w917,w2,w4,w3,w0,w1],[w95,w2,w4,w3,w0,w1],[w55,w10,w2,w4,w3,w0,w1],[w55,w2,w4,w3,w0,w1],[w75,w10,w2,w4,w3,w0,w1],[w75,w2,w4,w3,w0,w1],[w99,w10,w2,w4,w3,w0,w1],[w99,w2,w4,w3,w0,w1],[w81,w10,w2,w4,w3,w0,w1],[w81,w14,w2,w4,w3,w0,w1],[w81,w2,w24,w4,w3,w0,w1],[w81,w2,w4,w3,w0,w1],[w298,w10,w2,w4,w3,w0,w1],[w298,w2,w4,w3,w0,w1],[w220,w10,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_6 : LevelN true s8_T 7 s8_d_7_6 := levelStep_fast (nl := 2036) (nx := s8_x_6) (decHints s8_P 1845 [1013328188793823969,14330192528485506850,4463360804672118292,1228924018020720700,161586299228582879,1288161975737639182,3316585900746793086,2729202479121170913,16143555225939146719,16297975529857015824,4396092133984001537,3313249507424991456,16095311387074879264,5616567097587863412,5617079473111490647,17429136304238813079,5616567122585954125,5616319168092692550,5616836317827031015,8421485034608787895,537299450049984518,3310294494984068878,14361405686987022357,16069091963580577832,1162559892035145076,17357154781939950043,5619332523297399154,8880536408061321784,1143932863528171744,2166246883450691089,16188010696330948839,1628136964489086560,16081808940166148097,5616285624392620164,5616798105011287752,2163101608864448952,16095302598784987105,16122323882986047637,18412086702723957620,16208540794018007373,1157586173846826525,12889596361845050206,3317746518876615200,17357169879564176881,4463366310252509261,17645386779122000255,17861014099378561387,7922143172892827161,9830779333254257512,9574390784200678161,6778393067612340494,16073365765558342879,13357097055930942945,16073397741573509344,77652769501153670,1156885107547435278,16213487721355992894,49396604058341632,141827267056135665,9574556523137785630,16093980440331890187,1238233251205481620,5065976598094681568,5777538742183006432,4463207833362364640,14042164599430897581,16193341115699645946,1013315405426494235,1153120375250356063,122968298086326334,1432323769795666190,11388725351574790206,76785897496552417,1360149132370960158,699429110028308960,16071012665937737695,114243142492749029,7929367655620075310,699429368324480785,17533321756783468334,1504073967451784493,2800976245106482689,17357155172787383804,14848383476589182045,54009239535178463,8219158891703164791,14149732678324576062,14649629113155789024,13712884467296482527,5616567855297342962,5616598964831122142,16077887288380631820,16069341407496578244,10511120245592162307,6772699017655754757,16211636984892547303,16103832107472793080,6774281215662750148,14846332634186974175,1013324372466851857,767546175434120992,153932707233140225,16080994439850549006,5619563106944286148,1504180620093612277,12758735131968925700,1011913707643170288,602904054432051729,12738113889260998923,4463877248501353232,886630830817140556,3310340029445769995,16099185790672571253,10321670766894906820,17305974024760325087,13582379248993119565,15267181081293247711,17491069317130613435,10511152276012227917,6769338907753520646,1233432727604289608,4468068767386252000,3310673660241605599,10655283468582379685,2323284425267081911,2163282389522840288,16126830360238616074,16095315668344113348,14793746247560597444,4466128620296717023,16080976641699983408,1383040895683770245,16080976654302765488,13386069368958466277,14186104749781021105,5570375154796469002,5616036065147035179,12682895998462320589,3316586525614797490,9075563075401285857,2366481018323472426,2166041064291747039,16090812558338622319,12745220115536197076,17333877721346690546,3102509411271904845,9646464137141621216,17403843061262528009,16142640426931849325,15338988634934284070,1130930713751179960,1938533905924742942,17644872450671186014,16146305027262242832,1009421385361485298,5616539452763688451,2158878253378580271,15555169282189025292,16164366777246105102,16216020962396618258,367571401768505346,12168853040554958622,16151647673430970592,16257433826584698392,5755892785314070652,10236160643002650112,17644854854939813855,16090795172308516363,4464721314132706015,2377978694852141120,1225577331802726670,17400503792987759104,1154804271973572701,4638133958983246849,6770903514432189663,8464199489381968,12827904748737912918,16095915597033857303,1005947446175537154,423056960326668117,19753757583060998,16077205114888586719,1803092518790760453,13236378788752056078,2159396516653972983,7340603630180827273,1013328882761891326,1323523451325144597,18020555093274723039,17586021143202357157,9321871917912650077,63369327262167265,16243777902081036513,10474793660774605056,12543951989775080185,709280795102746079,513503888493568016,2728940444238021166,621252785930100513,16077850832369746464,12538584402514413844,16166372320271080961,3315408173998792720,4468175423201022431,1348368451232465121,17737347624501059104,1017834073075294301,16330419420807823632,16075042375348534801,288562434803843525,17736827898849788974,16145686621175460173,63615412769517859,63631134807950049,6770614486738013712,7673564380672391968,15167417598390415858,16068913920270671882,16081826181083432741,1306338650695276581,2452123000701317150,16073782742778491408,423076112039285380,6768929100715400735,3881841255438750018,1018114842401316369,17501452016163033617,17861150219293491549,2471316564422434324,842748043667824907,1010623668064828912,6768924558805203835,870847362836586454,1576022606445076512,2162330218543313446,13716978]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_7 : List (List Nat) := [[w220,w2,w4,w3,w0,w1],[w10,w14,w2,w4,w3,w0,w1],[w10,w14,w4,w3,w0,w1],[w10,w56,w2,w4,w3,w0,w1],[w10,w9,w2,w4,w3,w0,w1],[w10,w9,w4,w3,w0,w1],[w10,w2,w24,w4,w3,w0,w1],[w10,w2,w12,w4,w3,w0,w1],[w10,w2,w12,w3,w0,w1],[w10,w2,w62,w4,w3,w0,w1],[w10,w2,w4,w43,w3,w0,w1],[w10,w2,w4,w6,w3,w0,w1],[w10,w2,w4,w3,w115,w0,w1],[w10,w2,w4,w3,w0,w25,w1],[w10,w2,w4,w3,w0,w1],[w10,w2,w4,w3,w0,w1,w22],[w10,w2,w4,w3,w0,w1,w16],[w10,w2,w3,w0,w1,w48],[w918,w2,w4,w3,w0,w1],[w19,w2,w4,w3,w0,w1],[w19,w2,w3,w0,w1],[w61,w2,w4,w3,w0,w1],[w494,w2,w4,w3,w0,w1],[w104,w2,w4,w3,w0,w1],[w137,w2,w4,w3,w0,w1],[w545,w14,w2,w4,w3,w0,w1],[w545,w2,w4,w3,w0,w1],[w108,w2,w4,w3,w0,w1],[w14,w56,w2,w4,w3,w0,w1],[w14,w56,w4,w3,w0,w1],[w14,w9,w4,w3,w0,w1],[w14,w2,w12,w4,w3,w0,w1],[w14,w2,w4,w6,w0,w1],[w14,w2,w4,w3,w0,w23,w1],[w14,w2,w4,w3,w0,w1,w48],[w14,w2,w4,w3,w0,w1,w16],[w102,w2,w4,w3,w0,w1],[w299,w2,w4,w3,w0,w1],[w299,w2,w4,w0,w1],[w919,w2,w4,w3,w0,w1],[w56,w9,w2,w4,w3,w0,w1],[w56,w2,w62,w4,w3,w0,w1],[w56,w2,w4,w6,w3,w0,w1],[w56,w2,w4,w3,w0,w1],[w56,w2,w4,w3,w0,w1,w131],[w56,w2,w4,w3,w0,w1,w16],[w56,w4,w3,w0,w51,w1],[w193,w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_7 : LevelN true s8_T 7 s8_d_7_7 := levelStep_fast (nl := 2036) (nx := s8_x_6) (decHints s8_P 1985 [16081802512080101182,13798459332731211269,9369736881922576864,3320533568917069954,3196976706698101984,4616998931092725780,16081795723705717984,9240806859077451573,292172194140996608,2620515622204681851,18019021470302484,6768914644276740321,6769721401653911779,5034761537004298500,16103600205690167141,554189132246550787,12764683546041533919,6727798687906410013,1217115682833891809,9655990653751637,2237751632270004241,16433084941488885256,10474797415649259008,2329792435148681280,2162021730817045727,18311482016899784772,2728721732169892429,17295834534199169085,18034065641570254941,510559328935219821,17311033391576276466,17442474642257216093,5616236002469238605,8096150451342143642,16105585051108376615,17334903572087832868,154213791099294813,1310005296210059793,3319186048664733151,2378711141444489472,8224101914088898574,17375416288172628770,17385882676810046573,12699624361197341757,2170983300606269367,13177376508183991777,1261674139607167603,6187775867189485046,9321872425756683768,12732286784353263394,8952582955414806000,797423410781478657,2240086574766785759,1208335838958870014,6132763456993320433,16077308391864000289,1270927629994825045,16075283014286975200,5621626889794822663,2585084742973911047,2369175385229099855,6769157630341284069,1901608738641277302,2169107601975271262,72356709242469872,16220925690896126212,16153866514785728756,16069591679271067122,3317224240277490019,6768932311237164529,17356894818382245926,91724560434520925,4463107916995813182,154493844978802712,16075420688357847136,16072795750350718069,7340706867694144259,16195276244498505484,1247804822931906064,1157809937079788255,1275184937148944608,16082938513492411871,13438169773403674386,1950369879328186591,1225230441438660063,7304260511485019615,6187703054300108255,8601300459752325501,6772292200087550399,153155512000442390,6769214700271829217,17437957390189715430,1009053835692514685,16196173445371866747,3337415218085159280,6566285837701546831,13438163702447604224,17449537463698677234,5616909984578330837,1176075214910334120,2440702663644358432,16078525628621852196,2860350935540900965,1021828791088657375,16082948030835204097,16078425808230821111,6769510735942657527,17451081469364478659,5617191459335713373,8215132337627996856,2442461666383908338,1157460728268981518,1514862169658626272,16144876903146675697,128438286331174386,17357141648182043359,2162257188807330893,1254074310950137425,1009208780286914789,16214082366900605663,17451010814369660417,17375175294350053981,18091768035988682845,16654317061845102941,6769594620978879989,9646478215348347127,3169458757186745008,2245191607605667039,58614896566071306,2450126551149348319,26441107799744112,18019710698408654303,17296671989421850973,325912213487413085,16068940630940582879,342800892160903825,2170495186279678177,8401766368059258079,17630886652641477649,16088298315335458754,1481998208905321605,1568624399622725441,16743806040380925278,16073511855392890353,16213046486823672883,16171880916484925936,4964458693677530641,15744009896398507643,17768353096254172660,63336271664430461,258357745811646384,1483337041331937038,17311264911003936014,1288119659712607200,12204175637332758017,16077851884369389535,4467852443025091799,12785966222696048385,2656857808223277799,2166307230047924487,16252085376825565920,1360120166767873523,75999412715905054,1017206447627874576,1504212162856394256,16165756575042969093,17374339770707770868,5755850316408991565,949695016104189424,9079278698855146719,2166759785680199697,16213273126930088192,5626086698672787460,1224999852431173376,16153866580628740624,11952274126766669329,16081802443400220170,16122332661905491749,18205202594843723636,16182082112115956317,4616240302428077557,17393568000805322225,16077306070860661341,288478656633908629,3319229749975703313,16247947303155863819,6769158588871020546,16073841978980237644,8493949829408363701,1467601598295176672,10110011481842907872,3313160446531204064,946282716836716333,17933452867000459038,4747105286044539933,6768928029974027761,2158595935159443433,75336196314700590,18005844643985874689,16180903432127884125,16074156439809043984,5034762562481030821,51192234356325893,6769207124737188174,72636006378168539,17989029881472483598,6769156651369925213,17489129979203739716,5832578635858451293,13105226434943585793,16145932519377427967,16146495452149341686,16169151885674163696,3312615089585909839,221766401678171965,16216052684789187326,1866493581180403823,14726190304354832414,16145912638761684481,2262741345951284757,17907551465401016336,16163821416324544589,2116115545602257172,4818921974594459103,17473386088831705102,16213267486245650913,2055856971260698122,1216001920961142814,16188855129740770800,325348797264560401,16213096500964491745,9074841078831582725,2162538199342178797,2165635116866502625,4602964696021995537,1013328736741286192,16103993817998361604,209256922930481652,6770563965831356385,770361933723394099,15411192625144727294,14001116003098779130,3552]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_8 : List (List Nat) := [[w920,w2,w4,w3,w0,w1],[w526,w2,w4,w3,w0,w1],[w921,w2,w4,w3,w0,w1],[w65,w2,w4,w3,w0,w1],[w9,w2,w24,w4,w3,w0,w1],[w9,w2,w12,w4,w3,w0,w1],[w9,w2,w4,w167,w3,w0,w1],[w9,w2,w4,w43,w3,w0,w1],[w9,w2,w4,w3,w0,w42,w1],[w9,w2,w4,w3,w0,w23,w1],[w9,w2,w4,w3,w0,w1],[w9,w2,w4,w3,w0,w1,w48],[w9,w2,w4,w3,w0,w1,w16],[w9,w4,w3,w0,w51,w1],[w9,w4,w3,w0,w1,w35],[w31,w2,w4,w3,w0,w1],[w31,w4,w3,w0,w1],[w129,w2,w4,w3,w0,w1],[w21,w2,w4,w3,w0,w1],[w39,w2,w4,w3,w0,w1],[w39,w4,w3,w0,w1],[w41,w2,w4,w3,w0,w1],[w41,w2,w4,w3,w0,w1,w16],[w2,w270,w4,w3,w0,w1],[w2,w530,w4,w3,w0,w1],[w2,w98,w4,w3,w0,w1],[w2,w368,w4,w3,w0,w1],[w2,w922,w4,w3,w0,w1],[w2,w495,w4,w3,w0,w1],[w2,w376,w4,w3,w0,w1],[w2,w546,w24,w4,w3,w0,w1],[w2,w546,w4,w3,w0,w1],[w2,w24,w12,w3,w0,w1],[w2,w24,w62,w4,w3,w0,w1],[w2,w24,w4,w6,w0,w1],[w2,w24,w4,w3,w0,w51,w1],[w2,w24,w4,w3,w0,w1,w35],[w2,w24,w4,w3,w0,w1,w16],[w2,w923,w4,w3,w0,w1],[w2,w85,w4,w3,w0,w1],[w2,w924,w4,w3,w0,w1],[w2,w12,w62,w4,w3,w0,w1],[w2,w12,w4,w111,w3,w0,w1],[w2,w12,w4,w6,w3,w0,w1],[w2,w12,w4,w3,w0,w51,w1],[w2,w12,w4,w3,w0,w1],[w2,w12,w4,w3,w0,w1,w35],[w2,w12,w4,w3,w0,w1,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_8 : LevelN true s8_T 7 s8_d_7_8 := levelStep_fast (nl := 2036) (nx := s8_x_6) (decHints s8_P 1746 [1874902719931023841,18307660448689688590,15555162624901582859,16135854172411006495,720045653132971477,12970646271735949279,16088235835134143302,18036352066760088725,2140523180864167697,1099414730602049601,6770126167737323002,16076476850856726970,2188173392432023525,6769721320049587227,4494013952632611118,16075288666184424945,7268565569844940083,75337296261550340,1009407613871190542,17435087308684288735,16142675666379198573,2450189429520064388,9077206118134837520,1253775242866585810,17480526175631531506,12271729669025285965,795748669351292401,16112821685125046020,4465395855391656643,7926199965903090394,3310341579803385729,17716913947549032301,351279937662946821,17716894646486894720,15195003709355277810,9646766605651533702,87784106427211648,16105119538910596609,16095302611642486245,3312397998174013173,2165515497251932414,1228920924614983155,6768911558688169728,320845426829025428,9364636320153132830,16099810201297261535,8421451167684232211,1852350579538361871,17614386550169526016,17501090376258205485,17924148388079559021,2199076305881276461,7922335655628019167,1264189830497956705,13033288356077666432,10727532934555873723,6771238399423704560,4553823058040733726,495148053328527792,16275868899187034115,10232324446933306889,5034775898302560223,17717053209633078796,16145474897707196292,9286440485498576928,17501256836291359967,5624404257791837997,7924085640445621727,6043699241416843344,86463404261115919,16150593594367205134,13763101783290752496,14942389826247155197,16104311164507201032,5618472390941866006,16190843015641559282,5616199705855651951,3809802459637997647,1648262539959545344,4675033304232082958,5616117236962637279,7660044486044415015,16068862660875691231,16086869637404163366,16071206179226845269,77006354155376293,16069138632946235103,16072519168814943461,16214420867539409860,11771829013308190209,16073902726940253969,17421944210421913508,14186326689560120925,1599304607721283099,17374203324734562094,17356894820491981297,1216107680366655053,18149529991570825952,3954058690610390829,71495970686053883,12055557042786238708,16077291730709284063,17962289442052764580,1420005330874829693,6770036227275415296,18040840210659426341,5568383198256034016,4543646997890953951,17529944340473241345,2543962787218474093,1431869008475242368,1196864570331708933,17429047509687096334,10767527346490509901,17294129551341369311,6053043825014711661,5616004197403979854,589396461204017465,17300135899880615952,9614607831115100230,6259772592676032737,5616292912953184283,16075091857153847578,2073027589713034725,2167046219486388014,7922147930895374047,17630256587069059366,7268550422931948381,17429082694069145085,15451271216385481037,9074883950341896159,17311895645254063341,5616235143475799629,108894826155410505,7380820058961272590,7412773726473936640,8565568541908872702,4463250221847223793,775145971325853793,5615999343348748514,16078446614141940217,16077888273649627829,16106681995986355830,7412643946775040886,13969898205094358795,16193851322949111307,17297789471683375183,16185392667908142669,1156879861896453617,1362302624838205415,1014865583528611854,16145510082608494304,16198178992637234672,17908246676619190288,8871526135010155821,13487701304241295584,16149364971198609632,16649823322397294069,359744674242514455,16144276634148792287,17933342847036035311,587760296146295677,17366128300635840286,16078448108184374589,16708141440319757764,4257836818362273300,16073361242923744016,16144864669932195238,18354384332534296751,5621447669128953725,18294046501357093345,1881975525193428829,10871412415412503038,266750446257856028,279555233183686942,7922360257732296176,15266939482636681226,397124913321804295,16211918451892477710,16213274380044464401,16073629648627793392,12024348226113973335,2060079143768547118,17442624833601199886,6516132133906433053,16146004864539025168,16175080415547482131,17973285699895430675,16077902209588977920,16078446611002240951,16078429017144691094,2163037197754574388,6043549298472822495,16150020886115655686,7268543785630379536,13987647827461677314,1307417295474294294,1013556542048988658,16004069049999847392,3319203636686296800,7922946509179696607,13476771164155659,7921937166044623073,16187028901552775674,16225907473840623090,17343939150356798981,1375813552084003645,1174860128883638302,17446946146271306209,3161927632843629051,16264571869712821778,14767497658753969651,17357189957991530721,16229686562688983677,2484700522239761913,1537380106620567819,16072192848908096991,16221207167768663221,8477818224934387,17501322738253431009,7511426801720173949,7934382528278266847,7922151032916230623,135433313206530475,829064692037135883,12745556716122276577,16213446283092119024,11825876345235042484,16216092388776522465,16245994519970771200,16259649467627560441,63435764815486194,2513202290299240161,5616567086534560526,17861032069879357248,2449975935807524390,14330225126345102559,16073595648680607276,2141144056000883126,17357564822755021330,5616571557357806205,16081809676703293229,16311501309583692808,13992152161529028864,44567]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_9 : List (List Nat) := [[w2,w12,w4,w3,w0,w1,w16],[w2,w12,w4,w101,w0,w1],[w2,w12,w3,w0,w23,w1],[w2,w12,w3,w0,w1,w48],[w2,w44,w4,w3,w0,w1],[w2,w44,w3,w0,w1],[w2,w496,w4,w3,w0,w1],[w2,w116,w4,w3,w0,w1],[w2,w50,w4,w3,w0,w1],[w2,w59,w4,w3,w0,w1],[w2,w59,w3,w0,w1],[w2,w62,w4,w43,w3,w0,w1],[w2,w62,w4,w6,w3,w0],[w2,w62,w4,w3,w0,w130,w1],[w2,w62,w4,w3,w0,w1],[w2,w62,w4,w3,w0,w1,w16],[w2,w62,w3,w0,w1,w48],[w2,w300,w4,w3,w0,w1],[w2,w925,w4,w3,w0,w1],[w2,w926,w4,w3,w0,w1],[w2,w92,w4,w3,w0,w1],[w2,w58,w4,w3,w0,w1],[w2,w58,w4,w3,w0,w1,w16],[w2,w4,w393,w3,w0,w1],[w2,w4,w138,w3,w0,w1],[w2,w4,w509,w3,w0,w1],[w2,w4,w378,w3,w0,w1],[w2,w4,w160,w3,w0,w1],[w2,w4,w927,w3,w0,w1],[w2,w4,w928,w3,w0,w1],[w2,w4,w929,w3,w0,w1],[w2,w4,w535,w3,w0,w1],[w2,w4,w547,w3,w0,w1,w16],[w2,w4,w930,w3,w0,w1],[w2,w4,w43,w3,w931,w0,w1],[w2,w4,w43,w3,w0,w51,w1],[w2,w4,w43,w3,w0,w1,w35],[w2,w4,w43,w3,w0,w1,w380],[w2,w4,w43,w3,w0,w1,w16],[w2,w4,w510,w3,w0,w1],[w2,w4,w196,w3,w0,w1],[w2,w4,w60,w3,w0,w1],[w2,w4,w511,w3,w0,w1],[w2,w4,w82,w3,w0,w1],[w2,w4,w6,w3,w49,w0,w1],[w2,w4,w6,w3,w115,w0],[w2,w4,w6,w3,w0,w23,w1],[w2,w4,w6,w3,w0,w13,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_9 : LevelN true s8_T 7 s8_d_7_9 := levelStep_fast (nl := 2036) (nx := s8_x_6) (decHints s8_P 1438 [2839201883570298625,1802811017817624754,2172109295270945294,77091237694784017,16255001719217143281,4473152909728505339,1156884182618480079,16563970041037578222,4597170231387823634,16263991364940549618,6718793270746280127,1573127509386327777,14946915372724934367,16004041415106534942,12961078473215057855,46546665121529342,7506920122064977393,5709990511302878688,2067883945190940433,1288268559645954622,15483114620558828511,1154949962343309082,16149362955629942495,1131493131986862626,3316763544884993838,13177320569961551583,8308571975385443826,636941638069743088,2161119650514539487,1156778449932521692,16072801758188003486,18149788942351598323,16073362535424726301,16113346572406627251,15923287292097210869,1144196748550207713,16279789122235997680,6187699789866221049,1250696619687276828,12636521696660074763,17482496499675371231,7053016820199661869,1164038039360496607,1164249944301707297,17370915784898811615,7922432065779379821,7957283165706252990,1154365454880477473,16649255965796758046,17167147963442978593,2139960230895083281,1155647369620955137,17378896117870073567,1021738151371160429,17478309560711335409,8080071267060827421,7596999786131546030,17789002396733792000,17788946076312612341,4463154564336127479,1063376862873641137,1288267528853905790,135440053697511678,8690891560257790,135422451946307073,1720477991061151662,368167075112346174,18305972560669958030,2368979248344998412,5773579614690992158,9605602961104887854,1513242536920897248,17717053251429021151,16213011304050192940,16198910550113918128,1009870504435363983,16193573160466103809,5416106389976940024,2298806486999893170,7922428164654067184,9075082981833564313,5620407531462975408,52681827783016948,17704313464672378882,5899482449198486349,17297785067426799368,153124182073319549,12961093679577259506,1289540162316615158,5616296280207700959,16073508556854129001,14642032027246931445,1865580282153364978,2382442444716342769,1271949333807750944,17384314511001116430,2157876772838907437,2454780588682568085,16078003767850714079,2446825836946256307,16285353918133633038,9075283434112152082,1720370638456037985,1018451091032969744,2167603672749490144,9080911674090586368,17861744780141453569,15339026071091670877,16708141440316669465,1013916708031696409,17933335907965902816,1431863473098235005,3958274959445519,18307660517399377375,5624999790913654802,14767595515332274143,864512944106239969,2193779706041512879,16086325309651950142,16153937553228962535,8467201846677631,423635279415336449,18307220309793571198,11522203323215699983,1156892836974755344,17172243520571723934,16167378269727750368,1432160151439375861,5196574389977346254,2440990021893218048,3449860745432981517,1432313172820250896,1251449709248991166,16158380965247901952,22357402029645846,3233670379730568673,4463349326289416795,4463124268159655938,4025987170029207658,17307350973056884229,16158370784114390637,3505610238319459858,16176387665413840400,16225907671566254352,2584993661527875078,521838135101984257,5403818034352486369,2082878633937655007,16213240571055968270,13308147575616867121,1012490638278721816,1555676227773850847,191085285811150641,959793455924033712,16083445184787000819,12758699734657269223,17922269193814538424,17933351513998164044,16147058802374506861,16252931557839210672,5616799087778684402,17890513443848577401,1013330798756290406,16167385309765309135,9502315379700391704,16234929816587013647,12762655375761673730,16086312577904087043,16153866509389531719,720016155878862864,17316306817558384097,6769402150580382045,395736294834958763,4466871399995987167,1754115845551350041,16086312580423944415,5178926350573965987,17475427643744519,1144158525763739409,16071521741206056976,18065872162020852371,16119313201167828349,17662537303544765430,3315178257743025888,2734776180014326751,1360364292978303005,30]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_10 : List (List Nat) := [[w2,w4,w6,w3,w0,w1,w48],[w2,w4,w6,w3,w0,w1,w16],[w2,w4,w6,w3,w0,w35],[w2,w4,w6,w3,w13,w1],[w2,w4,w37,w3,w0,w1],[w2,w4,w37,w0,w1],[w2,w4,w66,w3,w0,w1],[w2,w4,w112,w3,w0,w1],[w2,w4,w32,w3,w0,w1],[w2,w4,w32,w0,w1],[w2,w4,w47,w3,w0,w1],[w2,w4,w47,w0,w1],[w2,w4,w88,w3,w0,w1],[w2,w4,w88,w3,w0,w1,w16],[w2,w4,w3,w115,w0,w1],[w2,w4,w3,w115,w0,w1,w16],[w2,w4,w3,w115,w0,w16],[w2,w4,w3,w115,w1,w16],[w2,w4,w3,w932,w0,w1],[w2,w4,w3,w57,w0,w1],[w2,w4,w3,w933,w0,w1],[w2,w4,w3,w540,w0,w1],[w2,w4,w3,w100,w0,w1],[w2,w4,w3,w0,w282,w1],[w2,w4,w3,w0,w27,w1],[w2,w4,w3,w0,w934,w1],[w2,w4,w3,w0,w935,w1],[w2,w4,w3,w0,w296,w1],[w2,w4,w3,w0,w155,w1],[w2,w4,w3,w0,w936,w1],[w2,w4,w3,w0,w937,w1],[w2,w4,w3,w0,w151,w1],[w2,w4,w3,w0,w79,w1],[w2,w4,w3,w0,w71,w1],[w2,w4,w3,w0,w89,w1],[w2,w4,w3,w0,w25,w1],[w2,w4,w3,w0,w383,w1],[w2,w4,w3,w0,w128,w1],[w2,w4,w3,w0,w42,w1],[w2,w4,w3,w0,w51,w23,w1],[w2,w4,w3,w0,w51,w1,w48],[w2,w4,w3,w0,w51,w1,w16],[w2,w4,w3,w0,w80,w1],[w2,w4,w3,w0,w361,w1],[w2,w4,w3,w0,w130,w1],[w2,w4,w3,w0,w23,w1,w35],[w2,w4,w3,w0,w23,w1,w16],[w2,w4,w3,w0,w13,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_10 : LevelN true s8_T 7 s8_d_7_10 := levelStep_fast (nl := 2036) (nx := s8_x_6) (decHints s8_P 1631 [17302288674778378654,2166246883151853885,1161383359127949792,740805927297224763,16069316276312531262,16069441919355201800,3593907420465590369,16145701535012032522,1216003956494450160,335200469179765216,16347791210996752158,3449933777334390258,2296854118874103280,4463243762217811441,6516129082235547816,2159854115070276064,99605986776768415,3887979583753150270,11952322586548763104,16216254852660858881,4602993287577030129,15344574273225151729,16073638749353680207,16073688322196702369,1622667030041590628,4642632499811543007,6781810669658662879,2111922266082117599,1467919800036048369,73821476731911665,4464756331268711903,4268005945318105286,17574090823406116609,14330191109427325549,8025521237002227224,1093808219897271228,4268872998872806111,16085515425536007995,1224418100719388065,551373255797366529,16348038601146556190,16202964062953491956,17406378003519889424,16179865489158216045,8610315924963999218,16147059237157462751,16164401995430440432,1648227835713830384,15266921852064697870,7939274911864548857,5052468650218239199,17573097620350664176,6769720583528621949,1214667809894760554,3319680820231593758,2220253682103877861,17789500256729171966,16514154943701099645,16075463488525983217,16091482353824562551,17676943912032534135,1505625154298778092,17371141184986537758,73858455604164477,4463912249936291295,119909350972121270,1277172892376706563,43468027757805043,10101686242975539626,16116698484141065450,1373605925085907747,4590820599313850113,16078433488235882207,2513188023493136407,14027059315028995586,215622893390856456,18307220309020848097,16228226427133034512,1166650479218863617,16151665237762707966,8520230089749569823,1166397797990556639,10238218928952185854,2203068625549713168,5618081146726647519,16073629512804327933,1296491677988295063,2089136856864004320,4142732214789920735,3310436965288899041,17624801340711756171,16708102821075279840,63430267210042901,17531936375104802558,1360137037669035504,7340812462939168848,17370601327663378714,11736155561332418893,17511012803078905630,17872217373983855405,16221488654992779645,3310456642545151474,16786559442652885406,1225843028866488031,14275831446969795807,3599007157941952273,17370932278160275423,921885086724510845,16227544638456061745,2166442390448971249,1360172222043221488,12096690454603489360,5737040709204111328,13332589014659636762,16216998132919635446,16280088175150444117,16073893724681986304,3336595233323219462,6908854249745963489,16284591789033094640,928025402877410816,16149624675122621937,1648042579000695312,17371728324528115215,1866424829695077933,1228745884017220401,3310991196837576976,1116315592852824251,1794403651343143391,2801026157931135744,17373189575749864960,1238047833301414989,12758242405062388979,2157698651971784424,12474392589789880397,18426160180917686751,16142112691461290365,17734599054830989328,756026257118875616,17296820795728622560,1463092844785790525,3311011378620524255,16080803889499398065,323681943259644017,15122868612520342272,16068863063555776001,1950388895626632805,16073543741794508273,16123007551616013541,16266524604607082790,3310457742058876402,16101484533979673022,18249956854171006454,4025955382876774525,1461382005705797914,17434698531901464369,17516490028345305629,8826478425975934845,15123031602247491376,2170419073473110077,1360104052334947824,16076722608103481424,5618489982743081414,11520278412859072548,1981005355762286064,17501035696993137632,1958488623659556189,12335376313884241392,17862365741302281184,3768936673114795117,3672367872249185503,16069148369968357169,3473123243250808503,10233588885875935199,3251029598152760819,16563977406720839681,3319630280368652551,3539319201924607475,9074771039185698291,2242213188934169355,5624809975736963552,1161383384595759329,135390761103908734,2162028951151440174,3666008634238566657,72232888567416031,9079592274952869087,1009289960685109475,2163337365232345567,1237133078185249458,16127511143947097567,17155307052181880759,16099834682602487322,1288556219897614344,16501485910895689217,2162012353577876998,72187195716323295,6773367518346084654,3320243641677709326,9075261420841912031,1157929990845095713,452575685110730845,1887536093436956464,2441429452545989406,596691003279984351,9078027453137285211,1274829961426836343,14212781750472519970,6558069948117287003,12758164481499455259,73999190159215377,9075683512010303199,900139512992096577,3205985760861614609,1159498726822846945,15411065724479069952,11411540929503244295,4468962671144396255,17370539831082218209,18300060032641916461,1157899122377879405,3463795887596175567,1010725924198281498,3019498]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_11 : List (List Nat) := [[w2,w4,w3,w0,w1,w30],[w2,w4,w3,w0,w1,w377],[w2,w4,w3,w0,w1,w319],[w2,w4,w3,w0,w1,w132],[w2,w4,w3,w0,w1,w253],[w2,w4,w3,w0,w1,w54],[w2,w4,w3,w0,w1,w499],[w2,w4,w3,w0,w1,w370],[w2,w4,w3,w0,w1,w500],[w2,w4,w3,w0,w1,w22],[w2,w4,w3,w0,w1,w371],[w2,w4,w3,w0,w1,w131],[w2,w4,w3,w0,w1,w35,w48],[w2,w4,w3,w0,w1,w35,w16],[w2,w4,w3,w0,w1,w537],[w2,w4,w3,w0,w1,w45],[w2,w4,w3,w0,w1,w48,w16],[w2,w4,w3,w0,w1,w380],[w2,w4,w3,w0,w1,w16],[w2,w4,w3,w0,w1,w16,w528],[w2,w4,w3,w0,w1,w16,w302],[w2,w4,w3,w13,w1],[w2,w219,w3,w0,w1],[w2,w170,w3,w0,w1],[w2,w6,w3,w49,w0,w1],[w2,w3,w49,w0,w1],[w114,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_11 : LevelN true s8_T 7 s8_d_7_11 := levelStep_fast (nl := 2036) (nx := s8_x_6) (decHints s8_P 1132 [204314746838834946,2800976657123746527,16126913009284935684,7923580929072561446,12636545405288531,4962727954269922271,2339371457249271556,9075078975732451295,240906299707879523,6332049522365701616,14924929611230248446,4575078922487459841,6043569145151479554,3316584045651604090,7922239036046855666,9075104961624465794,16189909308008620326,1155778994015493905,817367095696625678,215627443268959760,478189706614473242,16069583300051693040,1156213445179079494,2169860969277611822,16072680624309501424,4043654124250462311,17185157907963056352,2369355465089081105,17501122489681633296,1035581684740780909,1017469227198447888,1162503626843626725,16128584271352291105,6129829405390675011,9075238468536485343,7926061424456163243,16095387827040100913,16123715706417967430,1162247640178560740,9075131339922007329,18043635754740949333,2441332588465460861,4463377435110661906,16144965202533552228,16077292883570450517,17329816984927209585,2441075379751882621,94018435581200351,72611606332051295,680570338683195902,2162014785260945694,6769719871374491914,17588490588421746749,18294992799910613613,81070318465426797,14330213977208802800,567187767039829439,2162052317310743076,9074768796380051423,17471678537640378469,15619612655687549,16078032792952271090,1339785241953314295,4463159448272076274,16186042480036918004,3316413900857532200,11387296687292090335,72635942856240641,5867609818006487342,7921962444788915968,2382507625870917878,16245312962862903826,17296951710599077635,531178488911062909,16221414044954927374,6567620543551532544,1157438332181815387,16077870326024631264,13059858381566512759,2368900267122137055,2873315382974209806,16086303587030103775,16069162595287698039,2513243054072136599,1011816908465889038,7922171965834398177,17361342963998851141,1144196140586026365,12961097594409456560,17422542331290443557,2312280768491010941,9101201884842489823,5328323943792596703,1515425153416160479,2383274874919919090,9075071169038901707,2441282093229531079,4463377435127439122,16108898619231178868,5616271320135179094,63347271537188623,8637743647193768673,10943484332196552975,16086330109356613141,72636060401538535,7923352228163944750,2379555369693347910,2167690614916243214,1225298028666028304,1360104820865765026,1109819718634758192,16072820429265349408,16145688208387150615,1014119229747948082,17573676893438157024,6775477481173455229,3459362691599206367,2369420130746973683,17506862989547797170,16073365518814394221,18149895166839624692,1302118747331377277,2590096598123298289,21178725452086450,17347406145685734879,18444174646617071389,17313330086985801869,2159733364790079629,80503926512803709,1536015412607955679,280631997271040030,16236902027801067806,6772815799877840385,16157781033027100924,17374335445667712497,17717284689026226749,2157752116307825469,16069193471102214391,18360913096440940210,16501718097383907308,16213238415943589634,10227707808231321861,15027931421675028656,1]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7 : List (List Nat) := (s8_d_7_0 ++ (s8_d_7_1 ++ (s8_d_7_2 ++ (s8_d_7_3 ++ (s8_d_7_4 ++ (s8_d_7_5 ++ (s8_d_7_6 ++ (s8_d_7_7 ++ (s8_d_7_8 ++ (s8_d_7_9 ++ (s8_d_7_10 ++ s8_d_7_11)))))))))))
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := (LevelN_append s8_l_7_0 (LevelN_append s8_l_7_1 (LevelN_append s8_l_7_2 (LevelN_append s8_l_7_3 (LevelN_append s8_l_7_4 (LevelN_append s8_l_7_5 (LevelN_append s8_l_7_6 (LevelN_append s8_l_7_7 (LevelN_append s8_l_7_8 (LevelN_append s8_l_7_9 (LevelN_append s8_l_7_10 s8_l_7_11)))))))))))
def s8_x_7 := toC16 s8_d_7
theorem s8_n_7 : 555 = s8_d_7.length := by decide +kernel
def s8_d_8 : List (List Nat) := [[w29,w2,w4,w3,w0,w1],[w5,w2,w4,w3,w0,w1],[w18,w2,w4,w3,w0,w1],[w34,w2,w4,w3,w0,w1],[w11,w2,w4,w3,w0,w1],[w28,w2,w4,w3,w0,w1],[w15,w2,w4,w3,w0,w1],[w38,w2,w4,w3,w0,w1],[w53,w2,w4,w3,w0,w1],[w46,w2,w4,w3,w0,w1],[w7,w2,w4,w3,w0,w1],[w252,w2,w4,w3,w0,w1],[w90,w2,w4,w3,w0,w1],[w33,w2,w4,w3,w0,w1],[w139,w2,w4,w3,w0,w1],[w8,w2,w4,w3,w0,w1],[w10,w2,w4,w3,w0,w1],[w14,w2,w4,w3,w0,w1],[w56,w2,w4,w3,w0,w1],[w9,w2,w4,w3,w0,w1],[w2,w24,w4,w3,w0,w1],[w2,w12,w4,w3,w0,w1],[w2,w62,w4,w3,w0,w1],[w2,w4,w547,w3,w0,w1],[w2,w4,w43,w3,w0,w1],[w2,w4,w6,w3,w0,w1],[w2,w4,w3,w115,w0,w1],[w2,w4,w3,w0,w51,w1],[w2,w4,w3,w0,w23,w1],[w2,w4,w3,w0,w1,w35],[w2,w4,w3,w0,w1,w48],[w2,w4,w3,w0,w1,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 555) (nx := s8_x_7) (decHints s8_P 2121 [14938682321914429376,723406911921057887,2390831397183029983,1006397218605804779,6985139040773599395,17294842349199883264,17392623170217691929,1099709405064118306,3419577464102362885,11321479675934023162,6980331187104661727,16115583678689549559,207053425410634514,17739491439582056030,6128822621171670901,10589950452227094575,4276835993362718943,17752999331931747598,17562736119150648448,17667405503122062169,17627021838584331093,18204076390084427881,15933155329081302821,3310416198991816432,12253453318014065729,981553848988404495,11225767494202296847,8578791247440801566,11170439260818839280,8133230107499327278,12645281719659774206,4571527653164125683,13959502957283060466,2260557225679721752,4111207711262806239,2248405622062051807,1472627797498257659,17775458204813951985,4562418624120680953,5696513252149648913,10444242216251879709,8017531102899018655,7574488169084553971,12636732077680730335,17699391989154791255,16667573724544666502,2512735909155835376,1007701168479715787,13212169290256349003,15936847039007931512,15488918017262188095,10880537867464969099,8058080966834647327,10057655828175624956,8068756939199789583,17398468679530319354,1963315241000491293,18207865362632874522,17430323706838511921,9222261466030113069,17408370588351590677,4752108187343618010,1355984869485645393,17388944743900544814,11592108790352240407,5859662441228398960,16077458564719648241,18397154097599348432,14119101144624918848,13770241505889410971,18004405520977428977,9159787825126379987,11173045167581404955,17426662328166825883,12186160532456272023,17725902016902803952,8002322527794762797,11567478107052949983,16080368066799464608,139857543840075058,3317586187860705983,17356870824724000991,14919846019528123380,13780462350875166367,1941244089929242867,17677089117264011093,16275821164424683037,16275821166262703382,16100774457690762839,17501393182271676064,3320893651204256029,2157530370521960927,2158721160708878673,8155444231081447720,17450873860413846865,1290758366634571089,17838637116381008351,16223357439625928473,11176385731571560016,8453817311391445278,6132264768181761361,3311642766849786335,1270566148315107587,2157578392853647189,11511796560297009074,5643258019317947890,17437144005868409471,1044585669886834445,11737820378726467413,10461287233869444432,6472199674686993744,6778727534181867550,2158033591306497616,8112986202393542931,3312239587601379495,3312239656320856225,6120484147429863443,12175215574120296672,431235013243958528,16196053405766022645,373358965491441139,16102349674329005941,16102343055179713298,4746640839578944050,2193310321843037954,2157762668910625247,2440683876675346260,16839052525209509636,5973744328248516357,700888566613274960,17803171189088973031,17829807197277677853,5652264905066621725,8138292466064470239,8070947640132509200,8205408232180413758,2159318410804534782,2159318590069108984,1099405480375054521,12744956532823224807,17294194064382390275,17545836260366606209,2157414871316058653,17295038487242993717,1031346267619262665,16696921755081371879,9664161102520720881,18307941206630949343,7052362267223865869,12042057376441179633,7052576533873177311,2160709533634025299,16581675767783995350,8205547654655708663,2161518774244663152,3971597017302938903,16092612573810477045,12644803009692695665,2159400221510793151,139857084407734135,10326883816603508650,5196581605801324630,8794966103840621023,468901080229415023,16128830561086419679,6120397326027455585,16069634143721417328,10308191505193305520,18195069882703407547,11893440925189902167,9358198954660063664,13888512041168866827,5878919286047505627,11626075359050330449,17568286448247763361,5899571571174897949,14947762043933236730,16102396295990291697,3672515033647794577,3321456490578927127,9880318267046072799,2157246271868434417,18316666695552458678,17339034934415782685,1309973337064117277,8134659800507085040,558165367905983991,17600594070190624447,8072209602845732964,1121923458549785055,12630941024259117552,346505795626642429,17318301336814936287,1287773407644968477,10309046439500783097,17426395848061872570,5899497807242328349,2512753295279368721,11177359444748746517,3887126765912109535,16074773043542695409,17423052518548446129,16839481403504779685,16074456335864946448,2265625035783666017,17371353390946055959,1272299859442872605,17404996121970164191,2674571628479711773,13969910747467039217,3817292766948465580,16117290099219043665,17427790578569714226,13969973788228565789,2157589388036677405,1639837128334024684,5696474893952028783,16100391690765213168,4540914712032117873,2157459490290478600,2157226549124833451,3598501644042624828,14636124092032220095,16531885154342139136,2158642351256182256,17296023649659646061,6291611120559915030,6127395644393711422,15050841980628063498,765423966903817485,6701846756342111765,2158774391644741393,16840950837283780574,16090501216691412753,5871833224622165985,7862710872543600113,16073885513476584945,6853408666563771617,17994618387906436607,17374638808856502625,2157228696312794888,2157347504754028648,4541196188847374520,4980400705624804873,4818666822660988400,16090223482100788723,12817133834568857345,17428767958946656269,17428786650497771513,17337494002914543099,16136148953528782365,17708021724776102434,17431669030883639112,17338901419381096459,463689329078669085,505475448407814623,1360267339039883487,923483205229731630,2157233433662725653,135566339374883022,4544386071064539615,18015207669441263347,13763914275714215981,11664145436144270963,1287749028271296008,2158581168637484541,5790817643856263090,13488894346165442416,17428649202953362928,8485027378159019781,17829941071664102640,1281307018760603917,5906174192928571871,17627616096773116383,17667081829599773229,8006822762835467293,1290828433923382865,17718270969143975599,16668342349848470061,1130930440716819963,9187956740511987952,6980424588597534199,16093455286578050829,62801836645486561,4624624178680565551,16105767203830898288,16077410870127691664,14347893854640734209,8367108791759492369,3312062252717321713,16869909593842605939,5899529824614620661,2216297759725932824,2167609921085957390,5777539008927887839,17409607870791560693,5878589285219808045,8205379710054686494,15212584573444431355,10511265319600685535,17820677883584036088,12817091836030976813,12406429830454386161,9870378287874265567,2158666309091181023,18171940031526199250,16072817044845695773,5922761159602036530,17428836927546716639,8083389597426126764,18015207381762322346,17600033241771782189,16209176257348407064,4454255]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
def s8_x_8 := toC16 s8_d_8
theorem s8_n_8 : 32 = s8_d_8.length := rfl
def s8_d_9 : List (List Nat) := [[w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_9 : LevelN true s8_T 9 s8_d_9 := levelStep_fast (nl := 32) (nx := s8_x_8) (decHints s8_P 40 [13383800682152259743,18358011350849800889,17652344385111386921,8944980155994054525,15690065680570265372,3216429925623581112,3983]) s8_cfg s8_l_8 s8_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 10 := lowSearch s8_B s8_l_9 (by decide +kernel)

def stop_T : Nat := 1233723514873159680
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,12,13),(1,40,42),(2,9,13),(3,5,13),(4,0,16),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,10,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,10,[0,2,3,4,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[13,15,16,17,18,19,24,25,26,27,40,44,48,49,50,51,52,56,60],[0,1,2,3,4,5,6,7,8,9,10,11,12,14,20,21,22,23,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,45,46,47,53,54,55,57,58,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 35184372088831 19 45 (ofL [35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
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
def stop_d_10 : List (List Nat) := [[w2,w4,w3,w0,w1,w938]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := stop_x_9) (decHints stop_P 1 [12286]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1233723514873159680
def wit : Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [16, 17]⟩], 18⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 20) (p2 := 52) (p3 := 53) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130924__k13

theorem PEqualNP.Outside.V_meta_130924__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1233723514873159680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1233723514873159680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130924__k13.upper, PEqualNP.Outside.V_meta_130924__k13.lower⟩
