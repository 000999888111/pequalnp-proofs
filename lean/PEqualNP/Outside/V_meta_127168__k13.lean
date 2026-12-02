import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127168__k13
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

def WT : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xecececececececec,0x4c4c4c4c4c4c4c4c,0xc8c8c8c8c8c8c8c8,0x3232323232323232,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xeaeaeaeaeaeaeaea,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0x5454545454545454,0xc0c0c0c0c0c0c0c,0x3030303030303030,0x2222222222222222,0x4444444444444444,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xcececececececece,0xc4c4c4c4c4c4c4c4,0xdcdcdcdcdcdcdcdc,0x8c8c8c8c8c8c8c8c,0xaeaeaeaeaeaeaeae,0xa2a2a2a2a2a2a2a2,0xbabababababababa,0x8a8a8a8a8a8a8a8a,0xf000f000f000f0,0xcc44cc44cc44cc44,0xaa22aa22aa22aa22,0x50f050f050f050f0,0xff00ff00ff00ff00,0xaa00aa00aa00aa00,0xaa00aa00aa00aa,0x30f030f030f030f0,0xcc00cc00cc00cc00,0xcc00cc00cc00cc,0xd000d000d000d00,0xccfcccfcccfcccfc,0x2f022f022f022f02,0x3100310031003100,0xf0fcf0fcf0fcf0fc,0x3b023b023b023b02,0x3f003f003f003f00,0xfefcfefcfefcfefc,0xd4fcd4fcd4fcd4fc,0x3d003d003d003d00,0x2b002b002b002b00,0x3300330033003300,0xf2fcf2fcf2fcf2fc,0xb020b020b020b02,0xf000f000f000f00,0xcefccefccefccefc,0x2302230223022302,0xcecccecccecccecc,0xff02ff02ff02ff02],[0xfff0fff0fff0fff0,0xf2f0f2f0f2f0f2f0,0xfd00fd00fd00fd00,0x202020202020202,0xd0f0d0f0d0f0d0f0,0xdd00dd00dd00dd00,0x88aa88aa88aa88aa,0xeecceecceecceecc,0x2200220022002200,0xf000f000f000f000,0x2f222f222f222f22,0xa0aaa0aaa0aaa0aa,0xffccffccffccffcc,0xc4ccc4ccc4ccc4cc,0xf500f500f500f500,0xfaf0faf0faf0faf0,0xa000a000a000a00,0x3b0a3b0a3b0a3b0a,0x54fc54fc54fc54fc,0x5656565656565656,0xab00ab00ab00ab00,0xbbaabbaabbaabbaa,0x99aa99aa99aa99aa,0xb0a0b0a0b0a0b0a,0xafaaafaaafaaafaa,0xa5aaa5aaa5aaa5aa,0x2322232223222322,0xe000e000e000e00,0xf100f100f100f100,0xe0e0e0e0e0e0e0e,0xfef0fef0fef0fef0,0xee00ee00ee00ee00,0xcfcccfcccfcccfcc,0xe0eee0eee0eee0ee,0xf200f200f200f200,0x200020002000200,0xfdf0fdf0fdf0fdf0,0xfc00fc00fc00fc00,0x300030003000300,0xf3f0f3f0f3f0f3f0,0x2022202220222022,0x3200320032003200,0xcd00cd00cd00cd00,0xc8fac8fac8fac8fa,0xfa00fa00fa00fa00,0xfeccfeccfeccfecc,0xce00ce00ce00ce00,0xfdccfdccfdccfdcc,0x80a080a080a080a,0xe0c0e0c0e0c0e0c,0x3230323032303230,0xa800a800a800a800,0xddccddccddccddcc,0xfdfcfdfcfdfcfdfc,0xd0c0d0c0d0c0d0c,0xf5f0f5f0f5f0f5f0,0x3130313031303130,0xa8fca8fca8fca8fc,0x5500550055005500,0xfefefefefefefefe,0x5700570057005700,0x2aa02aa02aa02aa,0xa8aaa8aaa8aaa8aa,0x1100110011001100],[0xf8faf8faf8faf8fa,0xa2a0a2a0a2a0a2a0,0x500050005000500,0xeceeeceeeceeecee,0x8a888a888a888a88,0x300ff000300ff00,0xd5d50000d5d50000,0x7474fcfc7474fcfc,0xf5f50000f5f50000,0xd4d4fcfcd4d4fcfc,0xffff0000ffff0000,0xa0aaaaa0a0aaaaa,0x8b8b00008b8b0000,0x8282aaaa8282aaaa,0x3100fd003100fd00,0x2f2f00002f2f0000,0xcccc0000cccc0000,0x3300ff003300ff00,0xffff0202ffff0202,0x2f2f02022f2f0202,0x5c5cfcfc5c5cfcfc,0xdddd0000dddd0000,0x5500ff005500ff00,0xf4f4fcfcf4f4fcfc,0xf4f0fcf0f4f0fcf0,0xc0cfcfc0c0cfcfc,0xf00ff000f00ff00,0xfcf0fcf0fcf0fcf0,0x2222aaaa2222aaaa,0xa3a30000a3a30000,0x3b3b00003b3b0000,0xf0f00000f0f00000,0xd00fd000d00fd00,0x3b3b02023b3b0202,0xdcdcfcfcdcdcfcfc,0xdcccfcccdcccfccc,0x3030fcfc3030fcfc,0xfcccfcccfcccfccc,0x7e7efcfc7e7efcfc,0xa2a2aaaaa2a2aaaa,0xd080f000d080f00,0x8888aa008888aa00,0xf0f00000f0f0000,0xdd88ff00dd88ff00,0x3f3f00003f3f0000,0xfefefcfcfefefcfc,0xffaaff00ffaaff00,0x8080aaaa8080aaaa,0x8888aaaa8888aaaa,0xf6f6fcfcf6f6fcfc,0xdd00ff00dd00ff00,0x3322330033223300,0xaaaaaa00aaaaaa00,0xf2f2f0f0f2f2f0f0,0xffaa0000ffaa0000,0xff22ff00ff22ff00,0xbbbb0000bbbb0000,0xd4d0fcf0d4d0fcf0,0x8a8aaaaa8a8aaaaa,0xcfcf0000cfcf0000,0x8888aa888888aa88,0xd4c4fcccd4c4fccc,0xddcc0000ddcc0000,0x3333000033330000],[0xaaaa0000aaaa0000,0x7777545477775454,0xb0b0a8a8b0b0a8a8,0xbb00aa00bb00aa00,0x5500aa005500aa00,0xb0b03030b0b03030,0x4f4f8a8a4f4f8a8a,0x3333222233332222,0x3120330031203300,0xa0a0aa00a0a0aa00,0xf5a0ff00f5a0ff00,0xa0a0aaaaa0a0aaaa,0xdedefcfcdedefcfc,0xf500ff00f500ff00,0xf0a0f000f0a0f00,0xcececccccececccc,0xff0aff00ff0aff00,0xafaf0000afaf0000,0xf3f30000f3f30000,0xa0a0aaa0a0a0aaa0,0xf5f00000f5f00000,0x5f5f54545f5f5454,0x8c8ca8a88c8ca8a8,0xaf00aa00af00aa00,0x8c8c0c0c8c8c0c0c,0x7373a2a27373a2a2,0xf0f0a0a0f0f0a0a,0xd0c0f0c0d0c0f0c,0x3130333031303330,0xd4c0fcc0d4c0fcc0,0x8080aa808080aa80,0xd5c00000d5c00000,0xc3c30000c3c30000,0xddccff00ddccff00,0xf5f0ff00f5f0ff00,0xd0c0f000d0c0f00,0x3130330031303300,0x5454fcfc5454fcfc,0xd500ff00d500ff00,0xff2aff00ff2aff00,0x7e7e54547e7e5454,0xbf00aa00bf00aa00,0xbcbca8a8bcbca8a8,0x7f7f54547f7f5454,0xabab0000abab0000,0xff000000ff000000,0xff000000ff00,0x3f3f0c0c3f3f0c0c,0x3f3f30303f3f3030,0xfcfc0000fcfc0000,0x8080a8a88080a8a8,0xfdfd0000fdfd0000,0xbebeaaaabebeaaaa,0xc0c0fcfcc0c0fcfc,0xc300ff00c300ff00,0xff3cff00ff3cff00,0xfefe0000fefe0000,0x100ff000100ff00,0x100fd000100fd00,0x2a2aaaaa2a2aaaaa,0xfffcff00fffcff00,0x8280aa808280aa80,0xc3c00000c3c00000,0x700ff000700ff00],[0xf8f8f8f8f8f8f8f8,0x5700ff005700ff00,0x700af000700af00,0xf7f7f0f0f7f7f0f0,0x7777000077770000,0x1300ff001300ff00,0xaaaa0000aaaa,0x3100ff003100ff00,0x7700ff007700ff00,0x8888000088880000,0x8080808080808080,0x300ab000300ab00,0xfcfc0000fcfc,0x7474747474747474,0x202aaaa0202aaaa,0xfefeaaaafefeaaaa,0x200aa000200aa00,0x100550001005500,0xb0b08080b0b0808,0xc0c0f0f0c0c0f0f0,0xf3f3f0f0f3f3f0f0,0x3b00bb003b00bb00,0xfcfcf0f0fcfcf0f0,0x6666666666666666,0x1100ff001100ff00,0xf1f10000f1f10000,0xeeee0000eeee,0x3e3e30303e3e3030,0xffeeff00ffeeff00,0xd0d0f0f0d0d0f0f0,0x1e1ef0f01e1ef0f0,0xf1e0ff00f1e0ff00,0xe0e00000e0e0000,0xeeee0000eeee0000,0xd0c0f0c0d0c0f0c0,0xf1f0ff00f1f0ff00,0xcfcfcccccfcfcccc,0xf1f1f0f0f1f1f0f0,0xffff2222ffff2222,0xf2f20000f2f20000,0xffff2020ffff2020,0xf2f22020f2f22020,0x2d2d20202d2d2020,0xdfdf0202dfdf0202,0xfdfd2020fdfd2020,0xf2f20202f2f20202,0xd00ff000d00ff00,0xffff0a0affff0a0a,0x3b3b0a0a3b3b0a0a,0xd00af000d00af00,0xf2f23030f2f23030,0x3333f0f03333f0f0,0xccccf0f0ccccf0f0,0xfffff000fffff000,0xf2f2f000f2f2f000,0xd0df0f00d0df0f0,0xccccfcfcccccfcfc,0xd0d00000d0d0000,0xfff2ff00fff2ff00,0xf2f22222f2f22222,0x2f2f22222f2f2222,0xd0d00000d0d00000,0xf0f02020f0f02020,0xcece0202cece0202],[0xcece0000cece0000,0xfd000000fd000000,0xfd000000fd00,0xaaaaa800aaaaa800,0xffccff00ffccff00,0xf0f03030f0f03030,0xfff0ff00fff0ff00,0xcccc0c0ccccc0c0c,0xcccccc00cccccc00,0xf0f0f000f0f0f000,0xffa8ff00ffa8ff00,0xaaa8aa00aaa8aa00,0x5702ff025702ff02,0xd0d02020d0d02020,0xeeee2222eeee2222,0xdddd2222dddd2222,0xd0d02020d0d0202,0xe0e0c0c0e0e0c0c,0x2e2e0c0c2e2e0c0c,0xee00cc00ee00cc00,0xee22cc00ee22cc00,0xfff00000fff0000,0x2fff00002fff0000,0xa8a0aaa0a8a0aaa0,0xfdf00000fdf00000,0xfdf0ff00fdf0ff00,0x2222000022220000,0xf4f46464f4f46464,0xbb00bb00bb00bb00,0xf0f02020f0f0202,0x8c8c88888c8c8888,0x4f4f46464f4f4646,0xcc00ff00cc00ff00,0x5f00ff005f00ff00,0xa0a00000a0a00000,0xdd000000dd000000,0xeeeecccceeeecccc,0x4444cccc4444cccc,0x5050f0f05050f0f0,0x4400cc004400cc00,0x1100330011003300,0x2200ff002200ff00,0xf0f05050f0f05050,0xf00af000f00af00,0xfcfc0c0cfcfc0c0c,0xf0f000f0f0f000f0,0xaaaa00aaaaaa00aa,0xddddff00ddddff00,0xd0d03030d0d03030,0x2d2df0f02d2df0f0,0xececfcfcececfcfc,0xfcfcccccfcfccccc,0xc0ccccc0c0ccccc,0xc00cc000c00cc00,0x300330003003300,0xd0d0f000d0d0f000,0x2c2c20202c2c2020,0xd100ff00d100ff00,0x2300af002300af00,0x2020222220202222,0xafafaaaaafafaaaa,0xcece2222cece2222,0xf0f00000f0f0,0x3333303033333030],[0xb00bb000b00bb00,0x6666f6f66666f6f6,0x2222f2f22222f2f2,0x33ff000033ff0000,0xffff0f00ffff0f00,0xb0bf0f00b0bf0f0,0xf4f40000f4f40000,0xb0b00000b0b0000,0xb00ff000b00ff00,0xb0bf4f40b0bf4f4,0x4b4bf0f04b4bf0f0,0x4f4ff0f04f4ff0f0,0xb0b00000b0b00000,0xa00aa000a00aa00,0xf5005500f5005500,0xfafaaaaafafaaaaa,0x500550005005500,0xffb0ff00ffb0ff00,0x4f00ff004f00ff00,0xbabaaaaababaaaaa,0x4500550045005500,0xaaaaa0a0aaaaa0a0,0xf4f44444f4f44444,0xb0bb0b00b0bb0b0,0x4f4ff4f44f4ff4f4,0x4f4f44444f4f4444,0x1300bb001300bb00,0xdfdfccccdfdfcccc,0x5f5f00005f5f0000,0x5c5c5c5c5c5c5c5c,0x2f00af002f00af00,0x5a5a5a5a5a5a5a5a,0x2323202023232020,0xc0c0ccccc0c0cccc,0x500ff000500ff00,0xcdcd0000cdcd0000,0xfafa0000fafa,0x3e3e0c0c3e3e0c0c,0xcdcdcccccdcdcccc,0xcdccff00cdccff00,0xfafa0000fafa0000,0x3636cccc3636cccc,0xcdc8ff00cdc8ff00,0x3232000032320000,0xfffaff00fffaff00,0xc4c4ccccc4c4cccc,0xc4c0ccc0c4c0ccc0,0xffff0808ffff0808,0xcece0808cece0808,0x3939080839390808,0xf7f70202f7f70202,0xfdfd0808fdfd0808,0x3100bb003100bb00,0xcece0c0ccece0c0c,0xcececc00cececc00,0xffffcc00ffffcc00,0x3131cccc3131cccc,0xf0fcccc0f0fcccc,0xf0f0ccccf0f0cccc,0xf0f0fcfcf0f0fcfc,0x3131000031310000,0xffceff00ffceff00,0xcece0a0acece0a0a,0xc4c40000c4c40000],[0xcccc0808cccc0808,0xc4c40808c4c40808,0xfafa0a0afafa0a0a,0xf5f50a0af5f50a0a,0x3131020231310202,0x3232303032323030,0x3a3a30303a3a3030,0xfa00f000fa00f000,0xfa0af000fa0af000,0x3bff00003bff0000,0xa888aa88a888aa88,0xfdcc0000fdcc0000,0xfdccff00fdccff00,0xa0a00000a0a0000,0xdcdc5858dcdc5858,0xaf00af00af00af00,0x3333020233330202,0xb0b0a0a0b0b0a0a0,0x7373525273735252,0xf000ff00f000ff00,0xf5000000f5000000,0xfafaf0f0fafaf0f0,0x5000f0005000f000,0x5000f0005000f00,0xa00ff000a00ff00,0x3300bb003300bb00,0xcccc4444cccc4444,0xfcfc3030fcfc3030,0xcccc00cccccc00cc,0x3939cccc3939cccc,0xf8f8fcfcf8f8fcfc,0x3030f0f03030f0f0,0x3000f0003000f000,0x3000f0003000f00,0xf5f5ff00f5f5ff00,0xc4c40c0cc4c40c0c,0xc4c4cc00c4c4cc00,0x3838080838380808,0xc500ff00c500ff00,0xf0f0c0c0f0f0c0c,0xf2f20a0af2f20a0a,0x5a5adede5a5adede,0xa0acece0a0acece,0xffff3300ffff3300,0xcccc0000cccc,0x8080a0a08080a0a,0xbbbbaaaabbbbaaaa,0x2323cccc2323cccc,0xdcdc0000dcdc0000,0x2323000023230000,0x2300ff002300ff00,0x2323dcdc2323dcdc,0x6363cccc6363cccc,0x7373cccc7373cccc,0x8c8c00008c8c0000,0x2200aa002200aa00,0xdd005500dd005500,0xeeeeaaaaeeeeaaaa,0x1100550011005500,0xff8cff00ff8cff00,0x7300ff007300ff00,0xaeaeaaaaaeaeaaaa,0x5100550051005500,0xaaaa8888aaaa8888],[0xdcdc5050dcdc5050,0x23238c8c23238c8c,0x7373dcdc7373dcdc,0x7373505073735050,0x5858f0f05858f0f0,0x7700aa007700aa00,0x5555aaaa5555aaaa,0x5555f0f05555f0f0,0x6666cccc6666cccc,0x9090303090903030,0x8e8e0c0c8e8e0c0c,0x7070f0f07070f0f0,0x8080000080800000,0x7676fcfc7676fcfc,0x6464cccc6464cccc,0x7272f0f07272f0f0,0xff88ff00ff88ff00,0xfd88ff00fd88ff00,0xd8d8f0f0d8d8f0f0,0x808000008080000,0xd080f000d080f000,0xdd880000dd880000,0x9988330099883300,0x7777f0f07777f0f0,0x4e4ecccc4e4ecccc,0x5e5efcfc5e5efcfc,0xe4e4cccce4e4cccc,0x6622cc006622cc00,0x2a2a00002a2a0000,0x3e3e3c3c3e3e3c3c,0xc0c00000c0c00000,0xfe00fc00fe00fc00,0xaeae0c0caeae0c0c,0x7722ff007722ff00,0xffa0ff00ffa0ff00,0xb2b23030b2b23030,0xffa2ff00ffa2ff00,0x5d00ff005d00ff00,0xcc88cc00cc88cc00,0xf2a2f000f2a2f000,0xff00aa00ff00aa00,0xa8a8aaaaa8a8aaaa,0xfda8ff00fda8ff00,0x5702ff005702ff00,0x4040c0c04040c0c,0xbb003300bb003300,0xfda0ff00fda0ff00,0x8800aa008800aa00,0x2020000020200000,0x8a8a00008a8a0000,0xddccffccddccffcc,0xa0a0a8a8a0a0a8a8,0xffff5454ffff5454,0xf4f4a8a8f4f4a8a8,0x5555000055550000,0xaa000000aa00,0x5500000055000000,0xffffaaaaffffaaaa,0xbbbb3030bbbb3030,0x4f4fcccc4f4fcccc,0x5f00aa005f00aa00,0x5555cccc5555cccc,0x5a5af0f05a5af0f0,0x4c4ccccc4c4ccccc],[0x84840c0c84840c0c,0xc480cc00c480cc00,0xf5a00000f5a00000,0xa5a00f00a5a00f00,0x5f5fcccc5f5fcccc,0x5a0af0005a0af000,0xbaba3030baba3030,0x5f0aff005f0aff00,0xff8aff00ff8aff00,0x7500ff007500ff00,0xce8acc00ce8acc00,0xf0a0f000f0a0f000,0x1010303010103030,0xaf000f00af000f00,0xa000aa00a000aa00,0xa2a20000a2a20000,0xf5f0fff0f5f0fff0,0x8888a8a88888a8a8,0xdcdca8a8dcdca8a8,0xafaf0c0cafaf0c0c,0x7373f0f07373f0f0,0xeeaacc00eeaacc00,0xfaaaf000faaaf000,0x1100aa001100aa00,0x500aa000500aa00,0xa0a0a8a0a0a0a8a0,0x5450545054505450,0x99cc33cc99cc33cc,0x7430fc307430fc30,0xd1c0f3c0d1c0f3c0,0xa8a8aaa8a8a8aaa8,0xfdfc0000fdfc0000,0x5544554455445544,0xffcc0000ffcc,0xffffff00ffffff00,0x100030001000300,0x8888a8888888a888,0x5444544454445444,0xa5f00ff0a5f00ff0,0x5c0cfc0c5c0cfc0c,0xc5c0cfc0c5c0cfc0,0x5550555055505550,0xfff00000fff0,0xd5c0ffc0d5c0ffc0,0x5400fc005400fc00,0x3c3c3c3c3c3c3c3c,0xfdfcff00fdfcff00,0xd0c0f000d0c0f000,0xc4c0cc00c4c0cc00,0x2828000028280000,0xbfbfaaaabfbfaaaa,0xa8a80000a8a80000,0x14143c3c14143c3c,0xab000300ab000300,0xffffc0c0ffffc0c0,0x8282000082820000,0x7777fcfc7777fcfc,0x5f5ffcfc5f5ffcfc,0x5d5daaaa5d5daaaa,0x5151aaaa5151aaaa,0xfb00aa00fb00aa00,0x7575aaaa7575aaaa,0x4545aaaa4545aaaa,0xef00aa00ef00aa00],[0xbbaaaa00bbaaaa00,0x8800880088008800,0xf300f000f300f000,0xafaaaa00afaaaa00,0xa000a000a000a000,0xcf00cc00cf00cc00,0x3c3c28283c3c2828,0x3f3f2a2a3f3f2a2a,0xc3c3c2c2c3c3c2c2,0x300aa000300aa00,0x303aaaa0303aaaa,0xf000f500f000f500,0xf000a000f000a000,0xcc00dd00cc00dd00,0xcc008800cc008800,0xc0c0d0d0c0c0d0d0,0xc3c3d2d2c3c3d2d2,0xc0c0c4c4c0c0c4c4,0xc3c3c6c6c3c3c6c6,0x3c3c14143c3c1414,0xfcfc5454fcfc5454,0x3c3cbebe3c3cbebe,0x8282828282828282,0x3333aaaa3333aaaa,0xf0faaaa0f0faaaa,0xddddccccddddcccc,0x3131fcfc3131fcfc,0xfd00fc00fd00fc00,0xd0dfcfc0d0dfcfc,0xf5f5f0f0f5f5f0f0,0xa0a0f0f0a0a0f0f0,0x8888cccc8888cccc,0xffff2a2affff2a2a,0xd5d52a2ad5d52a2a,0xfcfc2828fcfc2828,0xd4d40000d4d40000,0x2828fcfc2828fcfc,0x2828282828282828,0xd4d4d4d4d4d4d4d4,0xd7d70000d7d70000,0x2b2b00002b2b0000,0x2a2afefe2a2afefe,0x2a2a02022a2a0202,0x9595aaaa9595aaaa,0x1515000015150000,0x7c7c54547c7c5454,0x3c3c00003c3c0000,0x3e3e00003e3e0000,0x3d3d00003d3d0000,0xaaaa0202aaaa0202,0xc1c10000c1c10000,0xfefe0202fefe0202,0xc2c20000c2c20000,0x7d7d00007d7d0000,0x2828aaaa2828aaaa,0xc2c2eaeac2c2eaea,0xc3c0ffc0c3c0ffc0,0xaaaaa8a8aaaaa8a8,0x5555545455555454,0x5500fd005500fd00,0x5754ff545754ff54,0x303cccc0303cccc,0x303f0f00303f0f0,0x300fc000300fc00],[0x303fcfc0303fcfc,0x3030fc303030fc30,0xc0cfc0c0c0cfc0c,0x5656aaaa5656aaaa,0x5754ff005754ff00,0x3232222232322222,0xe0e0a0a0e0e0a0a,0xfdfc5500fdfc5500,0xfcfcff00fcfcff00,0xfdff0000fdff0000,0xabaa0000abaa0000,0xcdccddcccdccddcc,0xf1f0f5f0f1f0f5f0,0xcfcccccccfcccccc,0xf3f0f0f0f3f0f0f0,0xb0b0a0a0b0b0a0a,0x5959aaaa5959aaaa,0x2323222223232222,0x6565aaaa6565aaaa,0xd2d25a5ad2d25a5a,0xf2f2fafaf2f2fafa,0x2300aa002300aa00,0x8a8a88888a8a8888,0x5a5ad2d25a5ad2d2,0x3333cccc3333cccc,0xf2f2fcfcf2f2fcfc,0xd0d0fcfcd0d0fcfc,0xb0b0ececb0b0ecec,0x3b3b08083b3b0808,0xb0b02020b0b0202,0x22aa00aa22aa00aa,0x22aa22aa22aa22aa,0xa2a2a0a0a2a2a0a0,0xb00aa000b00aa00,0xc6c66666c6c66666,0xceceeeeececeeeee,0x6666c6c66666c6c6,0xf0ff0f00f0ff0f0,0xcecefcfccecefcfc,0xc4c4fcfcc4c4fcfc,0x8c8cf8f88c8cf8f8,0x2f2f20202f2f2020,0x2323020223230202,0xaaa00aa0aaa00aa,0xaaa0aaa0aaa0aaa,0xf8f80000f8f80000,0xf8f85050f8f85050,0xecec0000ecec0000,0x8b8b88888b8b8888,0xbbbb8888bbbb8888,0xc4c44444c4c44444,0xe0eeeee0e0eeeee,0x202eeee0202eeee,0x2020eeee2020eeee,0xfefe3030fefe3030,0xe0e0eeeee0e0eeee,0xe0e0e0e0e0e0e0e0,0xf1f1c0c0f1f1c0c0,0xffffccccffffcccc,0xf1ff0000f1ff0000,0xf1000000f1000000,0xeff00000eff0000,0xf100ff00f100ff00,0xe00ff000e00ff00],[0xe0eff0e0e0eff0e,0x1f00ff001f00ff00,0xe0e00000e0e00000,0xfefef0f0fefef0f0,0xfe00f000fe00f000,0x1010f0f01010f0f0,0xee000000ee000000,0xfffff0f0fffff0f0,0x1000f0001000f000,0xf1f0fff0f1f0fff0,0x1000f0001000f00,0xe0f000f0e0f000f0,0xfeeef000feeef000,0xeee00000eee0000,0x1111000011110000,0xeeeee0e0eeeee0e0,0x2222020222220202,0xeeee0e0eeeee0e0e,0xe000ee00e000ee00,0xd2d2d2d2d2d2d2d2,0x2020202020202020,0xecec2020ecec2020,0xd0d0f2f2d0d0f2f2,0xcccceeeecccceeee,0xf2f2d0d0f2f2d0d0,0xf2f25050f2f25050,0xc2c2c2c2c2c2c2c2,0xffff3030ffff3030,0xf2f2c0c0f2f2c0c0,0x2f202f202f202f2,0xff00f000ff00f000,0xaaaa0a0aaaaa0a0a,0xf2000000f2000000,0xdff00000dff0000,0xf2ff0000f2ff0000,0xccccfefeccccfefe,0xf200ff00f200ff00,0xccccffccccccffcc,0xf2f200f2f2f200f2,0xff22ff22ff22ff22,0x2ff000002ff0000,0xfffffd00fffffd00,0xfd00ff00fd00ff00,0x200ff000200ff00,0xff000000ff0000,0xfffdff00fffdff00,0xfd000000fd0000,0x202ff020202ff02,0xfdfdf0f0fdfdf0f0,0xdcdcd0d0dcdcd0d0,0xf3f3d0d0f3f3d0d0,0xf200f000f200f000,0xf200f000f200f0,0xf2f0f0f0f2f0f0f0,0xd000f000d000f000,0xfdf0fff0fdf0fff0,0xd000f000d000f00,0x20f000f020f000f0,0x22ff000022ff0000,0xf222f000f222f000,0xfcfc2020fcfc2020,0x2e2e2e2e2e2e2e2e,0xf3f32222f3f32222,0xf0f0d0d0f0f0d0d0],[0xc0c2e2e0c0c2e2e,0x222200002222,0xd1d10000d1d10000,0xaa000000aa000000,0xfdfd3030fdfd3030,0x2222cccc2222cccc,0xf0f0c0c0f0f0c0c0,0x2f00ff002f00ff00,0xfd00f000fd00f000,0x2020f0f02020f0f0,0xfdddf000fdddf000,0xddd00000ddd0000,0xf0000000f0000000,0xf0ff0000f0ff0000,0xddddf0f0ddddf0f0,0xddddd0d0ddddd0d0,0xc0caeae0c0caeae,0xfc000000fc000000,0x2222fefe2222fefe,0xfc00ff00fc00ff00,0x2e2e00002e2e0000,0x202222202022222,0xe2e2f2f2e2e2f2f2,0xeeeefefeeeeefefe,0xdd00fd00dd00fd00,0x2f0022002f002200,0xd000dd00d000dd00,0xdf00dd00df00dd00,0xf4f40000f4f4,0xfffff4f4fffff4f4,0xfbfbf0f0fbfbf0f0,0x4040f0f04040f0f0,0xecec4444ecec4444,0xa3a3a0a0a3a3a0a0,0xd0d05050d0d05050,0xafafa0a0afafa0a0,0x3232fafa3232fafa,0x202fafa0202fafa,0x808fafa0808fafa,0xc8c8fafac8c8fafa,0xfefe0c0cfefe0c0c,0xcdff0000cdff0000,0xcd000000cd000000,0x32ff000032ff0000,0xcd00ff00cd00ff00,0x3200ff003200ff00,0xcdcdc0c0cdcdc0c0,0x3232ff323232ff32,0x505000005050000,0xfefeccccfefecccc,0xfafac8c8fafac8c8,0xa0a02020a0a0202,0xfafa3232fafa3232,0xc800fa00c800fa00,0x404cccc0404cccc,0x3700ff003700ff00,0xc8c80000c8c80000,0xfe00cc00fe00cc00,0xfefacc00fefacc00,0x32fa000032fa0000,0xfa000000fa000000,0x400cc000400cc00,0xcdccffcccdccffcc,0x100330001003300],[0xc8cc00ccc8cc00cc,0xc6c6c6c6c6c6c6c6,0x808080808080808,0xf8f80808f8f80808,0xc4c4cecec4c4cece,0xcecec4c4cecec4c4,0xf0f0fafaf0f0fafa,0xcece4444cece4444,0xffff0c0cffff0c0c,0x2ce02ce02ce02ce,0xff00cc00ff00cc00,0xaaaa2222aaaa2222,0xce000000ce000000,0x31ff000031ff0000,0xceff0000ceff0000,0xf0f0fefef0f0fefe,0xce00ff00ce00ff00,0xcecec0c0cecec0c0,0xcece00cecece00ce,0xf0f0fff0f0f0fff0,0xff0aff0aff0aff0a,0xfdfdccccfdfdcccc,0xf4f4c4c4f4f4c4c4,0xcfcfc4c4cfcfc4c4,0xce00cc00ce00cc00,0xce00cc00ce00cc,0xcecccccccecccccc,0xc400cc00c400cc00,0xfdccffccfdccffcc,0x8cc00cc08cc00cc,0x3100330031003300,0xaff00000aff0000,0xce0acc00ce0acc00,0xfcfc0808fcfc0808,0x3a3a3a3a3a3a3a3a,0xcfcf0a0acfcf0a0a,0xccccc4c4ccccc4c4,0x30303a3a30303a3a,0xa0a00000a0a,0xc5c50000c5c50000,0xfdfd0c0cfdfd0c0c,0x3b00ff003b00ff00,0xfd00cc00fd00cc00,0x808cccc0808cccc,0xfdf5cc00fdf5cc00,0x31f5000031f50000,0xcc000000cc000000,0xccff0000ccff0000,0xf5f5ccccf5f5cccc,0xccccc0c0ccccc0c0,0xa0af0f00a0af0f0,0xf5f5c4c4f5f5c4c4,0x3030baba3030baba,0xa0afefe0a0afefe,0x3a3a00003a3a0000,0x2020a0a02020a0a,0xfafafefefafafefe,0xf500fd00f500fd00,0x3b000a003b000a00,0xc400f500c400f500,0xf700f500f700f500,0xcacacececacacece,0xdcdc0000dcdc,0xffffdcdcffffdcdc],[0xefefccccefefcccc,0x4040cccc4040cccc,0xf8f8f0f0f8f8f0f0,0xececccccececcccc,0x88cc00cc88cc00cc,0xf100f300f100f300,0xeee0ccc0eee0ccc,0xe0ecccc0e0ecccc,0xaa000000aa0000,0x202000002020000,0x22aa000022aa0000,0x7777cccc7777cccc,0xa0f000f0a0f000f0,0xcd00cf00cd00cf00,0x32fa30f032fa30f0,0x3232f0f03232f0f0,0xaaa00000aaa0000,0x5f5ff0f05f5ff0f0,0xb0f030f0b0f030f0,0x2222aa222222aa22,0x7733000077330000,0x8ccc0ccc8ccc0ccc,0xa0aaa0a0a0aaa0a,0x5f0f00005f0f0000,0xeaeac0c0eaeac0c0,0x303000003030000,0x5500cc005500cc00,0x5500f0005500f000,0xfdfcfffcfdfcfffc,0xf1f0f3f0f1f0f3f0,0xf8fcf0fcf8fcf0fc,0xcdcccfcccdcccfcc,0xecfcccfcecfcccfc,0x15003f0015003f00,0xa8fc00fca8fc00fc,0x5d0cff0c5d0cff0c,0x5100f3005100f300,0x7530ff307530ff30,0x4500cf004500cf00,0xa8000000a8000000,0x808aaaa0808aaaa,0xfbfbaaaafbfbaaaa,0x2020aaaa2020aaaa,0xefefaaaaefefaaaa,0x1111aaaa1111aaaa,0x505aaaa0505aaaa,0xfcfca8a8fcfca8a8,0x303020203030202,0xc0c0eaeac0c0eaea,0x5d5d00005d5d0000,0x5151000051510000,0x7575000075750000,0x4545000045450000,0x3300aa003300aa00,0xf00aa000f00aa00,0xfdfdfcfcfdfdfcfc,0xd0d0c0c0d0d0c0c,0xf200f300f200f300,0xdd00cc00dd00cc00,0xddd0ccc0ddd0ccc,0xd0dcccc0d0dcccc,0xce00cf00ce00cf00,0x3131303031313030,0x31f530f031f530f0],[0xf500f000f500f000,0x3131f0f03131f0f0,0xd5d5c0c0d5d5c0c0,0xa800fc00a800fc00,0xa8a8fcfca8a8fcfc,0xaa00ff00aa00ff00,0x5d5d0c0c5d5d0c0c,0x7575303075753030,0x2a2a00002a2a,0x3e3e3e3e3e3e3e3e,0xffff3c3cffff3c3c,0x3c3c00003c3c,0x3f3f3c3c3f3f3c3c,0xff00fc00ff00fc00,0xc3c3c0c0c3c3c0c0,0xfe00fe00fe00fe00,0x2020a8a82020a8a8,0x808a8a80808a8a8,0x57ff000057ff0000,0xa8ff0000a8ff0000,0xa800ff00a800ff00,0x5757000057570000,0x55ff000055ff0000,0xaaff0000aaff0000,0xa8a800a8a8a800a8,0x3232fefe3232fefe,0xe0efefe0e0efefe,0x202fefe0202fefe,0xfc00fc00fc00fc,0xdcdc5454dcdc5454,0xf4f45454f4f45454,0x8a8a02028a8a0202,0xa2a20202a2a20202,0xfffffcfcfffffcfc,0xfcfc00fcfcfc00fc,0x5454000054540000,0xfd005500fd005500,0xab00ff00ab00ff00,0xa8fc0000a8fc0000,0x3ff000003ff0000,0x2aaaaaa02aaaaaa,0x300000003000000,0xa8aa00aaa8aa00aa,0xabaaffaaabaaffaa,0xfcff0000fcff0000,0xa800aa00a800aa00,0x2aa00aa02aa00aa,0xb3b3a2a2b3b3a2a2,0x8080a2a28080a2a2,0x2a2a08082a2a0808,0x1d1d0c0c1d1d0c0c,0x8f8f8a8a8f8f8a8a,0x80808a8a80808a8a,0x2a2a20202a2a2020,0x3535303035353030,0x2020a0a02020a0a0,0xa8a8a0a0a8a8a0a0,0xa8a88888a8a88888,0xa0a02020a0a02020,0xfafaf2f2fafaf2f2,0x5050d0d05050d0d0,0xaf00ab00af00ab00,0xff33ff00ff33ff00,0x9999aaaa9999aaaa],[0xd1d1f0f0d1d1f0f0,0x2a2a0a0a2a2a0a0a,0xee00ff00ee00ff00,0xf800fa00f800fa00,0x8880aaa08880aaa,0xcf00ff00cf00ff00,0xc3c3f0f0c3c3f0f0,0xa200a000a200a000,0x3f300f003f300f0,0x8aa0aaa08aa0aaa,0x808888808088888,0x8888080888880808,0xeeeececeeeeecece,0x4444c4c44444c4c4,0xbb00ab00bb00ab00,0xff0fff00ff0fff00,0xa5a5aaaaa5a5aaaa,0xc5c5ccccc5c5cccc,0x2a2a22222a2a2222,0xfa00ff00fa00ff00,0xec00ee00ec00ee00,0x20a022aa20a022aa,0xf300ff00f300ff00,0xc3c3ccccc3c3cccc,0x8a0088008a008800,0x3cf00cc03cf00cc,0x20aa22aa20aa22aa,0xf8f80000f8f8,0x707000007070000,0x8080f0f08080f0f0,0xf8f88888f8f88888,0x7777707077777070,0x8888f8f88888f8f8,0x8f8f88888f8f8888,0xffff0e0effff0e0e,0xdfdf0000dfdf0000,0xf2f20000f2f2,0x2200000022000000,0xf0f0f2f2f0f0f2f2,0x2222202022222020,0xbbbbb0b0bbbbb0b0,0x4444f4f44444f4f4,0xecec0000ecec,0x1313000013130000,0x8080cccc8080cccc,0xececa0a0ececa0a0,0x5f5f4c4c5f5f4c4c,0xa0a0ececa0a0ecec,0xb3b3a0a0b3b3a0a0,0xffff3232ffff3232,0xf7f70000f7f70000,0xcece0000cece,0xa0000000a000000,0xcccccececccccece,0xa0a08080a0a0808,0xafaf8c8cafaf8c8c,0x5050dcdc5050dcdc,0xe0e0c0c0e0e0c0c0,0xc8c8c0c0c8c8c0c0,0xf3f3a2a2f3f3a2a2,0xcfcf8a8acfcf8a8a,0xf3f3f2f2f3f3f2f2,0x3030202030302020,0xcfcfcececfcfcece],[0xc0c08080c0c0808,0xc0c0e0e0c0c0e0e0,0xfcfcfefefcfcfefe,0xc0c0e0e0c0c0e0e,0xc0c0c8c8c0c0c8c8,0x3030323230303232,0xd0d0c0c0d0d0c0c0,0x2200330022003300,0xc4c4c0c0c4c4c0c0,0xa000f000a000f00,0xa8a80000a8a8,0xa2a20000a2a2,0x8a8a00008a8a,0xa0a08080a0a08080,0xfafaf8f8fafaf8f8,0xa0a0a2a2a0a0a2a2,0x5050545450505454,0x8080a0a08080a0a0,0xf8f8fafaf8f8fafa,0x7700550077005500,0x3030000030300000,0xc000f000c000f00,0x8888808088888080,0xeeeeececeeeeecec,0x88888a8a88888a8a,0x4444545444445454,0x8080888880808888,0xececeeeeececeeee,0x5f0055005f005500,0xc0c00000c0c0000,0x3000330030003300,0xffff4444ffff4444,0xffff5050ffff5050,0xcccc8888cccc8888,0xf0f0a0a0f0f0a0a0,0xffffffff00000000]]

def s0_T : Nat := 12442509728149187756
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 4369 65535 s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_d_2 : List (List Nat) := rdLv WT 11 1 0x8008003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 10272304543006887566
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 4369 65535 s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_d_3 : List (List Nat) := rdLv WT 11 1 0x8008003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxHeartbeats 0 in
theorem s1_n_3 : 1 = s1_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1736164148113840152
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 65 4095 s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_d_2 : List (List Nat) := rdLv WT 11 15 0x2804cc01001024600800811300400408180201e004c0080e01a60080000c300402c001802000028c01009000600404000300e004001806002000c028010006008020033
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxHeartbeats 0 in
theorem s2_n_2 : 15 = s2_d_2.length := by decide +kernel
def s2_d_3 : List (List Nat) := rdLv WT 11 12 0x40040001440040040001340340080080040040040c80040040040000e40040040000d4030008008004004004000174004004000164004004000154004010008004004004000034
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 15) (nx := s2_x_2) (rdH 0 1 4 18 0 0 0x775567aaaaa1d) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxHeartbeats 0 in
theorem s2_n_3 : 12 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := rdLv WT 11 1 0x8008003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 12) (nx := s2_x_3) (rdH 0 1 4 12 0 0 0x555555) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxHeartbeats 0 in
theorem s2_n_4 : 1 = s2_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 9114861777597660798
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 6 2 1365 4095 s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_d_2 : List (List Nat) := rdLv WT 11 15 0x2002088c0100104260080082030040040f981a032000c0100003c60080e8003004070001802036000c0c00102e600404000300e004001806002000c028010006008020033
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxHeartbeats 0 in
theorem s3_n_2 : 15 = s3_d_2.length := by decide +kernel
def s3_d_3 : List (List Nat) := rdLv WT 11 12 0x40040001440040040001340340080080040040040c80040040040000e40040040000d4030008008004004004000174004004000164004004000154004010008004004004000034
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 15) (nx := s3_x_2) (rdH 0 1 4 18 0 0 0x2ad75557aaa1d) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxHeartbeats 0 in
theorem s3_n_3 : 12 = s3_d_3.length := by decide +kernel
def s3_d_4 : List (List Nat) := rdLv WT 11 1 0x8008003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 12) (nx := s3_x_3) (rdH 0 1 4 12 0 0 0x555555) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxHeartbeats 0 in
theorem s3_n_4 : 1 = s3_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 9863033681891854560
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(43690,3,[1,2,3],false),(52428,3,[0,2,3],false),(61680,4,[0,1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[5,6,7,11,15],[0,1,2,3,4,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 2047 5 11 17600780175361 36028797018963967 s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_d_2 : List (List Nat) := rdLv WT 11 2 0x8250466090000233
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 3 2 1 0 0 0 0x0) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxHeartbeats 0 in
theorem s4_n_2 : 2 = s4_d_2.length := by decide +kernel
def s4_d_3 : List (List Nat) := rdLv WT 11 8 0x20001182c404e0080082540020ac00023404e0040002a400200011829404e00812000400200014023404e004000264
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (rdH 3 2 1 4 0 0 0xf5d) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxHeartbeats 0 in
theorem s4_n_3 : 8 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := rdLv WT 11 6 0x2700200011a0270040040002c504e0080082b000a09c010010000a5413802002000142827004004000035
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 8) (nx := s4_x_3) (rdH 3 2 3 19 0 0 0x7f7be7a6a359aad66) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxHeartbeats 0 in
theorem s4_n_4 : 6 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := rdLv WT 11 1 0x4e008008004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 6) (nx := s4_x_4) (rdH 3 2 3 26 0 0 0x226568991a26359) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxHeartbeats 0 in
theorem s4_n_5 : 1 = s4_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 9342859987709886888
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (3855,5,[0,1,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (65280,5,[0,1,2],true) := mkSlice (w := 8) s5_B s3_B s3_L (by decide +kernel)
def s5_Z : List SliceD := [(43690,4,[1,2,3],false),(13107,5,[0,2,3],false),(3855,5,[0,1,3],false),(65280,5,[0,1,2],true)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,1)]),(1,[(0,0,1),(1,0,1)]),(1,[(0,0,2)]),(1,[(0,1,2)]),(1,[(1,0,1)]),(1,[(1,0,1),(0,0,1)]),(1,[(1,0,2)]),(1,[(1,1,2)]),(1,[(2,0,1)]),(1,[(2,0,2)]),(1,[(2,0,2),(2,2,0)]),(1,[(2,1,0)]),(1,[(2,2,0)]),(1,[(2,2,0),(2,0,2)]),(1,[(2,2,1)]),(2,[]),(2,[(0,0,1)]),(2,[(0,0,1),(1,0,1)]),(2,[(0,0,2)]),(2,[(0,1,2)]),(2,[(1,0,1)]),(2,[(1,0,1),(0,0,1)]),(2,[(1,0,2)]),(2,[(1,1,2)]),(2,[(2,0,1)]),(2,[(2,0,2)]),(2,[(2,0,2),(2,2,0)]),(2,[(2,2,0)]),(2,[(2,2,0),(2,0,2)]),(2,[(2,2,1)]),(3,[]),(3,[(0,0,1)]),(3,[(0,0,1),(1,0,1)]),(3,[(0,0,2)]),(3,[(0,0,2),(1,0,2)]),(3,[(1,0,1)]),(3,[(1,0,1),(0,0,1)]),(3,[(1,0,2)]),(3,[(1,0,2),(0,0,2)]),(3,[(1,1,2)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(3,[(2,1,2)]),(3,[(2,2,1)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5,7,8,15],[0,1,2,4,6,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 46 46 2047 5 11 17600780175361 36028797018963967 s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_d_2 : List (List Nat) := rdLv WT 11 12 0xf41d983c0000ecc0003807460e40003830340001b981a0000d8c1383500060d00003330040001918310000c0c0080005e60b80002d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 46 6 1 0 0 0 0x0) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxHeartbeats 0 in
theorem s5_n_2 : 12 = s5_d_2.length := by decide +kernel
def s5_d_3_0 : List (List Nat) := rdLv WT 11 48 0x820001c02c404e1040085540340002583840340002303b40340642a00040840680c80040840080081240000441c03b404e0080085340020a00883b40040a00883840020002903b400400029038404e06400052409e0001c013404e0d00c800408e0000a03b40021181d80d40020002883b40040002882c404e0682300d404e0680005140341381580040340001c050404e13c26800404e0081f04b409c0082680040040001802c409806c0003b400200025023400412c1c01540040001c04a404e06825815404e0680004a40341242280040340002403b404e11c22000404e10400846408a1100080040000e01d843408400800800407e0080d800408400800811400200016823404e10400800408001400038407e01400800404e0081f0004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3_0 : LevelN true s5_T 3 s5_d_3_0 := levelStep_fast (nl := 12) (nx := s5_x_2) (rdH 46 6 4 21 0 0 0x154582d60680b58188b40d) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3_1 : List (List Nat) := rdLv WT 11 6 0x1681d823404e00800859407c0001d823404e0081f05840000e02b82c404e008008564
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3_1 : LevelN true s5_T 3 s5_d_3_1 := levelStep_fast (nl := 12) (nx := s5_x_2) (rdH 46 6 4 3 9 0 0x15) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3 : List (List Nat) := (s5_d_3_0 ++ s5_d_3_1)
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := (LevelN_append s5_l_3_0 s5_l_3_1)
def s5_x_3 := toC16 s5_d_3
set_option maxHeartbeats 0 in
theorem s5_n_3 : 54 = s5_d_3.length := by decide +kernel
def s5_d_4_0 : List (List Nat) := rdLv WT 11 48 0x138650040000aa8270340000a83b504e0680101202aa09c0d0020220554010000500e00aa8270340000a80d500412422801000a09c3200200200141381a00411400280208a0040002850041140003802aa008008000900ed41381a00400024282708800400048504e10400800404e10401001000a09c2080100012141380208e00024282700400423048500411400800090a09c2080100005541380208e0000aa8270020001d843504e00800038086a10801001000809c2100200200142100200200021a83f00400400043504e008008000c6a09c0101b00010d41380200204421a84200400400015504e0080d80002aa09c010010000b541386200400400284004e01400800504e01401000070a09c0280100003541381a00a0000aa82700a00400043504e00830801000a09c010040c000141380200800425a8020be0040003b504e17801001000a09c0080007617541385c0040040028270040040005b5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_0 : LevelN true s5_T 4 s5_d_4_0 := levelStep_fast (nl := 54) (nx := s5_x_3) (rdH 46 6 6 79 0 0 0x19d40b0061f9bc7ea2d0333884f0f97d16574073331b132033d88e240c5e3f078dd0f81d01aed0da6c4161f42f0348b4063b03a2c07032) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_1 : List (List Nat) := rdLv WT 11 48 0x40003807603541380200211806a82700400400070504e008008000a2a09c0080001a19941386500200006a8270340001c00d504e0680081201aa09c0d0010220354008000500ec06a84e00400415800504e1bc01001000a09c0d04e00200142700200200014284e0020001d80d5004004000380a0a09c0d00100014141384f00200028282700413400050504e0081f000404e0081f001000a09c0103e00014141380200212c28284e00400400050504e13c0080001aa09c0103e00003542100200200006a8270360040003b504e00800800060a09c0106e00200142602700406c00282703406c0000d504e1b401001000a1b0010010000e14138020021ac00282703019c00800504e0600100108ca09c010000700314138020d400400282700400400069504e0080084b02aa09c010010001a14138020020002528020000e00a83b504e19c0100002aa09c010460700554138020aa0e00aa8270040000a8665
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_1 : LevelN true s5_T 4 s5_d_4_1 := levelStep_fast (nl := 54) (nx := s5_x_3) (rdH 46 6 6 76 16 0 0x3dc8eef5be8b56b82c070301ac748b01b3c7e3f41681b1c40b01afe86af40e0b5bb8e46806bcd034fa8b03a0702c061f8183e03479fc16a1cee8b8188ea) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_2 : List (List Nat) := rdLv WT 11 48 0x68328010000ed41381a0c00001da8270340040004b503419401000070a06800038076809c0d0670000e141381a00400023281a0040042a000504e00800812086a1080d0020020014138010000441da82700400008838504e008008000f8a09c3d8020020454328020020003d28270040040887a504e008008000f2a09c010010001e141381a0ee00400282700400400076504e1d401001000a09c0d0020e80014010600020001428020020a02583b50040042c028076a19c010010000a14010010501181c2802002154140385004004000280cca068008000500ed40d0020000a01c282700400414011504e008008000a4a09c010010001cd41380207c00014284f00400400038504e008008000e4a09c2780100004d4278010000a01da82708200400028500411c00800076a09c010010001c541383400400400282700411c00014500411c00028070a09c300010000354138010960ec06a8270021601d80d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_2 : LevelN true s5_T 4 s5_d_4_2 := levelStep_fast (nl := 54) (nx := s5_x_3) (rdH 46 6 6 86 31 0 0x10322d6f3f82e060b23d1c8b40d1767338168182d63a2c05a2c165be8b69f3f517d1e6e65f030da3f02c7e0322c07379399e5f1f63ac0d50182d160b8787d0f916ff03b0340e0b) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_3 : List (List Nat) := rdLv WT 11 21 0x2700400400084504e00841801000a09c010010962094138020001681da8270040042c050504e0081f000076a008300000700ed40100100012c1c28270040040008150ce00400038076a0080080008c0ed4138800040040028270040042307f504e004000380aea09c010010aa1214138410020001c28270ce00400066504e008300000cca09c010010001f94138020020003ea865004004000665
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_3 : LevelN true s5_T 4 s5_d_4_3 := levelStep_fast (nl := 54) (nx := s5_x_3) (rdH 46 6 6 32 46 0 0x3bcf4ee5d56ec0d6f4782c3f0359dee8b3de1dbba95d07f03) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4 : List (List Nat) := (s5_d_4_0 ++ s5_d_4_1 ++ s5_d_4_2 ++ s5_d_4_3)
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := (LevelN_append (LevelN_append (LevelN_append s5_l_4_0 s5_l_4_1) s5_l_4_2) s5_l_4_3)
def s5_x_4 := toC16 s5_d_4
set_option maxHeartbeats 0 in
theorem s5_n_4 : 165 = s5_d_4.length := by decide +kernel
def s5_d_5_0 : List (List Nat) := rdLv WT 11 48 0x2703400800038504e0680100100004981381a00400400043604e1ec0d00200200181380200200008a82703400800800022c09c0d0020020003d30270ee00800800504e0083a001000a008008000500ed4010010000a01c282703400800800050c09c010010000a028302709e00800800504e13c010010000a181380200200014048604e00823801000a09c010470020001430270020001d80d504e0080080007003581381a00200006a8270040040002801ac09c2700200200141384e0040040000d604e008008000a0a09c010010000342830270040040000d086c09c0101b0020014138020360040000d604e1b001001000a09c0c0020020001c30270040040000c504e0080080002a0ed8138020000e00aa82703400800015504e008008000500558138020020000a80d604e00822801000a09c010450020000ab02700400400048504e0080080002a12181380200200021a82700400400015086c09c0280200200141380500400400015604e008020010000ed8138020be0040028270040040005d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_0 : LevelN true s5_T 5 s5_d_5_0 := levelStep_fast (nl := 165) (nx := s5_x_4) (rdH 46 6 8 755 0 0 0x40e97035a58fb02e96e3c63c2759efb02c8b40c45bed45a47cd70fc06b1cb7b4b09a2c0b4594d11ed2c33598a6d31980e0ba9342701dc392609a81b7701816019160b2988f0988f55f9670182c8b05c0d3994f7c068b7de0b7aea340d5b758069ef82dd6800188d03399517531cd0000ce5d5ba8c8b51b4f4592767e206e7d40351600d1671e57c46a1db38162363e0b1cfa81a01a0b0060b606a2301a89f65ea7f4591f05a8d3ba9711b1b4580d034ec9dd46ced32f05aa301c0c0647ea301c0d45a775188c7b93751b0b05b2b01a06032a2e5643dc46038180c35c460381a0b1ee235feadab722d6fa806a8f2075b19e89c8b0190301a5359eb7d1680e06a1c6382d0fa89f54a645a01a55ca6a7d3f8160180b29a07058a2d1fa9781a2e068b28d239d6034580d175b50f905badada034580d1680d5b48f036b6a35d691d46889f5416db5ada535b703298976b615d260b566a06a2c030594d2cc4b94c068b0183f94d160341625ca6018a345a8d167de7671c82c000e068cceb82d00ce3a2d4068ccd30035034165319a2c006699a72ef0324e33d1661c1680d0ee89f5532be05987500d25e40ea631c2f816032060355a605a01a55da64fc8f9160188b6984f45882c6b9378182e060b11a8b0ae0b0fe8b02ca75344639c1dd458734060b0182ea680c160305a0354c73c0da988d398e7113eaa2c4696d6a6d352dc0d69a535481a8cc2394d09ad308ed4d09a2d40d69a11ca68cc060b0182c330182c065a60b01a8b5a6b38182702e8b40300e0b501b2b00c01d458230588c160006acc53003503403058a60b0) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_1 : List (List Nat) := rdLv WT 11 22 0x4e008008000761998138020c000400282700418000800076c09c0100100012d4138020020002583b604e008008000762098138020021600003b604e008008000761418010010000e01da827004004000380ccc09c3380200200141386700400400038604e0080080008ca09c010010001181c3027004004000380fec09c010010aa0001c302700400400038090c09c0100100019941381a00400400066604e19401001000a09c0d0650040040030270340040003b5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_1 : LevelN true s5_T 5 s5_d_5_1 := levelStep_fast (nl := 165) (nx := s5_x_4) (rdH 46 6 8 320 141 0 0x7da0e4faaec60b45a0645a060bb5a0ccb93e83b5bcf62ecb1b701a8306ecb45c0d17039ef1dc1727d073be36db8de8d9b66fc17a2c034580d03458dba0b51a4f6dbc761f0345c0d1745d2780dd680d475b51b0e068b81a2d41bbf60edb01d0751a4f5d73b41a0322fbed06bfdf669d0645bee6fa2c9ae49d0302d0682d50e8b01641bee538aed68b05a06b1bee53a0e060b8182c4bb1bb72ef01afb3ce67c960b24b05c0e2ba2e53bed8596e27a16bdcef8b60b00c165dea2c068182c463bcb6ebccbc0c170305cc71de0339a0311d4c46438182d7dc0c16e9cc796c072dc463bd39bed9580e96e7d6fbecc3a0c5721c96a0d40313f4b90e8312d968390e5582d160b0568b05a2c1703e96406ddd6baacbf8ada5c0e3f82d19d160b15a074b81b17e9620c8ba5b9719f0bcbba0c8b02d0301683416a7f) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5 : List (List Nat) := (s5_d_5_0 ++ s5_d_5_1)
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := (LevelN_append s5_l_5_0 s5_l_5_1)
def s5_x_5 := toC16 s5_d_5
set_option maxHeartbeats 0 in
theorem s5_n_5 : 70 = s5_d_5.length := by decide +kernel
def s5_d_6 : List (List Nat) := rdLv WT 11 9 0x270040040003b504e00800800070a09c0d0020020014138020020003d282700400400028504e0080080001aa09c0c0020020014138020020000aa827004010008005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 70) (nx := s5_x_5) (rdH 46 6 7 480 0 0 0x819167bc20618722c137818ef08b0fe0ba0c8b10305a0da754168352034bf50040c05fc0b04be0639c8f7d87700168b7db4eaa2df640d480d11d581d2e074b541161005845800b53d4b49c86e80d51be1161bc02c040dd64e70300000e0601a2c200c1610061021035191180c40c1ae03518670188c01a2d465faa8b5182c4623aa0b119034116ab653091603ad80d4580311617c0653581d6e075b50060b2986ea82ca622c03818406116034580d4ec66800c160308b0000c8b000d54da68020580ea6480da60b00602d6075381d4d516d35545b4c0300b52b598070308401a2c060016030580000302c) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
set_option maxHeartbeats 0 in
theorem s5_n_6 : 9 = s5_d_6.length := by decide +kernel
def s5_d_7 : List (List Nat) := rdLv WT 11 1 0x4e008008004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_7 : LevelN true s5_T 7 s5_d_7 := levelStep_fast (nl := 9) (nx := s5_x_6) (rdH 46 6 4 24 0 0 0xa068b50305a2c82d40d2a2ca0b) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
def s5_x_7 := toC16 s5_d_7
set_option maxHeartbeats 0 in
theorem s5_n_7 : 1 = s5_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 8 := lowSearch s5_B s5_l_7 (by decide +kernel)

def s6_T : Nat := 9331643148037826560
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (2290649224,3,[2,3,4],false) := mkSlice (w := 3) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (2852170240,4,[1,2,4],false) := mkSlice (w := 9) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (855651072,5,[0,2,4],false) := mkSlice (w := 8) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (251662080,5,[0,1,4],false) := mkSlice (w := 8) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (4278190080,5,[0,1,2],true) := mkSlice (w := 24) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_6 : SliceProp true s6_R s6_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_7 : SliceProp true s6_R s6_T (4278255360,8,[0,1,2,4],false) := mkSlice (w := 8) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(2290649224,3,[2,3,4],false),(2694881440,3,[1,3,4],false),(2852170240,4,[1,2,4],false),(855651072,5,[0,2,4],false),(251662080,5,[0,1,4],false),(4278190080,5,[0,1,2],true),(2863311530,6,[1,2,3,4],false),(4278255360,8,[0,1,2,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_7
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,0,1)]),(3,[(0,0,1),(1,0,1)]),(3,[(0,0,2)]),(3,[(0,1,2)]),(3,[(1,0,1)]),(3,[(1,0,1),(0,0,1)]),(3,[(1,0,2)]),(3,[(1,1,2)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(3,[(2,0,2),(2,2,0)]),(3,[(2,1,0)]),(3,[(2,1,2)]),(3,[(2,1,2),(2,2,1)]),(3,[(2,2,0)]),(3,[(2,2,0),(2,0,2)]),(3,[(2,2,1)]),(3,[(2,2,1),(2,1,2)]),(4,[]),(4,[(0,0,1)]),(4,[(0,0,1),(1,0,1)]),(4,[(0,0,2)]),(4,[(0,1,2)]),(4,[(1,0,1)]),(4,[(1,0,1),(0,0,1)]),(4,[(1,0,2)]),(4,[(1,1,2)]),(4,[(2,0,1)]),(4,[(2,0,2)]),(4,[(2,0,2),(2,2,0)]),(4,[(2,1,0)]),(4,[(2,1,2)]),(4,[(2,2,0)]),(4,[(2,2,0),(2,0,2)]),(4,[(2,2,1)]),(4,[(2,2,1),(2,1,2)]),(5,[]),(5,[(0,0,1)]),(5,[(0,0,1),(1,0,1)]),(5,[(0,0,2)]),(5,[(0,0,2),(1,0,2)]),(5,[(0,1,2)]),(5,[(0,1,2),(1,1,2)]),(5,[(1,0,1)]),(5,[(1,0,1),(0,0,1)]),(5,[(1,0,2)]),(5,[(1,0,2),(0,0,2)]),(5,[(1,1,2)]),(5,[(1,1,2),(0,1,2)]),(5,[(2,0,1)]),(5,[(2,0,2)]),(5,[(2,1,0)]),(5,[(2,1,2)]),(5,[(2,2,0)]),(5,[(2,2,1)]),(6,[]),(6,[(0,0,1)]),(6,[(0,0,3)]),(6,[(0,0,3),(2,2,3)]),(6,[(0,1,3)]),(6,[(0,1,3),(2,2,3)]),(6,[(2,0,3)]),(6,[(2,0,3),(2,2,3)]),(6,[(2,1,3)]),(6,[(2,1,3),(2,2,3)]),(6,[(2,2,3)]),(6,[(2,2,3),(0,0,3)]),(6,[(2,2,3),(0,1,3)]),(6,[(2,2,3),(2,0,3)]),(6,[(2,2,3),(2,1,3)]),(7,[]),(7,[(0,0,3)]),(7,[(0,0,3),(1,1,2)]),(7,[(0,0,3),(1,1,4)]),(7,[(0,0,3),(1,2,4)]),(7,[(0,0,3),(2,0,1)]),(7,[(0,0,3),(2,0,2)]),(7,[(0,0,3),(2,3,1)]),(7,[(0,0,3),(2,3,2)]),(7,[(0,0,3),(2,4,1)]),(7,[(0,0,3),(2,4,2)]),(7,[(1,0,1)]),(7,[(1,0,1),(2,3,2)]),(7,[(1,0,2)]),(7,[(1,0,2),(2,3,1)]),(7,[(1,1,2)]),(7,[(1,1,2),(0,0,3)]),(7,[(1,1,2),(0,0,4)]),(7,[(1,1,2),(0,3,4)]),(7,[(1,1,2),(1,0,4)]),(7,[(1,1,2),(2,0,1)]),(7,[(1,1,2),(2,0,2)]),(7,[(1,1,2),(2,0,4)]),(7,[(1,1,2),(2,3,0)]),(7,[(1,1,2),(2,3,1)]),(7,[(1,1,2),(2,3,2)]),(7,[(1,1,2),(2,3,4)]),(7,[(1,1,2),(2,4,0)]),(7,[(2,0,1)]),(7,[(2,0,1),(0,0,3)]),(7,[(2,0,1),(0,3,4)]),(7,[(2,0,1),(1,1,2)]),(7,[(2,0,1),(1,2,4)]),(7,[(2,0,1),(2,0,2)]),(7,[(2,0,1),(2,3,1)]),(7,[(2,0,1),(2,3,2)]),(7,[(2,0,1),(2,3,4)]),(7,[(2,0,1),(2,4,2)]),(7,[(2,0,2)]),(7,[(2,0,2),(0,0,3)]),(7,[(2,0,2),(0,3,4)]),(7,[(2,0,2),(1,1,2)]),(7,[(2,0,2),(1,1,4)]),(7,[(2,0,2),(2,0,1)]),(7,[(2,0,2),(2,3,1)]),(7,[(2,0,2),(2,3,2)]),(7,[(2,0,2),(2,3,4)]),(7,[(2,0,2),(2,4,1)]),(7,[(2,3,0)]),(7,[(2,3,0),(1,1,2)]),(7,[(2,3,1)]),(7,[(2,3,1),(0,0,3)]),(7,[(2,3,1),(0,0,4)]),(7,[(2,3,1),(1,0,2)]),(7,[(2,3,1),(1,0,4)]),(7,[(2,3,1),(1,1,2)]),(7,[(2,3,1),(1,2,4)]),(7,[(2,3,1),(2,0,1)]),(7,[(2,3,1),(2,0,2)]),(7,[(2,3,1),(2,0,4)]),(7,[(2,3,1),(2,4,0)]),(7,[(2,3,1),(2,4,2)]),(7,[(2,3,2)]),(7,[(2,3,2),(0,0,3)]),(7,[(2,3,2),(0,0,4)]),(7,[(2,3,2),(1,0,1)]),(7,[(2,3,2),(1,0,4)]),(7,[(2,3,2),(1,1,2)]),(7,[(2,3,2),(1,1,4)]),(7,[(2,3,2),(2,0,1)]),(7,[(2,3,2),(2,0,2)]),(7,[(2,3,2),(2,0,4)]),(7,[(2,3,2),(2,4,0)]),(7,[(2,3,2),(2,4,1)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[11,13,15,23,24,31],[0,1,2,3,4,5,6,7,8,9,10,12,14,16,17,18,19,20,21,22,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 148 148 67108863 6 26 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_d_2 : List (List Nat) := rdLv WT 11 1 0x218088853
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 148 8 1 0 0 0 0x0) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxHeartbeats 0 in
theorem s6_n_2 : 1 = s6_d_2.length := by decide +kernel
def s6_d_3_0 : List (List Nat) := rdLv WT 11 48 0x12e2ec00096411409c4b8ba412e2545900041142e400096411409c5c800404e2245c00041142240009641142b84480041142dc44800404e2544480041142c844800416c2d4008b441140045a0a841142d45a0b3411426058096411425c58096411425c590b0411409c588b0411409c568af415c2b4000ac40342ac000aa4114004548a8411409c510a7411409c000a6414a220000914110000488a4411000408885411028c0009641102880009641240700009a404e27c000a14114070000a0408427c0009e404e0684e89c41362540009a412a0004d099400425408885413025400096412e25400096404e25400094404e2400009341240180009140842400008f41140180008e411409c0d08d404e0684608b411409c44800404e220000874
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_0 : LevelN true s6_T 3 s6_d_3_0 := levelStep_fast (nl := 1) (nx := s6_x_2) (rdH 148 8 1 0 0 0 0x0) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_1 : List (List Nat) := rdLv WT 11 48 0x1a828c00096411428c6989641a428c0009641302f80009641143740009641142605e09641302ec0009640342180009641140685789641140085a0dc41140045a0db41140086c0c440003604b0da40040006c89640040006c0c4414435c600aa404e3006b0aa404e288600d54144150600aa41a82880009641142886989641a428800096411033451000411409c5e800404e22468800411434044800404e22044800411433444800416c008678b4411433c5a0ce41140085a0c8411428c658964114288658964114334510cb411409c660cb4034328000bf4114008648c84114004628c4418a0004b0c740020004b0c64002314000c4412e30c600bf404e308600bf404e25c600c1412e150600bf412e2f80009641142f400096411425c5e0964
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_1 : LevelN true s6_T 3 s6_d_3_1 := levelStep_fast (nl := 1) (nx := s6_x_2) (rdH 148 8 1 0 0 0 0x0) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_2 : List (List Nat) := rdLv WT 11 48 0x1143f00d08d403438000085404e068760fb404e3cc0d08d4114064000fa4114064088f940843c4000ac404e3e0088ac404e3d47600041143d42a00040343807b000404e0687008d41140687b08d41143dc0d08d41143d87a800411409c7a8f4404e3cc0d0af41141080d0af411409c3d8f2411404408085403421800085404e3c443011400235c600f0400430c600ef40321e8728ee41da064140e5411409c6e800404e224760004034150600ac404e068600eb404e3a8600ac40343a4600ac411409c0d0e8411439c44800404e218448004114398448004034218730004114068730af404e218000e54114008648e44114004548e34034388000bf4034384000aa413e0444b0bf41200444b0aa403438000096403437c0009641140686f0964
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_2 : LevelN true s6_T 3 s6_d_3_2 := levelStep_fast (nl := 1) (nx := s6_x_2) (rdH 148 8 1 3 0 0 0x1dd) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_3 : List (List Nat) := rdLv WT 11 3 0x343f80008541140687e8854114068468854
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_3 : LevelN true s6_T 3 s6_d_3_3 := levelStep_fast (nl := 1) (nx := s6_x_2) (rdH 148 8 1 0 1 0 0x0) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3 : List (List Nat) := (s6_d_3_0 ++ s6_d_3_1 ++ s6_d_3_2 ++ s6_d_3_3)
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := (LevelN_append (LevelN_append (LevelN_append s6_l_3_0 s6_l_3_1) s6_l_3_2) s6_l_3_3)
def s6_x_3 := toC16 s6_d_3
set_option maxHeartbeats 0 in
theorem s6_n_3 : 147 = s6_d_3.length := by decide +kernel
def s6_d_4_0 : List (List Nat) := rdLv WT 11 48 0x2320040003b1dca464010010002454450020022c08c288a04e0040011b50042ec00800230a2280100100041d4138010442a88d288a0020002e885504e0688c890000a228010010224614450000062682ea88a0040008b89a511400801891116a2281391600622d41380200627845a88a00400c8a88b511445000003134a2281391300044944500200621488a88a00400c4291051140080188521ca2288780200621544500200005442a88a04e0688510e511409c0d109116a2281380321a22d41380200023086282703427c0008c511400800003216a2281380021439544500000603442a88800400001891504e0684400320ca09c0d08800042544400200200084288a00400001907504e06c018aa20ca2280001700621544501a02e00c4b288a00400001905511409c0d104116a2288180100026944500200200081288a00400408896511400800800202a2280080001a3fd41390011024000288a0020000b8ff5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_0 : LevelN true s6_T 4 s6_d_4_0 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 4 0 0 0x55) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_1 : List (List Nat) := rdLv WT 11 48 0x11409c02800266a2281393200200144500200200098a88a0020009700d511409c02800260a4bc1380512000144500100005c97282700a05c5f90650042540080025ca09c9689500200141381a24e2540029260040040012e524c09c96801000a2481392d00200144902724e00400289204e01448000511410893801000a2282100512000144502724e00408a82725827c00800504e27c95801000a228138010004a944502725200400292804e49c0080051140080001520aa09c4f80912a00149302713e00411288a24a0040009a511400892000230a228918020020014450020003708c288a00400469918511400851800230a2280080023036d4451220020008c288a0040045e118504e48451000154a228010a200046144502714400090288a00433c001185114470010cf000a2280100119646144511f00400400288a04e0040011e511447400800230a2285a80100046144511c16a00400288a0000544d05d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_1 : LevelN true s6_T 4 s6_d_4_1 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 4 4 0 0xc18b3183) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_2 : List (List Nat) := rdLv WT 11 48 0x11410801140000a2281392d0020454450270044fc08a8271e627c00811504e3cc01090022a2282109f00204544504200424008a88a04e008a0011512409c00800278a2481393b00200141389000023c21a88a00c00048843511409c0313f000a2281380100024d44902700200047a8f300400048815504e3cc9f001000a2481380100024d44902727a00400289204e01848000512409c0302b000a228210010004f144504227600400288a00400047015508427c4a801000a4982109f00200144504200200047a88a08401848000511409c0d800278a2280100020e05549302713e06c00288a04e4ec00811504e27c4a801022a2285a8010004b944513a16a00400288a0040040012e51144b400800140a228028010002814450272700009ca88a04e49c9c000511409c0080026ea49c008000763b944502726c00400288a04e4b4000bf526a09c0280017ea2281391400a2c144502725a24000288a04e0149a0005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_2 : LevelN true s6_T 4 s6_d_4_2 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 13 4 0 0x2f07e0dc1382707e0fd41382f5) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_3 : List (List Nat) := rdLv WT 11 48 0x1144740009102aa2281394e23a00141389523a0ac00282712a47400013524c09c00800126a4981394d00200149302723a24000288a16a00048815504e0684a80011ea2281393f0002a944502713e4fc00288a0044fc0008e511400800800298a09c7980200252d47980200200080a94a1e600800800504e3cca4801000a09c798022900014138f30040045a28271e6008a380051e600800800134a518798020020014138f328a0040028f30040040009152883cc01001000a3cc010010002594570f30040040028271e64b400800504e3cc0113f000a2282100200250d42109f002000a1284228227c008005114108000bf154a2282109f0002fd421002120000a1284228200848000511410848000154a2282109f12000144504225a00400288a0840089f80051e61084f801000a3cc2100212000144904213e00400289208400848000512409c0113f000a2481389f03600144902700450000288a08427c0d8005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_3 : LevelN true s6_T 4 s6_d_4_3 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 3 8 0 0xfc1f89b) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_4 : List (List Nat) := rdLv WT 11 48 0x4e254a6801000a2281380122e57544502700257c0aa88a04e5780a95d511409c9f00122ea09c9f0b800005544513e2b80000aa88a04e56c00015511409c9f00022ea4980100002a21544502703432cad280212a0040009a504e0684f895000a228010b200232d4451590040040029580042c8008005114008590012aea008590010005594010b2002000aaa88a0042c8001525114008aa0b2000a2281395423a0014450b223a0ac00288a16447400013511409c5a948000a228138b50022d14450b500200048a88a2882d40080051142d40080012ca228570b500200144502716a51c00288a16a0040009a51145185a801000a2285b8b505600144502716a000a9288a04e54c8e800511409c8e8002a4a2281391d0005454450270042c0a9288a0042c85801351140085902b160a228138b50562c144502716a2c009a88a04e00858151504e53c008002a0a09ca794d00200140109516400009a80212a2c8158005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_4 : LevelN true s6_T 4 s6_d_4_4 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 0 8 0 0x0) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_5 : List (List Nat) := rdLv WT 11 48 0x42540016e070a0084a8000702694010950560004d282713627c4a80050042540009a026a09c0d16d12a00140d00212a00042a80212a000330ee51da19401095000a2281381a12a32d41396c00425400282713e25400066504e1944f895000a0684f8950002694a301a13e25400282703425400099504e27c4a800132a09c0d09500022d40d00212a0004d282700425400099504e0684f895024a09c7880212a04541381a13e25408a80212a004000855004254008002d6a09c0d16a12a0014010011801e8b4a827004254000e5500425400096026a06801095000259401095000258b4280212a0004b167500425400096070a0084a82b00025941389500059809a80212a0004b165504e25c4a800180a008b209500025940116300230014280212a30014038512a0040009a01aa09c0d08812a00144a80100005c4d28270342540b906504e0684a8002c4a0084a80100058540109508a58000280212a0000a8855
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_5 : LevelN true s6_T 4 s6_d_4_5 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 13 8 0 0x6f42f859867542384f5) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_6 : List (List Nat) := rdLv WT 11 48 0x4e0085c000304a2280115c00060944502700e000c1288a04e0080018150042e000015134a2280380002a269445002000054c0288a04e4ec0017f511445000015134a228010452c02c14138900004f0bf288a04e008be80051140086589102aa2280117c122055445002000244bda88a0040004893c50043440009102aa228010002f40554450022f20000aa88a04e19465815511409c32800278a228138002785e144500202205442a8270020009e10c511409c0d13b006a2280100002a42d4010451800a05fa88a04e018000e551a40080009602aa2284c00012c0554450970002580aa88a0000540688551100080009102aa2280001702a2154138952ee00400280212a0004d17650042540009a2eaa0084a8001345d14b980212a0004d282714a27c4a800513e00400169076a09c4f97212a0014138952700009ca82712a00400137504e2549e938000a228138010005c54138952e00040028022de254000385
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_6 : LevelN true s6_T 4 s6_d_4_6 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 7 14 0 0xfc2f80f0ae13c3789b) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_7 : List (List Nat) := rdLv WT 11 48 0x11409c9c000332a22813801000661445027002000cba88a04e65800995504e0045c000314a0045c0003240354008b800005cc92802170000c901550040045c192328a008008b832463540100117064cc928020022e0c908b5322008008b8116a0045c0001340354008b800005c4d28020022e04d19050040045c09a31aa63c010011702694138011700ec45a8270920045c08b504e0045c014116a09c0d00117022d41398e0040045c28270040045c18d50040045c09a116a5180100117022d413938170000c3a8270022e000185504e4e05c18c000a09c008b800062d445027002000c5288a002000c000d511409c00800312a2280380002a62144500100062006a88a0020000b988511400800015310a2281393800061d44502730c4e000288a04e00400185511409c528cb02aa09c010cb30605544504908a00465a88a04e4e00013c530809c00800278a228138a50004f141380200060c9e288a04e000bf93c5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_7 : LevelN true s6_T 4 s6_d_4_7 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 0 14 0 0x0) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_8 : List (List Nat) := rdLv WT 11 48 0x114004000db344a22801001178689445098002000d1288a0046b4001a2511400867800344a228d600219e0014450b5002000d1288a3582d400800511425c00800344a228138970006ad44500235400400288a04e008001a95114008008cb344a09cd40970002fd445114002000d1288a004004581a25114008d3801000a228011a600024544500012203006a8023460040009a500468c000381dca22813802000695469002002000d128270040805f9a451140080000c10aa09c0d09f346001445002002044d1288a04e684001a0511449000017122a2280001712203144500100067c48a88a00205c4e09a511409cb9817138a09c0081711e27144500102e6784e288a00205c4291151140040b885220a2280081710a43944510f00205c42a88a00200006885511409c0d162138a2281381733a2714138010002748628270342400009d511400400017216a2281381a33827144500233600048a88a0040040019a5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_8 : LevelN true s6_T 4 s6_d_4_8 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 5 14 0 0x19303664d) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_9 : List (List Nat) := rdLv WT 11 48 0x1140700009a086a2281392d03800141389f00027821a88a04e008000a1512409c0100013ca3cc008001340354138f300470000289204e27c0e000512409c2481c000a248138020002854490270046fc00288a0020005000d511410801000260a2282100237c00142108800424000292f0840084800051141084f81c000a228210020002794450270046f808a82711000848011511409c9201b196a228010cf00041d4451bd00433c00288a04e6ec001bc511409cdd940000a2280101b00023944502737406c00288a04e06c001b9511409c01000370a008a00000703b94db82703600055288a04e008db000511409c011b5000a228010010006d144400200200083a8271100089f800504e06844140000a4bc0100100041d4978270044fc00282736600848000504e6c801090000a228138020006c54450270046c00029af04e008a0000525e09c01090040a228010001b868944500235c000d1288a004004699a25
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_9 : LevelN true s6_T 4 s6_d_4_9 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 13 15 0 0x9710e21c3f88f11e88f443a1fd) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_10 : List (List Nat) := rdLv WT 11 48 0x11000800800122a09c0d0881200014450cd00400458288a39800800800539633401001000a22866802002729466802002000e4a8cd0040040018351143340080038ca228e40cd0020014450273906b400288a19a124d6800511409ce39ad000a228139ad0007194450cd35a0000a288a04e6b4001c5511409ca48cf000a2281380219e2d144500219e0004d288a28c0086780051140086780012ca2285700219e00144502728a33c00288a00433c000915114510010cf000a2286804919e00144502719e000e3288a04e004659c65114334008cb028a2286684900232d44502700232ce2a88a04e124678cb511409c678cb028a09ce18020007114139c300470400288819a12400800511033400800028a228d68001340354450273846b4002827110124d6800504e220d6800028a4bc1380200028549782700470400292f04e27cd6800511433c0009a01aa09c0d08800027944902700400098289204e008df0005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_10 : LevelN true s6_T 4 s6_d_4_10 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 3 19 0 0x23c4792b) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_11 : List (List Nat) := rdLv WT 11 48 0x4e068441dc000a068440010002154440010001987728ed0ca22000800511409c0d088160a09ced8880020014138881200003328270ca22048000503422048000122a5100d08812000141381a110000522827110240000a4504e06844000138a0684400100024541388800200052282703422048012504e3c444001022a09c0d08812004544400200200042a827034220ed0005110008008003b2a008008c00f476141388800200072a8880020004b01450342200080012ca2200080012c75d444001000258eb28880020004b03b51101240080012ca2200080012c5994138881440006029d511000400096504e22000165028a750010011800a14440011800a01da88809c74c0080051100040000d10aa09c4400238200144502700474806a88a04e008cf9d0511409ce89d001aa2281380238067d4139c01a200006a88a38073c0000d511409ce700001aa228139c000067d49780100003442a88a04e068581cd5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_11 : LevelN true s6_T 4 s6_d_4_11 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 10 19 0 0x15e0362dd513e807) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_12 : List (List Nat) := rdLv WT 11 48 0x4e004001302aaa09c4f8002607b14450273760009829eb04e00800130511409c4d800260a2281380026079d4138011a2000f5288a00273c001ea511409c0e8003d4a228138010007a544512400024406a8011a20004880d51140740009101aa228008002f40354450273d000400288a04e6f8001e75114004f300001aa228138651600354450270ca00098288a04e000981e551140040880d10aa09c010002604314450270346f80ba88a0020000690b509c00460028154a2281381c00039545d80100025806a88a1460004b00d51142880009601aa09c440023c800141388800478c0029e21100040003b51100040016e076a09c52888120001444001000244f0a888002000489e0511000400091076a22024801000245444001000244efa916110004000915004240000383b0a09c4d888120001413888376000de28273bc22048000504e22001000370a09c441bb37e001445027004000eea888002000488145
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_12 : LevelN true s6_T 4 s6_d_4_12 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 9 23 0 0x478af01e29c4f92b17e2fd) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_13 : List (List Nat) := rdLv WT 11 48 0x11409c00800408a09c0d0c01382a944502737600101a88a04e00800202511409c01000402a228138024007fd4138021a2000fa28011a2000fe00d5004344001fc02aa008688000067f14010011a27f0ff2802002344fe1f75004004689fd3f8a008008d13f82714fd8020023444e28021a2000018915004004688913f4a008008d11227dd4011f900234448a8270043441c09c504e008158d1138a09c010d113804d41381a0043444e28270047e0008d1504e008008d13eea008008d11222714a20020023444e2827376344001f1504e008688003dea09cdd8d10007d94138021a2000faa88a04e008001f4511409c010003e6a2280e8003e40354450010007c806a88a004000f90155114008000033e4a228139bb0007c54450273767c000288a04e008001ef5114138e9801196a228009ee13403544500116026806a8270022c0aa80d511409c4d8b001aa228270020562c1445001000268f6a88a0020009809a5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_13 : LevelN true s6_T 4 s6_d_4_13 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 0 24 0 0x0) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_14 : List (List Nat) := rdLv WT 11 48 0x11409c00218028a228b211d0002594450ae2c847400288a04e474001655114008b20b012ca09c001091ca2a944502700083072a827000300438aa50040040021712ca0680010912c2a944500200021c4b288a0040010b09650042ac00800154a00855a150020014450ab00200054288a156850008005114068010ab000a228010ab0005a144500215600454a88a04e6b400166511409c008a72cca09c510002122a944502714400109a88a04e84800013511409c0008739aa2290880200200144521000433c00288a04e00107813511409c00109128a228138002c421d44502700400107288a04e0080020d511409c56800418a2281380041654544502700400105288a04e00104a08511409c58800410a228139640008254450022c82ac00288a0040010409650040040010840ea004000c021036940100018042063a802002000842065004004000c040aa008008d100042144500214400084288a00433c001085
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_14 : LevelN true s6_T 4 s6_d_4_14 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 23 24 0 0x31c0780f1be0cc6f89b1ae9830e695301e33c5980f4038c718e31d) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_15 : List (List Nat) := rdLv WT 11 48 0x11409c588002b4a228138b500082145a8950020004b288a16a0040010851148405a801000a228138024402c141381a1802c055288a0042c04b0135114068010b012ca228010b012c5a1445002160258b3a88a04e754580135114008580962caa228138971802c144500215600458288a04e25c5815a511409c010b0410a0084a8011602594450021642c0b2a88a23a0045809651142d4008b012ca228570b50022c144502716a2c0b2a88a04e590b8000511409d0f819000a228138ad43c0014450270320010ea88a04e2b4000ac511409c0c8001caa09c568001802b144502715a0010e288a04e008b20af5114008b20e1000a008b20bb0002594450ad0320004b288a0040004b15251140080021b12ca008b20be0002594451642440004b288a0045905e09651142b856819000a2b8b20000282a9445027000598a9288a04e86800014511409cb20cb028a228139640007194450273aa000a9288a04e004002195
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_15 : LevelN true s6_T 4 s6_d_4_15 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 19 28 0 0xf1ee9074398ff1ee3dd47780f1ce03c77a8c7) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_16 : List (List Nat) := rdLv WT 11 48 0x2288e80012c59d41391d170000b2a88a04e47516800511409c8e8002cea2281380041259544502723a00116288a04e22400208a04e2248e800511409c448002caa2281388900200144511d000258b2a88a15c47400165511409c44800180a2288e8010008854450ab23a00400288a04e2240015a51142dc8e8002caa2281391d00082144a91d0020004b28ae12a47400800504e2548e8002caa2285911d00059544511d00200084288a0040040022b51148a801001000a2280100145225944522816a00460288a04e2d400a06516a0046007a1dca3b45a8011800a14570b616a00400288a15c004000a851142b913801000a228570b50002cd4450ae16a89800288a15c2d4008b4515c2d4008001dca22813a2700200144502716a89800288a15c2d40087a51142d40080044aa229120b500200144502700288c00288a04e2d4000d851142d4008002c2a229110b50020014450b500200110a88a16a2ac008005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_16 : LevelN true s6_T 4 s6_d_4_16 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 22 34 0 0x255d01e03d29e51d49b92f27ea92723e45d5) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_17 : List (List Nat) := rdLv WT 11 48 0x231400096470a228008c512c8dd4008c50008d84b288a0023144b106504e25c600b017ea09c4b9ee1802fd44522812e00460288a04e8d4008c0511409c4b80140ca09c4b8c00242fd51a02712e00460288a12e0042a0c0504e25c6023317ea2284b80012c2fd44509700225809288a12e00519896511425d1900012ca25c000c012c2fd4138970003945fa88a04e6b4000e5504e25c600bf20ca09c4b8bb00030144502712e00118a88a12e0004b014511409c4b8a2000a09c4b8002c42fd445097002000b0a88a04e47510000511409c8e8001caa2284c00012c56945701a00056855288a04e0004a15a511409c4b889000a2281389723a00144502700422400288a04e25c00230511409c010ba2caa2284b80012c56940109515600400282712e2540015a500458c008c045ea22917002002001445097164000ad288a0042c8002085004254590002caa2291411d00230144502723a00503288a23a0004b1685
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_17 : LevelN true s6_T 4 s6_d_4_17 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 41 45 0 0x9b0e6a67d483aa01e5fd01e01e15cb390f03637c2cc238c701e5dd09e53c8381b2de4dc4d96f25e3fd) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_18 : List (List Nat) := rdLv WT 11 48 0x114754d680012ca228571d535a0014451d500232c4b2827000588728bf504e0006009417ea0080080048825940d0002c42585fa88a0020004a09651140040024312ca329210020020014450ca002000eba8ca004004000bf511432801000190a2286500248200144501a19400400288a194008008c9511409c0024047ca228138cc0008f94450273aa00120288a04e0011f9c5511475465001000a2280080047c2594010010005851ea801000300b08da50040006016118ea008008002c28194010010003011e28270343005f88b500430c6016517ea0089200012c5954010010002591da802000258b297f50040051d00012ca0085d80012c5954010be000258b2a88a2440004b16551140085e0962caa228138cf18a001445027000594e328020022e00016151148a0008c5180a2281380118a81951400118a00060282718a000600c7504e004000c018ca09c008c500081951c88a0023144b2a39002314000965
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_18 : LevelN true s6_T 4 s6_d_4_18 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 27 55 0 0x1e71964acc99e73be90b2c68c736e5fccb98f30e31ceb9d737e73ce39bf55) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_19 : List (List Nat) := rdLv WT 11 48 0x433c6007a1dca3b4010cf1800a14570b600433c00288a15c33c000ce51142b9258cf000a228570020003214450ae00492800288a15c008678b4515c008678001dca22813a4b19e00144502700492800288a15c0086787a511400867800492a2292400219e00144500219e00123a88a19400867800511409c6600039aa228138cf0008f944400219e0004b288a00433c001615114888010cf000a2281380148c32d41381a18032c5fa88a00232c4b0145114068008cb12ca228008cb12c75d445001196258eb288a00232c4b166511409c510c0196a2286500200232d44502714432ce6a88a04e00465a3e5110008008cb12ca2286680119659944500235a32c4b288a00433c6589651142b8010cf196a228138cf1965994450273aa78c00288a04e754008af511475471001000a75469001000259445001000258e3288a0020012289653aa3500080012ca228ea9ae0002594451d500234c4b28ae3aa0005f8135
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_19 : LevelN true s6_T 4 s6_d_4_19 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 18 61 0 0x21f42e83d501e7bd3fe90b3ee7bcf7a8ef) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_20 : List (List Nat) := rdLv WT 11 48 0x4e28860251154a2285100012c2a944500214425809288a0042892889651149405100012ca288000c012c2a94138a200039455282714430055106504e34851000180a228138a200093d4450a200025809a88a04e6b523000511428c0009639aa2b80d00017e73544502714422400288a04e288d680051142880009639aa22065002002001413888144000e6a9d40040046024e51143345100039aa228668010008f94440cd002000b3288a450008d68c0511409c011ad40ca228d680012c75d4451ad000258eb282735a34400166511409cd6a4d000a228139ad000759445027000900b3288a04e6b40024c511409c449ad000a228138890005994451ad000258b3288a15c6b4001665114008d680048ea2286500235a001445027112000e6a88a1a06b400166511409cd680047ca220011ad0002594570880046b40028271106b4001665114334d68002cca228011ad00058544522800433c60288a04e00867a065
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_20 : LevelN true s6_T 4 s6_d_4_20 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 39 68 0 0x3fe967495d14e63d038b33ce03627ca79ff16693d1792b49e89cfba63d1fa03c07a53ca3a2f44e8dd5) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_21 : List (List Nat) := rdLv WT 11 48 0x230008896154a0086001112c2fd40080012c394552802000258728bf5114064000961caa068000c012c2b144501a0002590e280210c004000965114008008af12ca008000c01b83b94450021803711ba88a15c008000dc54ac00400096154a28c000c012c2a940080018036c77288a0023006da3751142b8008001b6a0092a80012c2fd44c0001802585fa8011ae300b30aa5228004000962cca008008004a825940080012c598f3a80200294c0009651a4004000962cca3500080012c5994451ae000258b3288a00234c4b16651148a0010c01b0a228138021b08195140020003006c28270003006c0da504e008000d840ca09c0100018036551c88a0043604b2a390040006c09650040006c096470a228010d812c8dd4010001b08d84b288a0043604b106504e288600cb154a09c5117c1802a944522800428860288a04e009290c0511409c010a240ca09c510c00242a951a02700428860288a0042882a0c05
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_21 : LevelN true s6_T 4 s6_d_4_21 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 36 77 0 0x29e58e53d5f955ba2cd57a06d43a574ce59d2faa754ea3d4fa8f52eaa26c39aa6f5) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_22 : List (List Nat) := rdLv WT 11 48 0x114008518964caa228010a34c82594452501460004b288a1460004b0135114008708002d0a0085d80012c5a144501900025931a8021c22f8008005114004000db1dca9884500100036d4450010005b86da88a0020006da3750020004b0db4c2a2f80080012c36d4450014c02586daa5f004004000965114008000961b8a228010014bc25945f1220020004b288a0020004b0db50042f800096026a2280125d00025940d00217c0004b288a0042f04b0135114068010bc12ca0085f0011782594450011782586da88a2440045e09650042f8000962d0a2289100012c5a1445002178258b428021760004b16751140080025c12ca0085f00012c59d445122000258b3a88a0042f04b16751140080025b12ca2284c00012c2fd4450980022592d288a1300052c89651142611900012ca2284c00012c0514010011802a92c2802002344658965004004600bf4aea008008b8160259400a460002585528024400004b0bf5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_22 : LevelN true s6_T 4 s6_d_4_22 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 18 89 0 0xadf530626d57acf5ceb7d6b90f55013) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_23 : List (List Nat) := rdLv WT 11 48 0x11400870801152a2293700200200144501a1c400400281a13e0004b0bf503424000096154a2280d0021c200144500102225855288a13e0040889651140080889617ea2280109002225944501a00025936a88a0340644b01251140680c81112ca2280c80012c9b144501a00025856288a0340004b010500437c0080012ca2280d26b0002594450020023784b288a1c4004001d751a4004000963aea3886a002002001445002000370772a62114008000dc51140080016e1b8a228010001b88dd40100012c3713528d40040004b0dc5114009348961b8a350011ae00025946a0010002580a288a0029a00009650343500080012ca228008d312c05144501a00234c4b28d4004004698965114008698961b8a228011ae1a625946a001000258eba88a35c0004b1d75114004698963aea3480080012c75944500100099c4b28d40020004b1d651146b8000963aca228008d312c7594450010009984b288a1460004b0aa5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_23 : LevelN true s6_T 4 s6_d_4_23 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 30 96 0 0x39a54d9bb2758fb2f58fb27556fabf58ec3d5bec1d3264ad5baef5feb7d7ba07) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_24 : List (List Nat) := rdLv WT 11 48 0x4e06870000180a2281381a0009dd44501a032150602827032000728ee504e3b40c8001caa09c0c8001ca2b153b02703200072a88a04e878000e5511409c0c87a1caa228138190503954138191d800072a88a04e0653a800511409c0c8004d8a228138190009d144502711206400288a04e224000e551142b80c8001caa2280d01900040541381a180048562827034300088ac504e068000e5158a09c000c01ca2b141381a0009cc562827034300578ac504e069390c0158a008008e91802b144502700039456288a04e00072810511409c0d012438a2281381a02287144502703422400288a04e2240021c511409c0d0004e2a09c0d08600087144501a1cc0010e280210c39800800511409c0d0af438a228010e60022bd4450270003950e2827034218000c0511409c0d0c015ea228710020003914450e20049c000288a1c4008008c951c40080080017ea008708010002a94450e100200071a88a1c29bc008005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_24 : LevelN true s6_T 4 s6_d_4_24 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 50 104 0 0x62e00dcfbbf76e03d5d3a03d28ea06dc3ab4f5b7b6740781f6be89b6beb574d5c77ad3c63ac755f8ef68e42cb1acdd97b3f) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_25 : List (List Nat) := rdLv WT 11 48 0x40ac618c017ea00800a801802fd4010012c030c6028011ae3000a0aa504e004be0c01e0a0093f8bb0023014138021760053f288a45000800a31511409c010014faa09c6900148c00144522800400523282700291855106500430c600bf026a09c011ee1803bd53e0d20040046028271a400800a7b51148a00100149ea228138020029e941380217688000288a45000800a20504e009100bf20ca09c6001117e2a941389f1800445fa827120300088aa515c00460011154a2b8010c00222fd4010011801f07728ed00400460073504e00460073154a09c010c00e62fd4138010009e472a88a04e684000e5504e008002781caa09c4f8001ca2fd44502722600072a827120000728aa504e008000e5158a09c008001ca2b14010010f43947728ed004004140e5504e004140e5154a09c010281ca2fd4138d200200072a8270042ec000e5515c004000e5154a2b8010001ca2fd4010014e61e87728ed004004142735
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_25 : LevelN true s6_T 4 s6_d_4_25 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 12 120 0 0x1e7af1d64ec7c0780f77eedc5981b) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_26 : List (List Nat) := rdLv WT 11 48 0x4e0684fa36138a2281381a53c27141389f1200451b288a04e06857a365114a740080010aa2294d89f0020014450270020014e288a53600848000511409c01000534a22801299000215413801044a608328270040814b906504e0687000020ca2281381a52c4194450270340014aa88a0340640010b504e0694a000158a09c0d08600041944502703400149a88a04ea4948800511409d4828f000a2291400251c08944522800208855288a04e088638aa511409c4f82218ea2281380251a08944522851800410288a04e240100da511409d45801040a229140020402fd4450270402fc6d28020020014528950040040028a10aa3c401001000a2547880100036842a8f100400063885511409d44019000a22813819000a19445027000a1d43280250a00460028500235c60284154a008008d71809394248011ae300552802002a0c600aa500474c008d7180aa08010011800a14010c3180a045fa80200230c6022f5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_26 : LevelN true s6_T 4 s6_d_4_26 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 3 122 0 0x7c5981f) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_27 : List (List Nat) := rdLv WT 11 48 0x2281387b1ea0014138f11ea000562827034380002ae51140687b00055ca2281381a11a82281381a00023544502703423557288a04e0687a2ae511409c7a80055ca2280d0f60002b144502703423456288a04e0687a0ac511409c0d0af086a2281387b0342bd44502703400156a88a04e068000f2511409c0d0af558a228138ea0002b144501a1d200056288a04e224000ac511409c01001556a2280d0e60002b14450021cc00539288a04e068002aa511409c0d000552a2280d0000202154450271e204408288a04ea980010c511409c0d000550a22813aa6022041445027034a9c00288a04e0694b2a5511409d5300054aa09c0d08600043141381a1e221800288a04e068002a4511409c0d2a3000a2281381a10c04944502703421808a88a04ea8800010511409c44800020a09c012a100200144501a1cc000082aa00043980080051e60080080010aa3f079802002001445027034a7c45a8270342411b08b5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_27 : LevelN true s6_T 4 s6_d_4_27 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 39 122 0 0xfbe178ab84ec0f83eac0703e22e07c075503edfdf781f5c7b876ae03df3bdf5eb80f01ebd75b7b5f) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_28 : List (List Nat) := rdLv WT 11 48 0x11409c0d0f111aa2281381a56e00144501a0009b442a8270343800010c504e068788e0000a2281381a000ad944501a1ec00136a88a04e06846a6d511409c0d00056aa09c328191d80014138191d800136a8270343b0002a8504e06876000418a09c0d0191d80a14138191d800086282703487876000546809c0c8004daa2280c8540004314450190a800039a88a03200042843504e3cc32819000a09c7981a000ac14138f303200136a8271e60690f000512409c0c8004daa228210f1032001445027034ad000288a034064000f9511409d59819000a2281381a56400144501900004442a88a04e3e00c811504e068002b1158a0687880015821541381a0002b087288a03400056085504e06876000158a2280d0540002b144502703400075a8271e200056043504e3cc0d000158a2282101a0002b14450270340015828271f0068000ac511409c0d00055ea09c788000222b14450270f604456288a04e3d4000125
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_28 : LevelN true s6_T 4 s6_d_4_28 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 46 134 0 0x281f8eec2f84e07ce9e37a1fa00e1b9a38bec5f89f15d7cec4701b43f73f0ddcbc4f346ffd7ee07c0dc475f7a80f) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_29 : List (List Nat) := rdLv WT 11 48 0x11409c0080821ca2280080058c215445002000b1442a88a004004002c4511409c01001586a00800800580afd445001000b0842a88a004001608855004004002c010aa3c4010015742154788020020015fa88a004490000855004004002be10aa2280080013221541381a00027845a81a13e0005f885504e3c4000bf132a2281381a16022d44511400200042a8020020015e8855034240000aa10aa228010001482154138f100029055288a04e0686589c504e0680008f138a228010015760494450020020015e28020023b000101504e00476000128a09c010ec00021d4010011d800042a8270040047610e504e00476000132a09c0d0011d822d4138021d80005228270340087609c511400800854562a228008540002654450020a800052288a0040042a07d5114008008001f4a22801001022aed4450020020447ca88a034064002bb511409c0caba4daa228138195729b544501a57000042a88a034001570855
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_29 : LevelN true s6_T 4 s6_d_4_29 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 11 145 0 0x6c59c5f8ae98ee68e4381b) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_30 : List (List Nat) := rdLv WT 11 48 0x11409cdd99317ea22813802326b614450021862fd6fa88a00400461ade511409c002d859ea2281380017eb75445027000b7167a88a04eb6c000bf511409ce88005b0a22813ada0002fd44502723a0016c288a04eb64000bf511409c5a8005b0a22813801000b5d44500100026963288a3f20040b89a5114008002d6122a22801000122b454450020020016aa88a00400048ac5511463c01003122a22813ad42700014450275a600400288a00235c000f0511409c000f05a2a2280127f0028c544502700400569288a00235c110aa511409c112d1154a228010c30003bd4450270003bd67a88a4f800800a4f511409c010015a0a228010c30402fd4450270402fd67a88a59c0040008551140096680010aa2296600100021544500259600042a802002b280008555920080080010aab200100100021556380200200077288a0ee0040008551140083a00010aa09c010011a24394450270040788728270040045c10e5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_30 : LevelN true s6_T 4 s6_d_4_30 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 2 147 0 0x1e7bc7) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_31 : List (List Nat) := rdLv WT 11 23 0x2281393814e2a944502700229d72a88a04e4e0fe8aa511409c009fd5caa228008d7154bb144500200235d75a88a04e001750aa511409c002d15caa228138005d2b45445027000ba055288a04e000af2e5511409d73800154a228139ad000b954450275cc00055288a04e33c002e5511409c010005c8a228139bb5c6001445027004b8800288a0020004d2cf5114008008005c2a228008005c02694450273762e85fa88a04e0085d2d85
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_31 : LevelN true s6_T 4 s6_d_4_31 := levelStep_fast (nl := 147) (nx := s6_x_3) (rdH 148 8 8 0 147 0 0x0) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4 : List (List Nat) := (s6_d_4_0 ++ s6_d_4_1 ++ s6_d_4_2 ++ s6_d_4_3 ++ s6_d_4_4 ++ s6_d_4_5 ++ s6_d_4_6 ++ s6_d_4_7 ++ s6_d_4_8 ++ s6_d_4_9 ++ s6_d_4_10 ++ s6_d_4_11 ++ s6_d_4_12 ++ s6_d_4_13 ++ s6_d_4_14 ++ s6_d_4_15 ++ s6_d_4_16 ++ s6_d_4_17 ++ s6_d_4_18 ++ s6_d_4_19 ++ s6_d_4_20 ++ s6_d_4_21 ++ s6_d_4_22 ++ s6_d_4_23 ++ s6_d_4_24 ++ s6_d_4_25 ++ s6_d_4_26 ++ s6_d_4_27 ++ s6_d_4_28 ++ s6_d_4_29 ++ s6_d_4_30 ++ s6_d_4_31)
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s6_l_4_0 s6_l_4_1) s6_l_4_2) s6_l_4_3) s6_l_4_4) s6_l_4_5) s6_l_4_6) s6_l_4_7) s6_l_4_8) s6_l_4_9) s6_l_4_10) s6_l_4_11) s6_l_4_12) s6_l_4_13) s6_l_4_14) s6_l_4_15) s6_l_4_16) s6_l_4_17) s6_l_4_18) s6_l_4_19) s6_l_4_20) s6_l_4_21) s6_l_4_22) s6_l_4_23) s6_l_4_24) s6_l_4_25) s6_l_4_26) s6_l_4_27) s6_l_4_28) s6_l_4_29) s6_l_4_30) s6_l_4_31)
def s6_x_4 := toC16 s6_d_4
set_option maxHeartbeats 0 in
theorem s6_n_4 : 1511 = s6_d_4.length := by decide +kernel
def s6_d_5_0 : List (List Nat) := rdLv WT 11 48 0x228138f100000c06b02700200c5500d20cc09c0100317e03483308a04e0680180d20cc09c4400212000001b08a04e06844000006c09c4400200200c83302711000800800212c2286680200200001b08a04e06c00003154c2281389f03600001b08a04e008a0000006c2281380203600c83308a04e3c400017006c09c008c002e00c5530270043000b80317ec2281381a18005c01b08a0040040b80312cc228139d500205c01b08a04e008b2017006c228138025de00001b08a00400400104134c2281380200241045b08a04e06800104154c2281381a13e0008230020020006010412cc228010010004104b308a04e40c4f801000c228138020022c006b08a0042c800800511409c5a801000a228010010003fd4452ed004004000ff611409c01001000439845100004004000ff611409c8000100022d8450272000005f8aa611409c8009f0002fd8450275dc008008006114400010010002598138f300400400288a04e3cc01001000c2282100200200144502700400460011611409c010010009cd8450275da0040000d611409c800880020018450275da004000176
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_0 : LevelN true s6_T 5 s6_d_5_0 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 82 0 0 0x800c05f206007f006400f01fc5d80ee06ca805f4401a00b0013c804e200c59806e01f903604ca5a00600b800e04c0181b143204c0270163ec01863016401a503680b) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_1 : List (List Nat) := rdLv WT 11 48 0x8a04e008008005eac2281381b00200055308a04e008a0001000c2281380400208855308a04e00800822234c2280100400200042b08a04e008008005e8c2281381a00200179b08a03400800800230c228138f10020002eb08a04e0688c801000c2281389f00800408b08a04e00890801022c2281380200232c0ab08a00401000003134c2281380212000c45b08a04e06800803116c2281380200242445b08a04e40000803116c228138025e400c45b08a04e00971803116c228010000062fc4d308a04e008018bf116c2281391413e00001b08a04e0097000317ec228138020002fc89308a04e00889af1000c22813802000bc144500200000c42a88a1e20080000310ac228138f100400c87308a04e43c78802006c228138f10040000ab08a0340080000310ac2281381a00400c87308a04e0680188b511409c0d00000622d8450270040008690c611409c0d00200023184502752800800003611409c0100000639584500200000c4b0bf61140680100000625984500200000c4b16860040006000312c2fd8450022c800001896611400400003134035845027004000019306
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_1 : LevelN true s6_T 5 s6_d_5_1 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 105 18 0 0x8130060a7a0a38d3033c0181b06604c137503602d0060168c3540191302fc018bb53f607fa00303dc81b0030a3003023c057033c1da81be06b803481341d805a00c0bb00fd22685980af1406d00b00680580329602602783330652c098) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_2 : List (List Nat) := rdLv WT 11 48 0x8a60600800800230c2288e30300400400308a004c0800800230c22813b0360400400308a00448400800602c228010010005688c308a00448459001000c2281392123a00400308a04e2d490801000c228011640020008c308a04e00800800600c228139d30020002eb08a0020004d05d51140040003b0ba3b9845027002000aa85d604e464010010003b98138ed23200800800611409c01001000bfd8450272320040003b611409c8c849002001813919004004001ec604e46401001120001845027004000e805d611409c248010004818452fe00400400288a04ebf801001000c2281380219e00144505c004004000ee611409c01001000bf58450275f800800800611409c2e0010002a98450275f60080080060044840080017e4618450020020005f918611409c011210022c18450270040045805d65f4008908010004618450275f200800800611409c012f80027fd8450275ee00400014611409c020011960518139210020000a0aa6114008008000284618450275ec00800800611409c8c8010000518450270020000a120604e008908bb0020018450271760040005d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_2 : LevelN true s6_T 5 s6_d_5_2 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 52 43 0 0x50134660cf832e0b781b0264598035412f0b305fca18db05fc81301609fa00c7181300b1b601605bc09a00690c0d82be5ec0da813) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_3 : List (List Nat) := rdLv WT 11 48 0x228138495ee00400308a04e00989001000c228138020be49000308a04e12402001196c228138020be00465b08a04e00988800620c22813802008945445027004c3c0080361140080080061c2698450040020004d05d6114010008001340358450020080000a89a611409c01001006bcd8138023a648400800611409c011212480018450022420040009a6004484008000763b9813849242004000aa604e008908010005558450270040040030d611409d860020020018450020020008c0aa61140084f80100046184500261600400118611400800800230c2984530900400400118611400800800230c218450020020008c1686114009190010004618450020020008c03b6114008248010004618011210020008c0aa660e00890801000461876802242004001186238008908010002a984500260c00400118604e4840080060a2a98450020020008c305611409c011211440018450020020008c120611447001001000481845027002001829206114bf80112100200184502700448467800611409c0112100232d84502760800800800611409d8189f0020018450276060040c8006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_3 : LevelN true s6_T 5 s6_d_5_3 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 91 54 0 0xb03638c153061800c830e2cc89830e2cc21f0260b300b00983341b710268ed06640997b066813466a04d1665ec0581349604c0b3077c09833075d40e78b33068ec19838e0db8131660d7837e41a701354058167) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_4 : List (List Nat) := rdLv WT 11 48 0x11409c2700500200184502724e00400017611409c0280002e2fd84502700a24000017611409c0280102e4198450270040040013c61140080080002a4b984502725a004000156114014010001220558450270ca01400015611409c0d12700005581392700425400800604e0144a8010005f9813805004254000bf611409c0d00512a00184502763000800800611409c0280262e00189302724e00800800624c09c028010005f98450050042c800800611409c0131600200184502700a008008b0611409c9380100010d84502700a24000043612409c02801000a2484502700a00400308a08401400800511409c2100500200184502700a00408a88a04e0040013c628c22813801000ba40ab08a00400048815628c2281380229c0018a308a04e0098a80002ac09c4f8950020018a308a04e4b001001000c22813801000c50aeb12604e27c00800628c2281380225600400308a04e00400314272c228139270020018a312811409c02801000c22813b1300200144502700ac4c00800611409c012ef0000558450270040244a800611409c0082202a2a989308a04e008008226
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_4 : LevelN true s6_T 5 s6_d_5_4 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 82 69 0 0x102c7201600c2bf0a9c2b70a7c1578b34157a00d1664059001851e13f8fb09bc28709dc2580b401850e3ec05a00d016803405a00c15805818c26708dc01a2cc25f08bd00b006848e127aa859a) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_5 : List (List Nat) := rdLv WT 11 48 0x45002002000168ee611409d9100200200184502700400400321611409d900020020018450270020009c97e611409c938010005f984502725a00400288a04e01496801000c2281380527000144502700a0040031f611409d8f00500200198388a04e49c008006114014008000763b984502724e0040003b611409c248010004e584502724e12400800626a2281380500200184502700a0040031d611409c02801000bb18450270040005f82d611409c310020002fd84502700a0005f97e660e228138050002fd84502700a0005f83b611409c028490002fd84502700a44c000bf611409c8a0050002fd84502700a008580bf611409c028023dc2fd84502763800800800611409c028900005f998388a04e01448000611409c028020002fd8450270020000a139611409c9380100005198d88a04e01400800611409c0280163400184502700a0040010c611409c0d1270020018138050040005f906611409d8c802002001813805004000600bf61140140100100025984502724e0040000d611409c3100100003584502700a0005f80d611409c0289000003589788a04e014008006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_5 : LevelN true s6_T 5 s6_d_5_5 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 65 90 0 0x861b386ce834f0cfc01868e1f602c29747d864e18780b2a006866e10d01b0cbd0c7c0194342ff0c1d0c5d006a81b0bdd0163ec0181b09bc35858e40980350b5c7d9) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_6 : List (List Nat) := rdLv WT 11 48 0x11409c2100200204584502700406c08a88a04e0040013c086c2281393b00200021b08a00400048815086c2281380227e0000ab02713e25400800086c4981389f00200021b08a04e0040008f086c2281380612000021b09211409c03001000c09c798020560000ab0271e600822801000cc9c138f30040040030271e600803001000c09c798021200000ab0271e60084a801000c498138f300400400309204e01800800512409c010060020018450420020000a8aa61141084f8010000558450420042400001561141080109500200189308a08400800800611410803001000a2281381b00005455308a04e27c0d80002ac228138022800000ab08a04e0083700002ac4984502700406c00308a04e0082281b000c2281380102205455308a04e27c0081102ac2281380212a00408b08a04ec9801001000c22813805004c9400308a04ec9001001000c2281392700400400308a04e01401323000c09c938020020007730271da49c01001000c228010010004b94450270040040012e611449c010010004b984513a24e00800800611409c5a9270020018450050040040012e6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_6 : LevelN true s6_T 5 s6_d_5_6 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 120 109 0 0x1630c01a87ae1cf84ae879e2cc387109c40735608c3c70361e3883e1df856e12f86fe133876e14f871e217881e1d7882ea1f3874ea87de0061f38405a5200d01600c002d0efc3b71f6a1d384ee80b1f600c3180b1f68030c68fb200c7d80b00621c7a02d0c60dfd40583670061b38130060cdc173859e1bb8130d9c36f5) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_7 : List (List Nat) := rdLv WT 11 48 0x9c7980212000021b09204e27c00800086c2481380212000021b09204e3cc01001000c2299500200200144502765400800800611410801001000ca18450420040040014266522282100200200184504228200800800611410800800154a2282109f0020014450420040005fa88a08400848000511410801001000419845042004004000c06114108010010001f5845042004004000736114108010010003b98450ed08400800800611409c01001000ca184502728200800800611409c210010002a9845027084008000bf6114108010010000a184504213e0040004361141080109000010d87984200400400288a1e610801001000c2482100200200144908a08400800800604e3cc2100200200184902708400800800607e3cc01001000a2281f8f300400400302759200800800511409d6480200200184502713e06c00043611409c0114000010d84902700406c00289211409c0101b000c228210020360014450270840080d800611409c4f80102210d84502700424008843604e3cc01001022a228138f300400408b08a084008008115
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_7 : LevelN true s6_T 5 s6_d_5_7 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 162 137 0 0x96e445f12bc14b892e2539430a1c49f00b28600650c50f13bc7d80b0c600c0586300618c8a0e27389fe26f8058fb0a02c1f627b89aea00618c2a80303180b0063ec0586300602c018a18fb0c600c7d80b0c60063ec31825f895e890e22b896e25384ee889e02c4bf00625b90163ec8030c602c4af00625380b1f602d00618c01a24b890e38c48f11fc31888e02c49700680b431803405a00d119c45746188be22782b40588ce00c45f202c8030169) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_8 : List (List Nat) := rdLv WT 11 48 0x9c4a806002000bf308a04ecc003001000c09c0109500200047b08a04e0684a806000c2281380200c004ffb08a04e018008002bac49813806002000bf312604e0080080011ec4981380200c0005fb12611409c0d006000c228010b200c00400308a04e2d403001000c228138022c801800308a04e0080080065ec2281392d00200021b08a04e0005f8aa086c2281389f0002fc21b08a04e240000aa086c2281389f12000021b08a04e0089f800511409c0113f00010d8450020020004b043604e3cc01001000cad8138f30040040032e665a09c798020020018138f328200800800604e3cc0100100008d8138f300412400800604e3cc010010000b18138f300400415800604e3cc010010320018138f300400400029604e3cc010010000a18138f30040040010e604e3cc010010009cd8138f30040040032c604e3cc010010003b99310271e600800800604e3b4798020020018450270040040032b604e3cc010010005f98138f300427c00800604e3cc010010007b18138f300400448000604e3cc010010004198138f3004004000c0607e09c798020020018138f313e004000436
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_8 : LevelN true s6_T 5 s6_d_5_8 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 99 164 0 0x95c5bf0031368b300602c00316600c02c598003066006293852e2678fb11dc4ff027b864e09be2db8a189ae1878b5e0c6a00c49f428f893e26386311bc537004e50d0162bf80315dc9402d24401aa02d5425f9434467) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_9 : List (List Nat) := rdLv WT 11 48 0x4502700454c0015a611409c010002b45458450272c847400288a04e008b211d000c228138020562c0ad308a04e0085815a026c228010b20022c14450270042c8008b0611409c5a801160a228138b500400458308a04e008b20b051140080009102a5698450270045380015a611409c010002a405581380212a0ac0015a604e0084a8002b404d81380212a2c800800604e0084a91d00200181380229e00400292604e0088e801000c228010b21200000ab08a0042c800015026c0084a8b200200144500212a2c800800624c00859001000a2281391d1200000ab02712a47400800511409c4a91d00200189302723a00400292611409c8e801000c228138b51200000ab08a04e2d41580002ac228138b512a00400312611409c5a801000c228138b508a00400308a64e09c5a801000c228138022a60000ab08a04e008b2095000c09c010950022c1445027004254008b0611409c8a00600005584502766400800015604e0084800011e05584500200c00048815611409c8b006000055845027004cc400015611409c0114e00c001845027034000478156
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_9 : LevelN true s6_T 5 s6_d_5_9 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 100 184 0 0xcce60c657189c19948030661cc63f18dca9873191c62f5063f2231788031534018bfe2e386b02606c5f706b181c5ef0c1e2f389b0c0e2f380350266ac60f400d06ad173d294018b9e20b8b3006a02c24f00303980310bc42700b0d62df80b) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_10 : List (List Nat) := rdLv WT 11 48 0x11400859001000ce5845002164004003386114cdc010b2002001845002164cd80080061140085900100003584500216400400017611400859001000b798450021640040022f6114008590010000ed8450020922c8008006114008590010000a1845002164000ad01361140085902b00056984502766a00400288a04e474158002b4c2285911d00200144502716447400800611409c8e8002b404d84500216447400800611409c5a801000cb184502716a004000ee64c4228138b50020018450271da2d400800611409c5a801000cd184502716accc00800611409c5a8010007b184502716a00448000611409c5a8010000b184502716a00415800611409c5a80100041984502716a004000c0611409c5a8010000a584502716a00400028611409d9980200200184502716a0040017e611409c5a89f00200184502716a00400023611409c5a84900200184502716a0040c800611409c5a82b0005698450b516400400288a04e2d459001000c2285b8b50020014450b704e2d400800611409c5a8002b404d8450b50042c80080061142dc5a80200200184502716a474008006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_10 : LevelN true s6_T 5 s6_d_5_10 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 75 205 0 0x6680314d58330034d5803066183c6c7191d181c6cf231f8bde3678b343678d8e200c2f38d8e2cc65f400c05865e00d217b80b552500633b8b318dc33b8034317a2cc) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_11 : List (List Nat) := rdLv WT 11 48 0x9c0109508a0005fb0271a40084a80002ac228138026840000ab0271e20084a80002ac09c0d09f12a0000ab08a0042540009102ac2281380229c25400300212a0040009602ac22813802000cf5a0b08a04e00800015680c09c0133f12a00400302700453c4a801000c2281380102c054aeb08a04e004018152bac22813801466054aeb08a04e004be0152bac228138010004f0aeb08a04e4f80081602ac2281393e0000580ab08a04e4f80200002ac2281393e00200c0ab02713e004000152bac498010010000544d308a04ecf80100002ac498138d20040000ab12611409c0100067ac22813b3c0040000ab12604e3c40100002ac4981381a13e0000ab027002000600152bac498010010002580ab08a04e008008cb2b4c228010010005684d30270040040015a2aac22813b3b00400400308a04e26c010002b4c228138022a8000ad308a04e00800152511409c010002a45698450270ca0080015a611409c0d0002b42a984502703427c0015a604e0084f8950020018450270340084a8006114008590010002a984500213e2c800800611400859001000ce984500216458c008006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_11 : LevelN true s6_T 5 s6_d_5_11 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 77 225 0 0xa50c0cd50421f80b554598e31862cc727080b1c7d198e5e38b8058e4e1a1c3670dde16600616636f8dae60c0cc65f006373833197c66f193c438f859a00c71f459a0d9d) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_12 : List (List Nat) := rdLv WT 11 48 0x138ed0340084a800604e0680109500043181381a1e20084a800611409c010950001998450270ca0084a800611409c0d0950002a981381a0042540017e604e0684f895000a2281381a13e2540030270340084f895000c2281381a12a0009cb08a04e0684a93d000c2281381a00425409308a04e06801095022c09c7880212a00400302703427c4a801000c09c0109500004c8330270340084a80020cc09c0116a12a004003027004004000c02d2c09c01163002000603027004254000c0070c09c01095056000603027004254000c0026c09c0d00212a00060300212a00400096504e0084a80100025980109500200060096615c0084a80100030181380212a00400166604e0084a8001805958138022c8254000c061140084a80100025987680212a004000286114008b18010000a184500212a00014038604e0084a8011800a181380212a00400343604e27c4a8010000358450270342540000d604e2200109500200181389f12a00400017611409c0d09500005d81380212a0040b906604e0084a80100058981380212a0046009c60042540080002a26981380212a580000156
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_12 : LevelN true s6_T 5 s6_d_5_12 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 101 242 0 0x22fc38fa38f90ae914e489f0e3e51c7d55485f213d1e7ca1578b31262dfaa837f1e9c837401a8f9e1f1c7ff1fdc81f1fbc817479f5550263f38fae7cc09a00d50363e78031f1c0d9ab026a7cc01a3db893006a11b8f4e08c79f03602d500650c78f) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_13 : List (List Nat) := rdLv WT 11 48 0x9c010950020004d300213e25400800134c5180109f12a00400302700427c4a8002e8c09cb980213e25400302700425400800116c228010950020004d308a04e5cc01095000c0084a8010000ec77302713e25400800076c09da680212a00400302713e1244a801000c09c0134c12a00400308a04e00800800696c22813b4a00400400308a04e29401095000c09c0109f002000b4b08a00400400169076c228010010001e8b4b0ed004254008002d2c09c0109f2c600400302700458c00800674c0084a96300200077308a00458c008002d2c09c010950020019d302713e25400800692c228138022e425400302712a004001392fcc22813801000d249cb08a04ed2001001000c22813b3013e00400302766027c4a801000c09c4a93d002000bf308a04ecc09e801000c22801095002001a3b02700425400913000c09c0134612a0040030270042540080068ac0084a8000703b941380213e2540003861140084a8000705a581380213e25415800611409c4d80212a00181389f12a00400014611409da200200200181380212a0000997e604e0084f89500004d81381a004254000ee6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_13 : LevelN true s6_T 5 s6_d_5_13 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 83 282 0 0x47b91de2af912e4ab929e3938aae447a38f8e3e90ee2cc49918e393927e4538e4e251c727003224fd16641781b0160018937459a493922e19fa500685980d918e24c06d26ad229c499239d16638f80310ce8e3e457918e2cd) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_14 : List (List Nat) := rdLv WT 11 48 0x450270040000ab50611409d4a0020000558138020020006013c604e009a78010003018138021800a05f815615c008000c017e0558138022c000060015604e008228001802fd84500200030048815604e3480100018005584502700488000015611409c010001ca0558450020002585f81561140084800012c0558450020002580a81361140680100012c0558450020002580a9686114008000962ce0558010001802585f8156114008000962ca05584502712e000600156114008b200012c0558450ae00459000015611409c008002780358450010000544d00d611409c9d8010000358450270040009801561140080009102a0358450270046f800015611409c7880002a0358450270ca0000a80d604e22001090000055845027034220000156114334010010000558450270020000b93c6114008000171220558450271e20000b815604e0040b81515441981380202e2fc0a906611409c0d01702a4198138022da25400800604e008b789500200181380212a0040016e611409c0109500232d81380269c25400800604e0084a938000a09c010950020018fb00212a0040009a5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_14 : LevelN true s6_T 5 s6_d_5_14 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 100 299 0 0x20160064d781301b02600d026267c06c016413a02650c81f48170cb203c4807009931e3f3a1f7c0d8331f5c04c01873e3df9b316600c2df25fcd590368f6e24c20058030b1c3587a701608c727235c01a48389b23fcf9916e00c92f247c6ac237c86f1efc7af5) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_15 : List (List Nat) := rdLv WT 11 48 0x8a04e4502480002ac228138022c02c00ab08a04e450010b002ac2281380208a2c05fb08a04e008229ee17ec2281380212032c0ab08a04e008480002f6c228138021200009e308a00424000015134c22813802120001aab08a04e4ec01090000c2280100012205455308a00427c0009102ac2280100046c2440ab08a0040000709102ac2280c0020002440ab08a04e4584f80002ac228138011960500ab08a04e00400014278c22813802000d500ab08a04ed4c0100002ac2281381a004001a930271e2008000151dcc09c768f10040000ab08a0040000a885511409c0100002a2158450f10040000a88561143f0788020000558450276a20080001561140680100002a2158450270ca0000a8aa611409c0d0cb02aa2281381a0004f14450270340009e015611409c0d00002a2658450270340000a88b611409c0d13b0000558450270ca00809015611409c0d09f0240558450271e200808815611409c3280202205584502703427c0881561140080080002a21584502703400465815611409c0d0010004f18450270344ec00800604e008008002784198138d20040000a9066
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_15 : LevelN true s6_T 5 s6_d_5_15 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 99 311 0 0xa370c5d287c507a50380b28600ca1819eaa819e06c29a6ad03610c3d80b03620162cc98725dc7871cdc0ec0cf033c9cf233c34c9e7277c805916e39781b0402c2cc016806c88716636c8771761664df90be80b215c84f07642399b0364058b30361c3a00b) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_16 : List (List Nat) := rdLv WT 11 48 0x4502730c0040035c611400800800310a228c3002002000c4308a00e00800800310c22813807248001445027002000c397e611409cc30010005f984502700e4e0002b0711409cc3001000c228138070026554450070020004d288a04e00465815076c2281384900232c0ab08a04e0086583802ac2281380205632c0ab08a04e00822801196c2281380200232c24308a04e008158002f6c228138026b600400308a04e0040013c2fcc09c010010004f0bf308a04e0040013c076c228138490020009e308a04e00800038278c228138020560009e308a04e009ad001000c22813802002001acb08a04e0080013c5a2c09c0109f0020009e330711409c00800278c228013580020014450270040000b182611409c0135700060984502700401000182604e0084fb4f002001845027004d3c00816611409c0134f00200d8450020000580a89a660e2281393b00200184502727600800816611409c9d80200200d84502700432c5f815611409c0100017e4f18450020002fc0a89a611409c9d8020002fd845027004d58000bf611409d4100200005584502722827c000156
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_16 : LevelN true s6_T 5 s6_d_5_16 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 77 327 0 0x6567aa07604c0ad72b1c567a801a16652b83b00b4aaf03648a2f4417202d286402c59800b4598356aa036a093a127a4df80b147e50d) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_17 : List (List Nat) := rdLv WT 11 48 0x8a0040040010551140097780100041584500201200400105611409c0480017e2a9845027012240000aa611409c01009000271845027004d8000800611400804801000259845027002000cc97e6114004000161340358450270340040b08b61146580100100060198388a04e65800800604e0089c0b8000d7d813801170001af987604ed78008b8318001801001170000c928020022e0c6000324c09c008b8318001afb0270040045c18c116c09c011241700014138022702e00028020022e00009a500427c008b80002698138020022e045a82700427c008b8116c228010011700004d30270022e00035f154c09c4f801170001afb0270022e0001872fcc22813801000d7cc3b08a04e008920b8000c22813b5e13e0040030276bc27c008b8000c09c008b8318000bf330704e0045c18c000c22813b5e00263000308a0040045c000324c228138020022e045b08a004490ae00051140089c15c000a228010012b8655445002002000c0288a04e004001876b8c22813807270001ae335d11409cc3001000c2280380100062144500730c004001886
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_17 : LevelN true s6_T 5 s6_d_5_17 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 114 350 0 0x47e023850c599026013a972e6ccb0716636cb570bb03b2963e06cb2f2f7d541da974e8132c7ca00c28c0032cbcb1f0830035297ca0ecb3f4aaaa2c5c6ed2c9cad72c3cac75280019bb226006376913293c1d95ae57f959e06d2bbcae741d813) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_18 : List (List Nat) := rdLv WT 11 48 0x114060010010002158450270040040036561140680100100068984502703400800364611409c78802000031845027034008d1800611409cd400200204584502703000848011611409c008175ac2a9845027002000d00aa611409c009a16c6001845027248240000176114004000171222a98450180020000b891611409c008171382a984502713e0040b89c611409c0d00202e271845027004004b109c611409c0100902e2718450276c40040b89c611409d6a00102e271845027002001b0a88a0020000b88551143c40080002e2158450271e20040b90e611409c878f100205d8450271e20040000d61140680080002e2158450270340040b90e611409c0d017138a2281381a00005c4e308a04e0040019d218c2281381a0020004eb08a04ea500080002ec2281380100005c72b08a0020000b896154c2280d00100005c4b308a0020000b8963aec004000c002e25855308a3aa0040001712cc2280100100067048b08a04e0080099c138c2281381a0006705fb08a04e06848000338c008008001806704b308a0040040019c12cc2281380233624000308a19a008008005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_18 : LevelN true s6_T 5 s6_d_5_18 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 104 385 0 0x623997e0ec018cb026657940da02c0180b006653916664f8035056a80b0f661f80b046a7ac00c4cc00c977015cc471a6a62b989e00d204d07600606380b008cc1743da03630bc516606d00301604b80180b2b602602783332656c098c0f305c81b02656d) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_19 : List (List Nat) := rdLv WT 11 48 0x8a04e1b001001160c228138180040ac58308a04edd0008006e6c228138180028cd4450276e40080081765f46a001001000689845002002240001a2611409db880212000184500200200048b7061146a0010010002458450180040004880c6114060008001220358450270040040bb64611409c01001000dbd8450270040046580c611409c0136e0020018450270045800000c611400800091018a2280100007003077308a04e00800183018c09c011a30020007730271da008d1801000c09c011a3002000bf302700427cd1801000c22813802002001b6b08a04e008d1800070c228138023460ac00308a04e0040000c2bac22813802056000d5b08a004db000800511409c0136c0020018450020d4004000ee611409c01001000dad845027004da800800611409c0106a0002fd845027004da4008006114008008000266898450276d000800800604e6a00100017e04d845027004d9c00013611409c0c00216004d84502700468c00013611409c0100035604d8139a81a400800800611409c01001000d998450271a40080000c611409c01001040691845027030008100bf6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_19 : LevelN true s6_T 5 s6_d_5_19 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 56 408 0 0x606c25816302b005a4302681b4098cef19de06c05a64b80d99be50c2199be200ccb740984b02600610c00cccf316166a331d) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_20 : List (List Nat) := rdLv WT 11 48 0x11494001001000689845002002e00001a2611400800800344dfd8450026fc004001a2611400800800344df58769a8004004001a26114df001001000689845002002000e69a261146a066802002001845027350008d6800611409cd400219e0018451d5004004001a26350008008000703b98450020020001c1a261140080082b0006898139a800400400183611409c01001000ded8450276f4008008006114008008003566898451ac004004001ab61146a00136c0020018450273502d400800611400800800344dd9845027004000d5b76611409cd40970020018450276f200800800611409db8802032001845371004004001a261146b1b8802002001845002002de0001a2611409db88026f00018451a800400400377635000800800154689845002002000551a2611409cd400200232d9839a8004004001a2611409c010010166558d40020020005f9a263586a0010010002fd8139a80040ac000bf604e6a00100017edd98139a8004004b000061140080080017e6898450270040adb3800611409c010016ea00184502735045000800611409c36114002001845027350008008b06
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_20 : LevelN true s6_T 5 s6_d_5_20 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 88 416 0 0x268ed48134668cb204cc58cb4098034766b39abe68f8b302640d80b500d98b001804d198cb353cd0702606cd2f351c281319669f9a6e693a345d03664c0199aea0d1f02680b49604c0368cb343cd07026a) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_21 : List (List Nat) := rdLv WT 11 48 0x6dc4502700406c00308a04e0080d800712c228138020360016fb08a04e008001bc026c2281380228000009b38811409c0101b000c22813802036c6800308a04e0080d800218c2281381a004500003027036004000aa20cc2281380270e004003027036004000c0154c2280101b0020004b308a0360040009a01ac2281380200200098308a0040040010701ac2281380227e00006b08a04e1940d80001ac2281381a28000006b02711006c00800154c09c440022800040030271100080d8003d8c2281381a11006c00308a04ee180d801000c2281380270a00400312f04e008a0001000c4bc13802036000f6308a19a0080d801000c22813802002e1000308a04e0080d801196c22800800134035c1308a04e70800800704c22813b8300200006b08a04e00800130704c22813802000b7006b02711000848000704c228139b300400400308a04e008001d0704c4bc13802120001c1308a04e6c801001000c228138020006f1c1308a04e008a0000704c6bc4502700406c00308a04e009c0800511409c0101b7020018450270040805f80d625e22813802002081845002002000d11d76
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_21 : LevelN true s6_T 5 s6_d_5_21 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 66 435 0 0x50062ccdff40183181b111c8180be40980066f79bae6f39b9e377c0da377c05a81b200c802c1f61b8e00780340d9b7e6cf805a00d369cdaf501606d) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_22 : List (List Nat) := rdLv WT 11 48 0x8a084008000bf01ac2282100212000006b08a08422001001000c4bc4504200400400308a0840080e000511409c0101117e0358450270042400880d611409c4400200204584502772606c00800611409c01392002001845027036684000aa611409c9201b0002a9845027036004658aa611409c0d8012f82a9845027004e4400800611409c0139000200184502771e06c00800604e008a00010003b98138ed0045000080061140080080020ea2281380200200083b08a0045000080020ec228de80228000400308a04e00867940000c2280101b00200083b08a004004000301dcc228138010000c055308a04e009c7001000c2281386e00200055308a04e0080080071ac2281380271800400308a04e06c000aa3d8c2281389f036000f6308a04e008001bc3d8c22813802280000f6308a04e6ec0d800511409c0101b27e00184502700406c0038b611409dc500203600197d08a04e06c000aa65f42281389f03600197d08a04e008a000061140080d8000703b98450270360001c0aa611409c011400000e18450270360ac000aa611409c0102b0006f1845027004500158006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_22 : LevelN true s6_T 5 s6_d_5_22 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 79 450 0 0xd3a3ce870c680b1f68030c600c7d8030c69016431803016003399d01681571cbe8031c2e0e5c067395c0982ae727a8db055c1572860ab85b7389ce2f16bce47387ce3f2805801aa8db385d1c1e2cce07) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_23 : List (List Nat) := rdLv WT 11 48 0x4502713e33c0000d611409c248cf00003584502711000867800625e2281380219e00184502709c008678006114e501380219e00181388800400465a88a04e22001001196c2281392403800006b08a04ee5c0080001ac2280081c00026806b08a04e5cc0e00001ac22813b9600200006b08a04e7080081c000c09c4f80100027806b08a04e0680009e01ac09c44002038000f6308a04ee540101c000c2281381a1100700030271100080080013cc22813802002070cab12f04e0040e000154c22813802038000e8312f04e0080e0003d8c4bc4502703407000312f04e0080080013cc2286680200207000308a04e7540081c000c2281380219e07000308a0020004d00d086c2281392d00200006b08a04e00800130086c2281380237c00021b02711000848000086c4bc1380212000021b08a04e27c0e000086c2281380200027821b09211409c0101c000c09c7984900200006b0271e613801001000ce50138f30040040030271e60080081c000c09c7989f00200006b0271e622001001000c4bc138f300400400309204e0080e000512409c0100103800184504213e0040000d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_23 : LevelN true s6_T 5 s6_d_5_23 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 104 468 0 0x10daf00610b01677f8019dde40cf170060166db9e2e06d00b25602c01801600603600b00632c00ceff3b5cd98bb3a9c599d4e77ba74f85be6dba74b81b39bce8f36fcde7399cdc73a1c2d7373d3bbcec739fd4edf39dcee700b3b1d4eaf0801a405aa00c058139fc487) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_24 : List (List Nat) := rdLv WT 11 48 0x4502700433dcc000611409c010cf00041984502700433c000c0611409c010cf0000a584502700433c00028611409c0139800200184502700433c001ec611409c010cf12000184502700433c0002c611409c010cf05600184502700433c0c800611409c248cf0007358450cd00433c00288a04e334010cf000c2286800219e0014450d004e00867800611409c678000287358450cd00433c008006114340010cf00200184502700433cd6800611409c2480119673584502700232c0a1cd611433401001196a228138cd00400465b08a04e754008cb511409c010cf196a2281380219e00465b08a0020004d00d39ac228139c2002000e6b08a04e004001c601ac09c44049002000e6b0271100040001439ac09c440cd004004003027110008009ad000c09ce1802002001497827004004d680061143344f8010000358450cd0020000a00d611033401001000a228440cd00400400312f19a00800800511409ce38010000358450273aa22000800611409c4f9ad0000358138880046b400288a04e220011ad000c4bc1380235a00149788a04e008d68006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_24 : LevelN true s6_T 5 s6_d_5_24 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 93 484 0 0x5202d4019f6e06cf871f6e02d1efe81b00b2167cb9633e1c859f3e7bfa3e5d00b42c689efe202cf573c7c818131663d3c819ece7a38f5f3cfc958f673cfc05a8133667af940583669e4e943c9d405a77381b) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_25 : List (List Nat) := rdLv WT 11 48 0x25e0080080012c03584502714a004001cd611409ce4001000735845027004004581cd611400800800122735813802002000c19cd611409c013a0002001845027002000e3288a04e004001c639ac22813865002000e6b08a04e068000bf39ac2281381a120000e6b02711000800890000c2281381a11000400308a19a0080080073ec228669d400400400308a19a0080080017ec2286680200224000308a19a0080080073cc22866802002001ceb08a73833401001000c22866802002e6c00308a19a008008005d6c2286680200200127308a19a00800800070c228668020020ac00308a19a00800800050c22866801000050e6b08a19a1240080039ac2281380273400144502738e004001cd611409c0080038a7358450270926b4001cd6114334011ad000a228138cd0046b400308a04e754d6800511409cd68000287358450cd004004d6800611409cea80135a00184502700433c0032c611409c010cf0003b993108a04e00867800611409c7680219e00184502700433c0017e611409c0109f19e00184502700433c00023611409c0104919e00184502700433c003996
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_25 : LevelN true s6_T 5 s6_d_5_25 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 111 508 0 0x47603681ba05e64d08741bc00d07f1f8e0ab904701b01600c32d01701681f8cb405cfaf3e9c883b80da0ee80340da02c157465a02c536632c02d36600c658f5f403cf9f4f67026a04e7cba03e64d0073e3c659e8e81381b4813a01e202c0d9405c059e7e80781b5101632c05a381c9bfe5) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_26 : List (List Nat) := rdLv WT 11 48 0x9c440010003000a302703422000800180c2200100100025941388800400400096611000800800180259857088004004000c0604e220008001805998139d5110004000c0604e220010010005958450880040040009661da220010010000a18451d4004004000286114220008000500ed81388800400460028604e22001001000d0d8138880040046008b604e220e980100003581388809c004000aa611422000800134035845027384220008006110008008001220358138881760040000d611409c00ba70000358138f11100040000d604e068440900000358440020020004b00d611409c00800744e99845027002001d280d604e70c44002002001813888004005d2000611409c0100e3a0035845027004944e800d611409c011ee3a003584502700405ce800d611409c010002607418450270047000700d611409ce000001c0358450270307000000d611409c011c002e035813802120000e800d625e008008001220358450277460040000d625e09c5d80100003589788a04e004003a2611409dd08010000358978271e20040000d625e09c0d090000035813802000300e800d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_26 : LevelN true s6_T 5 s6_d_5_26 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 66 529 0 0x8a3a1fe89fa03baaa813445d10740604d54058b343dc01a1de2ccd98135406439d250c32d5087878035540d84b05606d07f09077) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_27 : List (List Nat) := rdLv WT 11 48 0x22813916110004003088004004000381dcc228010010000e0ec302711000848000070c09c4400275e0040030271100084802b000c09c44002002eb800308a04e0080080075ac22813bac00400400308a04e26c44001000c09c440020006f0f6302711000848000756c228138020006f1d5b08a04e77844001000c22813baa00400400308a04ee5401090000c09dca888004240003027110008df8003d8c22813b950046fc00308a11000800800752c09c44001000050f6302711000448000028c09c4400212000009b08a04eea001001000c09c0d0880020007730271da06844001000c09c0d0880020008630270343c444001000c2281388800200033308a04e19444001000c2281381a1100005fb027034220008003d8c09c0d08812000144502703422048000604e06844001120001845027034220001bc611409c0d08837e00184502703422000812611409c0d0880020458138f111000800800604e068440021200018138880020000a106604e06844001000419813888004004ed000604e008008001807618139d4004004000c0604e220008001800ed813888092004000c06
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_27 : LevelN true s6_T 5 s6_d_5_27 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 89 554 0 0x6c91a3de83fa47e06d473d07f246e83f8059290fa44e907a06ce1f5016a31ea0ee8eba0ee00c8f79479c83ba83ba2fea39e51c720ee541dd55518745dd01dca6ef81b24678baa8e6701fd1675006a1ee04d0ef449d11f) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_28 : List (List Nat) := rdLv WT 11 48 0x8a0020006009a01ac09c0100100030098302776600800800180c09c5d80100030006b08a04e0052300001ac2281380100039406b08a0020004b0aa01ac2284f80100025806b08a0020004b01401ac2280d00100025806b08a0020004b00d3aec2280080012c75806b0010003004b0aa01ac2280080012c59806b08a04e288000c001ac228ea80100025806b08a15c7540080001ac09cf1088004004003027110008009dc000c09c44002002000b7308a0040040007a3b0c3b444002002000ec30273a80080080073ec220ea00200200077308a3a8008008003b0c09c44002002001cfb027110008009a1000c09c44002002001d9302711000800bb1000c220008000763b94450880020001d9d8611409c52888002001845027110008008b0604eec04400200200181388837600400282711000800800716c09c01001120000ec30273a800800890000c09c440011200001db02711012400890000c22001001000245413888004004000916110008008900002458a208800400448000604e2200089000077d81391611000448000604e22001001000271845088004004000916
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_28 : LevelN true s6_T 5 s6_d_5_28 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 106 584 0 0x2612af00606c0068a7a02650d451d13f03344dc512f009a53e88ba443c598cb441c04c05a50e92b47fd07f49fd01a2ae2cc002d01b02cd1ef246936648c93b81b477c058d9a45e90b805a47e497d1cf5257481d19725fc0875546fc547493d24746dd07f14fd41dd077519f) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_29 : List (List Nat) := rdLv WT 11 48 0x8a0022400009a01ac2281397312000006b08a002000488aa01ac2284f80100024406b08a0020000709101ac2281389f002001dbb08a04e6f800800154c2281389f37c0040032fa11409c011be000c2281380237c00407308a04e008df00102ec22813801000ed806b08a04e0085801301ac228138020004c009b08a04ed4c0080001ac2281381a002001dab0271e20040000d1dcc09c768f100200006b08a00200006885511409c0080001a2158450f10020000688561143f0788010000358450276a20040000d61140680080001a2158450270ca0005f80d611409c0d0b001aa2281381a0004c14450270340009800d611409c0d0001480358450270340004e00d611409c0d1be0000358450270ca0040900d611409c0d0900240358450271e20040880d611409c328010220358450270342400880d61140080080001a2158450270340085800d611409c0d0020004c1845027034008df000604e008008002604198138bb00200006906611409c008007680358450275280040000d604e004600281540358570010003005500d604e74c0080018003581384e002000600aa6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_29 : LevelN true s6_T 5 s6_d_5_29 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 95 599 0 0x311c59a311ca1aa647a9b5e967a00316600606c987023d0df423c34cc47311d2df47dc0ed2f74bbc801a3be8438b30400c06c00682cd1af03610d19f046036967a30e80345fd1771a68b799b16640180d9cde800d01695f8130b302602d) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_30 : List (List Nat) := rdLv WT 11 48 0x2281391403a001445027004000f89ec611409c011f00007b1845027376074002afa11409c011f0000c2281380203a7fd44500203a00048a88a04e005de800154c22813a8500200006b08a04e4901580001ac228139d300232c06b08a04e490008cb01ac2281384e00232c55308a04e1380097c154c2280080046c26806b08a0020005f89a01ac228138011602a806b08a04e27c008b001ac228138011600ec06b08a04e124008b001ac228138021600e006b08a04e008158b001ac2281384e00400458308a04e008008b00a0c2281389f002000f6b08a04e124008003dac22813bbc00400400308a04e00400130154c2281389f00200098308a04e00400130076c2281384900200098308a04e008001303d8c09c010010004c0f6308a04e00800130070c2281380205600098308a04e00800bbb000c22813802002001dd308a04e0040013059ec09c010011200009832fa11409c01000260c229dc802002001445027002000071ea611409ddc0010007a9845027030004001ea604eecc010011200018450277660080080e611409dd980200205d8450272482400000d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_30 : LevelN true s6_T 5 s6_d_5_30 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 76 614 0 0x13d74f1d3cf2805a98f8d301b4efce5f475a75ea71e9c3a200653971668034a194ddc00ca1914ee7200d28606c001a06c36618d542cd32f) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_31 : List (List Nat) := rdLv WT 11 48 0x8a00400460096138c228138020025984e308a04e008b20c0138c228010010002584e308a04e008b2000138c2281380200080cf6308a04e0680100e138c22801200002000bd32fa11409c01200000c09cdd8011a2001e0b027004344003c13e2c09c013c01a2000fb3002002344001fc5004004688003ec7f18138021a2000fb3c1604e008008d13ec27181391400234400282737600468800500400468800122a008008901a200048b0270040046889c504e008008901a227184500200234400091604e008688007822fd813802120344003c1604e008688003e27b1845027004001e09f1611409c8a0011a2001845027004f0048000604e009e00901a20018138021a2000fb1ec65f409c010d10007d9845027004f00001f66114008008d10007f18450270040046889c6114450009cf000a228dd80139e00144500200273cffa88a0040040017a511409c010003e2ef9845027376074003be677e228138023e000184500203a000f9288a004074f80003e4c228138023e0001df308a004004001f25114008f80010007c984500203a004001f26
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_31 : LevelN true s6_T 5 s6_d_5_31 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 111 635 0 0x267ac0da335513c08c34ca2cd417509d4cf51a6aaa4ba04d4172803133000d427505c46c02d32713fea8d350dd2aaa940f396541f4f5d4074f1d4a000672c3d8058e5a62e34c9f70f69eba7fe2cd3cf51a69f3a7be04d3cf0069469813) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_32 : List (List Nat) := rdLv WT 11 48 0x450022c800400161611409c010010008618450022c80004b15a61142b8011640005698450272c8474000c0611409c011641802c181380200200084a07604e0080080018085d81381a000300848aa611409c010002123958450270040006008760040040010912c2a9983802002000848966114068010002122598450020004244b168611400855801000a09c0080021259855308a04e00084966026c2281380100059909b08a04e00851000212c2281380242400400308a04e0680010939ac2286680200200084b08a04e00867800212c228139d500042409b08a04e0080080041ec2281381a00058884b08a004004001092c2c2281380278600084b08a04e008001092a2c228138ad00400084b08a04e008b2000416c22813802000821445027004590002086114008b2000212259845027004000602086004004000c02102a99838020020006010864720080080018042180100100030084236611400800800210599845002002000841cd611475401001000421845002002000b11086114f080100100025984502778400400162604e008008c01382a98450270340086009c6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_32 : LevelN true s6_T 5 s6_d_5_32 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 130 670 0 0x103600c7d759dcb2f833553d66f02660d54a9aa7e6ad63f58dd657591d4f7401a06c01ab1781b56fd59758dd61f1969ab52bfe0ccc1abeea6aca940cd2baeae3ab3eae7aa9feaa1e459900680ee03632d541d569d00640bf4c3f003e2cd55dd56f55555475066a8baaa480de06d196007c0daa7b9eb4c3f) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_33 : List (List Nat) := rdLv WT 11 48 0x228138020002fca8b08a04e008b2113000c22813802120000a8b08a04e2b401090000c228138022c8000efb08a04e008b200068ac2281396400005055308a04e27cb2000028c228138022a60000a308a04e008b20bb000c228138ad032001445027004590000ac611409c0116400054984502700459000010611409c010010003958138022a6000600bf604e008000c017e5458138022c8300140bf615c008b20001802fd8139640003000a0aa604e008b20bb00030184502700459000231611409c568190003018138022c8000600ac611409c010001805498450270045900021c61140080080012c5458450ad004004000966114008b200012c2fd8450022c8240000966114008b200012c0518450022c8064000966114008b20007882598450022c88c8000966004590000c012c2fd8570022c8004000aa61142b8010010005458450ae15a0080080061142b801164000051845027002000b3151611409cb20190005998450272c80000a1cd61143340116400200184502700486800800611409c0116400232d8450273aa5900c800611409c568010005898450272c8000b10146
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_33 : LevelN true s6_T 5 s6_d_5_33 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 95 720 0 0x6270060ccdff5cdca19bfead3e5727482b838018058035c7c02c00c0dad6eb7bab1eb8baddeb5fab87aafe96e7066b57ad1e803016a3b2867efadde04ca1965f53f7d550268b35adcfd74a1a7eb9687400d6a75a7d69720169555fd67f) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_34 : List (List Nat) := rdLv WT 11 48 0x23911409c5a801180c228138b50023003d308a04e2d4008c0050c2285a80100025944502716a0040009661142d40080018025984502716a004003c861142b85a801000a2285702716a00400308a15c2d400800180c228138b5002001a1b08a04e2d40080049ec228138b5002000b2b08a04e2d4008c020cc2285a8020020004b308a15c2d401001000c228138b5002000b3308a04e2d4008002c4c2285a801000258ad308a15c2d4008002b4c228138b5000594ad302716a25400800180c2285a8b200200060308a16e2d400800180c228138b500200084b027004004600b0154c228138021802c009b08a04e068010c0160c2280100116025944500200230058096611409cea8020022c1845027004300581656114008008001602598450020022c04b15a61142b8010011605698450270042c0b295a604e0084a8011802c1845002164004600b0611409c8e8011802c184502716a004600b06114008b2001000269845027004004003c7604e008b2001000555845027004004003c6611409c2480100054584502778a00800800611409d0f80200200184502715a27c008006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_34 : LevelN true s6_T 5 s6_d_5_34 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 112 745 0 0x2ac23a35b8d2e34bb0beaab08e901680346b7469f1a7d480b1006abf78cb5d7d459aeaeacceba7a869f1a5c69f1a5d57cf5f1d7a755efc01a10eaabcfacbe04ca8035ddd7675d7d65f0261cd5d5ca98134bb7ae9ea0e600ca5a22a00606c01ae7eb9b943) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_35 : List (List Nat) := rdLv WT 11 48 0x8a0042ac008002b4c228138002cc56809b08a04e0680015a39ac22866802002000ad308a04e7540015a026c2281381a000588ad308a004004001612b4c2281389700056944502712e0080015a611409c0111d000595845027004000b2a30611409c01000410569845002000258b295a611409c4b8001805698010950020004b15a615c0084a80100056981380212a000b295a616e0084a8010003018010b2002000600aa660e008590010003018010b22c6004000c06114008590011808bd845002164004001666114008590010007358451d50042c800800611400859001000589845002164004003ca6114008590002ca569801095164004000c064722281391d00230184511d0020004b288a23a004000c012cc2281391d00059544502723a00400165611409c8e80018059584502723a0046010661144740080012c5698450ae23a0040015a611409c8e8002ca56981389523a004000c061142c88e80100030184502723a0040010961140080080012cf258450ae004004003c96114ca80100100030184502700400460229604e2d4008001803b98138ed16a004000c06
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_35 : LevelN true s6_T 5 s6_d_5_35 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 180 790 0 0xce7b21ec03813553d78f1fbd5a7681d6af196843872f03303632c05a0deae3af4eb47a3cf83cb8b3607c1981b126ce3b35e0cd94f59075ffd9e70d6bc3b3decfbb3cecabaab33aac7affecd383363dd7f75dfd9d71f9d92f5e7c0daa8e8331f7d91f5e5c0db1debf787d75ddd639c099667d8df1367cc00d9bf20cc018330060cc5983300638b833409accfb1aebb7a00cf9a00d432d592f59dc59a555400c59aa8c778d3eb3baeceb1ce8d2eb37ac6fb1aeaa00d1962cd0068b3599c5371a7cfdf62dd14bd1a5cfd70134c4fb0bec4b80b) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_36 : List (List Nat) := rdLv WT 11 48 0x307004004000962cac2280100012c5945fb08a0040004b165028c22801232000258b2b0020003004b16517ec09c008002cc594553027004000b316517ec22813819000598b2b08a04e008510002cac228138002ca050e6b08a19a008008002cac2281380219e000b2b08a04e0080016538ac228139d5032000b2b027004000b116517ec228138002c45940a308a004004001612cac2281380200259445b23911409c008c5180c8e41380118a000603027002314000c046cc228008c500025944500118a00060096611409c008c51804198138970003005fa88a04e25c000c017ec8e44502712e00460308a04e25c008c0024c2281389700230119b08a12e00400096511425c0080018025984502712e004000e5611409c4b801180419813897004000600bf611409c4b80018005184509700400400096611409c4b80100059984502712e00400162604e009a70010003018450270048800015a604e068000c02b42a98450270040007295a6114008000962b404d84501a0040004b15a6114008000962b45a1845002000258b395a615c008008002b42a98450ae0340080015a6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_36 : LevelN true s6_T 5 s6_d_5_36 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 199 833 0 0x1465b52ebcfb48eac5ea83369fd627036d3b80b2cceaf3ae3eb33803166d1fab7e87facfeda780b19622b0e80581b68dd6a7565d166d179fb166ad87aab60ed7789b036066196d77b5cea419ab5ce06c39a06c0cdab76a7da7700d83369bda370d6d2fa8d2fb52e5e5c0d833556a3d4b50e0169a472931e2b3ae0cc0d940581b68fd01656c0d80368dda47036acf3906604cadabce02ca99e70366ad036bebb41e5f3c65833209d561c81f196be381b5b9c8170cb5efc0d901ecc3af6e0cc09a403b2febd781b5b7da0f587c55ff0b3) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_37 : List (List Nat) := rdLv WT 11 48 0x451d54a00040009663aa004000c012c2a98571d5004004000bf61142b8010010007158450ae3aa0040001361147540080012c7358450ae3aa004001cd611409cea9ad0003018450273aa004600cb604e008008002c48f581380200200060244604e068000c02c42fd845027002000b10e5611409c008001802518010010005884b0bf65f4008008002c425984501a002000b109661140040016212c75d8450ca00400400288a04e0040016238ac228138010008f94450273aa0040023e611409cea8010008fd8451d5002000b1096611409c008001808f9801001000300b08bf65f40080080018058591c802002000601616004004000c02c28d984500278600400096604e008008c017e22d8450270340046008b6114008008c012c22d8450273aa0046008b61140080080012c22d8450273aa0040008b604e008920001805958138020020006023b604e008000c02ca5fd81380200200103965604e00800a3a0003018138021802c0b28bf604e008f70c02ca2fd813802000301e58bf604e000601650282a981380217600060165611409c01000462595801001000258b28aa6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_37 : LevelN true s6_T 5 s6_d_5_37 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 109 881 0 0x409a81b721c6974697441ce3fb8de32dbdf026e3b9935579d2c6de79b3715dc4f719dc5f6e9d016b278b3016b88e2cda07567dc4f709c19a6cd4e078cb326e17a526cd496f9d82f5560bdbd75196da3aaa2cdba73f6817e04d1db72e6e3db8701600db7f6b7d6b5c06d6476ddda57693c018cb5) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_38 : List (List Nat) := rdLv WT 11 48 0x9c0100118032c5fb08a04e004600cb028c2281381a00230065b08a004004658965114008008c01962598450270023006596661140080080019625984500200232c4b1cd61142b80100119673584502700232cb31cd604e2200100118032d8450cd004004600cb611409c011ad18032d84502700433c600cb611409cea8013420018450273aa004003b2611409cea8010005d18451d500400400091611409c01001000f3d8139d500400400183611409c01001000f39845027002000e28aa611409c4f8010007158450270040ac001c5611409c013cd00200184502738e00400013611409cea80017e04d8450273aa24000013611409cea8d20020018450273aa004000ac611409cea8010007198450273aa00400010604e71c008001802a98139d5002300140aa615c754008001802a9813801000300e28aa604e754000c017e04d8139d51a4004000c0611409cea80100093d8139d5002000600ac611409c008001807198450273aa0040021c61147540080012c2a98451d513e0040009661140080080012c7158451d50020004b0136114754008190002598451d5002001e60966
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_38 : LevelN true s6_T 5 s6_d_5_38 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 89 916 0 0x753dd475a7d5d3f016397aaba4ee378135016e7fb8dee77b9ce04c85a58dcdf0269cf7735d442c0595b445401632d0bdc0181b3e3c2f75e9d727731c00b166e43b96ea7fae2e72bc65b69eb4bae1e00c05a04dc6f5199431a7d1a7d6ef5) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_39 : List (List Nat) := rdLv WT 11 48 0x15c22001001000735813888002000b31cd61a0220010010003018669d4004004000c0619a008008001802fd97d0cd004004000c06114334010011809398450cd004004003d06114334008002cc7358440cd004004000c064722281380235a30184500235a0004b288a0046b4000c012cc228139ad0005994450270046b400166611409cd68001805998450270046b4601066114008d680012c7358450ae0046b4001cd611409cd68002cc7358138880046b4000c06114334011ad0003018450270046b400162604e008678001803b98138ed00433c000c064722281380219e30184502700433c6007a611409c010cf1800a184500219e0004b288a04e0086780012cc228010cf0003004b308a04e00867800790c2285700219e0014450ae04e0086780061142b8010cf00030184502700433c00343611409c010cf00059984502700433c00231611409c010cf18041984500219e0040009661142b8010cf00200184500219e0004b1cd61142b8010cf00073584502719e000b31cd604e220010cf0003018450cd00433c000c06114340010cf00030184502700433c001626
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_39 : LevelN true s6_T 5 s6_d_5_39 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 132 939 0 0x1026f1797b3de2725680cf73805a32c09af67bc3ee7ba02d01a02d40cd5e6f71fc0da55653d402c0db3deac8f8f1bb8fe7efb9debc5eb8ee7ebaf13bc3eaa02d06606d01681b579ddff76fddf72aed3a7fb9fae7ebbb7eaabb4e901693fdd3f7cfdf2ade5006eb7833739d40db9beabcee6ba80b3f7cfd73f7cfd75) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_40 : List (List Nat) := rdLv WT 11 48 0x4e004000c02cc79d8138020020011e966604e00800a530003018138001805985f813604e34800800180599845027002001279666114004000962cc2a9801001000258b30bf65f40080080012c599845001000258b301361149400080012c599800800180258b30aa64722281380218036191c827004000600d8604e008000c01b08d98450020003604b288a004000600d812cc22813802180360833027144000600aa511409c510001802a991c88a04e008510c0611409c010a21800498450270042886025161140085100012ca228010a20003004b308a04e008510001cac22813802144300833027144004000c0154c228138a200030009b08a0042880080012cc09dd800200200060308a04e0052300039ac09c0d0001802fce6b08a04e004000e539ac2280080012c050e6b08a0340040009639ac2280080012c734ebb08a0020004b1d639ac2b8010010002fce6b08a15c0680080039ac22865002002000e6b08a04e288001cd511409c510010007358450270026b400166611409c0080047c735845001000258b31cd611409c510001807358440020020004b1cd6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_40 : LevelN true s6_T 5 s6_d_5_40 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 215 991 0 0x409e408ee2fc07ef9fbe6e00df77749caa0cdf2f5c475465b87efaf8b37d5d5fef55fe75fcf13606c32dfcf7f1d420cd5fc70361cd036196fcbbefefab82cc65be9eaeb9037d1d47d1df773a3e2cc65aabedea9f670034f97929f295eff1962cd343e00c59b47e8032962cc05abaef978b35573c8cb02652cd9a06dd577c5cea78331968a7b4ceb43a28e0cdd47166e57a27e066e9f8b344ddeb774dc65813512f7abdd2f166e53be2ee138b81e036f7b8136f7de57761dd17246f77bdbe32d94f5e4f75fd5cf206e87b26ef83ab9ef43ac9bbafef6b8cb78fdd77741deff445de6f749c59b7ae8cb443d91f747c59813441de3775bdcff) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_41 : List (List Nat) := rdLv WT 11 48 0x8008b80002585fb002002000600963cec0080080047a2594010010003011e8966004004000c012cf698008001802580a0aa60042ec0080018025984500200200118896611400800a460002598010001802585f81361a40080080018025984500200200127896611400800a200002598010010003004b3d96034004000c012c2a980d0020003004b0bf6114008008c00222598450020020004b0e56114008008004e625984501a032000600966004004000c012c2b18450020020004b21c6114009ec001000259801001000301eb8966114008008c012cf59800800180258551d761a8008008001802598450020003004b0dc6114008d7000180259845002002300698966002000600963ac2a9845002000301ea896611400851800180259801001000301ea0966114008008c012cf4d8010001802585f96860042f8008001802598450010003004b0db6114488008001802598450020023005e0966004000600962ce2fd8450017a40006009661142600080018025981380118032cb30aa604e004be0c02cc2a9813801000301e88aa604e45000800180599813802002000602546
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_41 : LevelN true s6_T 5 s6_d_5_41 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 118 1036 0 0x1027027c08e050e10f026dbbadee7ef8b34a1833841c09c07ee5b8d3e06d03302707fc1deb1bc1ef073b89ea50d60df0260cc6581362fe0d756ef833c19903651960cd03602662c6581380ddc9f366ac05ee4b81b809dc8f0262ce09740daf8f8cb1660265ec198136dbd6d7356ab6ceb678b36d7d6c702681bd036b42e0cc0dbf7ebf6e16702fa057) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_42 : List (List Nat) := rdLv WT 11 48 0x2280080012c75809b08a4a0004000963acc228010007aa2594450021460004b288a00428c0080012cc2280d002000f104b308a004004003d412cc229ef0020020004b308a004004000967a6c2280100012c2fcb4308a004240000962d0c2280100012c050b4308a004064000962d0c22801000788258b4308a004004000964c6c229ee8020020004b300217c0040009651140085f00100025980123217c004000966114004000961b6a228010010002586db08a464004000961b6c229ee0020020004b308a2440040009651148c8910010002598450024640004b0136114068012320002598450020022f04b288a0048c8008bc12cc228010010002f04b308a0048c8000962d0c2280100012c59c5fb08a0040004b167028c22801232000258b3b08a002f480009651142600080012ca2284c0020020004b3002248004000c012cc008008c01962585530020025f060096154c008008d1000258553002002000600962fec0080080040e259401001000301038966004004000c012cf6d88a002002000600966004004600b012c2fd8010013dc3004b0bf6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_42 : LevelN true s6_T 5 s6_d_5_42 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 154 1059 0 0x899d55626f513392a729232c0994b85fc1994b2868cc09af6e019ac3ff127c3af0afa50c099434770ffc3bf0e79867e1773e66ac49833885e1ef0270cfa3386dd55586bc61e7490cbc2de5865d0d3a871d432e1bf5863e167296ac31e5450e1575ebe13755613f5426e5265c483302656d21b72f093a409b70edbf814349702fc22e813) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_43 : List (List Nat) := rdLv WT 11 48 0x8a0040004b0bf026c348010010002594450d2004004000966114008008000402598450020020004b3e46114008008007c62598450020020004b3d961143c40100100025984501a0020004b0aa61140684f80100025984501a0040004b0bf61140680109000025984501a0040044b01261140080081112ca2280d0020020444b308a0040040001112cc22801001000f884b308a004004000964d8c2280d0190002594450020020004b0ac61140080080012c0418450020020004b3e161140093580100025984501a002001e60966114008008007ae2598450027c00040009661140080080012cf59845001000258551d7611427c0080012c75d845001000258099d761140040c80012c75d845001000f304b1d76114009ef80100025986a0020020004b288a1a80080080012cc9406a0020020004b308a0040004b0dc51149400100012c3718450020020004b0dc6114008d700012ca2292800235c0004b308a4a000400096028c2280d2500020004b308a004004698965114940010011a62598450020020006989661149400080012c75d845001000258eb0aa6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_43 : LevelN true s6_T 5 s6_d_5_43 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 152 1111 0 0x17c7286133e8d7e2b70670f3b16e0269438f7e3cf1d3f8f9c19c78e94363bf0cb5efd0671dbb1d3804eab1cfa39702650c198cb8e3c96387449e8338ddd82fc09b063943232d18abc1995b2868ec09ba6e065ac3cf127c60f1479434670f3c61f17f98b3e2a74066cc918cb027167c64f18ba3b8b9d5558b7c458f14f98b1e1ff45aea2f750338bbd62bf8a5cadb15fa951438a1dd2f) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_44 : List (List Nat) := rdLv WT 11 48 0x8a04e00800800202c228010010009cc80b08a294008008004e6c22813802002001f3b08a04e00800a7321cc2280d00200200080b08a15c008008004e6c2280100100030080b08a04e008008c021cc2281381a00030136b08a04e0680c8c0024c2281381a03230008b08a04e064000e5511409c0d019000395845027032000600e5611409c0d0190009cd81381a000300562827004004600af158c09c010014e430056308a04e068000c0158c2281381a00030008308a04e0680021c504e008430010008718450021cc00400288a00439800800438c228138020022bd0e308a04e068000c0438c09c0108600200060308a00439800800180c2281380200230057b08a0044900080012cc2280100119625855308a004004be096154c228b98020020004b308a1c400800800500427c0080012c2fd845114004004000966114008008b012c2fd8450020027b84b0bf60040044800012c2a984511600400400096611400870801000a2280080012c0505530021760040009651140085d8010002598450020020001109661140080080012cf99845002002001f28966
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_44 : LevelN true s6_T 5 s6_d_5_44 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 202 1151 0 0x3e00fa4f7631c0991d781b591fd277c74e00e49f2e6a4e78e7d24b964af545929c0974ab27aca7a926f803037247c9ae837d913d64f647c01c99e971f91fc0d8066b06b806c19aae2e8b9c98f25f80daa5ce38f2b93c87e06c19c70e06d00722381b019a89391de46f066ca7aae1e86b917d919c0189b519604c19c8ae8735cc75c1c01c19e0cd5c3e447647e43f036c18e01360bf731d70700632c0995b46af1b3a41f366a8fbc65b1f3a06604ca5c7bf20b8cb4d5a247547af12f819a50dd4712af19712bc30e0ce1ff) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_45 : List (List Nat) := rdLv WT 11 48 0x9c3280100030055302703400460028154c2b80d0010003005530270ca008000c017ec09c0d0021800a05fb0ae034008000c017ec09c0d0001802fc55302703427c000c017ec09c0d09000030055308a03400800854180c09c010011800447730271da008008c0022c09c008c00222a9445027002300088aa611409c4f8011800458138021800445fa88a04e0086001117ec2281380212030008b08a04e0080081112cc2285700200230008b08a04e00800b43022c228138020023003e308a04e008008c00e6c09c010010003947730271da008008001cac09c008001ca2a9445027002000728aa611409c4f8010003958138020003945fa88a04e008000e517ec2281380212000072b08a04e0080c8001cac2281380103200072b08a04e0080087a1cac228138020020a072b027004004760001cac228138020029d400308a04e008008004d8c2281380100039409b08a04e008000e5028c09c00800180394553027004000600e517ec2285700200200072b027004004002731dcc09c7680200200139b08a04e00800a730f4c228138020020a139b08a004004001015
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_45 : LevelN true s6_T 5 s6_d_5_45 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 204 1200 0 0x130f80b96fe61f98fe59f683d30b80396de61798de5977c5e65714650d7cf3a9e0ce64f6e9e3e797de64753de3df979c01600e56f98bc05803989e0ff98fc05cc3e50c01732bcc8f1e794300b993e3c728707bcc6e00e61728600358efca190071db94027286013901600d52872b3cb9e02c01a55f971d2df8b2bbe9e02979c058b352fbca8e02c59a5b71c6769bc04803036a00e54703600c405b3de200d93740580394fc5653701394bc0580301600e527947c02c571f166571f037077cb3eb2b8cb287073cb2ee33833286b27f8130362ce58f4b0e4813) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_46 : List (List Nat) := rdLv WT 11 48 0x570020027b8600bf604e008008c017efb1813802002580f70c0604e008008b81802c18010010003005f89a6114008008c31802fd801001000300488aa6004004000c046c24581380118032c0a0aa604e004be0c00282a9813801000300780aa604e0085d801180fa98138027d62ec008c0604e004000c00442a991c88a04e00800a31611400800800492a228010010008c524b08a04e00800a317d4c228138020028c483308a004004000c0492c22813802002301f5308a04e00523000154c2281380148c00009b23911409c0100148cc09c00a4600030055308a04e00800a4620cc09c010c01602fc09b0270047b8600bf026c09c010001803bc5fb0271a4008008c07d0c09df48d20040046030270040006002017ec8e44502700400527b08a0040040022551140080080049e89584502700400527be8611409c0100149e41984500200200060225611409c01001180fa1845027004880000bf611409c0122000005191c88a04e00800a20604e009100001802fd84502700400510106604e008008c0050f65857002002000603d9604ed4c01001000301845002002000600856
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_46 : LevelN true s6_T 5 s6_d_5_46 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 68 1227 0 0x409c23ec22e0060ecdd8031a606d9b7d166a40d5d9f02600604c9a9ceabac17b087cd4eb34ba06d435ab07e04c02c09932f81b5f5d55bd841e65f401809803013) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_47 : List (List Nat) := rdLv WT 11 48 0x11409d488007dea22813a8f000fbd445228004004112a3911409c00822154c2281380204431d44522800400410288a04e004100da5472228138020402fd9140f10040040028270040040028a504e3c401001000a2991c8f100400400085604e3c4008001b4a09c7880200031d44522803406400288a04e064003ef511409df7019000a2281381a000a1d41380250a004000c0604e0089202b00030181380224800460028615c00892001000301813849002300658aa615c008008c01962a9813802002301270aa604e008e980118032d813802248004600cb604e1240097c1802a98010011ae3005528270040046b8c0154c2b8010012f8300553027004004600aa7dac09c011d30025f0603027004004688c0196c228010011ae30055300200200060236134c09d4100200200060302722812400800180c09c8a0020023001430ae22800800800180c09c0102b1802c05fb0ae004004600b017ec09c010011808bc5fb027004004b00c0160c09c8a0020023005830270040acf70c017ec008008c31802fd41380200230c600bf6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_47 : LevelN true s6_T 5 s6_d_5_47 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 205 1247 0 0x68c0018b99006346000c5cc8039f3c75803405801cd8e67c7206a803016cf2e14c01933fcf1ea02ca1ae77733600006677f4eeecedf3b3a99b000d33600062e668c298030a61730018d18003173200c5cc68c8018b980060a6006036127474018272f9b9c6067425f393880b013338f80b409c25ec24e02c72c058b39c5d01609bfe69f16e7d08fcdee200c04ccdde) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_48 : List (List Nat) := rdLv WT 11 48 0x8a04e008008007f8c22813802002001fdb08a004125fd001000c22813801000fe0bf308a04e124008007f0c22813bf900400400308a53600800800511409d4d8020020018450277ee27c00800611409c0100017efe1845027004240003f8611409dfb80212000184500253200048a88a04e34801299000c228138f1004a6400308a04e19401299000c2281381a13ea640030270040056b0aa20cc008008005302a9fb3027004004d0800530c09c010015c02fc8330020020014b8bf7eac09c010012260014bb0270042ec00bf420cc09c010bb0028c483302700208855106511409c00822154419845027004005f9906611409dc300104441981380100008855106604e348010017e44198138d200400527906604e008100bf20ca228138020402fc83308a04e00800bf120cc2281380262e080833027004000100bf20cc2280100100042d4452940040040010b61140680100100042d84502703400136906611409c0d29403200181381a0002b083288a04e0680001020cc09c0108600200083308a04e069f8000511409dc3001000089845027004c5c000206
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_48 : LevelN true s6_T 5 s6_d_5_48 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 87 1277 0 0x3600742780ba15d423801aa80da1c7c5980b00650c058019434d9e00c40c8eb9afc81cd0e02c1ac85399dc358963983e4db813e66c09d00eb3f7a00d4fff3f781b04b98332e614cd1cfee0cc0da0d6268c1986b) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_49 : List (List Nat) := rdLv WT 11 48 0x450270040054f09c611409c008cb46c0518450270040051b3ea611409c0080080e2a984502700400603906611409c010b046c04d8450270040051b3e8611409c0100080c2fd8450270040060310661e20080080046c21587e0f100400400236604e3c4010010508d98138f10040051b10e604e3c4010010010158138f31e20080080061140080080046c2158450270040051b10e611409c0d00146c22d81381a13e24000236611409c0d00246c27184502713e00408a36611409c010900228d984502700400439a36611409c0100180a04584502713e00400404611409c0109000101184502700400414404611409c0100100100d8450270340011b0ac611409c0100115e8d984502703500800288a53a0040009a511409d4e8020022c184529d00400400091611409c0100100100584540000400415800611409c01001000ffd845027002001ff0aa611409c4f801000ff9845027004001ff1ec611409c0102b000ff9845027004ff400800611409d4e8bb0020018450271e2a7400800611409c32a9d002001845027034a7448000611409c0129900232d8450025320040009a6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_49 : LevelN true s6_T 5 s6_d_5_49 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 57 1291 0 0xa1de6bf99de89fa25d469d0be0ee837a21da1bda1fd0771c7d686f250d433833036801849833126000605980341fc0d805d07e907703602c727) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_50 : List (List Nat) := rdLv WT 11 48 0x11409c3d81900043184502703400204a88a04e3c40c800022c2281387b03204541381a0002b08628270343c4000ac511409c0d0f10002b1845027034000090ac611409c0d00015810d8450270f6068000ac611409c0d0000222b18450270343d400288a04e0687a800158c2281381a0002b1ecb08a04e068002ae511409c0d000158ab984502703400057a88a04e068000af158c2281381a0002b156308a04e008008af558c2281381a4e400056308a00400474800158c2281381a0002b10e308a04e00800a72438c228010e600200056308a04e06800010218c2281381a1e200008308a04e06809010511409c0d011020a2281381a54c001445027034a9800010611409c0d00054aa2281381a00004152b08a04e06843000511409c0d08600004184502703400008408604e0084300100102195008a04e06800010611409c0d0000208719500270040040021c61140087300100004184529d0020011b09a611409c0100153e22d8010011200011b09a604e0080089046c22d80109f0020011b09161140094c80046c24581380213e0051b09c6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_50 : LevelN true s6_T 5 s6_d_5_50 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 276 1300 0 0x6d3fe086350f8350b9497801a541e0ac0182b000c06c1d92e616cd181da01b0762e7523d42ec99f4fb9a301b17340d9a30360ee4ef4aa07927e91f5a67d2e681b4d19736a0f346d3ff4cbb273a933e497a61e47f17308301b0774dfad28f4c3a20c0d973a6fcd181d8a3507620e9bf5591fd14681b5286790fc1ad406d419c8bf26386b0374bfc8bf4bf819b4af86b036a5bcb9b25f86b64b7917c49d2ae06d5c9e94f5915d00747bd24ea81ba4be8efa37e47f028d7927c018430068119467c92f48b80303640183db46fa8ff040181b51fec8fe00e8ff28631424c19c8eeb3fbc88ea03723b819d16e00d12723bd15e06d0061ada29d919d1674478e4f443a0fe06e87f) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_51 : List (List Nat) := rdLv WT 11 48 0x2281380200200209308a04e008008730fac228138020020443eb08a04e00800ab1022c2280100100004442b08a04e0080081121cc2281381a00204445b08a04e06800800822c2281381a0040444e308a04e06801000820c228138f800400408b08a04f03c01001022c2281387b13e00408b08a04e1ec01090022c2281380200214d445027035038002827032001ec90c511409c0d019000ac584540d03406400288a04e0680040c511409c0d019574a2281381a032ae544501a03200042a88a0343c40c80010ac2281381a1e200157308a04e0680c80021cc2281381a0009b486308a04e068788004dac2281381a1c00014450270343800026d611409c0d0004db02da0508a04e0680026d611409c0d0004daab98450270340014b288a04e068002964dac2281381a0009b552b08a04e06400012218c09c0d0191d800144502703406476000646809c0d019000a2280d0190a80014450271e206400043604e3cc0d019000a228138f303406400309204e0680c80051141080d019000a2281381a6340014450271f00680c8006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_51 : LevelN true s6_T 5 s6_d_5_51 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 307 1364 0 0xb200ea8f4b7c9cf1a60ec0580300b00317606c118b3405803aa1c056000060ec518000c08b0018d1800cb9aa7f006971fa51c0d85cc00c2d9a30b600c2d800060b600603600062e6346400305cc68c8006347533ab6f55cf547d26e0765cc1da68ea77ae1c1d81b41dd6be68c0db537818e00c0db5b383b2ad7c0d83b0a350774f780dd03f2bfb2bbd3de07628e9ef40d883540b803063195dc007483d20f48387b561f57bd24f503ae3e4ca5e520803a97d5c7e91f0362e634600d173100752b87b0061eca56f000da91cb9d56f54f96ac72001d47ed45e06c1731a320401aa370c600c3181517a000681b007513d43e06ea87) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_52 : List (List Nat) := rdLv WT 11 48 0x450f10040042a00061140684f8010a800184501a0042402a0006114008008540001cd84500200200042843611409c0d12d0020018450270340089f800611409c210020020498138f30040040041c604e3cc328020020018138f30040040928271e600800800218c09c7981a13e0040030271e606801090000c228138f300400409308a08400800800218c228210f100400400308a0840684f801000c2282101a00424000308a084008008125114068010010003e58450275660080080061141ec010010002158450270040040041b611409c0d0010010698450270f600400099611409c0d0020010658450270f6008000a4611409c010012dc04584502700400400418611409c0001117e2a984502713e000088bf611409c480000222a984502713e240000116114008008110f43b98450270040060b81161143b4010010500458450270020a0088aa611409c010280222fd84502700400408c16611409c01001051055845027004004004146114008008000224058450020020003e0ee611409c0100100104d8450ed00400400073611409c008000e62a9845027004000398bf6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_52 : LevelN true s6_T 5 s6_d_5_52 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 106 1399 0 0x33604c01a43dd5ded5cf44f99baefc1d8477036237d5be0002c0180b00756388cf56388be02c018fb0630075df8630163ec01aab708ae18c44f0000eaa70275d780340980b553e0a3997e00c0d8fb03618c027003f32bcc9e991ca1d0de2ec11cb1e01380b0060138bb0472c38bb047317803e00f8bb04731380b987e617) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_53 : List (List Nat) := rdLv WT 11 48 0x1140680100017e21581381a1e20005f8aa611409c0d0001962fd81381a1e227c000bf611409c0d00017e2658450270340005f88b611409c329140002fd8450270ca008000b0611409c0d0001602a984502703427c000b0611409c0d0020502c18788020020005f88561140080080017e2158450271e245000800604e3c401001000af597d0f10040040008561140680109000021581381a1e2240000aa611409c0d09000032d81381a13e240003d9611409c0d09000022d845027004000523d9611409c78802000291845027034000520aa611409c0d00200107d8450270340004e0aa611409c0d09f000271845027034d880009c611409c0d2d4000271845027004005588126114008008000242158450270040040910e611409c008000242658450270340040908b611409c0d41e002001845027004000090a4611409c0d00202427184502703400a0e800604e194010011d80018138020023b000273604e068008ec00058981381a0043b000109604e068010011d80a18138020023b00010c604e3c4010011d800181381a13e00476000604e068010901d80018450020021500010c6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_53 : LevelN true s6_T 5 s6_d_5_53 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 136 1403 0 0x19bb21c34c518d303b753c72f0d6943b1fd0b6dd3d8ee14c598034bdc59af9e84386b40d8031661a7637b633b62fd8ae0ec59a50ec4fb11c0d8ab27606c59d10e05fa0ee06c9d9b13d0b6036a7ba3ae87f30fc71f16680d8b34a1d7bf60799b1a607634ccdb603803affebd70b3afdc5dabefaf3c06ebe70462ceb37006813b01dac7ebf76b1faf9cac5eb0f01600c0580340996b075ac1d01600eaf700b2) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_54 : List (List Nat) := rdLv WT 11 48 0x8a04e0080081621cc2281380200200c87308a04f09001001000c2281380200200088308a0040040008521cc2287e00200200087308a04e00800c2321cc2288780200200042b08a04e3c40080058cc228138f100400162b08a0040040027310ac2287e00200200139b08a04e43c010014e6c2287880200200080b0fc1e2008008007b2c09c78b5300400400340d1e200800800504e00800800580a09c788020020016030271e200800aba5114008008007b22158450f10040040008561150880100100021584501a2da004000856114068011dc000215878802002001ec88568423c4010010002158138f10ca004000aa60343c40080015421587e01a1e2004000aa6114068008001542158450270ca490000aa611409c3280100032d845027034004140cb61e20080080015421584500200200055085611409c788022480018138f1004004002be660e3c40100100021584501a13e00400085611409c00800132f658450271e200400099611409c0d001001081845027034bc80008b611409c0d2e300022d8138f10ca008000bf60343c40100017e21587e01a1e2008000bf6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_54 : LevelN true s6_T 5 s6_d_5_54 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 87 1425 0 0x1400662b81bf44fd12f603d9bf67b8d3b3bc1d989e06ba813507602765799b003365facafb2dccd801d8df653813483b2a66ec5f2862cccdd8be07606c0593ce06c0581b2ca76c9f6c97b21c1d81b15650db1fc42cc0d99bb21ca181b) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_55 : List (List Nat) := rdLv WT 11 48 0x2286900200200112b08a04e3485a801000c228138020402c05fb08a04e008f702017ec228138020010c05fb08a04e00a1780017ec2280100100008112b08a04e0080080085cc22813b5322800400308a04ed4c01124000c228138020020a114b08a04e0080080085ac2280d0020020015db0275903c401001000c22a1600200200042b08a00400400085852c22801001000214f0b08a004004000852ecc228010010010a842b08a00400400085222c2280100185600042b08a00400400085220c228138020020021530f100400400085852c3c4010010002147730ed1e20080080010ac09da880200200213b08a00400400085511409c010010010a184535100400400085604e3c40100100109d8451160040040008561145cc010010002158788020020003d0ee6114008008000f421584502700400400426611409d638020020018450271e21dc00800611409c788020e80018768f1004004000286114008008000502158138f1004004004166114008008008462158450f100400612800604e0080080021c3b98138ed0040040010e611409c0100101c4398450270040040b90e6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_55 : LevelN true s6_T 5 s6_d_5_55 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 82 1441 0 0x1ad400eba7b0debb7b4dd4c6703bc69a483b0d307662f81ce99b007c1d81341d803311c69819e0ec00e58f1a60eed2f1a60ec69da4e0eed1f007c01f02680302650072c38d307600c6983b3360076078d303b1a767383b026500b) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_56 : List (List Nat) := rdLv WT 11 48 0x1140080080033c2718450276c4004003b7604e3cc010010002718450275a80040017e611409d6a0010010dd84502700232c0a370611409c0080086c2a98450011ae0000a0aa611409c000145a22a98450cd0020000a0aa611409c678000282a9845027002000e30aa611409c0080086a2a9845027002000783d9611409c920010003c184502700200078370611409c0097c0003c184502722800607000611409c8a0bb002001845027004005fa3ea61140093f8bb0020018450270042ec002d1611409c013eb0028c584500217600400249611409c010bb19e00184502700232c110aa611409c0097c0442a98450270020021a0aa611409c008008662a984500200200011249611409c0112481c0018450270042c187013611409c0100017f0c98450021860005f813611409c000bf026b3d8450021640005f813611409c5a80017e04d8450270040005f952611409c0100017f0c584502700400077bd9611409c8a0020003bd84502700400077b0e611409c011ee0003bd8450271a400892000611409c010017e4fa184527c1a400800800611409c69001000b3d8450277d200800a4f6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_56 : LevelN true s6_T 5 s6_d_5_56 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 53 1455 0 0x31bedcf4c3d66e7b69edc7b67edbf3e7cf7f3e9c5981b19659b7c59db5f36b803b6dd440d669fb5ded97b5bed8f191c62f193c0d8b306659a5c0ddaff347ad875) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_57 : List (List Nat) := rdLv WT 11 48 0x8a00430c0028117ec2280100118600117b08a04e0005facf3d8c2281382b0002fd67b08a04e004b000059ec2281380017eb3dc1308a04e744000bf3d8c2280100122630c00308a04e0048980059ec228138020027ba20b08a04e00a20001000c22813802164004f7308a04e00800c3f5114008590012260018451140042c8008006114008590013dca2281391d0002fcf6308a04e2d4000bf3d8c228138b50560005fb08a04e2d400960000c22a1f02716a00400308a04e2d4009ee511409c5a8012260018451bb0030f400288a7726ec00800511409ddc001466a228138010010f1b9b08a77200800800716c22813c3b0020021d308a04e0089200057ac228138021200016b308a0047e400800134c228138021200021cb08a004490000915114008920001222a98450020020006589161140080097c0002458450020020004888b611463c0100100024584502722c0040008b611409c4f8010010e18450270040046589c6114008008001382698450272e60080009c61140085900100027184502723a0040009c611409c5a8010002718138020020004789c6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_57 : LevelN true s6_T 5 s6_d_5_57 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 117 1467 0 0x1387b383ab6b7aa0018b3000005518dc000060e580586cc31805816302b001770bb6ff801a2cc83b4cbcc9f283d143e50781b1a650d142e06d047d07f28681b1a6822f62380b321c72731fcb0fcc77) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_58 : List (List Nat) := rdLv WT 11 48 0x2281380289800225b08a19a00800800116c2281380235a00045b08a04e00867800116c09c0100100027845b08a00400400115116c228138025e4001aab0271e600800800116c228138025c6000f6308a04e00971800894c228010013dc0004d308a04e00800800892c2288a001000269445027228004002be611409c8a00100112184528200400400028611409c4f801000b81845027092004002e0611409c010015c0419845027004004142e0611409c010015c000d8450270040040044761144500080017e26984502700311800288a04e45000c46000c2288a4450020014450270042e85f9ec611409c0119317e7b1845027228004c9a88a004004000b0134c228138020022c045b027004004000b02aac228138020022c176308a04e00800800888c2281389b00400058308a04e1dc01001160c228010010502c01db08a0040a058038511409c278020022c18450020020011783b611409c0100145eb79845027004004582de611409e2180200200184502700400458441611409c010015c02c18450270040ac5830e611409c014420022c184502724a008008b06
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_58 : LevelN true s6_T 5 s6_d_5_58 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 84 1486 0 0x100bb23c10f041eeaf4a2741da2cca1a76e2cd4e3ee9728fc0ff9c5c2d90005800c598aa0069d7a71eb1dc9d389cf8b30030d62cc00c06c2cc0980186b0000) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_59 : List (List Nat) := rdLv WT 11 48 0x11409c008a71545f98450270027f45517e611409c011243faa228138a500200065b027004004000cb306c2281380200232d6fb08a04e008008008aac228138020e800465b08a0020a06583b5114008008281960e184502700411c008cb61140080080049c0e1845027004005272eb611409c01001196bad84502700515000800611409c0100119714984502700400465ad6611409c24801196dc18450278a6008008cb611409c011a600232d8450011ae001420aa6114008008d7000939845027000b445517e611409c248005a22a9845027000b458a0aa611409c011d3000b458450270005785517e6114008009a11ae001845027004684002d1611409c010012f914984502700400628800611409c668020025f184502700400628288a19a008009a1000c2286680224800400308a19a0080097c511409cd68001545f984502719e0005517e611409c248cf0002a984502700474c67800611513c1380219e00184502700433cbe288a04e008679a1000c2280113889c0014450026b04e000288a04e009aba51511409c0100089ac418450026b00040031f6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_59 : LevelN true s6_T 5 s6_d_5_59 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 117 1496 0 0x2a801957e2adc0d802c2cc06c0980590300b20606c000273f673756d9f5400b03600000aa7c380002c1bb00306ac00c15306182ebf) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_60 : List (List Nat) := rdLv WT 11 11 0x11409c01001001169845027004490004596114009428010000a18450270040ac002d6611409c010015ac419845027004004142d6611409c0100102eb5984502700400400458611409c01457000a2281380224915c00308a8ac008920005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_60 : LevelN true s6_T 5 s6_d_5_60 := levelStep_fast (nl := 1511) (nx := s6_x_4) (rdH 148 8 11 13 1511 0 0x9d1c798001800b) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5 : List (List Nat) := (s6_d_5_0 ++ s6_d_5_1 ++ s6_d_5_2 ++ s6_d_5_3 ++ s6_d_5_4 ++ s6_d_5_5 ++ s6_d_5_6 ++ s6_d_5_7 ++ s6_d_5_8 ++ s6_d_5_9 ++ s6_d_5_10 ++ s6_d_5_11 ++ s6_d_5_12 ++ s6_d_5_13 ++ s6_d_5_14 ++ s6_d_5_15 ++ s6_d_5_16 ++ s6_d_5_17 ++ s6_d_5_18 ++ s6_d_5_19 ++ s6_d_5_20 ++ s6_d_5_21 ++ s6_d_5_22 ++ s6_d_5_23 ++ s6_d_5_24 ++ s6_d_5_25 ++ s6_d_5_26 ++ s6_d_5_27 ++ s6_d_5_28 ++ s6_d_5_29 ++ s6_d_5_30 ++ s6_d_5_31 ++ s6_d_5_32 ++ s6_d_5_33 ++ s6_d_5_34 ++ s6_d_5_35 ++ s6_d_5_36 ++ s6_d_5_37 ++ s6_d_5_38 ++ s6_d_5_39 ++ s6_d_5_40 ++ s6_d_5_41 ++ s6_d_5_42 ++ s6_d_5_43 ++ s6_d_5_44 ++ s6_d_5_45 ++ s6_d_5_46 ++ s6_d_5_47 ++ s6_d_5_48 ++ s6_d_5_49 ++ s6_d_5_50 ++ s6_d_5_51 ++ s6_d_5_52 ++ s6_d_5_53 ++ s6_d_5_54 ++ s6_d_5_55 ++ s6_d_5_56 ++ s6_d_5_57 ++ s6_d_5_58 ++ s6_d_5_59 ++ s6_d_5_60)
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s6_l_5_0 s6_l_5_1) s6_l_5_2) s6_l_5_3) s6_l_5_4) s6_l_5_5) s6_l_5_6) s6_l_5_7) s6_l_5_8) s6_l_5_9) s6_l_5_10) s6_l_5_11) s6_l_5_12) s6_l_5_13) s6_l_5_14) s6_l_5_15) s6_l_5_16) s6_l_5_17) s6_l_5_18) s6_l_5_19) s6_l_5_20) s6_l_5_21) s6_l_5_22) s6_l_5_23) s6_l_5_24) s6_l_5_25) s6_l_5_26) s6_l_5_27) s6_l_5_28) s6_l_5_29) s6_l_5_30) s6_l_5_31) s6_l_5_32) s6_l_5_33) s6_l_5_34) s6_l_5_35) s6_l_5_36) s6_l_5_37) s6_l_5_38) s6_l_5_39) s6_l_5_40) s6_l_5_41) s6_l_5_42) s6_l_5_43) s6_l_5_44) s6_l_5_45) s6_l_5_46) s6_l_5_47) s6_l_5_48) s6_l_5_49) s6_l_5_50) s6_l_5_51) s6_l_5_52) s6_l_5_53) s6_l_5_54) s6_l_5_55) s6_l_5_56) s6_l_5_57) s6_l_5_58) s6_l_5_59) s6_l_5_60)
def s6_x_5 := toC16 s6_d_5
set_option maxHeartbeats 0 in
theorem s6_n_5 : 2891 = s6_d_5.length := by decide +kernel
def s6_d_6_0 : List (List Nat) := rdLv WT 11 48 0x22813802000300018bf711409c0d00200030001b88a0040040000312cc2280100100030001896711409cea80200200001b88a04e008b2000006c228138022c800060003711409c008000062a806b88a04e27c00800006035c45027004000018bf01ae2281381a00000c06b08a04e0080080301a419c4502711000800800006e22813802002000019cd711409c0101b00000d84502700406c0000301ae2281380100005c018aa711409c0100002e00c5fb88a04e06800017006c228138020023000b803711409c0100100000cce388a04e00804800006c22813802002000820aa711409c0109f00200082388a04e06801000208c09c01001000410833027004004000c0208c2281380200200060104711409c0100100041006b88a04e0080080002e411c450270040040045d208e2281390300400400308a04e40c01001000411c45027004004000b0611409c010010005698450270040040045c611409c800020020022db88a04ebb401001000c228139005da00800800711409c800010002a984502720027c00800611409c800020002fd8450272000080080020ce22813900004004000c0711409c0100100010d84502700400400011611409c80001000035845027200004000176
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_0 : LevelN true s6_T 6 s6_d_6_0 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 801 0 0 0x14b036e06c28600c02601604c07f81af0368058bb0060cc0181b40cd29645603dc06604c0578a1833196008e0cc45640cca5833286a6c833032e52c05b9435362860cc0d802ca580ef00602c0181b01632c0180cc058032a600c0cc039c0018330060cc001a0cc0d95300306605dc00604dc058b32001812f1f62cc0b780300b00606c803418c0b3803063000618c00302ae02c09800581b00602c00d5029e047c81809f176803036a2ecd9a00c0d80303648c00780b19602d01b00606c00c05a803418c0590060c61860018630060c602c000606c618043c02c5980b0020e00606c01801600d02300603fc08c00c09802c5d801600c11800301b01600d554a595b004e02c5980b0060360060162ec01a04602c01811800c118058006031c5980b00603600d00bf0364018b3014e06c0181b0018a03600603600606c006166000c0d600c3580300b000194b00652c06600c4198030660062960cc018058000c02629600d01b00652ca181b0009f00602c7580181b0030b300b00303600300b16602c0d80b02602c2d80b416c00602c0181b006000b0018b300303580314b06b400328600c0d80302600c3580301600c59800180cc018930068330060130030b30064058000183b00628c04c02c0030002c0181d80d80303b00341da01303b0058b30162cc00606c0181b0800f8017000e00681b2860160ec018a1802c00be28c59800b07602c0d802c06c01607628607602c2ec1d883176015c1d85980d8fb22ec50c006280d800181b000600b200650c5d80b03600c01600c013a06ce58007c058bb0163ec018635006143003431803009802c00c00b17600c11803408c05800650c80302600c1180160003418c01863006040581300b00603600c005803408c0180230058bb00b00300b) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_1 : List (List Nat) := rdLv WT 11 48 0x45027004010009ff611409c0200100005055388a04e00890801000051c450270020000a05d611409c0100417600400388a04e0080d801000c2281380200800411308a04e3c401004002001c4502703427c02001000e2281381a00448400800711409c0d00100017584502700401000811611409c0100100032c01b88a04e008008008c2c22813802002002308aa711409c0113800000d8450270040040031f006e2281380200200230308a04e008000032fec2281380200265401b08a04e0080080032a00dc450270040040045f6114008008000062698450272e600800003611409c0100100622d84502700400400003116e22813c5e00400400308a04e0080000317e2a9c4502700427c0000317ee22813802226000018bf711409c8a00200000d8450272280080000317ee228138025e20005fb08a04e008000037b2c2281381a0040000190c711409c7880200000d8450270343c401000006e2281381a00000c55308a04e0684f800006c2281381a00400086b02700400400003154419c1380200000c5f906611409c0d00200000c83388a04ee180100100000dc45027004c5c00003604e0080080018000c553b0704e0080080018000dc13802000300018bf6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_1 : LevelN true s6_T 6 s6_d_6_1 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 882 56 0 0x28600c0cc803066000674c19b8a305ee2cc173a0c5c0daa062e2cc01830f2f60bbc803063060e00c318140019e33a6a2cd017780346d80328640181300618c0180b00606c318030630160000d1b68030630b30c600c18c00310261006056e34c0ff8fb22cc0d8fb054e00b40d91b0031a602c5980306600c0d813053e00d06300618c00c040581300b00603600c002d00681180b0030460160003002c0190301680301600c0d80305180b0018518000c0d80316600c0980314600c0580303600181300030162cc00b03652c5d80d84180b00610600328600c04180310600c59800606c00c0d80314b17600c08300610600328600c0d80302600c4180301600c598018598001852c00c16ca180305b01600303600c2d80300b0003014b00b14b01600602c50c52c00b00628602c01802c00c058030a582d80b00182d81b14300616c04c0181b00b00006095c1d8063c5d80ed01ae2860ec5985d80ec7d83b02ec598bb1660ec0180ec0580303b000183b0030b300300127a0079c5da033d1662ed1663f6176801a2cc018b30062cc0ef8fd8b300ce06c0181b00303600c0d80307600c0980307602c00c5980307600006017c0581b00602c01a06d00650c02b81b024700606c0181b00301608bc06c16c05a0b600582d813002c00180585b00681b001800da00301b0030364000614600183b00628c02c200c01600c0eb88303b01b006076006903b002c00c0ec813401817f022e083b00681b00b076800c0d83b00b0a300b00638a301628c058a3076002c06c01601d80b0bb07620c242ec05f83b2260ec5981b0b30363ec1da00c06c05913006c100601b01600c005dc05903016001835816f00606b00306b00601604c000652c00650c0194b00b00604c0b38030d680317602c0d80300580301600c0d9030160360d602c0183580194300606b000602c0878cb0160001819803020e067c198a580cc00650c0060cc0180580030098) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_2 : List (List Nat) := rdLv WT 11 48 0x11409c013110020018450270040109c000611409c0130f0020018450020080040009a611409c01001000bcd813802242004000ee604e3b401121002001813802242004000aa611409c01121002000553b0704e00890801000c2281380213e48400800711409c011210020001db88a04e00824921002001c450020020008c288a04e00800800230c228011210020008c308a04e00890801000461c4511c00448400800611409c0130600200184502700448583001000e2281380224200400305711409c0112100200090388a04ec0c01001000c22813b0300448400800711409c0112160400400388a04e00890801000569c4502700459090801000e228138020020002e8ee711409c768020020002eb88a04e004000aa0bac2281389f0020002eb08a04e0040003b0bac228138490020002eb08a04e46401001000c228139190040040005d78c4228138020020002eb88a04e00800800240c2281385c00400400308a04e17001001000175c450270040040005b611409c0101b0020002eb8270044840080017ec22813802242004000bf711409c010010002fc2eb88a04e00802001160c228138022c80040032fa04e00890801000cbe8450270040040005d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_2 : LevelN true s6_T 6 s6_d_6_2 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 934 106 0 0x17b06d80314302636c04c6d8b301600c59a00c0d80303636c0d80316600c4365ec6d80328600cbd80316600c6d8031b600c5980062cc0400c5ec018b301604c058130165ec00b00602c0181b010168a18587166107c8db0b31b6169c7da36c20ec1478b31b62cc00db058e23f650c02c6d8098db16602c018b30360061660062cc2bf81345600985983302603600262f60160260018bd80584f70004c2cc00c06c001305770a0e13bc137c066e01002c026016006002cbd80b0aae16602c5980980b066849f0262f600b43613fcbd8058030002d026153c2cc24780581316680b0a2e2cc058b300b16602c5980b52f6143c0f1c51668837717b032f02bf06600022b2f6026aa50668ac04c0bda201980004c2738b300b16606c00c0d8280984d7098e11fc237837f06be115c10dc198022b004d15a04e7009897b004d15813456097e11dc5980330360cc0d8000268ac0984e71660162cc0181b00606c0404d159412dc5981300b066aa02cfda04c59833502600c5980b02602c099201600c05803036400016a2cc05846742cd0168130168330067ad026a06c1b780320cc0d8018331b6105c20381d39431b601650d01636c058db07fe072e286002c6d900b003000b143038f017b801604c02c36c059036c0031fb14306da1b1f636c2cd0260058db01604c0580180fbc02c04c0581b016004c0591b601600600f9c1e38026036026a016809839700b50062cc058b3500606c0181b063e0abc7ec018b30061fb01600c6d80594301636c05a18cfd8418b802cfd9405804c00b03602c803002c04c016813450d00b46d80b00980b1660c600c0d803036000980b01300b02602c6d805a28602c09802c0d801800b00181b00b40330060cc000c0cc018058030098000d0360cc0194300606c00c1b7813001836701600c0d8030165ac00d06b40186b00606b0000303600c0980302600c1980301600c5980306600c198000c06602c00d05a0cc000301636d003016) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_3 : List (List Nat) := rdLv WT 11 48 0x4502700400400139611409c0280200200232388a04e49c01001000c2281380524e00800800711409c010010000b58450270c400800800611409c0286200400400388a04e014008002fccc1c4502700a00400308a04e01400800076c2281380509200400308a04e0140100017ec22813805004004000bf75f42281380500400400388a04e01401090000c228138050040040000c711409c0280100005184502703401400800611409c0280200200083388a04e01401001000301c4502700a00800800050e2281380500200006b08a04e0140080002ec228138020020000a939711409c938020020000ab88a04e0140080002a5f9d8388a04e0140080002ae228138050040005f815711409c028021200000ab88a04e0680280002ac228138050020000a80d711409c0280100005c0ab88a04e01401095002001c4502700a00800800682e4984502700a00800800711409c02802002000ad388a04e01400800086c228138010000558a0aa711409c010900000558a388a04e0084a801000c51c9308a04e00800800628e228138050020018a308a04e00a31801000055c4502700402400015611409c01001044055845027004bdc00800611409c01004248001845027004010008cb6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_3 : LevelN true s6_T 6 s6_d_6_3 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 753 187 0 0x237c044787f70094f016809802c0d80180d8000b4018fb086a805aa0134473846b88a7016225c44380311ae2cc047a02c5980303600c0d87ef0f9e00c358030661e9c3bb805a10ca180b0d9e3ec05a10c02c433843002d14301610c01606c00c005a286801600c0980b166217c2180303600c0d80303600c1e7c7d80581301600c1f688857101e02c287d900641f64011e080580304278807002d08602d02600b108e10c06c0058fb08602c09802c006280b0130fb402d0c620fc2180d80181b23ec50d55400c3e387b701b0f2e1dbc10cb59c35508600c0d8032d601600c7d836b805880187ff0431431410c363863400860361e3c3b380b0030362800342190200c10c05a00604c02c0184300180d80b006069f0001686b0ebe8059430163ec2186ff005a8433960160cc7d801604c3ec0980581b0163ec80b540180a02c09800b003002d0fb500640587d802c018158fb0161f60030016191c0180d940980303600c39787270dee2cc018fb0061b3c31f871f0dde2cd00018b30058717006406c7202d00387800c5980b000c5980018b30560066ad47d8058b31f602d126843400d0162cc058fb28680b1f680b0860cc01a47d9016914a00302602c00c80c1e02c323aaa0c686471660068617459a20607500323eca000303600624c0194300b1f600d0fb01604018b301600302600068fb0060318001a18c018b30001813003202ca180316602c0990068e02c0180b00606c00b1e202c00ebc000062093e4067e0297002c0d80b) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_4 : List (List Nat) := rdLv WT 11 48 0x450270040040008f02ae2281380200c0005f815711409c010061200000ab88a04e0680300002ac228138060020000a80d711409c0109500c00400388a04e00803001000d05c9308a04e00803001000e2281380200c0040015a711409c0100100010c77388a04e3b40100100010dc4502700200055043611409c4f80100010d8450270040005f843611409c0109000010d8450270040040004320ce2281380200200060043711409c010010000a021b8271e600800800511409c798020020018138f300400400043611409c7980200200021b89204e00800800086c2484502700400400043711409c01001000f2584504200400400288a04e10801001000c2282100200200021b08a04e1080100100010dc4503f00400400043611409c0100100018d84502700a00800800611409c0101b00010d84502700400408843611409c0080002a2a821b88a04e27c0080002a10dc4502700424000015086e2281380212a00400043724c2281380200200021b88a04e01800800086c09c798020020000ab08a04e3cc01001000055c490270040040001561141080100100005584502700406c00015611409c0100102205584502700a008008001dce228138ed00a008008007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_4 : LevelN true s6_T 6 s6_d_6_4 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 923 299 0 0x1b5e361c00c0586b00635bc6a38a3f16602c1d5c91a7e00c3ff9e34d5a80b451b843447d8031f60359c34dc018fb0b3000602c003016003459a9ab0162ccd58b34499eb001836fa90eae2cc058b34a19e3541600c1980342cd0e0e8fb0c6317c2dbca18fb01618c00ca1a00c7d863189e16ce16ae2861a0e33dc02c7d80161430baf169e017b80162860161f602c1f633fc6778c070a18bf7174e166e08cf1f68db15ae2ec553a801863000c286173e2d1c07ff000c50c00c18d401818c5ff850c5f78b970b2f0630861b1d0c6823153e02c018c1f0b8f2863ec0586300328601dc02c01a18c60b85c38013801f14300631fca18b3f026046026552430fc058c372430bc309c01892480160aa0068098b5724058b30162cc900606c0181b2401dc007c058c070bff164e2c1c15ee80194317ce016006152e10163ec8030c617ce00c58f8aef2862a3c058bf70bef007e2f9c2c5c57f8030a181afc058563803002c7d80b401863200dd003161e50c35b8abf007e00dca00c026008f016075e00c2aa02c7d80b47d80b0c602c7da00c318034318030c600c3180301600c31924801600310c6a286801a03ec058130162cd00c600c0980303600c31900618c01823016951400c0986306af016156e0a87003506300604c3538aaf14fe02c7d8030c6a00c28600600bc3180580180163ec018635006143003005e18c02c00c00b286129e02c0980b0fb0160860061ffc2180301600c0d8030002d0068a5002c0181300614ee00b401aa14069f016400c09802d356277c4d7897f1666ac5278a471f69ab13ae1d1c4d389771668a370d8e281cd589cf0368234058fb00618c4ff9ab138e24c327896f0163ed00618c33389f709bf286263d1f600d0fb016013de803136e3ec01818bc7d80803140e02c0909ff09f700680580803036900624c01943006035602c0019ab1431ab143280306bf016029006dec0581200dbd80311f600c1abc0580a401a02c0500300b00604c050060230160401823003069f016000c09801849f88ff2863ec44f843402ca180b1f610d28624dc05943016239c3ec05843) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_5 : List (List Nat) := rdLv WT 11 48 0x45027004c5c00015611409c010013fe0558450270020000a95d611409c01001000054aeb88a04e4f80080002ac4981380213e00400015724c09c0100017e05589308a04e00800015026e4984502703400800015724c09c010010003000ab88a04e008008002b42a9c4502700427c008002b4e22813802002000ad03b711409c01049002000ad388a04e008000382b4c22813802056000ad308a04e0080015a026c2281381a004000ad308a04e00800800050569c450270040040015a01ae228138020020000b95a711409c0109500200184500216400400288a04e00859001000c228010b2002000ad308a04e00859001000569c450b70040040015a611409c0100100119584502723a0040015a611409c0111d002000ad388a04e2d400800511409c5a80200200184502716a0040015a611409c5a802002000ad388a04e008b20002b4c228138020022c0ad308a04e0084800002a569c450270040000a95a026e09c01095002000ad308a04e0084a801000569c930270040040015a61140085900100005584502723a00400015611409c5a80100005584502716a0080080002ae228138022c80000ab08a04e008008b002acc1c4502700c004000157
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_5 : LevelN true s6_T 6 s6_d_6_5 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 929 440 0 0xd580b00031431ab0030dfe04c000601980018a18030661abe000c0980301ab222e80591973562863562866ac02ca5a455cd58a197c88ab8355c02c32f80300b04600602c3ab80306ac0fb522ce457cd58a19ab1f61663ec5987d8b31b68bb5488f88578a470cae0063560066ac019ab0019ab00628634fc00180b1f624d294058fb4853a0b1a6e90067ac00c85f909f0b301680180b16600d10b706600c857909707b38b3094f0060cc81f85980b0060cc0180b16600d35606600c81b83d5c5990066ac1980183300306624c00c04c01859800180980300cd1263a3c80f804c198403c7a38b306686b1dbe06624c74390270660ff71e3e2cc358ed7033006506600d50330214e0031660030598001902f0b31efe0d6026006417c2cc05809f00602c59801833006415c2cc058b300b0061ab400c498098931660162cc049a00c0d8030f580303600c0da29ab066aa80306600c1980306600c1980306600c1980335600d4d92480060d5a20cc04c498018b300b16601980302600c0d8030664018330061ad080f8e4f1c8e200e3fbc1e7e3c5c00c0983303b3c200c39fc0cc018fff1e6e04c76380cc01893006025c198030b307978f0f000312600c04b83300616600c80b008ff70e2f1c4e50060b300478f070eef040183300639dd1661e0e00c3b9d543dbc243c80b49240183d3c92400b000c058b3094f01604c92405a00301600c0d80310002c8f1f0dff28a0062cc78381d7e0060cc803516683adca1bae1400604c1d5e14373c6e3940a400c0980326ad1cbe06c71b8e0f0261aca18e871cae1f602c35a50e4f40e2f400604c4981b9e006391c389c6ff8dd71b8e09ab00638fcd581c3e802801b43050064d5834bc1b9c01b430060cc000d07d81450031f616600c5987d8080340581248031a4e016000c01600c598058031a4e01600c04c01a02c081a3e00c098000c06b02800c3581b5c003026068f00180b) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_6 : List (List Nat) := rdLv WT 11 48 0x22813802002000ce015704e0084a8010003b98138ed00425400800611409c01095002000553827004254008002fcc09c0109f12a00400308a04e0084f895002001c4502700425400800076e2281380209225400800711409c010010005a5845027004254008002d2e228138022c600400308a04e0084a963002001c4502700425400800692e2281380212a00400139711409d980020020018450276600084a801000e2281380212a4f400800704e0084a8010002fd8450270042540080017eebe81380212a00400308a04e0084a800070c2281380212a0ac00308a04e0084a801000051c4502700425400013611409c0d00212a0018450270340084a801000e2281380253225400800704e0084a80100041981380212a004000c0611409c0109500200060388a04e0084a8010000a1c450270042540080001ae2281380212a00400017711409c010950020004e38270042540080002a5f9c1380213e2540080002ae22813b3000400400015704e0084a80017e055845027004254000bf02ae2281380212a0000a813711409c0d00212a0000ab88a04e0084a890000055c1380212a0040001520ce09c0109500200060015711409c0100002a04da0b82700425400800682c22813c66004004000157
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_6 : LevelN true s6_T 6 s6_d_6_6 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 714 564 0 0x29701600c29803297e24c09893144f0b3279e024c9c380da3312603626ad0660068356527ca33809893006143126166024c9bf80d893b9ab24ae0366ac5980b26ae42bc5980316602d3d6356284e02c9ff84e5c9a7842bc8d59006452dca53aa949f1ab28fe517ca1b805940700602c01f8c3713fe4f1c9db93a7271e4d1c99b93072803249e48dd243e6ad1262cca0780301600dc59933f126a947716602c598934d58b30162cc0593671269ab44478a2cc24d0d5a8498d592e7424c04c01893288e2cc02c5981b00301b0030368a2393bf12600c0986ad066893288e2cc02c5980303600c0d9ab25be24c93780303600c0da8934941f1666ac0180b126a80b265e1c9c598933d600c59800fc01b8058132200b00602c0181b000b35627fd16602c9fba2cd1ade8930164c9c499eb0498031260006126400604c4981b9e00189300650c0181b0031b8e7ac24c9006093000340d5a006804c498599ab25ae24c93380d813671260361ab4198e8f02cc049a04c6ac96780da1fdc598019eb200c8538a1260cc74385992ff258e0360429c2aaaaa12600646c6990b3497b92bf5248e48bc06cd5a91b0031a602c5980309300606cf5896f0030360061ab00b1ab50033d6489cd580181cc4d580067acd5a805aa8019eb24be00c90b9ab2a9257490f80181312604d00341ab06650d12600606c498dd74a8130366ad02606c0981b4058b3535624c058eb202c59a82335680b16602c0d830ba24c0d9ab0061afe1c7ca184477c293c3378019430031ab00b00635dc058810030e2e6ac00181b00635650cd58e875016a00cf580b1f600cf58d670e1e4019434019430e6080194300340cd1ab003356439bd000602c00c598058) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_7 : List (List Nat) := rdLv WT 11 48 0x8a04e4580100002ac2281380229c0000ab08a04e0040001402a2a9c450270042ec0080002ae228138d20040000ab08a04e0080033d02ac22813802000055ecb08a04e0680100002a431c450271e200800015611409c0d0f10040000ab88a04e06800015154c2281381a13e0000ab08a04e0680101202ac2281381a0040440ab08a04e3c401001000055c4502703400400015154e2281381a13e00400015704e0080080002a2a88338270040005f81520cc2281380200005409906711409c0d00200005483388a04ee1801001000055c1380200200060015154ec1c1380200200060015704e008000c017e055845027004000600bf02ae2281380212000060015711409c0100018005409b88a04e06801000180055c450020020004b0156114008008001802580ab88a04e75401001000055c450270040006016502ae228138022c800060015711409c0080002a2a806b88a04e27c0080002a035c450270040005f81501ae228138021200000a80d711409c0d00002a0358450271100080080002ae228138020020000a9cd711409c0101c00005406b88a04e0080d80002a035c450270020000b815154e2281380200005c5f815711409c0109000005c0ab88a04e0680001702ac2281380200205c0a9067
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_7 : LevelN true s6_T 6 s6_d_6_7 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 674 680 0 0x607fc06c80365c367c05803602603601611cf1d3e363c33f801b060f0162cd0fee80181b0033d600d05803001b00b01b00b2d0e58dc00c8fb913f23de451c08f7a03602c01846fc89b80d805806c02c000c0ff900b000301300600b26ee23607fc7d80b006a8aa801600195972abe479c8939eb41607600d0360163ecb63936f0d300634c204d5c85f8058518fb080a02c0fb016116cf2d6e8fb268e4cfc8ef911f216e0598fb45981d92016004c7c00064900b0262e000340980181b0764c3ccd8d300682c019ab12fe28c058b301b202d01b12ee0ec98399b1f61668aab80b20600602d006553cd580300b000cd581f1c00302600335600cd58032860064bfd0260cc0d900b2a8e4bdc40d0063ec0580303600b052e1ec02c0180b20601632c00c05a00d01632c058034af7a35680300b0006013207b70018a1800c098019ab2c3e06c0260a18130068132c2e06c04c50c0d960f0fb0164b1c0d833480596070368058fb257e19606c01aa833013066a4adc93f91c70a1910f53619ae1ebc658098199435360cca1a579caeb813254e50c198a1a9b00587b00b00632c05a06c09a00c94781b06600d40d928703300601689af16602c803249e6cc89a71663ec1e5c0580340d803405878f2b0e6ac81b0c648124700604c000cabf80b026001600c06c0180b40181b491f9b312600c2980301680d814b80301b005803001606c2aae0162cc00c954f005876f00606c80161d9c3181b00687d95470061f6002c7d801648bc01813000303602c006a92270ebe1ac14b823) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_8 : List (List Nat) := rdLv WT 11 48 0x8a04e01c008006b8cd744502700e00400308a04e01cc3001000c22813802002000c3b08a04e01c01001000d71c4502730c00800800611409c0398600400400388a04e01c00800154c22813807002000bf330711409c03801000c2281380713e00400308a04e008008cb02ac2281380200200065815711409c0100119605455388a04e0080097c02a2a9c450270040040017b611409c010010005ec55388a04e00800800278c228138020020009e015711409c010010004f055388a04e0089c00002ac228138020020018f815711409c01001000c4184502700400400182611409c010010006080ab88a04e0080017f02ac22813802002000ca815711409c0134f002001845027004d3c0080002ae2281380200200233b08a00400400015134c228139730040000ab08a04e0080080002a22dc4502700400400355611409c9d8020020018450272760080080002ae228138020002fc0a8aa711409c0109f0002fc0ab88a04e0088980017e055c4502722800800015611409c8a0020002fc0ab88a04e008580bf02ac228138023dc2fc0ab08a04e45001001000055c45027004004000153cee228138021200000a8aa711409c0109f1200000ab88a004000488155
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_8 : LevelN true s6_T 6 s6_d_6_8 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 993 752 0 0x20d00b32fe86c418058830131060eccbf80d883194700681b43600644c0588302601616c0ccb80b00602c0181b026064dc002c0ec65fd01607601683b402607620d03b00606c0181b1fb0067ec018fd83b32ae00b0518002c1d80b14602600b01b0160060001607601620c0d91303b00b41da01303b194f327e02c0ec01994f16604c1d80b16600c0d80303607600c5980307ec1d805a04ca180580310602c1d9430058518b3000583b01628c04c05813001601b0164018005841a016a1b10601620c04c4183b22603620c80322606d0d80191301620c0980585b002c098202c0180b00606c1000b03b01628602c0ec05911300981d88322616600c0d80303616600cfd8031fb076a60dcbeba977717070165a9c0d80581b2a4e441d400b03602c0d80b03600b00606c02c01800b00600b146014b80b0be7803405800c598a1803404c018b300b00060162cc0eaea625cc4fa982f2f8ea5dbc5bfc5a7cb47966f2b8e55bc02c598a19116650c45fc058030d2e06c09803401606c00c0d96f735600c06c018a6f0d2e0058b328058033563ec06c3ec0580032a2e6ac018a18018fb0b300616608bf1f600604c000303600ca8794316622dc0d80303606ac1f600312600c2860068fb0060130030b300601600060d581f6987712650c058031f60263ec598058b301b1f600680d80180d8034598d580186ac0180580062866ac00c02c00181300301600c6580b29606c02c6ad0062863560266ac018058b31ab002c0181b356599c0181b00606d30be00c0d80b41ab01600312628635602600c59803008f0160006609cbdf856fc7d90b4e0eca8394cf241e143229e43fc5987d8b31b6169c0ec3ec598fb1663ec0181ff0fb01600a63800c09800c2cc0065b9ca6b9b317606c00c06c2f6e003f006e00c50c00c7d809803166016000c3ec058a1894f1f602621f6299c018b30162cc7d8b3303e5ebc0181b00606c7d969700606c018adb9307e3ec0d8032dbe2cc5338fb4341c05a00c05801a81b300e00c0d94319fe00d28600c05883700696b01b2480160019e30dbf0160b62fde00ce1882f01600c1ac8820827000030a604103e000c058030b678c02c0193301600300b00602cf18033565e9c33dc02d3d6a81b2f3e5dfc0581ff28633bd5146acb1fa569d2ace0000d91d71ab1d4e369c52f873f0d0e001b) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_9 : List (List Nat) := rdLv WT 11 48 0x4502700400448000338e2281381a002000ce30270040040019c20cc09c01001000300ce308a04e00800800180671c450270040040046c338e2281380233600400308a04e008cd801000671c45027004004000cb611409c01001000735845027012004000aa611409c010010011ad845027004024008008d4e228138025de00400308a04e00804aef002001c45027004024000bf611409c010091200018450270040240080020ce22813802012004000c0711409c0112400005984502700400400199611409c0113800005984502700400400469611409c0100132a0598450270040063400061140080080002c2698450270040040b08b611409ccb0020020018138020022e00035f604e008008b800061d813b5e0040045c000604e008008b83180018138020022e0000aa611409c010011700005538270040045c0002fccc1c138020022e000302700427c008b8000c2281380213e0045c000711409c01001170001afb88a04e008008b800061dc450276bc00800800611409daf0020022e000388a04e008008b8318001c45002002570000aa61140080095c0005f998388a004004ae00061140084f8012b800184502700e004001876
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_9 : LevelN true s6_T 6 s6_d_6_9 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 1190 821 0 0x1b2742cc80b1b0f03600c59802c50b300b0b300b16600b01b001610301640c016006002cad80b2b60cb016232c058cb00b15b19600b003001601315b01685980b2b650c59802c59802c00c0d80316600c098031e600c0580316600d0f30160000c01606c02c20602c56c40c052e01650c018b301604c05903001600606c02c19602c9180b46580b009801603602c0ebc01801628600b0d739adf0b3000b166002c0031a600c998098016006001600316602c698230061a60160068d340261a62cc02c59800c0d803036003b800f861f01be02c00d16650c00c11a4cc50c00626606c0018230060b3000311a628604603600c04616646c11863208c05800c5980b400ca182300602c006009d1666ec003e00c118018518006697cd038338e28c0657c0581138030802c14600b0a300b14602c5980b0a1828c04c058130016036006002cdd91308300334ae6ec01850c337e20c0182cc00c2cc328e44c000c37611308343620c04c4194300b00620c04c418b322602602c418b303620c2cc019130362cc00c59837600c02c286336e6ec064dc02ca5802c37602c018b300b01300b02602c2d801604c01600606c02c16c002d22630ae1a4f345e0ec286076166192f22601d8db076226335e0ec898b30762cc01134d1f99cf07ec898598fd8b31767ec44c00cfd8db03b00b0a1866bc1da013040898b30260ec058b300606c0181b03b0062cc0183f60ec20c6a3c059a6f08343610602620c1d9a6f01b10634ae00d03601686c00cdd828c402c28c002c51809802c06c058d2f80300b076001604c0585b00b00602c0181b01620c0166a1c16c000b003b34de016a0ed00981d88340d80181b00b03b0fd83b00668fd3f604cfd8033f60a30d1380585180058a301300580d80b200c02c1d80b00980059bb0162cc0583b036681c5980980b0831a1701667bc20d0d8418098830766ec06c4190066ec0d805a1b00337604c02c2d80580301600c0d80b1060cf380160b6005883b402607637607600c0d803036076687c33ee00b0260ec0980ec7ec01a8fd8031fb07637602d0262cccff805813166673c09a9a0f16604c4180b01b376480b07606d16600c5980580980581301616c401600c05803036000580310602c0980b45980b33bea2cd01681301681337600b028c002c1d802c06c05900601628c04c0059bb089841a1b10602c22603620c80322606c4180988343600644c0588300b0dd80b00602c0181b02601616c0982000b1bb00b08981d80303600c0d80ec48983b0260ec0983b3f644c019fb0063f60eccd3802c146000b07602c51809802c06c058caf803000b) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_10 : List (List Nat) := rdLv WT 11 48 0x11409c0d1a800400400388a04e0680c002120001c450270340080000c611409c0c00200204584502700268400017154e228139240020000bb08a04e4900080002e2a9c45027002d8c000aa611409c0080002e2fc55388a04e0080080002e2c1c4502700400638000611409c010018e00005fb88a04e6ec0080002ec22813802002001c5817711409c010010011bd8450270020000b9e7611409c010013fe05d845027004004001ff02ee2281380200200237308a04e0044800002e2a9c450020020000b891611409c8b00100005d8450270040040b89c611409c0100100005c4e388a04e00a36801000c2281380100005decb08a04e0680080002e431c450271e200400017611409c0d0f10020000bb88a04e0680001717ec2281381a1200000bb08a04e0680080033ac09c0080002e2a88330270040040001717e419c450270340040001720ce22813b860020000bb08a04e0098b80100005dc138010003000b8aa611409c0080018005c553827004004000c002e2fdd7d027004004000c002ee2281381a0020006001771140080080002e2598450020020006001712ce228139d50020000bb08a04e7540080018005dc450270045900080002ee22813802002000ce0bf7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_10 : LevelN true s6_T 6 s6_d_6_10 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 879 872 0 0x681b1060060ec02c5980181b19604ce2786303618d0362cce2380343ec058fb00b0100604c00603602c000d0bb0162ec02c8006000b16601600ce17859879803384e1e6001879813000c0058018f30168b300b0060166802c2cc02c59900166b9c5980b00061ac027c00602c018b30161330060162cc0581b01604c05933002c09802c00c0d8058998000580181b0018b302b6008c01650c0591b01606c0582300582301606c02c5980581b01602b6008c01650c018b301604c0582300b01b002c00c0d80b0030ad8058799430161e600c0162cc058f301600600580180ad8018ad80300b0062862b600180b14300602c006016006056c01802c3cc598a180b1e602600b003036006002ce0f8b3381e02ca19adf16602d0062cd1a60460d34ab3823367e2860d303604606c318d3008c0d82303608c018d3002300058d300b01b00b1400dcba08cd9ba3d606c11a06c08d00b40d80b03602c0d9b8f1eb0366b5c5980b0360162cc058d30062cc058d301604c05823002c0180b00606c002c00c4cc00b1a600c998018405800c059b8710634c1185980b0d30034869800186990268032abe045c11a600d16600608d0058b30760062660061b2f26600c9980326608c001859800c023006023236120466c9c6987b1a606c5980d8b30c634d00616600c3d81660802c0d803016001881955701610300b10301600604c001656c01650c0595b0032a9e1ac018016003026551c0586b4018230062cc0585988180188180194301620602c40c0160030160062cc358030cb016043cda78cb15b065802ca1802c6580b003001601300595b36ce2cc28602c02600c083833006000b00181301fe6d7c59a00608c058330162cd0cb456c32c45603dcd8b8a18cb01306632cd63833456432cad8cb286a8c8cb368e56cd8f94354628632c59803065801963016196001de02c65802c658058034658b32c601632c00656c07380b00316600c199b2f03600c05803036) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_11 : List (List Nat) := rdLv WT 11 48 0x450273500080080039ae228139d535000800800711409cd40020020001c388a04e6a001001056001c4502735000800800356e228139a800400400376711409db88020020018450276e26a001001000e228139a8004005bc000704e6a0010010002a984502735000800800154e2281381800400465b08a04e75401001000cc1c139a800400400308a04e0600100132ac09cd40020020005fb08a04e6a0010010002fdc45027004005b3800611409c0c114002001845027030008008b0611409dba0020020018450270306ec00800611409db900200200197d02735000800800611409cd400200224000388a03000800800122c22813802002001b2308a04e008008000183b9c450271da00800800018e22813802002000060aa760e2281380200200006388a04e008000bf018c2281380212000006308a04e00800038018c2281380205600006308a04e008d1801000c228138023460040000c78e22281380200200006388a04e00800800356c228138020d400400308a04e00835001000031c4502700400400069611409cd400200200009b88a04e0600100017e04dc4502700400006013611409c0c0d200400400388a04e06001001040c228138f1030008008007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_11 : LevelN true s6_T 6 s6_d_6_11 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 861 910 0 0x46580b3f6813166a79bc0191962cc02c65a81b00303600606c0181b0068f239d1f03698b481b53d8e00cf5a04c0d8cb4f03813478fd03604c00c65a00c0d80302600c098034058018b31dc7080001a81b0033d1e80da00d02600d032c01632c00b0cb00b009802c00c00b4598cb01650c058b300b3cde04c05a1030162061d8f01640c001600c5980b02602c0980b19602c6580580301600c0d80b196002c19602d0da32c00b000c28602c32c202c658016a50733c0200601300300b0001a06cc580303600c0d809803196785cf038132731c00ca180303600c09900602c018b30000c44011e0160060002c12013e4397e000c5980304300628604c2180984340581b01606c218b331604300606c0181b00606c01882c0594301662c0581b01610c00b03601662c10c02c0d8201600c0d80302600c0980331602c00c598c580080318b00682d31602c0000680da00cedb81300602606d1434ed38633aee84303610c0d84303611a6705cbc384303610c0d80086719c47aca180184301308606c02c06c00c06c00c0d8433ade757c741ca184300328680308600c219d571cf71430060162cc02d0030165ac00c21a01600c05800610c80180580018a18e7781ffc00302600608600c80860163d600628608618c10d0580da04c00308600c0980300b0e9b80180980303600c009803210c00c02c04c00ce979d1f02cc01355003439ee2cc02c0d8a72dce2b80303600c0f580303600c0d80184300328684300610c019eb09caf0019eb28030098018b3006011e02c000c04c00683ed143400c5980581b4218030000980303600c04c00c098030860068a180302600c0d8058001903602ce679caf036729cc5894f202ce1a4cd395e2cd0ffe06ce43821a8016725c10c05800678c059c3504a780340da02c1f602c10c02d086036016204c200c6ebce2f83b) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_12 : List (List Nat) := rdLv WT 11 48 0x8a04e3b40101b002001c45027036004000aa611409c0101b002000553b0711409c0101b002001c4502713e06c00800611409c010010006f184502700406c008008e6e2281380228000400308a04e0080d940002001c4502700400400030611409c0106e00200184502700406c37001000e22813802036000f632fa11409c0101b000c228138020360001c308a04e0080d82b000c2281380203600009b08a04e0680101b000c2281380203600400106711409c0101b00200060388a04e0080d8010000a1c45027036004000aa01ae2281389f0360040000d711409c010010006f006b88a04e008a0001000035c4502700406c0000d3d8ebe84502700406c0000d711409c0d01b0000358450271100080d801000e22813802036004003a6725e2281380203600400388a04e0080d801000735c4502713e0040000d704e228138020002fc06b82711409c44002002001c1392f11409c01001000e09c4502700406c00382611409e3900200200006b88a04e0080082001ac09cd40020020007730271da6a001001000c22801001000689445027004004001a261146a00100100068984502735000800800344e228d61a800400400308a04edf001001000c228139a86f8008008007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_12 : LevelN true s6_T 6 s6_d_6_12 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 801 1001 0 0x1b650d0f780328600d0c7831803143435e867d0c3a147424e845c02d05ba0a70b3135e04dc36cb59d3551b62cc02cb580180b0c6402e05ee00c405803017b836c50c10bfa13f036c56b8fb0b3134e04bd0bb8210f41ce005de00d0130062cc02c0062cc000186341778030c6a006a850c78b300b03642de84dc847d083a0df417e00d0b781b075e80303600c81803196267c093801a18ca1803159e18c01a46d8001a28600c31803036016000346da2868018b300b03600302600c0d80316600c265c31801813003031aa200c063202c339d2063200c058a03af04001a46d803409800c06c00183180300b02600068db500602600c06c31a006016863166431a802c431840168030db01636c02c801813000c0d80b029dc0400640c08f8db408e80194300618d001a18cdd8018cb0c60018130630260062cc01863001a06701640ad70030b301600cfdfa859903780b40be80dc0d80b0c602c5679fb740ae80bc0d9000b036401a0204f01600606c0180b11b66cd00618c0181b246863006a8058031b600c0d8030c650d00618d19602d218c01aa87d9fbf47e5d0069fbf0362003c02d036a1f8f500b218c2801600c5980592301650c02c7d88318005a18c01606c00581300b4560130cb0261667c7c0980d80098c580980580063167d5c001300b0b300301b0004cf3b8c58cb3c5e316773c737ce378cb00011598b01328cb55456026062c0cb3e2e1f0f000099f4f1660162cc0d80181b00133cfe799cfa38f938cb3cae775cf779ecf3d4e7a5c011580268ad0fa78004d15813456032c598cb166793cc58099ee71e9f03600009a2b0267d3c058b30162cc0181b00606c0404d15813) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_13 : List (List Nat) := rdLv WT 11 48 0x8a04e00800800050735c4502711000800800611433401001000a228138cd00400400308a19a0080080039ac228138cd004004001cd71143400100100073584502700400400474611409cea8010007358450270046b4001cd611409c0100135a000e6b88a04e00867800511409c010cf00200184502700433c001cd611409c010cf002000e6b88a04e008008cb39ac2281389f002000069cd711409c00800028034e6b8271100080080039ac22813888004004001cd725e09c010010007358450cd0040040000d611409cea8010000358450270046b40000d611409c010cf00003584502700433c0080001ae2281380200232c06b08a04e0040e000154035c4502713e0040e00001aebe8450270040700000d711409c0d01c0000358450270040040009e01ae228138880040040e000711409c01001038001d3392f11409c01001038001c450270040040e00039ae2281389f00200006843711409c0100017e03421b88a04e0084800001a10dc4502711000800800086e4bc4502700400400043711409c0101c00010d8138f30040040000d611409c7980200200006b89204e0080080001ac2282100200200006b08a04e0080081101ac22813802036004000ee7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_13 : LevelN true s6_T 6 s6_d_6_13 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 907 1094 0 0xb4c5e036957c40c04c05891805923013024600c5980b1666cd00606c0181b2468fd80316600c59a6cc65a02c6580b19602c6580b1968d9aaa32c02c6580b36602d519202aee02c09f836632c04c91805819602c0980b166865a00c0d80303602c6580b4018cb00640c987d244f488e02c098cb097dd2eb8947d27b8933c202c91fc32c058134bde945d263832c059230166c1c65802c06c4a1e93bc00b24602cd838cb00580d80b200c0a485e00b02625e74b9e125f852ef920fa417280b00d880ebd27384058cb01691dd036927380b006aa4901692a790e39200c4a5e492005800303605de00c09900602c0181b24900602c80001949fe47de51400b036939c92dc02c659016a06d1257948f3d1e39420a02c0980b26cd48be2cc09a42747fe40ca1a48748ae0c600c81a5244f401604c918483e8479e016911c90bd20ba3ef478e09b301690fcd981207a0202dc9a050164d9805b9301632c232f202700580980b401810058130464e005a063028a01618c06c01606c18c10168030249016231f003005800606c00c05a31f00300b040c0a00b2060805c02c098946ae02c17b9e35471e6cc01aa2e71b63fde01600c470e18c05863046de467e02c3180d800b006140580301640c05a367466e8b7c0d803208f01681b54d98030366cc0d9233f6005a01f4f1a9504781b00606d28686c058cb0169036a03f51738ad7455e6cd1438b345d803489fc3cba25736606d17ba2ef0c69b344ee1e3d03fa24f03602c7da00c31a2a736689bc919fc7448e00c7d8030c69fdf453e44ce50c3c380b443180302297405a25f0c6002cfd38630405a2af006049153914f80b100304058b3480b24602ca180b01b3006002cd98a18d98a185016158e00c080b796a00c09016f2c05863016006863016156e00c00582ed401810162ec00b0a7700601600c098058db21f7436e50c31a12f1b6a00650c01863) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_14 : List (List Nat) := rdLv WT 11 48 0x11409c4400200224000388a04e220010010000e1c450271100080082b000e22813888004004001bc711409c44002002001d5b88a04ee5401001000c22813b9511000800800711409c440020026fc00388a04e22000800028c2281388800400400013711409c0d08800200184502703422001001000e09c4400200200083302711000800800180c22813888004004000c0711409c4400200200014388a04e2200100100022dc138880020005500d611409c440010002a806b88a04e2204f801000035c138880040040000d3d8e09c440020022400000d711409dca80200200006b88a04e22000800028035c450270342200080001ae09c4400200200006906704e2200100100030006b88a04e0040001401ae99c13888004004003a6611409dc30010000358450270051d40080001ae2281380200265406b12f04e004000aa01ac2281380200074006b08a04e008008003a0035c450270047000000d625e09c0100112000006b92f11409c00800028035c9788a04e0680080001ae4bc138020020006000d711409c00800076735845027092004001cd611409c010010002fce6b88a04e00800890000735c450270040040003839ae228138020020ac001cd711409c00800028735845027034004001cd6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_14 : LevelN true s6_T 6 s6_d_6_14 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 695 1236 0 0xd981b530ea3dd24600c00dc0d923540da00c0d9234d981b00606c01a91f246a10f03648cd9a903648d54cf80351ce817c0d9233f6a06cd980b00648d00606c007e00dc00c098034058018b31000066cd15381b401a96f40daa37d1b3a48c019233f624632d243a89180da8b750fe16602697246a0e70360167ec934baaa805883076aa891a206d457a87750b32afe055cd9a20c00c1d80b0062cd00606c48cfda24706cc02c00d4d9801842cfd814f1b3002d3667ecd9aa805801a9fb502e00d4039b32aa80f00b02648c09a016a051c1b319650d2460162cc91a42f4a8131666cd0262cc098b34918b33660810166cc40ce0058b300636650cd980b40192868dfd02b84f7e80594345ee7f9c00b1b30030168ddca490e8033f68030c602cfda36f409e00ca190b0402ca1805a4658d98059b3246f4201606cc0180058a18d980b0260408e0160030360060058196001628602c65846be00b02602c3660166cc059b30059b30162868d5c00581b34e0e801a7774e8e6cc00d4d98a18d98a19b30032b68feba4e8e00602c00c5d80b469e1fd700602d04780306cc06354eae9d3cd98a19b30c603618c21a06c18c0d82354e1e934fa2ef3f9e01600c31a00d2469401863534ba1b467e50167ec058d98cb00b19601632c9180580980b01b000b013016065a48d247a61f009865a25ff4a4e06c81a4df4d5e80b4cfe03600603600d353a19602d34fa67712a381b02ef01632c058cb4c7e03600603600c65a6cc6580b4c6e2537036405819601648d243a62719625df49fe06c81a4d7465a02d50cb04d2e00b03600b00d800b) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_15 : List (List Nat) := rdLv WT 11 48 0x2281380237c0040000d711409c5d801000035845027002001d100d611409c0100017e04c06b88a04e34801001000035c4502700200006bd9611409c0d00100003486388a04e3c40080001ac2281381a1e20040000d711409c0d00017e0358450270342400000d611409c0d0010240358450270340040880d611409c7880200200006b88a04e0680100017e035c450270340084800001ae09c00800154034833027004004000bf01a419c450270020000a00d20ce2281381a00200006906711409c0131700200006b827002000600aa01ac228138010003005500d711409c4f80100030006b827004004000c017e035d7d027004004000c001ae228138010003000a00d711409c0d00100030006b88a0040040009601ac228010010003004b00d711409c0080018059806b88a04e75400800180035c450270045900080001ae09c440020020007730271da22001001000c22813802002000ec308a04e22001001000761c450273a800800800611409c441d400400400382711000800800154c22813888004004000aa760e09c440020020018450271100040003b611409c4404900200184502753a22001001000e22813888004004000bf704e220010010007b1813888004004480006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_15 : LevelN true s6_T 6 s6_d_6_15 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 793 1345 0 0x59803581e18c0da2ff0c680598018598aedd5b3801a7d74e5e9f3d39b827cf42cc00c4f5e9c9c2cc00c16623f2e839d00606c058031660167ec05a1b00059baf2000180980b001a92f083375e18c0180b5455400032b2e05fd3e3a7173f686c34c01a2cc00c31abf7524e07602c1d840030c610521e9abc00c4cc401a031803095ffabe7431a8ff51ee9efd387a6a7006c31a06c34c90030051ae000b24801828cf000b00681300b16634d46399b07602d0d80b366895c99859900606c01a166893c69a8bf33618c06d01605dcd980b003002cd9882dc00b02600b36602cd980b28601600c0b78058030d600d409a8b70068cb166006059d457835a00c318030162cc006027c8980180b0061ac05aac7d1b3405801800b00991053802c50c01604c02cd9ab4f166013050c0980b409ab471660262862cc0180580306600d01680306600d59f8318034a87f16632c00d59b8b3400c31a87703316602d54658098cb550dea0dd3db850d37faa30130cd7413e0cc32ca1aa319650d562eac1c09a85f28632c50d51a2cc09a02d4278b319600d459a8470cb01600322600602c1980302648c09aac7552e091859a9f724603648d49fa3b2461663668cb00b486cd56b8099230161430918058599b3539e03648d49b94179b3501e16636648c54bea7bc6cd44fa24602602c91aabf1660162cc0d80181b1660062cd2abf551e48c0581336648c65a48d55f80316602c599b354ae00c0d8030366cd44b923504e00c59803166a48d026123005923002c48c01604c91848f3c00b24602ca180b16602c01a3c73f6246405848c2005a6cc246016804c6cd52780d9b3511e48d40f8598246166a47c24632d247809824604c6cd52380d9234d9a8870b300b16602c018d981b006a43d34f81b00606c01a7ec1b3535e006a5dd4afa90711b3202c9a7c9b35553cea75ca69d4bf94aba94f51fea2fd477aaa9cf006007e8a9c613a0168d9958702be8147) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_16 : List (List Nat) := rdLv WT 11 48 0x77e2281380203a001845027004074f8000611409c010010007c58450270040740080077ce228138023e000400308a04e0080e9f0002001c45027004074000bf611409c0101d0007b197d08a04e0080e800611409c0101d120001845027002684000aa01ae2281392400200006b08a04e49000800154035c4502700232c5500d611409c0097c1540358450270044900080001ae22813802002000bf80d71140040009a01aa2281397300200006b08a04e7080080001ac228138010002fc5500d711409c4f8010002fc06b88a04e008008b001ac228138020020005800d711409c010011602fc06b88a04e008009ee17e035c45027004004001ed611409c010010002fcf6b88a04e00800800260c22813802002000980bf711409c010010004c006b88a04e6ec0080001ac22813802002001c580d711409c01001000dcd845027004004001ea611409c010010007a806b88a04e004001e701ac22813802002000ff80d711409dd98020020018450277660080080001ae228138020020023b308a04e00448000154035c4502713e0044800001ae2280100100024406b08a04e4580080001ac228138020020004e00d711409c01001000edd8450270046f8008006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_16 : LevelN true s6_T 6 s6_d_6_16 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 994 1430 0 0xc8d8130031e602c00c5982eb700604c172b8001869974fa00c0d3003469a0130d31660162cc8da0f58033d600c3dae7700184cc000634c0193301300616600c02c000031661ec6987b0030f61a60068d340261a62cc02c599737ae5f0060698035cde06c098d30063d634c0181b0061eb00340994300187b0061eca1800c4cc0d8000c3d80326602600c2cc01901600604c0000c1ed00350591b00601ec2cc3d90161ec598d30f682c00c0f604c00c7980b003166001813040800183d8031430060f603600c83d80981ec598058b32361ecf58d301b0067ac0187b01600d11780b4b585992d07200019e323bf0061e65c4e02ce9a22700602c40c882221f0000b1d604442e00580301600c799e300301628c00300b00602cf18035c0e2cff46cd5bf9ab72b7e16bc0c78001669fbc6cd253a3af462e825d007802cc019baf0b32cf7011cf91d380302cc04c2cc00c4fce927c472e801c166b7fc05801868380b5b4e00d3660035bee7ec67fadbf5b3eaaa593eb0dd5eb8031660062cd53fa6e75000c5980316600c5980062cc00c05800c058003266009f0031016800606c50c05a02602c00c0d801802c003036823d5556a3ad4f52c97585eaf3caefd5bb80195af030e06c50c0da22cc0980b400606ca193b78030167fdc598018b300181b400d2c2701600cd98b3016460e7fdc0181b30c600c005aa6f36602c50c02c3180d80b02600580300d8859c3180162cc05aa6728606d0ab8b301b01b306300592301614300b43180b009801603602c00c00b06cc063569392328600c058630130c616618c05803406c00c0d8b30030b300681b1b300b0d980b003002c50cd9805801802c00c0980580183300656c598018058a18d980986cc00c058b336680301600c0d8019b356de00c59803166ad0f0062cc01a0d98030059231431b301301600606c0581d7803002d6778b34018b328633dc05accf286ab39c59803375e50c677acd7598ea0c64ed38d32b4e063547ea81d3ef850d39fa6df086769c0d83181b0d30c603618c019baf063006014ff802c0980580301b005ac1716602d5079ab0462cc06c4007e00dc058a180b00618c04c01606c00c0160c6a00c50c1778630130c62cc0580303640c6af1d17f80303600c0d863036acaf0062cc018acf863) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_17 : List (List Nat) := rdLv WT 11 48 0x11409cea8022c800400388a04e008b2001000589c45027004590000c02b4e09c01001000300848aa760e09c0100100030084b88a04e06801000180425c45002002000848966114008008001804244b388a04e00800800212599c450270040040010939ae228139d500400400109711409c0100100058884b88a04e008b2000212c228138022c80006010971140080080018042184502778400800800180e228138020023004e308a04e00800800180271c450272280040000e611409c0100100080d8450273760040000e611409c010010011e1845027004004ff80e611409c010018ee00184500200200007091611409c0100101c27184502700480000800604e008008d1000f05813802002344001f1604e009e00011a2001813802002344001f6604e008008d10002fd8450270040046880017ee09c010011a2000f632fa04e008008d1000c09c0100112034400308a04e008008901a2001c4502700400468800782e22813802002344001f1711409c013c0002001845027004f00008d1000e22813802002344001f67114008009cf0002fd84500200273c001ec65f42280100139e001845002002240e7800611409c0101d0007c5845027004074003be6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_17 : LevelN true s6_T 6 s6_d_6_17 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 1116 1495 0 0x180b0060cc058cb0060cd166a833401944a1d20cd89fb12761fec17c32c05b00f3d600c65ac47d60ae50cd5ac45c0dac23d86bb0af006833600e00d4066a3314b46602bc198cb301f0bf9c0ccf9a06652d066a6d1983360de52c05bafff53606d4dab03f22cd7fb9eb036ab0370cb016051d103600c6580db08f58178cb4058cb501b413bb0270b3602e6fdc01800f81b00cd454c0cc0184a5fbe41981b2a657f78035033608e2968935540d81981b14b00cc0d8a18330130360cc01681b166001f01689ab00668f5a0cd37ee06c19a06c90b8a19ab03303650c04c7acd5a0369eb00606ca1800c4cc0035efebc9c2ee72660deb80b0b9fc100184cc00613300181b00614309980980316601600c09800019cb03d805af7739602c286016bb7c3d80b00d80160362e670f6005872c03da0b23602646ca1800c3d80987b16646c06c0587b16606c3d80980323603600606c1cb0160061432ed73960032b6172b80061cb00303600602600604c018f300602c018b3000c0980061e6000659be1a65e3c3daf6f5e9e34c28606980d8b93c3d8d303610c6983d97678d30f606c3d81b001ed5ebebbbc1eb0f608cf580d8f581b07b00b3d610c1ec00c2861a6bb3c3da01307b16601607b40181a60f606c098d30063d634c0181b0063d61ec46cbebc01af8f11b41623602646c2cc8d97bb80b4598d35f1e00682c00ce584cc400c4cc000c998098030b30065efe02c0031a6000604c018f300602c018b300191b001afa70f30000c034d7c7801a1a60f5a34d0098698b300b16646d0035ebe7ad0130063d613317a3801899800193301300616600c80b000c6980300980019cb00606c018d3166bc9c0d80980311b2f37006bc3c46d0588d80991b0b32364059cb16634ce5801a0b00339604c00c7980b003166003236178380061e60018234d0098698b300b1663961a6bcfc5e2e00302634c09834c1eb006a3d600cf58e580340981b5e3e00604c0daeef026abcbc0d81323600c2cce59200c698b340d80303600602600604c018f300602c018b3100000c8d80302600d03600d77fa81b401a04c01a04ce5800c13300030f600c2cc019016001933013000672c0f623682c8d80185987b202c07b2360261ed0580181ec058018b30030e58030260063cc098200031cb0061a60062cc02c0f60d310f634c0987b0261ec3d61ec019eb0061ed763800c26600031a600c998098030b30065cfe02c000311b400d74fa0b23600646c04c8d85991b2e670168b31a6ba7d0580187b) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_18 : List (List Nat) := rdLv WT 11 48 0x11409c01001000598ad388a04e008008002b4735c450273aa008008002b4e22813802002000b115a711409c010002ca569845027004000601652b4e09c010950020006015a711400859001000301845002164004000c02b4e2281391d00200060308a04e47400800180569c45027004004000c0792e228138b500200060308a04e2d401001000301c4502716a004000c02b4e2281380200230058308a04e008008001802c1c45027004004600b02b4e228138022c8004000aa711409c0109f2c800400388a04e008b20010000edc45027004124b2001000e22813802002000b4308a04e008a9801000c228138022c854c00800711409c01001000545845027004590008002a2e228138ad00400400308a04e008b2479002001c45027004590000bf611409c0116412000184502700459000014611409c0116403200184502700459000800050e09c01164002000600aa760e09c0116400200060388a04e00800800180545c4502715a00800800180e09c011640003005fb08a04e008b20001802fdc4502700459048000180e228138022c800060014711409c0116403200060388a0045900080012cc228011640020006009671142b801164002001845027004590008002cce228138022c8004001cd7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_18 : LevelN true s6_T 6 s6_d_6_18 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 762 1587 0 0x4018330064a5daa7859b3ff616eb5470cb0169b9d033110700602c1980306600d6a7e61be32c05b38f5033006487da9b859b3f703600c19803014198936afed49c19b4ff5a67b3df435b36760fe5066803251ed3bd9c381b60cea401b51f5a63b3d70264a1d9afaa9b400635600d4da006aa50d4d94340980660060cc6ad4d833401ad2fd9e799ab833032c00c0cb34e7401865801a32d0598658b30cb166a877780362bed2dc81aa80351963e3d8afb34f5460ba04c7c7a56f400fa8058019a0ba5155559ff805a801b3bf1f2e8016a2cc02c19a016aa00d5196cd1d129600c296a006914b4dcea1d5e62ae00c50c29600ca1809800d06b000ca181b5400d4a5ab15702602c5980b659e46c00c05833319f006833166cc1c803166cb1c018330162cc198b30030160cc01a5ed98f8b3200c598332f60cc01833001833000c0980d80306600c598058000c098a18130031660162ccbd8657e0cc0181300606c019430061bbe0cc00c098eff2cbfd97780b0060059fb14301680980b00303602c0ebc018005800c77b8b306600650c0181300604c900b32e7003195780b000650c00030160060cca1800c5ed00060cc80302603abc0030331430335006120cca197ef833500680b02003066075e0006019803202c01a0cc01886ba41980301303302600650c6580b64cec79c00065ed93fb22f63bec71c058ef7612e7eca1a56f16602c19801600d927813286c89d8eba02d8c7984794400d8f7a0662f6000650c01990f97b03662ae0cc00d7f7b21706606c018335907b1cf636ec61c0da95bd006ab207066c6fd8cb81b4198131434565196aac5bd4d81328604c575c0cb9434d6066a04ca1a0cd8b7b06f097b0330262860660260cca2ccbd84c59c06604ca181315cf0668b34018330030360cc018cb016a4199) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_19 : List (List Nat) := rdLv WT 11 48 0x8a04e754010018f4001c450273aa00400013611409cea8010320018450273aa00800800050e09cea80100030055308a04e754008001802a9c450273aa27c00800180e09cea802002000600bf75f409cea80200200060388a04e00800800180715c450273aa004000c0026e228139d5002064000c07114754010010002598451d5004004000c012ce228571d500400400308a04e75400800180735c138020020006016217eebe81380200200060162711409c0d001000300b1388a0040040016212cc22801001000300b1096711409cea8010005898450273aa004000c02c4e22801001000300b0b08a04e009e1801000301c450270040046008b611409c0100100030045b827004004000c02ca2a9d83827004004000c02cae09c010001805945fb08a04e008000c02ca2fdc4502700400060165028e22801001000258b2b08a004004000c012c595c45027004004001662cae22813802002000b29cd711409cea802002000b2b88a04e008008002c4595c45027002314000c0611409c4b80100030184502712e00800800180e09c01001000300ad0aa760e09c01001000300ad388a04e008000c02b404dc45027034008000c02b4e22801001000258ad308a004004000c012c569c450ae0040040015a6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_19 : LevelN true s6_T 6 s6_d_6_19 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 760 1727 0 0x580301632ca80b00608011e0058cb005819600ccabc0580349b1d19602c8cb01602619604c02ca1972ce2016e3dd0cb18b000b28602ce4bcc58b338bf196016dfddc938cb16602c65833006e57dc778002cc5ae47dc73a60770cedc7c019eb2863e3c0d80319600d722ee37c59b5df617e8f8f405b24f5721e32c59b717632e8cb0262868ad5c6baa34c89c19a81328604cac1cda39434e6196a04ca1a71aee11c19604c50c32c04c62c38cf19698b0cb4c75c0da0cb02650c09957f94a11ca32dc53b88f6e1ee0dc0cc01b80f3f600c19ae21d705e50cd9ae1fc59ac63daebb0af016833700e02c5196a3b15b4766c5c1960cce05cdfbc32d01a19656d196a8d1d8cb708e56cd8fb7ff5462cd518196b18f1630cb016149bf391962ccb196fee02c32d5c0f8ada48d1661962cdb7fb5cf62fec29c56c0cb16628632c04c598cb001a2cc0d8007c01b09f06584d98cb47ed1962cc65a2cdb7b8277500e2866cc32c599430131fb366859a7ec018b32866f3ede1dbab8cb016a0b016ab77f4018cb016066dd7c0360cdba7b70f1bb06d7ed9dc198a1801a80d8334ddb77703650cdadc01b3870360cd6ede06db9bb7076cde00d5ad7b12f5420cd098dda132bce06684c8333764560cc50c198136dae32c6d2ed99c03328602650d358a1833509b59f0666ec0da2b286db3db47a6b550581b50d8b36cbe00cca3c0da02c6580b507e8b17740da02c6580b00606c6580b54d6bc0da7ec59b657634e019865b6df6d8ea06624d419a01b03303606606c598658b30d6819805a86cde0ccd9fd016295df0660168334036066805b657036d71cd65c1980d8330d68016906604cada06d94780b0062cd00b5adf81b6c7ed83dab786580b676e00c058cb356b5670cb01652db178336beed77c9638cb675e06c19ac8fd6c4ed81d006d7bdaeb92bf0cb674e06d5495b927f6b1ed43cd37da57b467681ecfbc65a6b62dece7d9bfb377036359f62de254ed41da2bb3970331356040cc49b587620e0cd1a6bb4a7688ed01d9f38b3066c59c35b36f) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_20 : List (List Nat) := rdLv WT 11 48 0x11400800800180258ebb88a4a000800800180259c45002002000600963ace22801001000301e2096711400800800180258b4388a0048c800800180259c45002002000600962cee09c0080018059855308a04e004000c02cc2a9c138020020006016617eebe81380200200060166711409c0080018059809b88a004004000962ccc228010010003004b166711409c01000180361845027004288000c0611409c010a2002000603827004004000c017e735d7d027004004000c039ae228138010003000a1cd711409c0d001000300e6b88a0040040009639ac228010010003004b1cd71142b801001000735845027002000b31cd611409c00800180598e6b82711000800800180735c450cd004004000c0611433401001000300e6b88a04e008d6800180c2281380235a000601cd711409c010cf00030184502700433c00800180e2281380219e000601cd711409c0100118032d845027004004000c0196e22813802002300659cd711409c0100100075d84502738e00800800611409cea9c700400400388a04e75400800154c228139d513e00400308a04e754010010002fdc450273aa00800890000e228139d500400400038711409cea8020020ac00388a04e0080080038ac228139d5004004001c57
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_20 : LevelN true s6_T 6 s6_d_6_20 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 832 1847 0 0x5e2fb8774e662c6594302632ca9286a8c32de97b8ff5466ccbc571962cd1594354e60cd8ffa4a1a9b14306606d6c3ec43d3597b06650c098332a4a1a9b0336ecec7dd4d9ab2d85c1981b45650d535865bd270598cb6eaec3fc72c1e77bca7196286016a16632d396f53c599433ce7016e95c598cb7acef51dba7833006a1b2af4fd0060cc01af4dc59b5f761eef27c05ab0ef712e85465a231cb446ac5c32d11919672c8ac658a18196f41c198f31de4b8cb06650c04ca1a73143196a23782e32ce58b345650de7fbcbf4e6065bd0f79eea06624d419a01b0331661962cc35a0330360cc0d8a0cb003793e32cf2bd0062b0f196a0068cb41661962cde1b9e078cb0b3196801b0e7206a00632c00d19604ca5a785e2cd94780181b6e7e006c39de3fbc4f016ef7c0cce9fc01833366bbd703300656de379b9bb1b7196a87f066e9dc59b93f5e33bc47405b5ef61aea1dc0cdd378b35550dea0dde03a7371aeee9ceddda57bb1f758eeadc19ba67749ee91c598f05dc6b942fbb9f761ee97c32c136610cb246effdc379196e33c76ded29dd7fbabf755e06c81ba3f0146592377eeeefc65bb975db3baa761de40dd1bb85f28cb405a84f770ee95c59b83f5202dddba04d423bb5f753ee8bd51a280b1b3016a8d00b286a8ca1a04c0cb00b196dcbdaf3b1af619e366a8c65a02d3b57752ee89c6581980580199dbfa02c0cc02d066806c0cd525e7016e31dda781b0330361ad5405a833718e95bdd0faa016006759e945555402dd43b72714aee8006a06c00c65b727003618ea80b5419ba17456c0584ada805a456d24bf38bf220ec67c058a1856c05943013005a206005943166a805a95b717ea04cc58cb01632c01632c00b02616600c65802c0d801800b02628604c02cc58cb0058130162cc0181b00606dcdb8cb00650c01921b8cb00b260f28600b18b73ae002c6580b0260925f801619628619602c2739ecc1d19650cdf9c6580303600dcd788300b00632cce3c0581b65cee69d19680581b01632c0181b19606c02c018cb016e71c0d8cb4c5a01606d401a02c0019eb14300680980303600c023c0580006981c01606c6580b) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_21 : List (List Nat) := rdLv WT 11 48 0x8a04e06801090000301c45027034008008c0024e2281380200230008b08a04e06801001180045c45027004004000c0022e2281380200200072b08a04e06801001000395c45027004004000c01cae2281380200200139b08a04e068010010009cdc45027004004000c04e6e2281381a032000603027004004000c0158c22813802002000600ac711409c0100100030008388a04e00800800438c228138020020006021c711409c013d8002001845027004f6000800180e2280100100025855308a00427c0080012cc228010010002585fb08a0040044800012cc228010010002580a308a00400400096026c2280d0020020004b308a0040040c80012cc22801001000f304b308a004004000963aec229280020020004b308a004004000963acc22801001000f104b308a004004000962d0c228012320020004b308a004004000962cec0080080018025855308a004004000c012c2a9d838020020006009661140084f8010003004b38020020006009617ec228010010003004b0bf75f400800800180259845002002240000c012ce228010010003004b01471140080080018025809b88a03400800800180259c45002002064000c012ce22801001000301e60967
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_21 : LevelN true s6_T 6 s6_d_6_21 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 1149 1991 0 0x10060ce23bb007834e881ecb9d3538d300606c01600e197c19f00580333680275500b5400d20cbaf9fd402c0062865006143002c01c327831e00b00604c02c00e0c3823001943001f5500b5461e3c3cf863ea006aad5cdb79627037e026943001a22cdc4f80d80b6d0e2cc0db1370b3006f2dc0d94300328600b4c317006007c5980d961878037ceebc77713ed8dd89b8130060cc65813286500b050035428b300b16606c00c0d8077401600e183a06d94780b16600c0d9f37a00d026803033003217fc2e708330062e600c585be0cc00e0b78337cce01b03354cabc01b24f40dc2d742af0660360cc5cc046580cdf2f806c198b3196e51c5981b066c91c0d8b58198058801a06c02606d2d7059c2cdccb81b654f0a5c0981b013066c15f0b3730e06d94bc2a728606ca181b008cb06624d419a0130330b3196016e4dc0180d833003646e02c35abe570cb726e0cd91ba86583340d80314303301306600c02c5980301600c0d80328600ca18033e4f06606c28632d091e117c1bf286569e6d9e25a093c0870cb14341cf419ba67749e915813551a2b54632c098cb050c659099ca1a0db8cb20cd1d943568e32cdfbc098cb28680e08f865a2b1968ad196a8c0990a183383ff06bca18b0f81b77d6806efe1c0cd073d196286ce7d9bfa45604d5368ad4d833026943066286067069ca18331964198a1a33286585c1997f381306650cf9c02f0334560cd15a0cd4d813432c198acfc816f009dfbfa8cb0a1865819a631968099232d06632c160f411780fe7f6ea0cc28606698c066809920cd143540cd41960ce0b78cb0668ad0cd7026aab3736be581c0d7b003dfe7b051e057c0577f5e232c19a286196033204d043c65c01f06650cb5143065833196833404c820e0cb546aaacbcdab98b1811e32d3998b45628604d51c08f400f419943013286196a8c50d5181356047a7354ff3d419a94354604d5181354d98232e03baa336692b27032d22b196143032d06628cb06650c04ca1a731960cd450c198cb2033404c802e033536aa57fc0d397b17f1e0cd3597b45628604ca32d4dbf8f28602650c0cd4d8a1a9b2a55465aafe3d3594353604d4d81354d5820cdfbba9b356915f700cd22b06614306604d1962806650c04ca1a6b066fb5df47ab1f369e7a4ee3dc65b787624e286f8ddf07c4b0286fa5d404d196145604c286f53dc978b374be8ac65915aa3286a4d28604c943432dbbfb11f08286a4dbffa2b47632dc938135468ac65a2b5462cdf5bbe872bde067dea3b88f375f63de0cc50def3bdbf7d61f4ba286809a0cc28ac09850dbbbb21f036ce5d1583322b5368a1a8b0264a1af4fdc4381984143516bffd15a33066c85c09a9b4560cd15a9b036bc6f196ddbd9078b34a1a465af4ddc8bb62f06606d286906694357cce8ad5a57b2275e33b87f6c4ec45c0da943196e43cc81ca0cc0d8cb720e9286a8c50c658b3) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_22 : List (List Nat) := rdLv WT 11 48 0x11409c0100118032c55388a04e0080097c1802a9c138020020006017f604e0080080018081d8450020020006009a611409cb9802002000603827004004898001802fdc13914004004000c0604e450010010003005fb827004004600b017ec09c010013dc3005fb0270040045c0001802fdc13802002000600bf154e09c0109f002000600bf711409c8a00200200060388a04e008008c01602fdc45027004004f70c017ee09c01001000300f3b027004004000c047ac09c01001120000600aa71140080080018024584502722c00800800180e09c0080018005055308a04e004000c00282a9c13802176004000c0611409c010bb00200060388a04e00800800180089c4502700400400231611409c0100100030118b88a04e00800a46000c22813802002918000c0704e008000c017e04d845027004000600bf026e09c6900200200060308a04e34801001000301c45027004004000c0040e2281380200200127b08a04e0080080018093dc4502700400510000611409c01001440000603827004004000c07b2c22813802002000603d9711409c78802002000603827034004000c0154c2281381a002000600aa711409c0d09f002000603827034008000c017ec2281381a004000600bf7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_22 : LevelN true s6_T 6 s6_d_6_22 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 905 2200 0 0x56d0a1c059430058e580b286c27f01656c02c50c058031430037e6e50dbe78030a180300b0006defc7e5e7e4e286016df1d8a7814300b003002c65a32fa373850d5bf8cb2868b30cb16621feccfc1d8a181962cc8ac658098b319600384ee2cd058007c0183b0060cc00c05883202d000620016fc5d4367b1e02c70c19801a34f80b316bcfc3d6f6e200650c888cce18b4e140fc1d6f5e2800301306628600df7f80d80340981b003899e50c6599db80b06674fe00c198035131c199c07c2670060ec0183307602c1980b387097c2da1b00b0664cc0594b425700650c00637600ca1b093c0194b00314300314300b7dee50debf80b0a180b000c016f5bc7dde7dce286f5ddc5b801814300b0003897f193c32c05b00f848e34c0580319634d2860cd191c28658fc1994349b7dcfb8d303606606c50c0330364560cc04c0d833005c23f03686c003e02c6983ed7196de7d9338e986580b46170cb8b7ea16632d3a708bc28d9678a1a2ebba771660032c00c56ce32ca00e1139f678658598030598136f2e006c97c3a7177c09c21f16600604c658a3656ec21706300640c00650c01832c00c22f7a1960068cb40261962cc02c06dbc781d780375ae06c81afb1c65b78f64ae803409a56f40188cb0034658031430cb01319606cf21c058598cb03600606e2dba2b5f19600ca18032868031f5f9e438cb00683eb7066f59dcaf8e1a80d81980345872297a0cce1c1ff133735ecebc0d833143037151c03300b003328032c6e83ee7d5e06600c03604deaf805b95701b0e1c54f02707bc0d8058130664cdccfb079c3ec0586b00594301603300b08abe819805a0cd0098198b37aae011e02da138b303600606c35afa9c19bd57729e80b4098f8f405819805a4198031430330130662cc0580316606cd91c0180da293a162f06600ca18032868031f4f9b238330169000df4ba3368058000601300666e0e78a3692e003e026006a19f813007071c1d801813003e02d0cb2449f07d1ec43743bf00b6c7ec4fc66c000b28602e267c4bf337125e0df8b3885e02c85f8a303374de2cc02e263833891ee01e0db8b3884ecc1c058b3216e0ec01a0664890e0fa1d883e876e006f1fdc538cd8000650c01a99b88ff06bc0dc4170069abc99865b3a7036) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_23 : List (List Nat) := rdLv WT 11 48 0x4502700400400483611409c0131700200241b88a04f20801001000c2281380262e00640800711409c0131700004d8450270340098b800611409c00a910003698450270020006d3ef611409e3f8010003698450270020006d480611409c010015220006d388a04e00a3f801000c228138028fe004000da711409c0128f00031d84502700400063bef611409e3e80200031d84502700400063c7e611409c0100151e00063b88a04f1f401001000c22813c7d004004000c771148a0010010000518450270020000a0da611409c0100018e0518450270051f00080064722281380200208984522800400400013611409c008001b404d84502700400063813611409e3d80200200191c88a04e0080082061148a00d002002001845027004004003ef611409df700200200191c8271e200800800611409c0d001000369845027034008000c761148a001001032001845027002064000da611409c0101900031d91c88a04e0680c800611409c01001000a1d813802002684000c0154e09c01124002000603027004490008001802a9c13802002300658aa604e0080097c1802a9813802002344000c0154e22813802248004000c07
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_23 : LevelN true s6_T 6 s6_d_6_23 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 1272 2270 0 0xe1803001606c50c70c04c0580181b003001600316600c3580328600c1d80302600ccd8058000030161ac0183580d8598330d62860d60065ac86b28600c19b06b01b0031660018598000c2d62862d60265ac02c78c019e30063ac5ae3ff80301600c058018cd800666c05a00c0580071e7ccd8030a1866c04c00c002c00ca18033a600c098030e9800063a600cb5800c058018e1801670c02c00c059c31431c30130165ad1f3c02c04c001600c02c75805874c019430062cc0181300674c0181301600606c018e980b00000301600c7580b00606c02c2d62862d60265ac00c78c019e300614c5ae3fb80b00602c018058cd800666c01a02c001c79733600c28619b01300b000300b28602ce180b02602c38600058e180b2d600b0060163a60019d300300b00674c50c74c04c0196b47df003013000180b0030a600601650c0581b01604c05870c00c70c0980b00600b03602c018000580301600c298018b3003074c05800c3a60033a62863a602600c2988fde00602600c0eb0033a62861d602600030b300180b00196b1d3000ce98018058033a62863a602600c29a3ef8000602600c3a63ac019430062cc018130063ac0181301600606c1d602c000604c0000640c4018eb00616600c59a3ad000c3ac058007183c38614c0580300b0e1802ce18a18e180980b0060a68fae01602600b1c3002ce180580180b38628638602602c75a3e78005801809802c14c02c06c01600c02ce18a18298098002cb580594301606c05813016053002c098059c30a604c0580300581b01600c000161ac405853400b05301603602c0da14c01801715fc018a1801c7bf33600604c01866c02c66c00c8f1e02c01866c000183364787016000307600c28619b01300b0000ca180307600c098030cd80580181300b19b000c0980191dfc0580319b0000c44a66e3cf80591e5c000018a1801a66c00c098030cd800018b301604c002c0d803016000c50c00d33600604c01866c02c000303600c0980018b3016000c2d614c01a3c780b0065ac50c5ac04c2980180585acf18033c600c2985ac50c0758058f18033c600c1d71e1c0180b00602c00c2d6286014c00c78c019e30060538f0e02c0180b00601600c3581b00606c40185341000c14e3bb8030a600606c0181b34614c018530030b980180530064058031e303628606c2980985316604c0596b00181b02600cb5802c0d80181b01632c02c0191b00680b003405820006fd5d4166fbe00c74c65805a397803318fcfd3d7b4e201650c828dee18c6e140fd1d7b3e2800b01319628602df9f85980b4098b300b00632c019d3851e28d058018cb146) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_24 : List (List Nat) := rdLv WT 11 48 0x11409c012990020001db88a04e00824a99002001c4502700400400487611409c013fa002001845027004a65fd001000e22813802002001fc308a04e0094c801000fe1c450277ee00800800611409c0129990c00400388a04e0094c80017ec2281380253224000308a04e0094c800070c228138025320ac00308a04e0094c800026c2281381a004a64003027004004d0800154419c1380224800400106604e008920010002a883382700400400298154c09c010012260005f906704e45001001000419813914004004000bf20ce09c01001000a5c5fb0270020000a0aa20cc09c010bb00200083308a04e0080082220cc2281380200200011106711409c01001000ed18138020002fc09906604e3480100100041984502700400410106611409c0100100008083388a04e008008006a0c09c01001000f64833027034004000aa20cc09c0d0020002fc83308a04e00800800022419c4502752800800800611409c0d29400400400388a04e0680c80020cc09c010010002b083308a04e00800800020419c45027004005f8000611409c0100100121584502770c0080080090ae22813b8600400642000711409dc3001000051845027034e18008006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_24 : LevelN true s6_T 6 s6_d_6_24 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 976 2305 0 0x162cc058b3003005a4b7c95f1664018b309300312600624c06c018130062cc02c000c6ac04d06628624c00c598058b335624c0180004c0181b00602600c04d00b649bc92f006002c4a78a180b404c0580181b003001600316601600ca1800fc01b8018098a2016924e0018130000c0580301600ca1800c6ad000624c019ab00601604c00030931430935006409300b41624c06c00cd581300624c09800c2cc000c4980302600c02c0980018331260599ab12600601600980d801849833126001684980b0033c60448058853803013000c5980b0060000b20601691ce3a602c018e980b000604c000c3a600674c81802d0060eb0059050c02ca18401650c058030d6006919e0e180018130002c38601670c358401814c0064143003286400194300608180b48b7912e08196b19674c50c759d30040c00d5db903400d1030b3000c659d314206006081a45ef00310316640d16600717bc2cc019034003167203c65801840c00c15d790316650c00c8180990303601603600606c6580190301ac01a43fc85f03596b0d60cce185338650c03580580d6801a5a1c0d600580d8333860d60162806b48abe0160d601606c35a8abe03602c35a00581b900e0cc02c0d6016059fc3581b2860161ac04c358b301600c5981b0030360cc00c35800666c02c000ccdc7b700619b1030001628602ca18cd80b33602c3360d60000c50c0194319b00666c0199b0160018bb01608c009c00f80194319b0030a1899b402633600b16602c59800c0d80303666c018cd803b800faba736ee59dc0e3800d03650c02c5980181b906e0d60060d720bcd184359730062e7209c3580186b01b0d680197301b240b86b34606c199730120606b00b000c0b301b0665ac2996b52860cc06c0240c3581b28600c0d86b0130d600c02c5980b00303600c198030d60e980b00062cc50c74c04c0181b00b0001802c0d80b20600b00640c0585988180d8cb2062862065ac8180b240ca180b19b0b300b03601633620602c06c0581b000b) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_25 : List (List Nat) := rdLv WT 11 48 0x228138020029c8000ac711409c010010002b10e388a04e06800010511409c0108600200184502700421800800020e228138020020000840875402281380200200008388a04e00800800020871c4502700400465a3661140080080046c2698450270040051b08b611409c010011608d981380213e0044800046ce228010010008d848b08a04e00800a36138c228138010008d80a0aa711409c010bb0020011b388a04e0080080080ec228138020008d85f813711409c690020020011b388a04e0080080080cc09c788020020011b308a04e3c4010010008d9c4502703427c0080046ce2281381a00424000236711409c010010228d984502700400400404611409c0d0190008d984502700400400236158e2281380280400400308a04e00800800912c22813c0000400400308a04ea7600002002001c4502753a004000aa611409d4e89f00200184502753a0040003b611409d4e84900200184502753a0080080017ee22813a9d00400448000711409d4e8020020001c388a04ea7401001056001c45027004004003fe611409d4e802002001ff388a04ea7401001910001c4502753a00400014611409c0d29d002001845027004a6400800154e2281380213ea64008007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_25 : LevelN true s6_T 6 s6_d_6_25 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 879 2351 0 0x43581b25ac5996b0370bbc35803978ec2b7449a166e65c0db2a700600d9006800da41380385be00da10072dde5b7cb6796af0b5e5a78036a006a01b024c19c2cf12602624c598058b3049189300606c0181b903f0a9c0181b00606d96bf0b3ca50c0ccf18b33c606d12650e5a3b0b3d42cdcc381b652e1aca18058adcaf701650c01615b01656c24c7805a593850e373ae0f24650e3738599281c91a2cc16fe4c383b14312316648c599230d9cb1f24729dc659fb1664fd94300624656c758018a5cad700650c00614b00652c93fe0ca6f962e00d960e9a7c85790a1c6472f2e24ca1c6471dbf93ee34c06c923e24d03628612606c4981b1266ad049ca670664f580d94300612652c298cb1672b9d1962cce9a00c658b3935e32c2cc848c0590018918cb14312301300606c02c000190660372b1ce1a00c0cc06c0181b922e224c01900584983314309301300580181b003029402001fa0058000d02666c800f801b8031a7269c1dc90f28729bc4999b94beca3f927e2cd34b83b91fe50d12666e52bb28de4938d3932e06c85380b401a50c1004e401600600b4900650c007c018132005800019287c498031265cc00612600183300624c06c00180d9283c498006833400c1981b04983314309301312600c02c59849803202c018058030f180303600c0d80b24601648c2cc0581300581b00300b0031b302632c50c918059b324602c004e4f380303600c0d800980316602c04c058099430058d9c9d7001648c059b301604c016003002c48c50c48c059048d0d923939f24fc00c2cc00cd981301648c09802c06c002c9180b02602c09802c0018cb2460266cc9180580980d80180985980181b003106016003405a69f037249e4cba04d00b03648c0580303600c0d805800cc9bf03648d00b03648c05aa00680b00060bbc50c01a02600c0d8058000c0580181b00300580180b1961230003448c019e300602202d34b80301300b200301b0160000316601646c00c016902642bc59c93f200c59c8ff126) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_26 : List (List Nat) := rdLv WT 11 48 0x114068010010a800184502700400400043218e228138f100400400043711409c0d09f00200021b88a04e0680109000010dc4502700400409043604e3cc0d0020020018450271e606801001000e2481381a00400400308a08406801001000c228138f803400800800711409c3d80200200086388a04e1ec78802002001c450270f60684f801000e2281387b03400848000711409c0100100004477388a04e3b401001000045c45027002000088aa611409c4f801000045845027004000088bf611409c010900000458450270040040887a611409c0100105004584502700400400028022e228138020020020ab08a04e00800800023229c45027004004000114e6e228138020020003e308a04e008008000e6c2281380200200008873711409c0100100004486388a04e3c401001000045c4502703427c00800022e2281381a00424000011711409c3d802002045845027034064003d9611409c0d019000431a1088a04e0680c800611409c0d0f103200184502703400136a88a04e0680c800024c2281381a03200021b08a04e1ec0d019000c2281381a03200008b08a04e068000ac511409c010010002bd845027004004000af158e22813802002000562ac7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_26 : LevelN true s6_T 6 s6_d_6_26 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 1100 2428 0 0x12402c801932fc058030262896e0002c01cf274f072861f5d0638fb0630073b1d0c602c7d8030c732de54799b9dfe0ee76b863154f3c7ccdcef71668db0c62a7e78b99b9dde06c21a013cbe78789dce80160069b1e129e4e951e9e3e0169e2e0064caf0164054b8052a3c019430060ec80b16640181b994e8a8f00650c0199b00650c01866c02c66c00c993e02c0048030c600d81900b20064c97016405438001a06c00650c0183b00b16600606e6438139b5e00b00731fd016003409a0adce2f947d8439b3e0c6a10e6cb8bb04712be737a1d3ce272862ec058232400ca18bb047129e72f80388be873e50e70b80328686cf3a3e73f9127e24b9395c4bf80b143002e7078b30058bb001617602c4e879cef297e247817625dc1538a181761663ec553a9121e23f9393d12b803143000e70381b0018230006046a00c4a5788ee224f388e04628604603604618c54fa08c058bb00608c01c397026002c4018230058006517602c823003622f80164e3f871e00c04c0185980d803009800302600c118400f803404c00b000c002c00317604600e6f3801f016001a08e6eb94341180b17600c11a22b801a28600c1180160000ca2ec0590464a4f889e0068a1c36700302601602600606c31a00340980b000c5d8119001f0032868230162ec0182398de4afdcb63800ca1803003e34c1d823154f367d2d6e85983b0462a7e6cbabe740d82340d92402c8019319c05900039afe68c0064c1714600c51800183b00628c06c0068a3000625cc018b9841cc5f346269788300399bf31fe5db88300310603620c1d97301b261388334606d0032e600c4181b00606c40185b0030b980305b40185b34616c0185b410000c0ec018b980303b00341da01b03b17398af313c4d274c0f41d81b07606c1d81b265bcc6f200e183cbaf07600d90068036907e00e19b8036001aacc0f40036a4b8750064c470f600c3d803865e0f6001cba70f6140192e600687b00601b000c06c972e1ec001a4c3f0c600c3180a00c97300343180300d8006863000cb9900606c01843401821801cc3708680308600c2184c670006930bc1180304600e1938118801cb9f046001973430700606c01823001cb87046006036003006c982e8b9a800dca1f905e2e70bfe17382a8006d52e6b2ffe5fbcbef97bf0b5e5e7809030d7285e14b82060d606ca18030361ac04c3580300b16602c00c0d833856ec2f70d606e5f3c2b72803033) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_27 : List (List Nat) := rdLv WT 11 48 0x9c0d0010002a88630270343c400800154c2281381a1e2004000aa711409c0d1a10002a9845027034490000aa611409c0d12400200055388a04e06800800196c09c7880200200055308a04e3c4010010002a9c4502703400892000660e09c788020020018450270340080017f611409c0d09f002001ecb88a04e0687889f002001c4502703400400099611409c0d00100022d81381a0040005f90c604e068788020002fd8450270343c40100017ee2281381a0002fc55308a04e0680100017e2a9c4502703427c000bf611409c0d1130002fd845027034450000bf611409c0d1140040005fb88a04e06801000160c09c788020020005fb08a04e3c4010010002fdc45027034004000bf154e2281381a13e004000bf711409c0d114002001845027004004003d965f409c78802002001845027034004001e7611409c0d002120001ecb88a04e06878802120001c45027034240000aa611409c0d00212000055388a04e0684f890000c2281381a00400052308a04e06801000138c228138020020000910c711409c7880200200009388a04e0684f801000049c4502703400848000024e09c0d0020023b000308a04e068010011d8001d1a027034008008006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_27 : LevelN true s6_T 6 s6_d_6_27 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 1006 2545 0 0x1650c0599b11b00001619b00599b016a94319b069d07700002ccd80b459943a1ef41dc598a30762cc0583b00b0a30b301628c00b07602c5180d800b1460005a16600163cc01606c51802ce98b301628c0d8a300b6877d06f1033a6f217072d4e00b0b3002c06c01681a600b1a6000b1a601600c0983b002c00c05801a2cc6980b28602c5980583ba2be200c3cc058f300b0b300302600181b0160000c34c05a8d3002c018002c50c00626602c99805800181b00604c00603602c00199ba27f419c519430363cd16650d44dc05d0e716607629437c418b34fff9d6e5bbc4181b016019b8e1435e82f859ca77700f3fde6e79aaf2dce079c13f81df4d2e02e7f7cdc7140d85980328600ccd8418000030cd800ccd80354a18cd80ee87380000666c01a06ca1d0f7a1ce06c998d303600c6985194333650d0cdc4cf1a0f3a3c28c2cc50c59d0bf217e26603628606d4d5e2cc0362cca193305994300616626628666ca1a19b0933337131c67fce8749981d8598a182cc06c59d0b7216e00626603600c99800620c019330b300064cc0003406c000c2d800c599330019c303600c998b3266006a83599d39161babd700180d8006166003403b00183b000303b001813076006016000d0360ec0194300606c00c69d09728628ca180b003650c1d80d8a180d880305b01b00302601600c2d800c06c05800000c1d803146026016000303b006a0ec0580000c50c00614600c51800062cc0581300b00603600c05800666e833d0571460b62cd03650e83b81b076a09e00c1d8518a199b286866c504714666e25f8cf79cff40dc5186980d8a1806c2cc0da9a9ca18d30b31430b303b450ccd81d8a30d307620c6993301d91b0762cc0d85981b94de66c677ce77469d02f0762891b0369fcf3a9d60f91b16600c0336dc1406e533b0079fbf36fd7e7ac17372e6ffcdc790a70073f5e6db8a2cc06c05a66f8039f4e50e7c384191b016400ca1b28f204c8039f3e66e7bf83b003e00ccd8031a607634d0f696cf9f2e66e7bb8b31762cd0762cd0f6affd9f1e66e7b781b02301b40181320160064cd701600e1f3880b401a40090168036667b28f000f80b16600c0d80328600ccd80302600c3360163360064cc701600c66c000b) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_28 : List (List Nat) := rdLv WT 11 48 0x8a04e34801001000fc9c45027004004003e8611409c69002002001f4388a04efa469002002001c450271a40080080049ee228138020000805fb08a04e008008007e2c228138020020001048b711409c0100100008127b88a04e00800800050f65c450276a600800800611409da9802002001ecb88a04e00800800852c2281391400400400308a04e450008007b2c2281380224800400308a04e008920007b2c2281380200200114b027004004003d9218c228138f100400400308a04e06801001000ac5c4540d03400800800611409c0d002002ae984502703400800ab9604e3c4010010003b98138ed1e20080080061140080080010aa2281380200200042b08a1e20080080010ac228138f10040040008571143f0788020020018450276a200800800611409c78b5100400400388a04e45878802002001c450272e63c401001000e228138f10040040007a711409c7880200200014388a04e3c40100100108dc450270040040010e611409c7880200200087388a04e43c78802002001c450271e2008008004e6e09c78802002001ecb08a04e3c401001000f65e108271e20080080061140680100100021584501a1e20080080010ae2281381a0040040010e7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_28 : LevelN true s6_T 6 s6_d_6_28 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 977 2613 0 0x911f507c0181981b922e0d6016035cacf8a9e06ca180586b0130d62cc0580316606c00c0d8338acf165d8ace1ac058030d603686b470c0dc58f5407910f159d01681b0064cd243fc87790bf1f1e2c380d9f97390e28603600c3ff8036aa016093486f00584983301624c04c00b00606c00c06c000b037201c0cc02d0fb0161aca1c51f26628c00e9d7a9d380980319b1460260ec0058130162cc00604c0181b337143c200e9d3ac8f2665d7c51d2070030274efe9db99b146000183b00628c02c00c002c5980b03602c0980b0b602c9982d800c0580303600c0001605097200c0980b000303600c5980302600c5180301600c0d80305180b0000180515f201600c098030692e405800650c007c0181320058006135fc058003336016000c33628fb8033360760074c9c1dd1d700981d802c5980b16600303600c0d800ee00c00f9baf1a607fc1d802d35de80bcde700681b651e001f0162cc0181b00628600747fccd80194300619b00b19b00326b780b00000c50c00e8f399b00302600c3360163360064d5f0160000194300666c0194300619b00b19b00326ab80b000074cfc0261a60ec5980ec0da97ba94fc3a758fe34cba783b19b45180580063374cdc04c1d8030a183b00b0b300301b0774b1c00e94bc39f58ee34cba383ba2ce33634e84f8cd83b1a60ed7183b950e337141cb1bd5ef9c7f379e34c5cfcb5782d7043e0ed336469a0ec6983b46995419b034c03ba5de52bf58ce34cb9b81d8098030774c5c598058b303600606d003a4cf477e8dbd16fa29e0ed4c1d429e8438d352ff0772ade3d3d2afa4bf491e917ac5f378e5cbc10bd33f4098a531707600c0981d8a3a41f4c9d475c34c0ec0d8b303600ec5981b16606e55799b03b5257027489d62b8d32e4e0ec51a83ba62e02c5980b16600c0d803036401c367589e34cb8f9076d1d702601681b1660160ec00d16606c00c1da813003872e34c1d8900634d076aa553813871e34c1da66d499d0d9d027493c01cf9f4007c6981d8d3500b253f801c33f55007e00dc63b943001a22cc02c5981b003036007e1af9654fb0d7cddf820f951e001a04c03ba34d076521f376e081cb0d7d00683b51b740401813076016000e8efa84bd15f11346bccd80588001a336d18fa28e07743fe83f834c1dcd4f1a60ee807cf5f9d9f377d6239ba72e2e07dd5c633683b469a99ba33e0ee8a3d10f1a741fe6a381b005a69bd0079bae6e7c0f780333600650c5980b036) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_29 : List (List Nat) := rdLv WT 11 48 0x11409c0109f0020004e388a04e00800800138569c45027004d8800800138e228138020020004e3b7711409d6a0020020018450275a800800800138e228138020020004e437711409c008000282a9ecb88a04e490008000282a9c4502700200065814611409c0080019605055388a04e00400014154dc1c450270025f000014154e22813801000050551cd711409c008001e02a98450270020005f814154e228139140020000a308a04e004000143cec09c010bb0020005fb08a04e0085d8010002fdd7d0270042ec00800611409c010bb002001ecb88a04e008920bb002001c450270042ec008007e8e22813802002001f5308a04e0085d801000fa9c45027004fac5d801000e2281380217600400231711409c008000442a9845027004004003f3611409c0100100008a46388a04e008008000448c5c4502700449000013611409c010002fe04d8450270040005f8aa026e228138020002fc09bd9711409c8a0020002fc09b88a04e008000b0026c228138020002c05f813711409c0100017ec3809b88a04e008f700017e04dc450270040005f95a026e228138020003bc5fb0271a400800800154c228138d2004004000aa760e09c690020020018450271a4008008007b2e228139141a4008008007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_29 : LevelN true s6_T 6 s6_d_6_29 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 615 2692 0 0xa81781b65839c073d66fdc857acd70b300ee02c00d036abf7c359434d5aa04e06cf59be70f606eabb8b3202d35608c5980b286129e02c0980b08680b04300b00602c0181b0860058030360017407c3d81b37be2cc05d55f16681b35ae18c058a3aa2e34ca181b00b037543c95eee9dc40cbbb833f0b301b196935c40c058231f90354b7a94e2ceaaba4d76a83919640c599451c637a93e2cea57903a9fe935c91a146a16b8c5e059943017529d0550b328666c50c00d8153bc0185b2000c28c00c50c5180030b300065ac14600c518000614600c2cc003059800314600ca180316753bc0d80305185980323600c1460000c69a06c00c0d8018a3918f539c018cb16726bc6588180182072bbe2ef8b328600640c04c818b300b16606c00c0d8cb8bef189d8bee40c00c818b3274c59903451c61f54cf917f17dd0068b300628d245bc8af912f1f9e30b859860f05ce28616602c17b8166aa00612348a70018918cb00648c04c018b300b00062cc0003167203c32c00d06300640ca18598005d4270a3080b00305b00b01b002c50c2d800b2d602c2cc0d9433362864cea2383b16650c59801d43f256bb3af06b593e72fc06c2cc198ed706b00608b5e1ad521c76bd3efa7be06d033a86e86b0365267169c35d3d70374f9ea178ed7126899a85ae2cf803650c01d3df41540d826600b146001614601601b00580d800b26602ca180b16602c0181ba84e0b602c4180582d80580d80058030762cd00b16602c01933) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_30 : List (List Nat) := rdLv WT 11 48 0x228138020020005822f711409c010010002c0f6b88a04f24801001000c2281380200200058491711409c0100122600058388a04e450010010002c1c450270040048980061ce228138020022c187308a04e494010010002fdc4500200230c000bf611409c0080017eb3d845027004004000bf59ee228138013a20005fb08a04e008009133dc001c45027004004898002b4e228139140040040015a711409c010013dc569845002164004000bf611409c8e8010002fd84502716a004000bf611409c5a8020020005fb88a04e6ec00800920c228139bb002001b9b08a04eee0dd801000c228139bb00200119b08a04e00800800466c22813802002001c5c3c711409c01001000e2db9b88a04f0ec01001000c22813c3b0040040038b711409c01001000e2e1d388a04e0089200100079dc450270040040048f611409c010010007fe3b388a04f23801001000c22813802002000ffc8d711409c0112412000184502700449048000154e22813802002240000cb7114008008900002698450272e600848000611409c0100112000045b88a00400400091154c2280109f00200048b08a04e45800800154c2281391613e00400308a04e00800800870c228138020020004e0aa7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_30 : LevelN true s6_T 6 s6_d_6_30 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 952 2742 0 0x1a04c003ae3e2cc019430060ec0181320160000061ac01d72701600c358800c02c018b30d68d3e40197ef01600c0580316600c02c003ad5e60c1a90e006de4ae0e569f0030360062cc02c00680b3762a3b891a3e32b800c29803ad8e016003404c0820019eb00680980200c05ad57546f0075afc02c00c0d803016823c800c26600313300326600c69803266026003166016000310651665ac823c018b320060cc0193e7ad2e167593d97b80b06600eb47926602c00033d6ad0e8006acae02c20066ac54670037e60018332401bf30060cc0ecf084006133000634c019330b30062cc4cc020d45f00faf2401d64f00b03afc2003036a8be00c59805803402c018eb70160e583d80161ec05af7739602c28601687b01601b002c06c5cce1ec00b03660c6002d5379b301614300b43180b00d801603621670c6002ca180b31602c0d80b08601662c10c02c0d8563700b02b604602c56c08c402c1180594301646c0581b01608c01608c0581b00b02b604602c56c08c3bce01608c02ca180316602c0980b04601603600580181b00bac5e2cd0594303682c80b54ce50d01b42ae08c5980328602c0980b02602c2180598b08600c0580303600162cc05d61f1668630160030360160ad8018ad802ca180b16602c0980b2b6002c00c0d80580183300656c5980328600c0980302600c3160163160000650c005800cd980b0a31430a3143006abee051805a28d6839c272f9e8019d328757bc0581b00ba0df579c40c5f5eadb80b2f9e06c0590300606c699430761430d32860ec598698b3259394359fe34cbdf956bd0760d3299383b1a62cc1d8b301d8a181d80d80301d91b0761665edd59ee34ead383ba0bf575c2ceae3cb1f050e7ec13ba69f2f6e03601dc0180b0a18d30a3287193d6779c1f2f4e0a30d314301b114681b4edfa9b7c5180d8a31a60a18d3143007606c1d81b962e50d6738a34cbcf807653271a60ec0d83b0360eca1802c28c598002c1d80b02600b00d800b03b14303b0161a60ec418d30b303659af56fd1a65dfc1d80b408c02c018b3001f01604c05823001600606c02cd5d037601e703c02c59a7ac8180b1d6) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_31 : List (List Nat) := rdLv WT 11 48 0x11409c0100100065633b88a04e00a4b801000c22813802002000cac96711409c010010010e58450270040040008b39ae22813802002bc80008b711409c0100100022daab88a04e00971801000c228138025c60040008b711409c0100100022e25388a04e008d080017e2a9c45027004490000bf154e22813802002000658bf71140080080017e269845027004004000bf116e228138012260005f8aa711409c010010002fe20b88a04e004898007b2c228138022480005fb08a04e0080080092ac22813a8200400400308a04e45141002002001c45027228004000aa611409c8a09f0020018450272280040003b611409c8a049002001845027228008008002fee2281391400400400028711409c01001000b81845027228004000bf154e2281391413e004000bf711409c01001000b805fb88a04e45000800928c228014450020005fb08a04e5cc0100017ec228138020022e85fb08a04e0080099317ec22813802002000580aa711409c0109f00200058388a04e008008001600edc4502700412400800160e228138020002c01c308a04e00815800160c228138020022c03d308a04e00800828160c22813802002000140b0711409c0100100124d8450270040040022f6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_31 : LevelN true s6_T 6 s6_d_6_31 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 897 2791 0 0x2c018cb01652c0d8bd80328600c0980302600cbd80162f6016000650c001802cd5801d5ff0bb00181b001f00604c018bb00602c018b300030168b36fcea40ca1d1274d9a1667ec133913167613c0d90069b317606c0194302ef00604c018db00602c018b3401836c00062cc000e88f913166097c0d803b06e06d166019c7d80328602c1d80300b28601606c05a877ba7f306e00606c0591070d601600c2860ec4cca1c65f5c0e4ccc13825703b0b32c0f933af9e2cc50ebcb85bf487f8998b32662cc999b3a1aee03c127d78f3f600606c0186b0a600ca18d301605727ad6e00606c02d0478033460030998000c69803266003af8e4cc00650c0063a650c000628c019d300300b00604c006005933002c0d85980b0b600b036006002ce185b03628606c02ce193300b00604c058b305b00606c0181b3871b7c2dd807200ebeb980f0b601604c058030b650c01638650c00164cc059c301604c00580180b003133143133016412662862dbfaffe006601c1239c30b603604c016036000593301616c05813005800301b0133864cc02d14603600670e36badb7afee0065ffc2d80b00303600604d0171b3c09d7e726616c09805d7d7266202d00644080b16602c1980b0264008f002c00c0d805943166001a70ca1803166246f823f00606c0075c7c058b300b001d4ef57b72661415e7c00ce9800c133000307600c2cc4998019330b3000194300189981b000183b00604c0060b30200309980031a600c998598031662660100184cc000634c0193301300616600c80b0000e85fb3b75bfe0162cc01a6e70d600602d50b70d65bee8035b7e2cc0186b00606c35d75f5bde2ceba380b16600c358035b8e2cc00c05a52c1acb79d006b6dc5990062cc14b2bab86b2ddf00603604c0061660061ac00c35800606b452c5bae77dc1ac06c0b31430663b7ca580d600c06c09800c2cc018a58030d620018a5a4035d0af14b16e3a00603600c04c0185980d8030098001813006052c00c0d8a18030d600c598058000314b4358030a580181b0130360062cc02c598130030360cd) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_32 : List (List Nat) := rdLv WT 11 48 0x8a04e008920010000a1c45027004004002d6611409c01001000b5855388a04e0089200093ac22a2b00200200055308a04e008008a7154c228138020027f455308a04e004000cb076c2281384900200065b08a04e008008001960e1c4502700400415800196e2281380200232c3d308a04e00800828196c22813802002000140cb711409c010010012718450270040040024e611409c0100100032d27388a04e008008001965edc4502700526c00800611409c0100100032e4d388a04e008009a100032dc4502700449000800196e2281380200268400370711409c01001196dc184502700469800800154e228010011ae00055308a04e008002d1154c22813802002001688aa711409c010002bc2a9845027004004d097c000e22813802002684001cd711409c01124002000e6b88a04e0080097c39ac2286680200200055308a04e008d6800154c2281380219e00055308a04e008678010002a9c450270044e000499611409c01138000c41845027004d5c9c000611409c0113800094584502700400400251611409c01001000c7e26b88a04e0080080063ec41c4502700513000800611409c0144c0020018fb88a04e0080080063f12dc45027004004004986
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_32 : LevelN true s6_T 6 s6_d_6_32 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 1002 2831 0 0x9a00e3af8f302768bc51813003b43e28cac1e00d01644800303600c6580302640180b00606c03af000602e47b9c3f166005d97f00606c00c017509d681c5181459ef00b38600b0518002c1d80b14603600b01b11460200b051800b07602c5180d802c0d85181005828c00160ec058a301300580d80b200c002c15b2cdf903192701616604c01603601640c02c818016103456c103323e179c2cc14301b196937c81d9b7322e06ecd380303602c8180b31fe06c02c019034ad903190f40598f703640581b2b608180b0b3026002c06cad80b20608058ada0881d17715b002cc7fa16602c04c0585980d80b0098005813016056c02c598a180b206005803036006002c56c0590ad8058b301316601604c02c5981b00303632d002d02600b00765fc0d80328600c69803026400b0030000b20602ecc380301640c401600602c0d903472f5c4e40580180b0030360017643cc983555c079bc85967b1fe0162cc02c0d801802d00672c55471238fc6ef0058eb005d9270030168098104005a7ec05a026000b006314eaa7e0162cec8f80180b0060eae40161460161460160a30160ec058a3013000581b00300591b25ad0360eae00c0d900b19602d557d8f73a0f03762bc018cb01763bc8a300600059fb58e74002d62dc01900b366005c53aa6e002c6580b8a602c6584926784200b051800b07602c5180d802c0d8518106a97812cf9200bb15e006496e10058b3552f01606c00c05a00602d25780306ec226000cd2b9bb0061430034898030598018598651c89800183560fb0006545cd58030a1801a3ec0182cc00c2cc117e3ec000cbd8db00650c0197b0062cc018db00636c018b302c4b80182960bb0062960bb0800ca180310600c5980317600c4180316600182960bb0062960bb0173c00650c0181b00604c018bb00602c018b30030b30007623c0da1b2862cd0d9006543ca1a16622dc5d81b2f636c0194300604c0181300636c0180b0062cc000303600ec3f81b47d803052c0580314b00194300606c0181300652c0180b00606c0) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_33 : List (List Nat) := rdLv WT 11 7 0x11409c0100100114855388a04e008d08007b2c228138020020024f308a04e00942801000c22813802248a1400800711409c011240000e1845027004490158006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_33 : LevelN true s6_T 6 s6_d_6_33 := levelStep_fast (nl := 2891) (nx := s6_x_5) (rdH 148 8 12 150 2889 0 0x2c59802ecc3d9170060eae02cd1802c146000b07602c51802ed0b8a30058031460018b301b00628c0181b00b00019d30798b31431660062cc02c0d9d314600302600c0d9d38edeb48eb8fc7995a1f0030260063a628c2cc09800c06c000314600c5180300b026000616600d9d31460060168a33a71d9d71b8f331ef68fc) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6 : List (List Nat) := (s6_d_6_0 ++ s6_d_6_1 ++ s6_d_6_2 ++ s6_d_6_3 ++ s6_d_6_4 ++ s6_d_6_5 ++ s6_d_6_6 ++ s6_d_6_7 ++ s6_d_6_8 ++ s6_d_6_9 ++ s6_d_6_10 ++ s6_d_6_11 ++ s6_d_6_12 ++ s6_d_6_13 ++ s6_d_6_14 ++ s6_d_6_15 ++ s6_d_6_16 ++ s6_d_6_17 ++ s6_d_6_18 ++ s6_d_6_19 ++ s6_d_6_20 ++ s6_d_6_21 ++ s6_d_6_22 ++ s6_d_6_23 ++ s6_d_6_24 ++ s6_d_6_25 ++ s6_d_6_26 ++ s6_d_6_27 ++ s6_d_6_28 ++ s6_d_6_29 ++ s6_d_6_30 ++ s6_d_6_31 ++ s6_d_6_32 ++ s6_d_6_33)
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s6_l_6_0 s6_l_6_1) s6_l_6_2) s6_l_6_3) s6_l_6_4) s6_l_6_5) s6_l_6_6) s6_l_6_7) s6_l_6_8) s6_l_6_9) s6_l_6_10) s6_l_6_11) s6_l_6_12) s6_l_6_13) s6_l_6_14) s6_l_6_15) s6_l_6_16) s6_l_6_17) s6_l_6_18) s6_l_6_19) s6_l_6_20) s6_l_6_21) s6_l_6_22) s6_l_6_23) s6_l_6_24) s6_l_6_25) s6_l_6_26) s6_l_6_27) s6_l_6_28) s6_l_6_29) s6_l_6_30) s6_l_6_31) s6_l_6_32) s6_l_6_33)
def s6_x_6 := toC16 s6_d_6
set_option maxHeartbeats 0 in
theorem s6_n_6 : 1591 = s6_d_6.length := by decide +kernel
def s6_d_7_0 : List (List Nat) := rdLv WT 11 48 0x18388a04e0080080002ae2281380213e00400015711409c0100017e055845027004004000bf02aebe84502700400400015711409c010900000558450270040040001402ae2281380200005409b08a04e0680100002ac2281381a00400400015711409c0100100005483388a04e00800800180055c450270040040001501ae228138020020000b815711409c010950020018450270042540080002ae228138020020000ab41724c228138020020000ab88a04e008008002b4c228138020020000a95a711409c010060020000ab88a04e00800800086c228138020020000a843711409c0280200200184502700a0080080002ae228138020020000ab14711409c0100400200055388a04e008020010005f9d8388a04e00802001000e2281380213e01000800711409c011210020018450270040040005d611409c010040020005fbafa11409c01004002001c4502700401000800028e2281381a00401000800711409c0100100000c55388a04e008008000065f9d8388a04e00800800006e2281380213e00400003711409c010000062fd84502703400800003611409c0100100000c83388a04e0080080018000dc450270040040000301ae228138020020000b803711409c01001000411845027200008008006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_7_0 : LevelN true s6_T 7 s6_d_7_0 := levelStep_fast (nl := 1591) (nx := s6_x_6) (rdH 148 8 11 3479 0 0 0x356dac3563ed35600c0d8030366ac0d835601600c4d5968e16c02c2da6ad28602c019430164d58033562863562866ac2cc7870b7e02c52f1660160b60fb1ab07db6b21f60360315cc0f02e9c7d96fe00c0d8fb0368fb0062b9c7d90063ec1d8fd83b295ca4f257c28646b914e3ec2cc7d8b31c7c3338fb0b31f616647d80347da16600c7ec0ec11ab43630065b79ab00659f966e1b18adf00654f806c1b192f3ca40181300604d003253c94728600ca1919e6ac01841b0eee38b85a7149c0180d80302600ca18031433b6006036006001b00606c0181b0006003602600c7d903c78018ed827bc9e700614300300d803266167c00181300328600650c01bc00c006d0031f6d8c006003600ced811ee00019db00328600604c01bc00c9df35600c28600606c50c018f30b2e003000d91ab401b6c6200101b3d635659780362b5cf5952e01b02603649794335650cd58fbe00ede3878cbe2c78a3e2679006d1f600c01b000068d5803003600da5824f8018ed800c9c71d300606c2cc0185982bf8fb0003026003e00676c00c59801803602c7d80b1f600362d9c05964e00d80164df927e48b918e43f8fae00d8b31f60162cc7d840006c05b4b03601604c05813101b0d2d200d40d2d0163ec05a03ec06c058b5f00658f869681300302642b3c2a3c05936e49b88bf21dc01af301b00616676c00c0980316600c2cc7671f6145c058b30060360066ac01a0a03600c0d8030036003003600ced80c2e00030360064d78cd80300d803166003e00604c00c598018598030aee02c000c49ab0060a6ac018d59db2a1c3580986b267cd5924e1430d58a19ab0e0e2b790301306b01ab1f66ad1f60366ac47f80335606ced9ab01bc019ab01b2860366aca1803286676aa00699da8031ab0066760cc04c19801aced01b0266762afd1f6036879700681b1ab265c98f247c28645ba9b4f60269ec37f8ace32c04c0cc0d83303628600c50c0d80dea6c01a8a75600c80b0063ec00c7d86300b0c64bf8d990ceeac04dd58598ebe155c058a1e2cc02c18d1ab5ad809b5b00301b430f80340d87d8b30062cc06c0580d8b3007c0180b4287d803202c01a76c07d80304601608d1ab01f600603602c25380301606ced8fb25dc56c85f1f61663ec2cc7d854f0162838b300b0230b303600f80b00606c0581b0b300644a356a849a0378f9e3e3a81312604c49a917fd5166a935642528930267ac0d8933b681b1267ad35653d624c93d68133d606d0266ac0d849b733d624cdcd400db9809b730a8e8fb500324bcdcd4099eb00606c019036a00c0d80303624c7ac49921e6ac019ab1f3c7c7006dcc24db98eae32b89fe2639431ab1eb09306ad00069ab0062861ab1430e9e13dc00186ac04c018fb24401bc01801226ac7d9ab4ed9ab00606c0181b35606d35600c1ab500606c0181b35685320b0a642b9ab6e66ac50c3df9ab0066ac50cd58e8e32789de25f90582982356a06680306600c8419803419a00c1980335600d4d80306649000d1f3c7c75502600c0d813419a00c2cd46bf006aa2cc18ba01dd0034d0d0280326ac01b430330e7e139c001b73006b4300603604c00d1f628880194300321f68d5805047d80181b1f606ced8fb00647d80303600c0d87b1e30f6aa3ec2cc3238fb0063ec2cc3438fb6a63c60f6431a80b1f602d01f68030c600d00c600c058030c648030c6400b000d54a18031435401aa81300606c09a18d226f80b0b5d002e9401a6f602c09006dec18c01a3ec0189be02c050064d5801adec0180d8130036a64400c598019086a02c9432a02c0984302650168fb405908fb137c01f016a5008676d03602c0980b03647d901610c901610c05a04c0581b01604c0581b1100b6a602c21a356b5301329a9801a9a980303602c0d81301600c0d803202c00c0d803036a10c02c21aab530436a62cc1f680b00625b8fb0060160868fb00683ec090063ec2cc0185988fb00068d5807d91001f0032f600b45b016286088e21f8058b301716c1cb802c59817b805c7b0002c5180b1b602d598098402c09805813035f00b01b0164018805809802c2f602c2f62865ec6d8598db1661b62cd0d8fb086c41a1b01600db50d8db02600c5981300636c598db16603636c8031b606d0d801805ec02c2f602c0980b00650c02c098802c50c02c4372f601650c0597b002c0180b00606c059ab0000b0b602c36c058bd836c0590db01301b67ec50c42f1b616636c59871e36cfd8db0b31b616646d9fb02636c0185986d857e00c0d8030367ec7d9fb1b600cfd80303f60ecfd91292f6a215404c0d9026a435f5459a19b865e0c3cbd802ef056e0cc06f40d8330c5d0360cc0000003b60cc813501636c05a4236c327060e018c2e71b60abc0586300000ed863528602ca1a80b5004d01602602c0d863007c0585ae81b0162cc05804c058b301600c50c500600d90064cc0d801803600e0d80006006c04c018db00b00650c00c09801813006f0400c04c006003602c00c6d81300328600604c400628600697b00600d90063cc00603600606c00c0982000181b00346d8033a600d006c01a36c00c2cc0181b00603602c0000606c00d17b006006c8018130030260062cc1003013000cbd803401b201600ccd803401b026003e00604c00c5984058018b301600606c00603602c01af300302608000194b17652c5d81138146075c0581bf065c051c0ff05180b033c50c0518598a3008e02c518b300b8f628c2ec5180d8a314b0360fb80301600c06c05a00608b80d8a3019c0180b401a03602c2962ec29620c0bb010686ca58a180831661760831f620c2d802ec06c4190062ec0da0062ec06c418b30062cd0062ec06c598052c51852c5da52c0181b00606c2d81b29605b00b3b652c01892960c7805b01694b00606c0581b28602c0181b0b606ca58a1805b1660162cc02cd585b05d8a58bb03b14642ec06c05d843e0ec01cf1760ec0181b07606d17600c027e22ed3b62ec018bb01d9fb031c50c01d859801f8bb0760b300606c1d81b45d8030b30360763ec1d82296803600c1b729600c18705fc006c09b80303dc01b28600001b80dc1b0001b20fb9400c09803026006400da401a800da02c5d80b45d800d80b035e00c177001b02600604c025e01de02c0bf00206c018b30006d7981b00624a58035a76ca580314b06b049ced8359db0d604c0b729600c28600d640c01786b0133561ac00c3580d86b17652d1760361ac80329606c1994b01b0d650c0194301dc0194b01b2862a8019a00c52c018199db039c06604c00d066806c0cc08ba2ec06c19900681b14b02bc0a70061430033196009c19876c1980dea6c018a181b14300606c1981b51031803202c01a76c18c5d8018bb03180b027c6cc031859803001e02c018b30ed863452d0c603618c00c06c31900681b0bb01b16600f8030162cc018b301b0168bb1011803202c019db40bb3b62ec018119db04602d14b17608c06c1180180d80b200c0581b0c62ec09715b004616600c00380b0062cc02c7d8230b300606c0581b005c058030b303608a5a0000101b00694b006a0036401a00003600c59a033803516600c03600ca180302640181300604c803006d0064a180350006d0162ec05a2ec020000001b200d006c09900604c8880b0) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
def s6_d_7_1 : List (List Nat) := rdLv WT 11 48 0x450270340040000d611409c0d00200200006b88a04e0080080001a419c45027004004000c001ae2281388800400400308a04e22001001000035c450270040040000d74ce4bc450270040040000d711409c010010007358450270040040000d39ae228138020020700000d711409c0100100003421b88a04e0080d801000c228138020360040000d711409c01001000035c1388a04e6a001001000c22813818004004000aa760e2281381800400400388a04e060010010002fdc45027030008008003d8ebe84502703000800800711409c0c00200224000388a04e00800800018c2281381800400400013711409c0d01800400400388a04e00400017154c228138020020000b8bf711409c0100100005cf63afa11409c0100100005dc450270040044800002ee2281381a0020000bb08a04e0080080002e419c45027004004000c002ee22813802002000ce308a04e00804801000c228138020020000b0aa711409c01001000058bf3b0711409c01001000059c4502700427c0080002ce09c010011700014450270040045c000693e09c01001000a228010012b800144502700202000288a04e01c00800511409c0380200200184502700400400015154e228138020020000a97e7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_7_1 : LevelN true s6_T 7 s6_d_7_1 := levelStep_fast (nl := 1591) (nx := s6_x_6) (rdH 148 8 11 3363 407 0 0xe6d200d40e6d00618c01a018c2cc5d9c01ae4e1cda04c00c0990acf012f006b17ab7e553d507016bec2cc0580d9db01600c0980303602c06d40f0c64a9c0181b0161660166cc05a05980b16602c05980b282cc058030160b33b609c7802c00c598016b138cd80b16603602c0d800f80581300b03601600603602c97b803002c4d980b04a6cc058d990301320676c127587cd9ab6e1430d98a19b30130e0e97786b10301b30b3366565c059b316618cd9a18ced9b33adc059b30b32861666cca180b286716a0169c5aa80b1b301671632c04c65805ae2d0b3026716166944f0168b310ce8631b3585d60f56bc286aa3aa3506026a0c04c37fa5ce0cc32c598cb16628602c50c599d6ea8c059136675ba8dea33a81324604caa4d9909230267ec599233b68b3246a366a891a9aba540da952467ed36653f62468133f62cd0266cc59891bc33f648c5639fb047cf0c02de1809bc3500b579cf0c099fb0162cc059166a96390c6aa02c5980b16648c7ec91ab3e6cc059b351bd467016f0c48de19431b31fb4ffd3c74a7d26f12306cd00169b30162861b314309fb929700586cc04c805863243adc05801b33b66cc058b30162ccd98b34d980b0489b30c66cd50162cc058b33668eb21b1d6a7b9b37866cc50ca2f9b30166cc50cd990da7de9dfa51e933875836602c6580b211968d9a8a32c80b19602cd980b54602c6590157e02c117546f519d540980b03604d196919f40580da8d7e02d540d8ebf402d39340a02c9b3016e4c32c27ce4a1c016f0c05ae4c05859813100b4318a201650c02d42063202c31a366018c2cc318ed80b0c62cc02c898f19132adc3180b16602caa18c06c318f1a76e18c0586301b05ae18dd188980b4f2d40181202de583180b00343180b19fc018280b26cc02d79602c2cc0982ab805ba3201606c02c95280db401928654018130c604c01a8b300676c33f02600c0d8630068634019086300686340186319fc01f1200c319006e8c018db02600c5980302600c59830f808780353a346cd746026e8c2cc0180b02602c018b353a300640580300b1b600636c058b30162ccaaf041d55d1831ba300303606319fc0180b497c3180b0db016883181202c3180d802c06c431802d1b3063013001e02c18c800f8059131615404c0d8134a8dba35e465cc580cb3add16632d19f4598cb461d17f228e62d13f404d433d2a06d215e83f8cb000000076c058a18a02c05980582ce41888b8058a3166000b016602602ca180581300b0261d6e005843003201602600b00b302602c0194300b026200b14300b4c580b02cc01616600b00602c01843443c02c2d80b16604c10002c598058031431400c0d8037f600e1198b0019fda20e00181b10a70001933001843006b0c04c801813003026219e00616600c80b0400c04c00618b14331610c06c21a0b0c662c04303610c0d841646d058030086a0b08604c0181b02600c2181b08606c2cc219016021a0b00300c581300328600604c400628600698b00328600cc580b00316600cd9801862c0000063cc018219eb14342180d8433d618c018c5810d0ff3d610c0d84303610c0d84341dc019043013021a7ac2181300606c0980308606c2181b16601604307ac698f58430067ac0184325203ed00610c01a4210c01a13e10d06f00610c000ed8fb02600604c00d4a1803286a00d401340181b08600f8031a1c58716600c04c0181b00601300606c0180b38602d016602c2cc02d08680b08601606c0581b01600c002c5980168c580b1660261a1c02c0980581300b0360160062cc805809802c0198b006816600ccd80340b3026003e00604c00c0d802c59805afb00b2200181b000c5980b00604c10005800c103f15b3f9c0b30167bf95b0167ab9e9e01662a9c0581fe0599430003abc2ce418005993edca01604c0581300b16680b426656c1195b04607cb9330067bb9e8e04cc01953e07b9e0e28604cc00c06c998e870064cc0dc232660464cc2cc998b33edc0580301616600c56d00b217c2cc999d4e02c01a02d0b3006015b0046046d0595b143008d81b02303618c8d8f3004616608c80b008d00b04616608c0d80b03680b04616606c04ad80b16602c598f3166056c99856c118019db2b602c495b3cfc0798034ad80b16600c5994300602c598f316656c50c07980181b0030366cc7988d30118ad82303e3c69823266408c2cc04616608c80b008c0699eb2a5c411a76c1180b04677f8a18034c06c39fc118d300d80b16608c59a08c0580d8b30c634c0b34803500b340182300682300b30f6f00679b80598130030260a8f00ef00677b80116602c0d80166bec5980b12b602c12b640d3b656c058ad82060a873b677795b01614301030130d640ce770d66cc818059030b320616640c80b2b62cc1195b4118cb2b616640ca180b28675f80b2b616650c5028cb4058ad80b032c3b6073805a32d0598658598cb202d166217d0462b67739dbe02c28601960260cc659cde0cced8cb3add5180b14316628602c598cb00001668ada010b301695b016a0166029fc0581be00016602ca180b02602c0da75380b503640581301604c80b040059a00c943006a0000b301680304600d04600059880340b3002c09801f00604c00b8253806b80337600b051802c28c02c51837fcdf70161430da714602c1660162cc1a8e02c14600b07602c51809802c06c059006001604c359c402c0980586ec2260834361066f79bb1061430d9f0830b3041859869f913020c6d883016011301b10640191303686c00c8981300620c5988316688322604c018b301620c0980585b00b0dd80b00602c0181b0260801605b080581301600ca180581301600cde737602c2861b2e16c05850c02c59834dc05816c01607602c6ec0581d80b2226026044c0ec0181b00606c0ecfd89133f604c898032260ecfd86ef9bae0ec2861b1e07616603b0b30d2f2260ec1660ec0983b00691307616600c0ec6d83b000055000360001db000d9526ed400000000364d675459a000d803b6006c00003b600a18000036000ed82a80000036003b600000d80166000d83b60003605982a80000360003b6000da02c943016a000da02d22680b48980000000006c00000076c01b3563ecd58fb0c5f305d1ecbef175e02cb872ddcb4f2bbcaa714601628ca6714322be3d859c7b166393866f01616626b80585187db6b0136d635606cbcf00602c0180d80b5476c957e80345ff151c05aa35f8030161ab1f60d581f620c86c4194be6ac9670a18d58fb0b31f61660b8e3ec5371664361066ac01f60363ec8031f606d0031f68031f62cc7d8b351f62cc018b3) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
def s6_d_7_2 : List (List Nat) := rdLv WT 11 48 0x4722281380200200009ba3911409c0d002002001d1c88a04e00800819000e09c0100100030055308a04e008008001802a9d83827004004000c0611409c0109f002000603827004004000c017ec22813802002000600bf75f409c0100100030184502700400448000180e2281380200200060014711409c0100100030009b88a04e06801001000301c450270040040c800180e2280100100025944500200200060096611409c01001000300b3388a04e00800800180735c450273aa00800800611409cea80200200060388a04e00800800180589c45027004004000c02cae228138020020006015a711409c0116400200184502700459000800180e2281380200200060109711409c010010000385fb88a04e0080080001c7b1d7d08a04e0080080001ce228138020022400000e704e008008d1000a228138020023440034a004e008008005114008009cf000a2281380200007944502700407400288a04e0080e801000c228138010002a806b08a04e00800800154035d8388a04e0080080001ae2281389f00200006b08a04e0080080017e035c450270040040000d3d8ebe8450270040040000d711409c0100112000006b88a04e0040001401ac228138020020000980d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_7_2 : LevelN true s6_T 7 s6_d_7_2 := levelStep_fast (nl := 1591) (nx := s6_x_6) (rdH 148 8 11 3448 763 0 0xb0d606c0581b101614d002c59805829a02c2980581b01606ce185301600c00b0e18402c0980581300b03601670c50c14c04c05803053201602600b19b03608cda00604c00c098800c50c00d33600604c0199b402c00c598058cd805a00181b00319b00322c70160030cd800032d61ac0d8225ac758b31d62cc758b312d614c0d85303614c0d829803202c01a5ac2981300606c098030a606c2981b2d6286014c00c02cb58930b59e300678c018530044b873c65a12701632c112cbab87ab85a780b065dfe708962cdf47196777c058b3196e93b96edb7b5ce143052602c50cc27e5202c0980b0268058b319604c058ed8b34058014301632c887c50e1e7871e11f01601435d3cf4f00b819cfef81430b37cfcf1f80b775c5988af6fbc518a186580a1a137419bcdef33a3b604d5462cc658b30130163b62cceb754602c0286a4c08014319601632c0980050c05a380b063c9fd702862cc658058b3196e8fb95edb3b5be143065814352650c86580885ca1a1171964199fb0a18ba38e9b8cb74bced8cb02632c7ee05f3f9e050c2cc78dc65bb9e0b31d6e32d519db19676c2cc6588a76f9c1d8a1803eb06600e18706708780306607d65cfc7a38b3f0187006fe383eb7cddef7771dd7f036e8b833369e00c0d8330a1828b309f94018a1900604c01813400c0d83302600c76c0da00c11028600c198a1c2ff08380300a1966e0bf801c0ae7efc0a1952f78bc9980dba1e6e5c01b68e06c50c0cc143426e8cb143701dbff476c09aa6c0d83303602600c76c0d80dea6c0180800a1a8b028600c1980306604c002865cdc79f80064fdb81437cbdeef76fdd770360cc00c0d8330250c198a1806707fa8b28640cc0a18cb20cc50cf5850c2cbc69fc19b4ee76c198130663d70279faf0286549de271a6036371e0cdb3f00d806f066a6ced8333b60360cc50c5065801832c198cb06600c74c018b978cb003811c65bf4e0b30cb166a879ee719616632c06dd07370e00db370363a6a32c286019606698c65a02651962cc6580351962cc6580303300b1406632c06602c70c05859383300b80fc19bf3e01b0330b37c9cefb80b76bc5981b21fce5383301b066386a0cc286006698c066809941981b06602d41981b06602c98d401850c01a98c04d31a805a066a006832c19c14e32c1980319b0064c676d0dfe04d55c9cf372c7c17700380dd69bf2e01b2d3546bf384edd38036d5d5166a839edf016166eb781b21dce4f80301b6b5c66c0cb00cc11965066143006580ccf18b59e3033204c198f1c05e0cdf8f00d8198598ef78cb769c5980d8dbf8336cbc0364a0cd01b0662d68a286aaa2b1434b65c7c7978b174560b7a5b143456aaaa96d158a4a9286aa915850c2e2e3c9c5878167115be3ef8bbdaef67bb3eecbbaceeafb9fee7bb92ee47b64ed8fb59ed63850c96c50c8ad555496d158050c50a8cb43639686c5c3c6590da32d0598f5f9eb719616632dcef71fdb0f6afc72c76c65850c00cb4198a32c199430132868cfa73196546016546aa02c6cc05951805aa8d232ca8d196a97e02dd87196e73b8eed83b56e366b0bac1eaa8d1430265469cdd874b84ea8335459865831604c058b319650c059db47dd01604c658132a02c6580b4065a97e75b80b462d432d50366e9c0581b465a0168cb01662c05a7301632c05a04c0594301604c05943144f0f1f0b070160af93980980b0a180b3b69cc04d39a805aec3aa354dab833501631602c9cc0994302650d7073c5c02d4e691964e62cc196a5f80b5d57196ea7b9bee37b5fed578c580a32d3f62b67ec32c7ed19682cc32c2cc465ae6bb8ced7bb54e2b67739dbe432c50c0658332519675baa31962a8419a0b1bb41615fe0cc82d066806c55717ce2b83301b0663763b60cc28600668cb1403328602650c3174d60cca6d400ca6d4018d580329b00354da41994daaa0cd1fbc01b5de0cc6ac997263d54da28604ca6d2aa32d35b5dea81b033045ed40cd02600c0d83328600ced875e8030260cc09803516654018b350060cc01a00cd0060cc01a0cc7ef01bc00cbd8034d600c1992dfe00cf0f02600ca180302600ca183cb80ab80326b501300614300676d35809a6b28cb500355aef53600c5ec0193581328604ca195ee0a7801a9ad20cc9ad540d80cc7ef006b53e0cda9717b14019a7ac52cf58198f5a0cd00d819aa80d8833452c0af029c8198a180cc6590a0cc06f5360cce5800c26600309981a0767fc01850c66bc9980301b04cc0181b0ca780030f600c998098030b30064058000604c65bc400c09801872c0f611b416236cfb9cb23614319a711b01b0236036328e1ec8d81b08646c01807b0b30f640580f682c00c3d8130061ec0d87b03691b0f604c0181b07b0260063cc058018b30030e5803026080060f3080181300328600604c00d9ef39600c286333e3cc018a181e600c0d864fc00183d8031cb00606980320f602607b16601607b06983d621ecf58130f600c3db3cecef8d30a18ccb86980d80d301b19370f634c0361ec0987b00687b1a603600c218d3000005501660001db000002cd5272d4000000166596f540da00ed80b300000ed8000286005980003b60aa0000598000ed80001660ed800598000036000aa005980000ed800166803250c01a800016680343da00d0f6000059800000003b600c18df1b360dc3bb016bbf9b3016babae9e1dd8aef0160a382cc1dd95f5ca40581301604d00b57dd5ef28602ca1aafe6cc058483284e39393774b5c0585980b02602ca180b1433b601616601600598058b30016016602600b0c64a178058ed85b1d6bf01614300b059802c51936f00581300b28601650c3adc02c02cddd802c059a01618c5980b3b60ac38001676c02ca18058130eb700b5adcd980b0a18058b314300585b26ce02c00b377620059b1ae366c178042ccfd8d9ae8e00b30261662b9cfd827eaf394336650cd9a8fe01283e38fa7be9afa59e93f82cd4eccd986336618ceccbf3af6ebc78035ddd73f2660064ccadf04dc18dd9809bb3166beb80b00602c2cc018d9aa3b602d219d69714354be1180dc2300303638b93d700603693b899a6ae00d2c75016a8d7e00c05806cc03191b20b236b479b3577c28636618c06c3190580d898f8634adc0d88d9b300c616618c80b018d00b0c680b0c606c3181b50c606c0581b0136602c5980b1666cc5981b37661b30c600602c4d9ae6e3cc00c79a6cd28600c059430064d980b3662863662866cc00c06d417262e00d2af0361e62818c6cc0bd7af0e18dd990630b3031859863202c0631a63d634cad70c64058635a1d67f575c286aafaa4e18c06c318f581b1c3c9e786301b0c603643180b431a03602c34c0b300618c0186300b32ede00d72f02cc0034002cc01b9b16600604c01813163f571d5a7555d50f51dc0b303618c00c0d863045980b166218c2cc000b46cc058b3013016e6c02c59924f00b1db005ac6e38602c5980d802c06c4bfc31801604c007c02ced80581b00b) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
def s6_d_7_3 : List (List Nat) := rdLv WT 11 48 0x22813802002001ecb08a04e06801001000f65c4502703400800800218f0844502703400800800711409c788020020018450270343c401001000e2281381a00200055308a04e068010010002a9d8388a04e06801001000e2281381a13e00400308a04e0680100017ec2281381a004004000bf75f42281381a00400400388a04e06801090000c2281381a00400400012711409c0d00200200021b88a04e1ec0d002002001c4502700400400011611409c0d00200200008b88a04e0680c800511409c010010002b184502700400400010611409c010010008d855388a04e0084f8010008d9c450270040040023617ee2281380200224000236711409c010010008d80a388a04e0080080046c04dc450270340080080046ce2281380200206400236711409d4e802002001845027004a6400800604e008008001544198138020020005f906611409c0100100005083388a04e00800800026419c450270340080080020ce2281380200206400106711409dc3002002001845027004c5c0080061148a001001000a22813801000369445027004004000da611409e51001000a2281380200031d445027004004000c7611409c014a1000a8e445027004004000147
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_7_3 : LevelN true s6_T 7 s6_d_7_3 := levelStep_fast (nl := 1591) (nx := s6_x_6) (rdH 148 8 11 3428 1127 0 0x66c0593301604cc018a3006028c0180b00628c01c8ee66d09fc26e00c5192fae1f6e02c5e780fb803ab9ea2fa89d40980302628d280b5200c098030261afc01d5de66ca8bea2700314600d91a99f00b51de0064ece02c00006b8c01b2301b00650ca43c05a9b70003133600c50c336286a7fccd80b19b083a5fccd80319b08d8839d7c8d883006a2de877a09e78f5f3cfaf2f1c1ef019b57199b0b333603602ccd8b301b33616600ccd81b400c33606c119ba41c006286a87ccd80194300666e8f700b19b00ba69c00c66c00c9d5c05904000032266e907a8bea27550260ec0d8134b4e3d37ea6bccd80d30360ec598d30368b31a7497d24ea3fccd803b16634c0d83b16681b07634c1dae307732bcc9e8bdccdc25e81da5409b05fa5f1d797421cfa71a62efcb8f0b1c1e70765c6a00c99b006b8c0ed71801ab8d00d97194319ba7de9ef00ba65c0ec0d83b0162cc05a9971674bbd2de0074738698b31a600c0d80351ce06c6983b9d3c6983b28afa1be81f9e1c80382dd7bf3e7cbb7077c19b01628699b28602d411ae967a47c66e8df01460b301723799b017093c23e235872727f70baf2e1c0583ae28c166c6c2cc0580d94300b28602c0d80b01b45180b503642a0e016286280b016601600b3016a57e8d7016602c1660000582cc06c0581b290700b28601606c00b01b01640180058059d20e02c0181b00b28602c0181b0058a1805a66c058166c6c016166101600c0580303602c0d8cd85980582cc00002c02cd28666ca199b402cd8d8021674abd22e33746783b0016606c02ce64719b845c28a71c7e867a05e7ef9dfc81662e9cb7f0afc1cf0760cd8031434cd943006a0816a336813300d803919ccd803843e107102c38b93f38bdbaf1e00cf9726601b62603600c2cca18019430062cc01859a4cc01a8b320877003143140182806c00c0036003003600001800d803166520e00650c00c59801859803202c0003001b400c598019430031660031430034cd803006d00602c00c59803166336036c4c006036001806c00000c003694333650ccda0036a3368d3000db1300406c598003731f8cdc1fe00dd13e387d0bf407cfbf3bb97af5e1d0773e3c699006c900604c01b2b2016400c9cfc05801c1ee65742b8018130bd380b05cf82803266c00d65600c036002e0062cc0580301b01600606c00c2cc048030c600d81900b20064e6e02c819dc050064cd801ac0c01806c00c0982bb80b25ee000ccd900606c01aeb2401813006bac01f0855e005941bc003272f016003026276f0003208d4058bb01680bb401823006802300602c0182398dd22fa0ef837d00608ca4e3c8338058617054e200c943417ea00c0982302600d40980303602c0d80316602c0980316600c59803036007c6771200c118035b6402c801939380b003839cb6c33b88bcf80b05cb800333682dc0181b006b6c09800c0d80b00316602c00c59800c0d80060aa04e3e004989e4478b1e0a70554dde0000598000360022cc03730fc87e2d704fc12e0059803600000b30006d48136087400b30001b00116601b486e78e08f000b3001b5250d821d00002cc0003650c01628734380b28600b14300b89650c059430b30162cc4bee00b146963c05850c05943013005893003201602600b0261d6e0162cc02c098058a180b028602c8918028734f923991c0189300624c50c3f62867ec4919fb02648c019232867ec1430b325ef2467ec16648c09923006a7b9233f616600c1d9fb961c1d850c0062873378032860031430037d650c0194301b0064cd2eb8030362537001850c0194301300648c02c200602600302600de00606c00c09801850d006286049cc7e00c849814324601624c1430f58a19eb11267ac0989300624ca19eb050c699eb973c6980d92978933d601b12604c49803215c499eb01b006286848c05800ce9800c48c00c6580324616600c2cc967c91800068a189180980312600030260062cc400c09801889301600c02ce1802c24c02c1980b126036002c06c945c4980168a184980980b006126002c0980581b100b02601600c50c500302600ded900b20064c4e02c0199b0019ed81304000d69803616036400c0992a3801813003166259701600606c4a1e000c093006405803450c04980180596b0f18498033c600c498333c624c06c498b312316606c24c03624c098930068933c603600c5ac1b33adc058b324650ca7bad3e80b0099501648c05a4248c04c05a366a026a81b4a8e02c0da923202c9180000003b608d5a809a03780303624ca18857269d006013006a2cca803166a00c4980348449803449a00c4980001db02600c0d80302600c0d80302600604c00c0050e4c720691bc05903050cbbf87bf85bb80b06fc0143323b9402c0980b0260160a18b3000a1c4b100050c01c93e1ae4670061ac1432eee3ddc5b780db80302866477280314300302600c098018028606c0286fac450c4e9840c00c2061ac8186b3a600c74d76f2069d3206143010306b33652063b604c40c00c818599030b3240f20674c5981b00303632ce98b300640ca19032869033a62cc0194306b016138606b20606b38602c70cb670d69c30d6143006b33614358ed81306b00b0d60361ac598058b301b23df0d670c0d83338606c0586b2861aca1a1ace181b01650c4cd8030a1866c50c99b0163360d699b0063361030d72239030d666c018cd8707026aece7b796be0d780a66ca18032871f780333650ccd9430b3336901c0599b16603666d1eb80333606d6999b040c06b048186b4b586b0a18040c0d65acf18b590261ac5ac3580d86b1662062cc0d835806c359430d650d0d65ac06ca18332d6000000000014350368fbc0581b52064059030050c098eb701604c75f8acb87b385ab80b069c00000014316654018b340014300686b40186b000a1975f0067af81300de00c09807708ff019f006000011afc66f187c5be02860003b6000a18000ed80286aa0ed80000002871ab8eb8cbd17780b8b5c75800000ed800050c0580980b036c60e02d40d80b16602c02602c5980b000050c00b3000076c001430001db0050d541db000000050e34f0071938538b9c01c59e14c00000ed8030000a1803166c60e00d45980301300606c01804c0181b00600a18000036000ed803600c818b30062cc4018eb4018eb00316600c599d31d6800606c00c3ac0580030e98400c0980181300316600674c50c3ac04c0185308018098) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
def s6_d_7_4 : List (List Nat) := rdLv WT 11 48 0x228138020020005549d711409c0100100032d845027004004000cb154e2281380200200055370711409c010012f800055388a04e00800800154735c4502700451c00288a04e0089c000511409c011380020018450270040040031f611409c010010005fd84502700400400195611400800800134a2281397300400400308a04e00800800116c228138020020005f8aa711409c0109f0020005fb88a04e008009130002fdc45027004004000bf7b2e2281391400400400308a04e450010010002fdc45027004004000bf928e2281380200200058308a04e008008001602fdc45027004004000bf61ce228138020027b8000bf711409c010010002fcad388a04e51400800511409cdd801000a228139bb00400400308a04e00800800716c22813802002000f3b08a04e008008003fec22813802002240000aa711409c0109f00224000388a00400400091511409c8b0020020018450270040040009c611409c008000282a9845027004004000bf028ebe84502700400400014711409c010bb00200184502700400400022611409c010010002a809bb0711409c0100100004dc450270040005f813611409c69002002001845027004004000206
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_7_4 : LevelN true s6_T 7 s6_d_7_4 := levelStep_fast (nl := 1591) (nx := s6_x_6) (rdH 148 8 11 3483 1383 0 0x38600b0518002c1d80b14603600b01b1146002eba7ae7c8a30160b32d1f01614642290700b056c059030164240ef9f15bb53d1b2dc81a9cf01640e6bf01656cf37bcce80b2065285e469c1a4e68f890e02c29f16602ca195b02602c5990340581320604c05a81301650c059430162cc0581b1a0ea02c0da75ba90e02cad802d22ecaf114fc4fe02d22d9170345c02c50c02c2cc02c5980b91602ca1802c59833fc058a300b20602e4588184b0c70a4380581300b31600b493b29c00592301724c04c016801900b02611b746bc05c930b34bee01628c83adc02ce5802d18ec9f00b14300b0b300b0b300b6318059430058b30a0168a3114bc4ee02d18d90f0343c0163ac05c63013005a0063afc01604cc1fc02cd9802d14ec97001632c05c530cb09290e116c75afc05b14c0582cc78fc02d1462801604c02c002cc00001b050c00b3006c000050c00b3050c00b3550000014300002cc014300002cc02860059813199e00c0991cae337c23b82870060143166000286005980a1800166335d0d84fe00a180001664ccf540da000000050c01d7ee16e9a700616c226f028663fc01933196e04de00c00028600c0d85ba41c01d62f7978b300628640181300604c64b8030000014319601632c001432b0e463c391c65780b099c25f000050c098eb7233e02c5980b036325d40581b450c0581677cb8a1da8e059cd6e28712f98f7038dcc8f119c24f000002ce90700606c1d943007573d4de00000059ddde00c1d803b4fc1d8000b300666c01c4ae05981318ee00c09900663bc0b3190e048e00c00002cef8f1b3b4dc0530e1673579fb1b374ddd2f000b338bc63f9fb08fc23753dd5ff2866cc099b33add00002cc98eea81b4166050c998143146590f5f7d2cf4afd23e50e21f637d03f317c2270a3050c2cef875e9e02ef1716628776b805915e2660286036af6f00681b400d52f16600c5980d80b01b167483803016133014322660014307614ab933a45c0181b26606eeef26600c0d943885d8d7266401933315c21f03b050c2ccbd1c99de1e0b3520e4cc0181b26606c2cc018a1dd9e3f6453a1332d620cb58830a53c9980303628604cc00c06c998a180326606e4e7893c313c217200c998419330b35eee4cc019330b30062d758b93382772fdc9f70bdc1e66c0068775f38000c5180387614600d26600eb0f01601497d24e00e1d80d8038264000c59801838606c058b326650c0581bae1d01604c2d8132a02c9980b48499d61f48380b826386016ca1a06c0594301606d63f933521e02c2d80b937ce1a247883c0585b016813315e02c09934de22de0c47309c05841e16c0d8a181b826036541300338616ce185b413006af7c0d94338600c0dabdfa51e93f49af11f98a7200661f840e0b704c16e098b3099d61e02c01ddfe4cc018e1dcae0177039d300184cc00060ec019330b300616624cc0007637d8ce49980301b04cc884520e00608a5a835a00c35803210d600ebd70d749b8030d7353803296701dbff40186b298cf631d167206e1e3c18f80181b00650ca581300606c35a00c0986b02600d45998af50062cd02600ca180328600c0d806f1f9c0194b001a15d79e2237881c01a15b17e30dc0018a180180d80181b0070acc5380326600ca1800c0d80061ac01c2b06b245c8e07e70030260065ec0068675e3800312600e19809803402c200604c066e19780386603600c9994a6e00378019bb001a01d77e006286006036006036006c031400d26600650c00606c222f87fc01a01b16e30bc000c2980380602600d00b003b800c0996ff8019ab0019f9d76e000c198037e6066481f9c213de4f38035f980300d801a4cc51b97000c098018005980000360a18016600d8001430000360a182a80360000000000a180000001b050c01b02661dc058132697cc439157203e02c01b0000a1800006c050c006cc3fa0b405c006c01430006cb0eea8b34001b000000028763b8f351ee02c51843ee050cc2f8803860f80b146000028602c0d8a3a41c05d60e81b202c0980b02660fc05800000a180306600c19800286d2798571ffe7fb88f705fe0060000a18b3307ea00c59a04c037831700606c01801431a60a3143051bf46b8a3286b4bc28c0a18598a35a3e02c518b30a1c3cec1b9fce60b8a35a0e02c5186980a180d88a34036a41c5180b16628c5980d80b47ad52706980a190d300a183b0a18519e34c0ec0d83b0368d307606ca1ad2703b02861665a2e34c1d82cc1d81b07606eae71a60ec2cc0d934f94360bc6993d634cc0f076b3fcfd83b450d0006e697143877da3f609d1373f7c60380000003748380b16634ca180bab9ea770006d01634c05a34c00000000d80b33602e1d7006c09980f01604c8c0f87eb80b17fe0006c8d5a000028bf01b9a3cf58d5b4fed3b8036d1b98173d67e79f8e003642b92de50cd5813356037a000d9603d516680006c2c871d31460167343c98e3a70e7c38e0598bef0bdc5182cca1801671acb07c000b303628d40d8a355543d22cd26603600600d8000600d8598030b3126601637d8ce00c286006006c01c0b0290700316600650c00c59801800da00c798018b30062cce98f3001800d8002b0700316600650c00c59801d8be74c01850c00c00d8000c00000000166a4e98a30002ce90740d8a3ac1d03628e67f92fc74e1bf86dc0bfb81665409b0d3a2f9c2df1460800b300618c018630002cd25bc95f19f80386bc000b3093e0b3c401928600e1a740000b3026007c16b80303600c059802cafbc51859800160b301b00580d88a302ba7ae7c05850c02c16602e358058b30520e01606c02ca180581b00b00b300580b340585b00b03602c0d9c30b616600158b80581b00b28601606c02eb9738602c2860162cc50c0162cc005823864cc006e66f927c70e18785fc01b2fce853933000d8b3266a2cc99aa90fe806ca18003702cad5c08000006d49c32660037483a2cc99d62e8b32660000000dcccf24b8e1c2ef0b780365409b0afa5f7d0972662f7c001b0163ec058fb0100000da48f921e3170170b3800d924f211e016003680b250c05c2be8003604c00f86870162cc058000d80b) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
def s6_d_7_5 : List (List Nat) := rdLv WT 11 4 0x22813802002684000aa711409c010010002a9ecb88a04e00892001000c22813802248004000aa7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_7_5 : LevelN true s6_T 7 s6_d_7_5 := levelStep_fast (nl := 1591) (nx := s6_x_6) (rdH 148 8 11 269 1581 0 0x2d646cb591b2faf028d4f380b1462cc50c0518598a314301628c599283c56ec97a0be101628c46c5180d8a316bc6bc5180b146036ac1c51c73c37f0cfc25f08f33600b49bb31c00164cc05c9b0a3005a28c05d5fe00c0a71e9bf01726c2cd7a7805c73001606c02c1d38e63a603cc5980303628ca1803167627a00c098a302600d4598035b0e50c0181b1477b780314600ed5f2114600ebff1474db80314757fd20e00727f9d3455f1438031464c93b20e00d0571e604c683803026473382478019d31e674c79a398b31431671cc2ce39859d97e28602ce98b3be9ed57473b2fd4efa9d724f78a9d91f413c67f900b0f38e61471cc74c0d828eaff00602f16714602f0d73087) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
def s6_d_7 : List (List Nat) := (s6_d_7_0 ++ s6_d_7_1 ++ s6_d_7_2 ++ s6_d_7_3 ++ s6_d_7_4 ++ s6_d_7_5)
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s6_l_7_0 s6_l_7_1) s6_l_7_2) s6_l_7_3) s6_l_7_4) s6_l_7_5)
def s6_x_7 := toC16 s6_d_7
set_option maxHeartbeats 0 in
theorem s6_n_7 : 244 = s6_d_7.length := by decide +kernel
def s6_d_8 : List (List Nat) := rdLv WT 11 24 0x11409c010010002a98450270040040017e660e2281380200200184502700427c00800611409c010010002fd845027004004001ec65f42281380200200184502700400448000611409c0100100005184502700400400013611409c0d0020020018450270040040c800611409c010010008d984502700400400106647222813802002001845027004004000c0611409c010010000398450270040040000d611409c0c00200200184502700400400017611409c0100100005984502700400400015611409c01004002001845027004004000036
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_8 : LevelN true s6_T 8 s6_d_8 := levelStep_fast (nl := 244) (nx := s6_x_7) (rdH 148 8 8 1922 0 0 0xa18b30a18598443167c1c50f3b888793d89ee7dc716753e7f8a1c678be2219a7b474fe8dc79cc78af0be0b34430b30364430a19bfea81b549db55fa014316600050c00b3050c00b33be61c538572860002cd0360a082cced8000050e2180a18b302050c0d8014361fb7e2cced810457028667e9dc75cbf89f09e0059850c00b3886202cd2980b31bfc50f3780b6e05981b20b3a8e28713c0cdc04599db0599cf2ee25c238228687c650c0d850c06c1f1b23e175afb4e06e9fcf714388f0fc3e374ecbd37a2f16f2ce1fc1f80367c601b1f19bfea8b34286a4eda3bd0000a180000d82860e7d93a6744e00d9430001b4598280403676c000040a18b3001437c60286063f59f03676c0821b814372ec7d2fa1f15f0ee0036450d001b0a1800b2e036f8c400da5300362cc201b14dc50e17838f62e95d0b8ab8081b3b601b040059a40d802cc0d8297cef90f09c0c3c0b314f0de06d0599430000b359620b33b60b3006d22cc04000d8b30293ce78ff07c01b30748e2cc51c100d9430000dacb0201b3b601b0b2d494354b2c0362cb5280b30a5003602cc06eb38b301ba3f37e3bc170b2c8d74edaa5febdd1fa0f16627e4dc3383703600598000d8008b3100d9430002cc0365179af1be07801660206ced806c114343d3450d0f4d54a180ed83d3003b696c76de981303604c0d8ed81316613b62cc0981b09db03604c00801002a9433b60050cbbc81c4bced82f000a18b30850c0d8428696c0a1a5300804812862cc0090250c0d80143551db01430001db04b65250d096d4943425b551db0a19db28604b65ce3fe24e04e1db4a5b1434a606c25b2afd516691dea81b4286000aa005983b600b3001db50598134a18216604c0d8134a60059a06c140ed8b30261c1a945980aa1c1a545993b687062cc1db0b311f3b607d494354e0c2cc0d8e0c3b646baa06d059857676c0994308ed81303604c0d95d813480b33b6e0cedaa857683b604c0d9db28b30000ed8b301db04002a8042cc9db40016608b9db02e82cca180005981b082cdc185982a80000360ed801b03b606ced81403604d2860803604d29803604d1660a006c3b606c0982a8666a50360ccca50364eda19993b681b076c06d494354ccc0363332aa2cd0ed806c1542ab3b604ca18476c09806caac23b604c599db481206cedb330000076c0d9db02a8200020364eda00364eda006ced900d9430000d8b30800db3301b) s6_cfg s6_l_7 s6_n_7 rfl (by decide +kernel)
def s6_x_8 := toC16 s6_d_8
set_option maxHeartbeats 0 in
theorem s6_n_8 : 24 = s6_d_8.length := by decide +kernel
def s6_d_9 : List (List Nat) := rdLv WT 11 1 0x8a04e008008005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_9 : LevelN true s6_T 9 s6_d_9 := levelStep_fast (nl := 24) (nx := s6_x_8) (rdH 148 8 5 40 0 0 0x154154155542535555) s6_cfg s6_l_8 s6_n_8 rfl (by decide +kernel)
def s6_x_9 := toC16 s6_d_9
set_option maxHeartbeats 0 in
theorem s6_n_9 : 1 = s6_d_9.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 10 := lowSearch s6_B s6_l_9 (by decide +kernel)

def stop_T : Nat := 11574255460429639296
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,3,19),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,10,[0,2,4,1,5],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,10,[0,2,4,1,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(0,0,3)]),(0,[(0,0,4)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(0,[(0,1,4)]),(0,[(0,2,3)]),(0,[(0,2,4)]),(0,[(0,3,4)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(1,0,3)]),(0,[(1,0,4)]),(0,[(1,1,2)]),(0,[(1,1,3)]),(0,[(1,1,4)]),(0,[(1,2,3)]),(0,[(1,2,4)]),(0,[(1,3,4)]),(0,[(2,0,1)]),(0,[(2,0,2)]),(0,[(2,0,3)]),(0,[(2,0,4)]),(0,[(2,1,0)]),(0,[(2,1,2)]),(0,[(2,1,3)]),(0,[(2,1,4)]),(0,[(2,2,0)]),(0,[(2,2,1)]),(0,[(2,2,3)]),(0,[(2,2,4)]),(0,[(2,3,0)]),(0,[(2,3,1)]),(0,[(2,3,2)]),(0,[(2,3,4)]),(0,[(2,4,0)]),(0,[(2,4,1)]),(0,[(2,4,2)]),(0,[(2,4,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[7,9,10,11,13,15,19,23,25,27,29,31,34,42,53,55,61,63],[0,1,2,3,4,5,6,8,12,14,16,17,18,20,21,22,24,26,28,30,32,33,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,54,56,57,58,59,60,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 41 41 70368744177663 18 46 (ofL [70368744177665,4294967296,262144,1125899906842640,68719476736,4194304,18014398509482240,1099511627776,67108864,288230376151715840,17592186044416,1073741824,65536,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_d_10 : List (List Nat) := rdLv WT 11 1 0x25188a04e008008006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (rdH 41 6 1 62 0 0 0x277034d92c000399b8d163b79b4cf62b003a1c8d46537dc6d26430036dc4d063395b0ce62375accc61300365aacb60b85aecd61b) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 11574255460429639296
def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [10]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [9, 17]⟩], 18⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 10) (p1 := 14) (p2 := 15) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127168__k13

theorem PEqualNP.Outside.V_meta_127168__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574255460429639296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574255460429639296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127168__k13.upper, PEqualNP.Outside.V_meta_127168__k13.lower⟩
