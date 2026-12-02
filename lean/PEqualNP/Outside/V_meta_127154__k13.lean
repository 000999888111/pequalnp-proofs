import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127154__k13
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

def WT : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0x5500550055005500,0xf3f0f3f0f3f0f3f0,0xcfcccfcccfcccfcc,0xffccffccffccffcc,0x3300330033003300,0xfff0fff0fff0fff0,0xf000f000f000f00,0x5544554455445544,0x5550555055505550,0xfcfcfcfcfcfcfcfc,0x50f050f050f050f0,0xeecceecceecceecc,0xaa00aa00aa00aa00,0xaa88aa88aa88aa88,0xa0a0a0a0a0a0a0a0,0xecececececececec,0xfaf0faf0faf0faf0,0xaaa0aaa0aaa0aaa,0xa0aaa0aaa0aaa0aa,0xa0a0a0a0a0a0a0a,0xaa00aa00aa00aa,0x3030303030303030,0xf000f000f000f000,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffaaaaffffaaaa,0xcc00cc00cc00cc,0xffffccccffffcccc,0xf000f000f000f0,0xfffff0f0fffff0f0,0xff000000ff00,0xa0a00000a0a00000,0xfcfcccccfcfccccc,0xffffffff33223322,0xfffffffff3f23322,0xa0a0ff00a0a0ff00,0xf0f00000f0f00000,0x5050ff005050ff00,0xccccccccffeeffee,0xffffffff00000000,0xfcfcccccfffeffee,0xfffffffff0f00000,0x33003300ff00ff00,0x5f5f00005f5f0000,0xffffffffeeeeeeee,0xffffffff00ee00ee,0xafaf0000afaf0000,0xffffccccffff0000,0x3322332233223322,0xffee00eeffee00ee,0xffff00ffffee00ee,0xfff0ff00fff0ff00,0xfffffffff0fe00ee,0xffffffff33203320,0xccccccccffecffec,0xccffccffcceeccee,0x5050505050505050,0xaaaa0000aaaa0000,0x5555ff005555ff00,0xaaaaff00aaaaff00],[0x5555000055550000,0x5050000050500000,0xf0fffff03023322,0xf0fff000f0fff00,0xf0f0ff00f0f0ff00,0xffaaffaa,0xffff00ffffaa00aa,0xc0ccccc0f0effee,0xffeeccccffaa0000,0xffffffffcccccccc,0xffddccccff550000,0xffffffff33223300,0xccccccccffeeffcc,0x33223300ffaaff00,0xccddccff004400cc,0xfcffccfffcfeccee,0xf0cffcc0f0cffcc,0xcccfccff00000000,0xafaeffeeafaeffee,0xdcddccdd00000000,0xffff00eeffff00ee,0xf0fffff0f0cffcc,0xececccccececcccc,0xffffffff33003300,0xffffffffb3a03300,0xfafaaaaafafaaaaa,0xfffffffff3f03300,0xa0aaaaa0a0aaaaa,0xdcdcccccdcdccccc,0xffffffff73503300,0xc0ccccc0c0ccccc,0xf0fffff03003300,0xf3f03300f3f03300,0xffffccfffff00000,0xe0eeeee0e0eeeee,0xccffccffc0f00000,0xffffffff33303300,0x33303300fff0ff00,0xcccfccff000c00cc,0xccccccccfffcffcc,0xf0fcccc0f0fcccc,0xffffffff00fc00cc,0xfffc00ccfffc00cc,0xfffffffffffc00cc,0xb0abbaa0b0abbaa,0xabaabbaaabaabbaa,0xffffffff03003300,0xfcfcccccfffcffcc,0xf0fffff0a0aaaaa,0xfcfccccc00fc00cc,0xa0aa00aaa0aa00aa,0xf0ff0000f0ff00,0xf0fffff0f00ff00,0xcccccccc000c00cc,0xc0ccccc0f0cffcc,0xf0fffff00000000,0xfffcccccfffc00cc,0xfffcccccfff00000,0xfff00000fff00000,0xafaa0000afaa0000,0xffffffff23223322,0xccccccccefeeffee,0xf00ff000f00ff00,0xccccccccffccffcc],[0xf0f00000fff0ff00,0xf0fffff0f0f0000,0xccffccffccfccccc,0xffff00fffff00000,0xffffccfffffccccc,0xa0aaaaa0f0affaa,0xaaaaaaaaafaaffaa,0xcccccccccfccffcc,0xececccccffecffcc,0xffffffffa0a00000,0xdcdcccccffdcffcc,0xffffffff50500000,0xafafffffafaaffaa,0xffff00ffffff00aa,0xcccccccc40440044,0xeeeeeeeeeeeeeeee,0xffff3300ffff3300,0xccffccff00000000,0xcccccccc00000000,0xbfaf3300bfaf3300,0xbbaa3300bbaa3300,0xffffffffbbaa3300,0x4455ccff00000000,0xffffffffff00ff00,0x5050f0f05050f0f0,0x3333333300220022,0xf0f00000f0f0000,0xa0a0f0f0a0a0f0f0,0xccffccffccee0000,0xffffffffeeee00ee,0xffffcccc00ee00cc,0x11ee11ee11ee11ee,0xffeeffeeffeeffee,0xffffffffffeeffee,0xffeeffee,0xee00ee00ee00ee,0xf1f01100f1f01100,0xcceecceecceeccee,0xf0f000e0f0f000e0,0xff110000ff110000,0xff11ff1100000000,0xf0fffff000e00ee,0xf0f00000f0f0f010,0xccccccccddccddcc,0xffffffff22222222,0xffffffffaaaaaaaa,0xcccccccc00cc00cc,0xffff0000ffffff00,0xdfdfcccc5f5f0000,0xffffff00ffffff00,0xffffffffffff0000,0xa0a0ffeca0a0ffec,0xa0a0ffffa0a0ffa0,0xafaf0000ffafff00,0xefefccccafaf0000,0xeeeecccceeeecccc,0xffaaff00ffaaff00,0x5500ff005500ff00,0xffffffffaaaa0000,0xffee0044ffee0044,0xffaa0000ffaa0000,0xffaa0000ffaa,0xaaaa00aaaaaa00aa,0xf0f00050f0f00050],[0xccddccdd00000000,0xf0f05050f0f05050,0xaaaa0a0aaaaa0a0a,0xf0f00000f0f0,0x33223322,0xffffffffffaaffaa,0x3333333333223322,0xcccccccc00440044,0xaaeeaaeeaaeeaaee,0xf0f40044f0f40044,0xffffffff00440044,0xffbbffbb00000000,0xaaffaaffaaaaaaaa,0xccddccddcccccccc,0xcc88cc88cccccccc,0xf0f50055f0f00000,0xffff0055ffaa0000,0xffee00ccffee00cc,0xffffffff00cc00cc,0xff33ff3300000000,0xffccffccff00ff00,0xccffccffcccccccc,0xcc00cc00cccccccc,0xffff00ffffaa0000,0xffdd00ccffdd00cc,0xff550000ff550000,0xffff00ffff550000,0xffffffff00aa00aa,0xf5f05500f5f05500,0xffffffff31301100,0xccccccccfdfcddcc,0xffffffff00ee00cc,0xccffccffcceecccc,0xaaaa0000ffaaff00,0xeeeeccccffeeffcc,0x4444cccc004400cc,0xcceeccee,0xff00ff00,0xaaaaaaaaeeeeeeee,0xcccccccc,0x4444cccc4444cccc,0x5555ffff11003300,0xcccccccccceeccee,0x3333333300000000,0xbbbbbbbbaaaaaaaa,0x4444cccc5544ffcc,0x5555ffff00000000,0xffffffff00220022,0xff00ff55aa55aa,0xff00ff00aa00aa,0xf0f00000f5f05500,0xff000000ff550000,0xc0fccff0c0eccee,0xcc00cc00cc44cc44,0xffffccffeeeeccee,0xf0f000f0f0f000a0,0xf0f03000f0f03010,0xcccccccceeeeeeee,0xffffffff11001100,0xf5f45544f5f45544,0xffcc0000ffcc,0x3330330033303300,0xfffcffccfffcffcc,0xfffffffffffcffcc],[0xfffcffcc,0x2322332223223322,0xae00ee00ae00ee,0xafae0000afae0000,0xffee0000ffee,0x3333333330300000,0xf00ff00,0xfffffffffff0ff00,0xf0f0ffccf0f0ffcc,0xaaaaaaaaafaeffee,0xa0a0ffcca0a0ffcc,0xffa0ff00ffa0ff00,0x5050ffcc5050ffcc,0xff50ff00ff50ff00,0xffff00003f0f0000,0xccccccccccfccccc,0x4444444444444444,0xfffffffffcfccccc,0xffcfccccff0f0000,0x5555555500000000,0xffff0000ff00,0xcfcf0000ffcf0000,0x3333333300300000,0xfcffcc00fcffcc,0xaaaaffaaaaaaffaa,0x300330003003300,0xff000000ff000000,0xfcfccccc,0xff00ff00fffcffcc,0xa0affaa0a0affaa,0xfcfc00ccfcfc00cc,0xfffffffffcfc00cc,0xababbbbbabaabbaa,0xf0f0fffff0f0ff00,0x33303300,0xffffff00f0ff00,0xfff0ff00,0x3333333333303300,0xf0fc00ccf0fc00cc,0xf0ff00fff0f00000,0xaaaeaaeeaaaeaaee,0xffffffff000c00cc,0xfff3ff3300000000,0xfffcffccfff0ff00,0xaaafaaffaaaaaaaa,0xcccfccffcccccccc,0xccc0cc00cccccccc,0xefeeffeeefeeffee,0xafaaffaaafaaffaa,0xffffffffafaaffaa,0xafaaffaa,0xccfccccc,0xff33ff33ff30ff00,0xffff00fff0f00000,0xffffccfffcfccccc,0xffffffff30303300,0xccccccccfcfcffcc,0xf5f55555f5f05500,0xaf00ff00aa00aa,0xafaf0000afaa0000,0xffff0000ffaa,0xa0a0ffffa0a0ff00,0x5050ffff5050ff00,0xffffffff00300000],[0xa0a0f0a0a0a0f0a0,0xffffffff22223322,0xcccccccceeeeffee,0xcc00cc00cc00cc00,0xeeeeeeee,0x5f5f5f005f5f5f00,0xa0a0ffa0a0a0ffa0,0xeeee00eeeeee00ee,0x5f0f55005f0f5500,0x5544ffee5544ffee,0xbbaa1100bbaa1100,0xffee3300ffee3300,0xffffffffeeee0000,0xee00ee00ee00ee00,0xffee1100ffee1100,0xffee0000ffee0000,0x1100110011001100,0xffff000000ee0000,0xffff000000ee,0xeeee0000eeee0000,0x1100ff001100ff00,0x1111eeee1111eeee,0xff00ff0022002200,0xff00ff00220022,0x5555550055555500,0xffffffffff22ff22,0xffff00002222,0xcccc0000cccc,0xffecffecffecffec,0xffffffff00ec00ec,0x3320332033203320,0xffa03320ffa03320,0x33203320ffa0ffa0,0xffffffffffa0ffa0,0xffa0ffa0,0xffff00000000,0xffa00000ffa0ffa0,0x3333333322222222,0xff00ff0000000000,0xeeaaeeaaeeaaeeaa,0x5fdf00cc5fdf00cc,0x7f5f33007f5f3300,0xbbaabbaabbaabbaa,0xeeeeeeeeaaaaaaaa,0xffaaffaaaaaaaaaa,0x5f5f0000ff5fff00,0xaaaaaaaaffaaffaa,0x5fff00ff5f5f0000,0xffffffffa0a0a0a0,0xccffccffccecccec,0x5f5f4c4c5f5f4c4c,0xfffafffafffafffa,0x5f5f5f5f5f5f0000,0x5f5f5f4c5f5f5f4c,0xaaaaffeeaaaaffee,0xb3a0b3a0b3a0b3a0,0x5f5f13005f5f1300,0xf0f0c0c0f0f0c0c,0xfffffffff0f0f0f0,0xf0f0f000f0f0f00,0xa0a0a0a0ffa0ffa0,0x5f5f5f5f5f5f5f00,0xaaaaffffaaaaffaa,0x5f5f00005f5f5f00],[0xf0f0f0f0f0f0000,0x3310331033103310,0xff503310ff503310,0x33103310ff50ff50,0xff50ff50ff50ff50,0xff50ff50,0xff500000ff50ff50,0xafef00ccafef00cc,0xffff00ccffff00cc,0xafff00ffafaf0000,0xffff00ffffff0000,0xffff00ffaaaa00aa,0x5555ffff5500ffaa,0xf0a0f0a0f0a0f0a0,0xffffffffffaa0000,0xaaaa0000aaaa,0xffaacc88ffaacc88,0xcc88cc88cc88cc88,0x44004400440044,0xffaaffaa00000000,0x55005500000000,0xff00ff00000000,0xffff0000ffaa0000,0xffeeccccffeecccc,0x55ffaa0055ffaa,0xffaaffaaffaa0000,0x5555444455554444,0xccee0000ccee,0xffffffffcceeccee,0x5555555555550000,0xffff000000aa,0xff55cc44ff55cc44,0xff55ff55ff550000,0x5f0f00005f0f0000,0xfdfcddccfdfcddcc,0x3130110031301100,0xfffffffff5f05500,0xf5f05500,0xffeeffccffeeffcc,0xee00cc00ee00cc,0xffffffff11003300,0xffffffffeeeecccc,0xeeeecccc,0xeeeecccc00ee00cc,0xffffffff004400cc,0xffbbff3300000000,0xccddccff00000000,0x3322330033223300,0xffaaff00,0xaaaaeeeeaaaaeeee,0xffaa3300ffaa3300,0xffeeffccffaaff00,0xffffffffffaaff00,0xcccccccc004400cc,0xccddccffcccccccc,0xcc88cc00cccccccc,0xaaaaffffaaaaaaaa,0xffaa0000ffaaff00,0xf5f00000f5f00000,0xccffccff88aa0000,0x3333333322220000,0xff00ff00aa0000,0xccccccccddccffcc,0xaaaa0000ffaa5500],[0xffffffffbbaabbaa,0x88aa88aa,0xeeeeeeeeffeeffee,0x2222222200220022,0xffffffffffccffcc,0xffccffcc,0xff00ff00cc00cc,0x3333333333003300,0xddddccccddddcccc,0xffddffccffddffcc,0xdd00cc00dd00cc,0xff55ff00ff55ff00,0x3311330033113300,0x33113300ff55ff00,0xffffffffff55ff00,0xff55ff00,0xffffffff55550000,0xff00ff00550000,0xcc00cc00ee00ee00,0xcc00cc00ee00ee,0x7755330077553300,0x55550000ff55ff00,0xff00ff00aa00aa00,0x55005500,0xffff0000ffaaff00,0xffffcccceeeecccc,0xffff0000ffaa5500,0xffff0000aaaa0000,0xccff0000ccee0000,0xccff0000ccee,0xff005500ff00,0xffff5555aaaa,0xcccc0000eeee,0xffccffccffeeffee,0x5f4f55445f4f5544,0xcfcfcccccfcfcccc,0xff0fff00ff0fff00,0xfafafafafafafafa,0xfffc0000fffc0000,0xf0cffcc,0xa0a0f0e0a0a0f0e0,0xa0a0f0e0a0a0f0e,0xfafa0000fafa0000,0xa0affce0a0affce,0xf5f50000f5f50000,0xffff0000bbaa0000,0xffff000077550000,0xc0f0c0f0,0xc0f00000,0xc0fccff00000000,0xa0a0a2a2a0a0a2a2,0xfff0cc00fff0cc00,0xf00cc000f00cc,0xf0fcccc,0xff0f0000ff0f0000,0xfff03300fff03300,0xfff00000fff0ff00,0x3030303000300030,0xc0ccccc000c00cc,0xfffffffffc00cc00,0xfc00cc00fc00cc00,0xfc00cc00fc00cc,0xff00ff00fc00cc,0x303330003033300],[0xfcfcffccfcfcffcc,0x303333303003300,0x303333303030000,0xffff0000fff00000,0xccc0cc00ccc0cc00,0xc00cc000c00cc,0xfff0ff0000000000,0xf00ff00000000,0xfff0ff00fff00000,0xf00ff000f0000,0xff00ff00f0000000,0xff00ff00f00000,0xf0fff00,0xfffffffff0f0ff00,0xffccffccfccccccc,0xffccccccffcccccc,0xffffffffffcccccc,0xffffffffff000000,0xfafaffaafafaffaa,0x5050550050505500,0x3030330030303300,0xf0f0ff00,0x3030000000300000,0x5f5f55555f0f5500,0x5555555555005500,0xffffffff0f0f0000,0xa0a0a0aaa0a0a0aa,0xeeeecceeeeeeccee,0xffffffffaaaa00aa,0xeeeeffeeeeeeffee,0x2222332222223322,0xffffffffaaaaffaa,0xaaaaffaa,0xa0a0f0f0a0a0f0a0,0xa0a0f0f0a0a0f0a,0xa0affff0a0aff0a,0xeeee0000ffee0000,0xdddd0000ffdd0000,0xa0a0a0a0a0a0aaaa,0xeeee0000eeee,0xddccddccddccddcc,0x88aa88aa88aa88aa,0x330000003300,0xaaaa8888aaaa8888,0xf0f0c0c0f0f0c0c0,0xff00cc00ff00cc00,0xffeeff00ffeeff00,0xffffeeeeffffeeee,0xfefefefefefefefe,0x1111000011110000,0xff11ff00ff11ff00,0xffeeeeeeffeeeeee,0xeeeeee00eeeeee,0x3333330033333300,0xeeeeee00eeeeee00,0x1111110011111100,0xccffccccccffcccc,0xff22ff22ff22ff22,0xff220000ff22,0xffddff00ffddff00,0xdd00dd00,0xffffffffffff2222,0xdddddd00dddddd00,0x2222222222222222],[0x2222ff222222ff22,0xec00ec00ec00ec,0xffa0ffa0ffa0ffa0,0xffa00000ffa0,0xdfdfccccdfdfcccc,0xff5fff00ff5fff00,0xffffffff5f5f0000,0xff00ff00a000a0,0xffffffccffffffcc,0xff00cc00ff00cc,0xffffffffffffff00,0xffffff00,0xccccffccccccffcc,0xffffffff0000ff00,0xff00ff00ff0000,0xdcdcdcdcdcdcdcdc,0xdc00dc00dc00dc,0xefefccccefefcccc,0xffafff00ffafff00,0xffffffffafaf0000,0xffffffff50505050,0xff00ff00500050,0xffff0000aaaa,0x55ff000055ff0000,0xffffffffaa00aa00,0x55aa55aa55aa55aa,0xa0f0a0f0a0f0a0f0,0xaa00ff00aa00ff00,0x55004400550044,0xff33ff00ff33ff00,0xcc00ff00cc00ff00,0xaaffaa00aaffaa,0xaaaaaa00aaaaaa00,0xf0f0f000f0f0f000,0xf0f0fff0f0f0fff0,0xf0f000f0f0f000f0,0xffffffaaffffffaa,0xf0a0f0a0f0a0f0a,0x55000000550000,0xccddccccccddcccc,0xffffffff00550000,0x55005500550000,0xff00ff00ffffff00,0xff00ff000000ff00,0xffffcceeffffccee,0xffddccccffddcccc,0xffffffffff550000,0xffffffffffff00aa,0xddccccccddcccccc,0xffffffff55000000,0xffff5500ffff5500,0xaaff0000aaff0000,0xffffffff55005500,0xee00cc00ee00cc00,0x1100330011003300,0xcc88cc00cc88cc00,0x4400cc004400cc,0xffaaff0000000000,0x5500ff00000000,0xf5f0fff0f5f0fff0,0xff00ff00aa000000,0x5500ff00,0x5555aaaa5555aaaa,0xf0f0a0a0f0f0a0a0],[0xf0faaaa0f0faaaa,0xffccffeeffccffee,0xffffffffff00ffaa,0x8888cccc8888cccc,0xaaaaffff00000000,0xff00ff00ff55ff00,0xff00ff00ffaaffaa,0xffffffffffaaaaaa,0xffffff00aaaaaa,0xffffff00aaaaaa00,0x55555500,0xff00,0xffffffff00ff0000,0xaaaaaaaa00aa00aa,0xaaaaaaaaaaaa0000,0xf0f0f0f0f0f00000,0xff00ff00ff000000,0xffffff00ffaaff00,0xffffffffffffaaaa,0x55550000,0xfffffffffafafafa,0x3300330011001100,0xffffccccffffeeee,0xff000000ffaa,0xffffff00ff55ff00,0xffffff0055555500,0xaaaaaaaa,0xff00aaaaffaa,0xff30ff30ff30ff30,0xffcfff00ffcfff00,0xffdd0000ffdd0000,0xffcf0000ffcf0000,0xffcc0000ffcc0000,0x33000000330000,0xffffffffffcc0000,0xf0f0f0c0f0f0f0c0,0x5555554455555544,0xbbaa0000bbaa0000,0xffffffff33000000,0x5555110055551100,0xaaaabbaaaaaabbaa,0xffffffff00003300,0xccff0000,0xf5f5f4f4f5f5f4f4,0xff55ff44ff55ff44,0xccfcccfcccfcccfc,0xffaaeeaaffaaeeaa,0x5511550055115500,0xeeaaffaaeeaaffaa,0xfff00000fff0000,0xffcfccccffcfcccc,0xffffffffff0f0000,0xffffffff00f000f0,0xcfccffcccfccffcc,0xffffffff0f00ff00,0xcccccc00cccccc,0xffffff00000000,0xffff0000ff000000,0xff0000,0xff00ff00fff0fff0,0xffffff00ff0fff00,0xf0f0f0f0,0xccccccccffcccccc,0xffff0000ffff00],[0xddddddccddddddcc,0xf5f5f5f0f5f5f5f0,0xffffffff55555500,0x5555555555555500,0x5050005050500050,0xaaaaaaaaaaaaffaa,0xccccccccccccffcc,0x4455444444554444,0x5555555500550000,0xffff0000ff550000,0xffff0000ff0f0000,0xffffccccffcccccc,0xf0f0f0f0f0f0f000,0xaaaa0000ffaa0000,0x3333000000330000,0x5555000055555500,0xf5f5f5f5f5f5f0f0,0xff55ff55ff55ff00,0xffaaffaaffaaaaaa,0x5500550055555500,0xffaaffaaaaaaffaa,0xff000000ff0000,0xdd00dd00dd00dd00,0xffff2222ffff2222,0xdddd0000dddd0000,0x5f005f005f005f00,0xffffa0a0ffffa0a0,0xaf00af00af00af00,0xffff5050ffff5050,0xffffaa00ffffaa00,0x3333000033330000,0xffff0000,0xffff00aaffff00aa,0xf5f0f5f0f5f0f5f0,0x5500000055000000,0x550000005500,0x3333222233332222,0xf0f0a0a0f0f0a0a,0xff00aa00ff00aa00,0xff00aa00ff00aa,0xffffaaaa,0xcccceeeecccceeee,0xff00ffaaff00ffaa,0xff005500ff005500,0xffffffff0000aaaa,0xff00ff0055005500,0xffff0000ffffaaaa,0xffff000055550000,0xcf00cf00cf00cf00,0xffff3030ffff3030,0xcfcf0000cfcf0000,0x22002200220022,0x30003000300030,0x3300000033000000,0xccff0000ccff0000,0xbbbbaaaabbbbaaaa,0xfcccfcccfcccfccc,0xfffff000fffff000,0xfffffffff000f000,0xffff00f0ffff00f0,0xccccfcfcccccfcfc,0xff00fff0ff00fff0,0xff000f00ff000f00,0xffffffff0000f0f0],[0xff00ff000f000f00,0xffff0000fffff0f0,0xffff00000f0f0000,0xffaaaaaaffaaaaaa,0xff000000,0xaaffaaaaaaffaaaa,0xaa00aa,0xf000f0,0xffff000000ff0000,0xaaaaaaaaffffaaaa]]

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

def s2_T : Nat := 10272304543006887566
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 4369 65535 s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_d_3 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxHeartbeats 0 in
theorem s2_n_3 : 1 = s2_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 4369 65535 s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_d_2 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxHeartbeats 0 in
theorem s3_n_2 : 1 = s3_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 1880844493789993498
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (51,3,[0,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(51,3,[0,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 31 3 5 1057 32767 s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_d_3 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxHeartbeats 0 in
theorem s4_n_3 : 1 = s4_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 4485090715960753726
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (85,3,[1,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(85,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 7 5 3 4681 32767 s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_d_3 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 12316407014408104684
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 127 9 7 72624976668147841 (ofL [1152921504606846975,7]) s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 9851774511022115000
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(61680,3,[3,1,0],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 6 10 1127000493261825 1152921504606846975 s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 1 0 0 0x0) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxHeartbeats 0 in
theorem s7_n_3 : 1 = s7_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 646276407923050744
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(43690,3,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1127000493261825 1152921504606846975 s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 1 0 0 0x0) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxHeartbeats 0 in
theorem s8_n_3 : 1 = s8_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 12320910682756000508
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(13107,3,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 10 6 18300341342965825 1152921504606846975 s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 1 0 0 0x0) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 3381691970726276846
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(61680,3,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 10 6 18300341342965825 1152921504606846975 s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 1 0 0 0x0) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxHeartbeats 0 in
theorem s10_n_3 : 1 = s10_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 9867537350239750384
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(43690,3,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1127000493261825 1152921504606846975 s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 1 0 0 0x0) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxHeartbeats 0 in
theorem s11_n_3 : 1 = s11_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 16933230029544811262
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,9,11,13,14,15],[0,8,10,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 15 12 4 18764998447377 281474976710655 s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 6 0 0 0x0) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxHeartbeats 0 in
theorem s12_n_4 : 1 = s12_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 274160810678158286
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1285,3,[1,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(1285,3,[1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 511 7 9 18049651735527937 (ofL [1152921504606846975,7]) s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 8 0 0 0x0) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxHeartbeats 0 in
theorem s13_n_4 : 1 = s13_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 4534631067787607790
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (20560,3,[1,3],false) := mkSlice (w := 4) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(20560,3,[1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 31 11 5 1162219258676257 36028797018963967 s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 7 0 0 0x0) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4 : 1 = s14_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 1152376138517843966
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (4369,3,[2,3],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(4369,3,[2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 31 11 5 1162219258676257 36028797018963967 s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 13 0 0 0x0) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxHeartbeats 0 in
theorem s15_n_4 : 1 = s15_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9871478060044159230
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(3855,4,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,5,6,7,11,15],[0,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 127 9 7 72624976668147841 (ofL [1152921504606846975,7]) s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 6 0 0 0x0) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4 : 1 = s16_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 16932667071001324284
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(13107,3,[0,2,3],false),(3855,3,[0,1,3],false),(21845,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,4,5,6,7,9,11,13,14,15],[0,1,8,10,12])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 3 3 31 11 5 1162219258676257 36028797018963967 s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_d_2 : List (List Nat) := rdLv WT 10 2 0x806010c05004043
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 3 2 1 0 0 0 0x0) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
set_option maxHeartbeats 0 in
theorem s17_n_2 : 2 = s17_d_2.length := by decide +kernel
def s17_d_3 : List (List Nat) := rdLv WT 10 8 0xc0201800400c020040c400c0500400400c020040b4008010100a4024020040440080101008401c02004044
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (rdH 3 2 1 4 0 0 0xf75) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxHeartbeats 0 in
theorem s17_n_3 : 8 = s17_d_3.length := by decide +kernel
def s17_d_4 : List (List Nat) := rdLv WT 10 6 0x3008010000a502403008010014030080100008501c03008010014030340200400500c02004044
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 8) (nx := s17_x_3) (rdH 3 2 3 19 0 0 0x3e359ae7ad6638d553) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxHeartbeats 0 in
theorem s17_n_4 : 6 = s17_d_4.length := by decide +kernel
def s17_d_5 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 6) (nx := s17_x_4) (rdH 3 2 3 26 0 0 0x4ad23591a0026) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxHeartbeats 0 in
theorem s17_n_5 : 1 = s17_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 1925318218725464760
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (255,3,[0,2,1],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (8738,3,[2,3],false) := mkSlice (w := 1) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (13056,3,[0,2],false) := mkSlice (w := 8) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(61680,3,[3,1,0],true),(255,3,[0,2,1],false),(8738,3,[2,3],false),(13056,3,[0,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 511 7 9 18049651735527937 (ofL [1152921504606846975,7]) s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_d_3 : List (List Nat) := rdLv WT 10 2 0x80f0441040080f0000e4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 4 2 1 1 0 0 0x13) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
set_option maxHeartbeats 0 in
theorem s18_n_3 : 2 = s18_d_3.length := by decide +kernel
def s18_d_4 : List (List Nat) := rdLv WT 10 10 0xc0201800400c0200400059403008010001550080100010039414008010001050080f00010400c02004000394030080f0010030081300100300813000125
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (rdH 4 2 1 30 0 0 0x7b2e6b9bae6ab26b9ed64d6da7b) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxHeartbeats 0 in
theorem s18_n_4 : 10 = s18_d_4.length := by decide +kernel
def s18_d_5 : List (List Nat) := rdLv WT 10 9 0x3008010000a500c02068010014030080100019500c0d0080100140200400061002004000410030080100010500c020040005d40300801000125
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 10) (nx := s18_x_4) (rdH 4 2 4 222 0 0 0xd833658c07632986d830036b3358da6304c6d6986260d8398c00002603613d800134ac333735b6b09b604d0d60cd66c130d6d8c098c2634d6dac04cc) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
set_option maxHeartbeats 0 in
theorem s18_n_5 : 9 = s18_d_5.length := by decide +kernel
def s18_d_6 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 9) (nx := s18_x_5) (rdH 4 2 4 26 0 0 0x226c94dd94913) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
set_option maxHeartbeats 0 in
theorem s18_n_6 : 1 = s18_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 40531907029499790
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1145324612,3,[4,2,3],true) := mkSlice (w := 2) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (572662306,3,[4,2,3],true) := mkSlice (w := 1) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (286331153,4,[3,2,4],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (84215045,4,[1,3,4],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (255,4,[0,1,2],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(1145324612,3,[4,2,3],true),(572662306,3,[4,2,3],true),(2694881440,3,[1,3,4],false),(3233857728,3,[0,3,4],false),(286331153,4,[3,2,4],false),(84215045,4,[1,3,4],false),(50529027,4,[0,3,4],false),(255,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,7,8,9,10,11,12,13,14,15,16,17,18,19,23],[0,4,5,6,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 8 8 32767 17 15 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_d_6 : List (List Nat) := rdLv WT 10 12 0x841c00c02004006070030040008141c024030040050700900c0200400607c1c00c02004006070030080007941c01c030080050700700c020040060741c00c02004006070030080106141c06c030080150701b00c02004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (rdH 8 3 1 470 0 0 0x26076262b4c336cb0cb0c000007600acec01580eeb0761b0076130769b69d63b4c3b1300666c982b04c303b0cdb03118d80dd830000076008cec3302c077183b0d8076018761e66c31d8b0d83b03461f60d80dd80607615a60b761623131600000ec0119d8560180ee30761300ec0b0ecbac9963b02b4c160ec2d187d8260b) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
set_option maxHeartbeats 0 in
theorem s19_n_6 : 12 = s19_d_6.length := by decide +kernel
def s19_d_7 : List (List Nat) := rdLv WT 10 1 0x1c00c02004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 12) (nx := s19_x_6) (rdH 8 3 4 46 0 0 0xeeb5db5abb8d7694671f71aed28ac23) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_x_7 := toC16 s19_d_7
set_option maxHeartbeats 0 in
theorem s19_n_7 : 1 = s19_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def stop_T : Nat := 6872436953579389166
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,1,9),(4,4,20),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (572662306,3,[2,3,4],true) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1229782938247303441,4,[4,5,2,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (9838263505978427528,4,[2,4,3,5],true) := mkSlice (w := 3) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (12249977906276641280,4,[1,5,4,2],false) := mkSlice (w := 9) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (5519032976645,4,[1,5,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1431655765,4,[4,1,2,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (12297829379609722880,4,[2,4,3,1],true) := mkSlice (w := 33) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (217020518514230019,4,[4,0,5,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (13889313184910721216,4,[0,4,3,5],true) := mkSlice (w := 6) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (14699973487531969536,4,[5,4,0,2],false) := mkSlice (w := 10) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689348813882916864,4,[0,2,3,4],true) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3435973836,4,[0,2,3,4],true) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (17294086455919964160,4,[1,5,4,0],false) := mkSlice (w := 12) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (252645135,4,[4,0,1,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (17361641477096079360,4,[0,4,3,1],true) := mkSlice (w := 36) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (18374966855136706560,4,[1,4,0,2],false) := mkSlice (w := 40) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (5787213827046133840,5,[4,1,5,3],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3472328296227680304,5,[5,4,3,0],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14355442858917939,5,[5,0,2,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3689292520605548544,5,[3,5,0,2],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (67555025218437360,5,[1,5,0,4],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (264913582878960,5,[1,5,0,3],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (4042322160,5,[1,4,3,0],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (71776119077928960,5,[1,5,0,2],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (16711935,5,[1,0,2,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4294901760,5,[1,3,0,2],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (361700864190383365,6,[4,1,5,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (858993459,7,[4,3,0,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (17361641481138401520,8,[1,5,3,4,0],false) := mkSlice (w := 4) stop_B s19_B s19_L (by decide +kernel)
def stop_Z : List SliceD := [(572662306,3,[2,3,4],true),(1229782938247303441,4,[4,5,2,3],false),(9838263505978427528,4,[2,4,3,5],true),(12249977906276641280,4,[1,5,4,2],false),(5519032976645,4,[1,5,3],false),(1431655765,4,[4,1,2,3],false),(12297829379609722880,4,[2,4,3,1],true),(217020518514230019,4,[4,0,5,3],false),(13889313184910721216,4,[0,4,3,5],true),(14699973487531969536,4,[5,4,0,2],false),(3689348813882916864,4,[0,2,3,4],true),(3435973836,4,[0,2,3,4],true),(17294086455919964160,4,[1,5,4,0],false),(252645135,4,[4,0,1,3],false),(17361641477096079360,4,[0,4,3,1],true),(18374966855136706560,4,[1,4,0,2],false),(5787213827046133840,5,[4,1,5,3],false),(3472328296227680304,5,[5,4,3,0],false),(14355442858917939,5,[5,0,2,4],false),(3689292520605548544,5,[3,5,0,2],false),(67555025218437360,5,[1,5,0,4],false),(264913582878960,5,[1,5,0,3],false),(4042322160,5,[1,4,3,0],false),(71776119077928960,5,[1,5,0,2],false),(16711935,5,[1,0,2,4],false),(4294901760,5,[1,3,0,2],false),(361700864190383365,6,[4,1,5,3],false),(858993459,7,[4,3,0,2],false),(17361641481138401520,8,[1,5,3,4,0],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(2,2,3)]),(3,[]),(3,[(0,0,1)]),(4,[]),(5,[]),(6,[]),(6,[(2,2,3)]),(7,[]),(7,[(1,1,2)]),(8,[]),(8,[(2,2,3)]),(9,[]),(9,[(0,2,3)]),(10,[]),(11,[]),(12,[]),(13,[]),(13,[(1,1,2)]),(14,[]),(14,[(2,2,3)]),(15,[]),(15,[(0,2,3)]),(16,[]),(16,[(1,0,3)]),(16,[(2,1,0)]),(16,[(2,2,0)]),(16,[(2,3,0)]),(17,[]),(17,[(1,0,1)]),(17,[(1,0,2)]),(17,[(1,0,3)]),(17,[(1,1,2)]),(17,[(2,2,1)]),(18,[]),(18,[(0,2,3)]),(18,[(0,2,3),(1,0,1)]),(18,[(0,2,3),(1,0,4)]),(18,[(0,2,3),(2,0,4)]),(18,[(1,0,1)]),(18,[(1,0,1),(0,2,3)]),(18,[(2,0,1),(0,2,3)]),(18,[(2,2,3)]),(18,[(2,3,2)]),(19,[]),(19,[(1,0,1)]),(19,[(1,0,2)]),(19,[(1,0,3)]),(19,[(1,1,2)]),(19,[(1,1,3)]),(19,[(2,0,2)]),(19,[(2,0,3)]),(19,[(2,1,0)]),(19,[(2,1,3)]),(20,[]),(20,[(1,0,1)]),(20,[(1,0,2)]),(20,[(1,0,3)]),(20,[(1,1,2)]),(20,[(1,1,3)]),(20,[(2,0,3)]),(20,[(2,1,2)]),(20,[(2,1,3)]),(21,[]),(21,[(1,0,2)]),(21,[(1,1,2)]),(21,[(1,2,3)]),(22,[]),(22,[(1,0,1)]),(22,[(1,0,2)]),(22,[(1,0,3)]),(22,[(1,1,2)]),(22,[(2,2,1)]),(23,[]),(23,[(1,0,1)]),(23,[(1,0,2)]),(23,[(1,0,3)]),(23,[(1,1,2)]),(23,[(1,1,3)]),(23,[(2,0,2)]),(23,[(2,0,3)]),(23,[(2,1,2)]),(23,[(2,1,3)]),(24,[]),(24,[(0,2,3)]),(24,[(0,2,3),(1,0,1)]),(24,[(0,2,3),(1,0,4)]),(24,[(0,2,3),(2,0,4)]),(24,[(1,0,1)]),(24,[(1,0,1),(0,2,3)]),(24,[(2,0,1),(0,2,3)]),(24,[(2,2,3)]),(24,[(2,3,2)]),(25,[]),(25,[(1,0,1)]),(25,[(1,0,2)]),(25,[(1,0,3)]),(25,[(1,1,2)]),(25,[(1,1,3)]),(25,[(2,0,3)]),(25,[(2,1,2)]),(25,[(2,1,3)]),(26,[]),(26,[(0,1,2)]),(26,[(0,1,2),(1,1,2)]),(26,[(0,1,3)]),(26,[(0,2,3)]),(26,[(1,1,2)]),(26,[(1,1,3)]),(26,[(1,1,3),(2,3,0)]),(26,[(1,2,3)]),(26,[(1,2,3),(2,3,0)]),(26,[(2,1,2)]),(26,[(2,1,3)]),(26,[(2,2,1)]),(26,[(2,2,3)]),(26,[(2,3,0)]),(26,[(2,3,0),(1,1,3)]),(26,[(2,3,0),(1,2,3)]),(26,[(2,3,0),(2,3,1)]),(26,[(2,3,0),(2,3,2)]),(26,[(2,3,1)]),(26,[(2,3,1),(2,3,0)]),(26,[(2,3,2)]),(26,[(2,3,2),(2,3,0)]),(27,[]),(27,[(0,0,1)]),(27,[(0,0,1),(0,0,3)]),(27,[(0,0,2)]),(27,[(0,0,2),(1,1,2)]),(27,[(0,0,2),(2,2,1)]),(27,[(0,0,3)]),(27,[(0,0,3),(0,0,1)]),(27,[(0,0,3),(1,1,2)]),(27,[(0,0,3),(1,1,4)]),(27,[(0,0,3),(2,0,2)]),(27,[(0,0,3),(2,1,2)]),(27,[(0,0,3),(2,1,4)]),(27,[(0,0,3),(2,2,1)]),(27,[(0,0,3),(2,4,1)]),(27,[(0,1,2)]),(27,[(0,1,3)]),(27,[(0,2,3)]),(27,[(0,2,3),(1,1,2)]),(27,[(1,0,1)]),(27,[(1,0,2)]),(27,[(1,1,2)]),(27,[(1,1,2),(0,0,2)]),(27,[(1,1,2),(0,0,3)]),(27,[(1,1,2),(0,2,3)]),(27,[(1,1,2),(2,0,3)]),(27,[(1,1,2),(2,1,0)]),(27,[(1,1,3)]),(27,[(2,0,1)]),(27,[(2,0,1),(0,0,3)]),(27,[(2,0,1),(2,0,3)]),(27,[(2,0,2)]),(27,[(2,0,2),(0,0,3)]),(27,[(2,0,2),(2,2,1)]),(27,[(2,0,3)]),(27,[(2,0,3),(0,0,1)]),(27,[(2,0,3),(0,0,2)]),(27,[(2,0,3),(0,1,2)]),(27,[(2,0,3),(1,1,2)]),(27,[(2,0,3),(2,0,2)]),(27,[(2,0,3),(2,1,2)]),(27,[(2,0,3),(2,2,1)]),(27,[(2,1,0)]),(27,[(2,1,0),(0,0,3)]),(27,[(2,1,0),(1,1,2)]),(27,[(2,1,0),(1,1,3)]),(27,[(2,1,2)]),(27,[(2,1,2),(0,0,3)]),(27,[(2,1,2),(1,0,1)]),(27,[(2,2,0)]),(27,[(2,2,1)]),(27,[(2,2,1),(0,0,2)]),(27,[(2,2,1),(0,0,3)]),(27,[(2,2,1),(0,2,3)]),(27,[(2,2,1),(2,0,2)]),(27,[(2,2,1),(2,0,3)]),(27,[(2,2,1),(2,3,2)]),(27,[(2,3,0)]),(27,[(2,3,0),(0,0,1)]),(27,[(2,3,1)]),(27,[(2,3,2)]),(27,[(2,3,2),(2,2,1)]),(28,[]),(28,[(1,0,2)]),(28,[(1,0,2),(1,1,3)]),(28,[(1,0,3)]),(28,[(1,0,3),(1,1,2)]),(28,[(1,0,3),(2,5,1)]),(28,[(1,0,3),(2,5,2)]),(28,[(1,0,4)]),(28,[(1,0,4),(1,2,3)]),(28,[(1,1,2)]),(28,[(1,1,3)]),(28,[(1,1,3),(2,5,0)]),(28,[(1,1,3),(2,5,2)]),(28,[(1,1,4)]),(28,[(1,2,3)]),(28,[(1,2,3),(1,0,1)]),(28,[(1,2,3),(1,1,4)]),(28,[(1,2,3),(2,5,0)]),(28,[(1,2,3),(2,5,1)]),(28,[(1,2,4)]),(28,[(1,3,4)]),(28,[(2,2,3)]),(28,[(2,2,3),(1,0,1)]),(28,[(2,2,3),(1,0,4)]),(28,[(2,2,3),(1,1,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,5,6,7,17,18,19,20,22,24,25,26,27,28,30,32,33,34,35,36,37,38,39,42,43,46,47,48,49,50,51,52,54,56,57,58,59,60,62],[0,4,8,9,10,11,12,13,14,15,16,21,23,29,31,40,41,44,45,53,55,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 214 214 8388607 41 23 (ofL [70368752566273,36028801313931776,2199023517696,1125900041060368,576460821022908416,35184376283136,18014400656965888,1099511758848,562950020530184,288230410511454208,17592188141568,9007200328482944,549755879424,281475010265092,144115205255727104,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8796093022207]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_d_3 : List (List Nat) := rdLv WT 10 8 0xac280a82940b42a08c2240ac2c08c2240ac280a827409428004294094280042740980108c2240942408c224
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 214 8 1 0 0 0 0x0) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3 : 8 = stop_d_3.length := by decide +kernel
def stop_d_4_0 : List (List Nat) := rdLv WT 10 48 0xb4280a80008942b0a00011c2250ac2c0a00008942b0a02a1042250ac280a82308942b110280a80051182800400115425110280040050941c11001001425070010004350a001000420894260a001000225094240a0000894250a0011042250942800423089426070030042350941c0dc0108d425070030902350ac280a8400894250a0011002250ac1c0082a0fd42b070020a83e50ac280a83d089425070020043f50941c008010f94250a0010f42250ac280a83c0894250a0010f02250ac030a03b0c942b00c280a8325094030a0010c942b0a02a048225094280041208942b00c280ec2f50ac030a02a0bd42500c280042f50ac280e8000894390a0010002250e01c00c0108d431070370042350c41c00c2408d42b0d8280040050ac350a0000d143100c280043250c03300c020c9430070020c82e50c4030a0010bd430070020bc2e5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 8) (nx := stop_x_3) (rdH 214 8 3 19 0 0 0x6f7aa9333c74f1d52bb05b) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := rdLv WT 10 48 0xac6f0002308942b1bc440a00051b8241102800146e0900016c2251b8240002308942b0906d1b02250ac240005508946b090280002250ac6a09044001469070030006850ac1c1106700141c008660006551901c1100100141c00c63000625184370a00100145a09060000225168440a00100141c0dc0017c5e515c241102800145a0902800022515c28004000a545d0a00100022515c281700008945a0040016c22515c240005b0894570a00100027516801000230894570900008c22515c59004230894580a00100022515c281580008942d004001542250ac540a00114941c00c2814c525070371440014142d070030ec2350ac1c0dc3b08d42b0700313c235070021380013542b0a04c00022512c2800400089449128030a00050ac1c1102a00142b0702a0004350b41c00c2a08d42b070370a82350ac1c00c2c08d449120030a0005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 8) (nx := stop_x_3) (rdH 214 8 3 4 8 0 0xa195bdef) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := rdLv WT 10 46 0x70030a08e23142b234280048c522c281fc0008942b0a08a0002250ac281fc000a542b1647f08c225224281fc0008942b0a0880002250ac281fc0009d42d21c0016c2250b4870002308942d1102821c0050b4012188508942d210280002250b4831100100141c00c820008150b46f2000008942d1fc0016c2250b47f0002308942d110281fc0050ac281f47b1f947c0a0011ec7e50ac030a07d1ed47c00c280047b51247a0a0001954491e4370a00050ac1c19c0010d42b1e0370a000507037000771d941c0dc750007450b42819c0008942b19c0016c2250ac670002308942b1102819c0050ac2819c001cd42b0703719c725190440a00100146407001000435190240a0000894640040016c22519001000230894640a0010007351901c0dc011c941c00c710007050b46f0a00008942b1bc0016c225
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 8) (nx := stop_x_3) (rdH 214 8 3 2 8 0 0x171acb) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1 ++ stop_d_4_2)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) stop_l_4_2)
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 142 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := rdLv WT 10 48 0xa829c030a00100183129c030a0010018310700329801001831150030a001001831070030a0a500182b070a40040028d82b0a001000222898a10ac280040008982b280350a00100182b07035008000d182b280280003408982b070280040027d8312781c00c0200183107c1c00c0026983107c1c00c2800189d07002000085070030088f2700060c41c00c280000860c490070030080060c41c0a08f0000860c41c00c011009a60c41c00c280044060c41f070030084060c41c00c020049b60c41c00c010f49a60c41c00c280043d60c41c00c020f49960c41f070030083d60c41c00c020f40860c41c00c0200498625c2b0700223c946070030088f2509662541c00c0223c9460c41c00c280043c60c41f070030083c60c41c00c020043260c01c00c022483260ac3300c0223c3260ac1c0088f0c82e6070030088f2443260ac1c00c0223c9360c41c00c280041260c41f070030081260c41c00c020042f60c01c00c022482f60ac1c0088f0bc2e6070030088f2442f60ac9000c0223c2f6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 142) (nx := stop_x_4) (rdH 214 8 8 47 0 0 0x4b6aec99a0bc17ad357694bb376cc64c09602c2580b29600c99c6300bb5708c13a03e05d228c2183d80f401c8a3) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := rdLv WT 10 48 0xac1c00c020ec3262b41c00c022b83262b41c00c02004b562b43300c020043262b41c008010c82e60ac1c00c020a83260941c00c020043260ac1c0dc7f0001260ac030a001000b4615c1c0dc010001260ac030a001000b362c81c00c020ec1260ac1c00c280ec1260ac1c00c280a81260ac1c00c020a82360ac1c0082a0482260acb1070020a81260941c00801048226094b1070020041260941c00c280041260941c00c020042360ac030a07f0002f61241c008000bc2e61241c00c022c000615c030a0010002f60ac1c00c020ec2f62b4af00c020042f62b41c00c022b82f62b41c008010bc2e60ac1c00c020a82f60941c00c020042f60ac1c00c280e80060ac1c0083a0002260e41c008010002260e41c00c280040062b01c00c280ec0062b01c00c282ac0062b01c00c022ac3d60c41c00caa004006070030a001000a960e01c00c280040060c41c0a0010007e60c41c0dc280040060c41c00c240a00060c41c00c280044160c41c00c280042360700300801000a960c41c00c28000996
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 142) (nx := stop_x_4) (rdH 214 8 8 48 7 0 0x85b03e26c0ba8c304604c3b8870861ec1bd0fe8030f604c339c30a601c7985338685b13601d42fa15d26613c2383f04ea80f) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := rdLv WT 10 48 0x9428004000d02262f0030a0c00040060941c00cbf0040060941c06c02004be6094030a001000bd6094bc00c280040060941b0a0010002260acbb00c280040060ac3506c280040060ac1c0082a1002260acb1070020a84060ac1c00c020a89b60ac1c00c2a1009a60ac1c00c280a84060941c00801100226094b1070020044060941c00c011009a60941c00c280044060941c00c020049b60ac1c0082a0f42260acb1070020a83d60ac1c00c280a83d62e81c00c020a83d60ac1c0082a0f4b960ac1c2e0020a83d60ac1c00c020a89860ac1c00c2a0f49a60941c008010f4226094b1070020043d60941c00c010f49a60941c00c280043d60941c008010f4b960941c2e0020043d60941c00c020049860941c00c022dc3d62c81c00c020ec3c60ac1c00c280ec3c60ac1c00c280a83c60ac1c0082a0f02260acb1070020a83c60941c008010f0226094b1070020043c60941c00c280043c60ac030a07f0c80061243300c020c80061241c008320002e61241c00c022d800615c030a0010c8006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 142) (nx := stop_x_4) (rdH 214 8 8 34 20 0 0x13d89982f1de35c6fa39c5f8c7467aa2dd513e2bc4ba29d11e70c0f8531e605c299c3) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := rdLv WT 10 48 0xacbc00c28354006124bc00c282480060ac4800c280040060acd42f0280040062f0d300c28004006348bc00c280040060acd100c280040060acd000c280040060acbc00ccf0040060acbc00c283380060acbc00c283340060acbc00c28004cc60acbc00c2831c0060acbc00c280a800632cbc00c28004006328bc00c280040060acbc00cc90040060acbc00c28004c860ac2831c000884560ac280a80008942b0a02a0040008982b0a02a0002211582b06c280a80008982b0a001000c60898c50ac460a0010018c50a0010002211582b1181b0a0010018490a001000221158490ac2800034089828300010003408982b0a001000223118250ac2800400089825070010009a0898252c41c00400269825008010002230d82507003008013098250a0010002250941c0a001000226094b107028004006070030a0010004260981c00c280040060941c0a0010007e60941c0dc280040060941c00c240a00060941c00c280044160941c00c28004236094020a0010002260941c00cc1004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 142) (nx := stop_x_4) (rdH 214 8 8 62 30 0 0x1874c6a6b5b64cd5d95545b629e53c9335764cd5d89b93f12f24e23e45c87a54c1ce2dd2a41c4cc7fa3dd11eaa19c5387f) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := rdLv WT 10 48 0xba070033800026982b070030a0e000182b070b80a04c00182b070b813000269849070020004d512c1c2e0010009a612c1c2e0280040060ac1c0084c0002260ac1c00c2813000612c1c0080100022612c1c00c2800400637c1c00cb70009a637c1c00c282dc00637c1c00c280040060ac1c00cdc3780063741c00cdc00400636c1c00c280ec0060acda00c280040060acd900c283580060acd900c283540060ac4a00c280040061241c128030080060acd436428004006364d300c28004006348d900c280040060acd800c280040060ac1c00c020a8c260ac1c00cc10a80060ac1c00cbf0a80061241c120030080060ac020a800088c360ac020a02a0002260ac1c06c020a8be61181c008010004560ac1c0a8002682260acb10702a0009a60ac1c0a02a0002260acb1070280a80060b41c00c280a80060ac1c0a02a0007e60ac1c0dc280a80060ac1c00c280004760ac1c00c2c0a00060ac1c00c280a84160ac1c00c280a82360ac030a02a000bd60acd700c280040060acbc00c28358006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 142) (nx := stop_x_4) (rdH 214 8 8 46 49 0 0x71c60c0590e66fce3a6fd5864ecdba61d6d8af10e53ca58d39af1de33d25fccf865cbb96f31e59c4b95f5437adb) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := rdLv WT 10 48 0xad2781c00c020018af070030083b0018f607002000e552c81c00c3b0009a60ac033cc283d40062c81c00c280ec006070030a03b000e560b41c00c280ec0060ac1c0a03b0007e60ac1c0dc280ec006070030a03b000e460ac1c00c28000f460ac1c00c4f0a00060ac1c00c280ec4160ac1c00c280ec2360ac033cc280ec0060ac8d00c280ec0060ac1c3c801000f160ac1c0a001000f062b41c0a03b000e562c81c00c020ec4060ac1c00c020ec9b60ac1c00c3b1009a60ac1c00c280ec4063bc1c00c021fc3d6070b80087f000ee607003008003b8ed60ac1c2e002000ed62e81c00c0238800607003008013b0e160700700800384eb615c1c00c023a83d607003008003a4e86070b800801000e9615c1c2e002000e862541c00c022dc00625c1c00894000e760ac1c00c02250e662c81c00c020ec3d6070030083b0f4e560ac1c00c280ec3d6070030083b0f4e460ac1c00c020ec9862b41c01c02004e162b41c00c02384e362b41c00c02388e160ac1c00c3b0f49a62e81c00c28380006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 142) (nx := stop_x_4) (rdH 214 8 8 29 58 0 0x1d985806c1d81b07652c01d9bb6654e319e73be75c4faa1dd2d83b10622ed5c23) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := rdLv WT 10 48 0x22c030a001000fc60ad0d0a001000fc60ac030a05c000fc60ac030a0010010c60ac031640108cfc6224030a001000fc60ad0b0a001000fc60ac030a056000fc60ac030a0010010a60b41c00c280050960b4030040016cfc60b4030040008cfc60b4034202800400641c2d0a001000fc63fc2d0a001000226070070a0004150660b4070a0004142260acb1070280045260ac1c00c28148eb60ac1f070030a05260ac030a0011490460ac030a0011490360ac1c0a0011490260ac1c00c281490160ac28004000890063fc2b0a0010002260acfe1a8280040060acfe0a0003f42260b4370a001000fc60ac370040016cfc60ac370040008cfc60ac1c0dc003ac5060ac1c0dc003f45060b40309028000fc60ac3709028000fc60ac030900016cfc60ac030900008cfc60b40309002000fc60acb1070fb0040060ac1c00cfb000eb60ac1f070033ec0063e81c00c283e40063e81c00c023e43d60c41c00c283e4006070030083b2700060ac1c00c02000f460ac1c00cf80ec0060ac1c00cf70ec006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 142) (nx := stop_x_4) (rdH 214 8 8 26 61 0 0x276ced27710cf592b2d62565ac495ab0c9d92b58684ad6d94b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := rdLv WT 10 48 0x1241c448030080064442d070030006860ac1c3f8370006864441c0a0000210664442d0a0000202260700318c010005b6070030a08f18c0061682d0a0010002260dc7a0a091004006168600a0010002260acfe180280002260ac241800008945a070030906000181c00c0218c0044181c00c0223c63001897070600080039d8571102800400515c1c00c2843c00616828004000894570dc7a0a00100181c0dc280040017d8570902800022507003090280005f61681c00c240a000615c1c0dc240a000615c28004001042261741c00c2800400615c1c4342800400615c1c00c2817000615c280040016c2261681c00c010005b615c1c0dc010005b615c1c00c240005b615c590a00100022615c280040008c2261681c00c0100023615c1c0dc0100023615c1c00c2400023615c1c00c590042361601c00c2800400615c1c42c2800400615c1c00c2815800615d0e00c28004006070030080017c5e607037008010005f615c1c0dc020005e61681c00c2400800615c1c00c283a8006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 142) (nx := stop_x_4) (rdH 214 8 8 90 65 0 0x298333160cc29acb4518ab3276a1d6192b586a1c04ad14622d59a7f095a6f5865664ed33a4745e8159ab0d33895a3f44e858692b56695c95a4f5291d1faa1f45e89d0fab342e4ad07aaa4e1adb) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := rdLv WT 10 48 0x1b81c0dc240a00061b81c00c240005b61b81c00c240002360ac240a06d08942b070030906d1b186900c240a00008986900d1a09028001869070030a000465869070030900016d82b3f8240a00045182b09028000224018ff0ac240a00008982b3f86a0902800182b1a8240a00008982b3f8241100008982b3f8240a11808982b070fe0904400182b1a8030902800182b070fe0900010d82b00c240a00045d869070030a00045986907c1c00c28001869070030a000021869070030040016d81c01c02200003ad81c0dc021fc001dd82b00c284547f00181c00c02000771d982b07037008001d982d070031bc0200182d00c240080045182d070032080026982d070032080005d82b0703719c0026982b0703719c0005d82b0703719c00049849070020006552b41c008010006560ac1c0088f0006561901c0dc010009a61901c0dc010001761901c0dc010001260ac1c008670002261901c00801000226070031c4020011362b41c00c710080061a41c00c240009a61a41c00c24000176
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 142) (nx := stop_x_4) (rdH 214 8 8 53 83 0 0x12b53cb2565aef2df192b0336359ab2c348afc495819b1ac419c31369130a60ac399130a683989b0e614d5864ec2d853) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := rdLv WT 10 48 0x490a0010002249182b0dc014611d08982b070370051847582b0dd1a0a06700182b0dc280040048d82b0703719c001f98490ac28000fd08982814401000fd08982b0a001000224898640ac28004000898640a0010002251901c0a001000226190b1070280040061901c0a0010007e61901c00c240a00061901c00c010005b61901c00c0100023619028004003f42261907a00c28004006190370a00100022619037468280040061901c0dc010007e60ac6a0dc280040060ac370a0010011762b41c00c710a00060ac1c00c710005b60b41c00c6f0a00060ac1c00c6f0005b60ac1c00c6f0002360b403090280011460ac37090280011460ac030900016d1460ac030900008d1460ac03091210a00060ac1c00c240a12060ac6f0a00008942b1bc240a00008991f00c240a00008982b00c244784400182b00c244611d08982b0700309118475897090280002246d82b470240a00008991107003090002059110902800022395897070280011946d911070280011939586e09028000225
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 142) (nx := stop_x_4) (rdH 214 8 8 70 93 0 0x33561a4ed6193b586acc67ecdd97a14f92a24ed42db0f60ebfcb0d1504ac9d9bb2560332560cca1c430a6b0d338b9d6fa12b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := rdLv WT 10 48 0x2b0dc7a0a07500182b0dc7a0a0670018490dc7a0a09200182b1e8280040019582b4ac7a0a00100182b1e4370a00100192a0dc7a0a0010019290dc7a0a00100182b0dc7a0a0014a18371e828144010018640dc7a0a0010018640dc28004002698640703709028001864070370040016d864070370040008d82b0702819c0008982b2c41c0a06700182d070030a06700182b0702819c001f982b0700319c0016d82b0700319c0008d82b1e8030a06700182b0dc7a49c0100182b0dc7a0a0d600182b0dc7a0a0d50018371e8d30a0010018d20dc7a0a00100182b0dc7a4980100182b0dc7a0a0ae00182b0dc7a0a07f00182d070370a07f00182b070370a0001d982b070371fc0016d82b070371fc0008d82d0dc280040045182b0dc010005b45182b0dc010002345181c0dc010007449181c0dc010007439d82b0a0750002249182b0a0670002250ac2819c010002260ac2819c000892460ac370a0670002260ac280040049422641c2b20c2800400641c28004000892460ac830dc28004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 142) (nx := stop_x_4) (rdH 214 8 8 59 108 0 0x12b72e58675ee9d212b566a3c4eda7b3f66ecbd5796fe6eedbcb0c09588e19eb256a4ecb0d256545864ed5993b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := rdLv WT 10 48 0x2d0a0012182250b4280040049422641c2d20c280040060b4830a0010002260b53600c2800022641c2d110010002260b53500c4400400641c2d0a0014602260b4030051847422641c2d070440040060b41c00c014611d641c2d070010004360b48300c280040060b403468282080060b4030a0010012360b5340a0010002262c81c00c28208006070030a082000e56070030a0820013360ac1c00c820005b60b41c00c6f2000060b41c00c280007660b41c00c7f0005b60b41c00c7f0002360b4030040016d1460b4030040008d1460b4800040008942d0a07f0002250ac1c0a07d4c07e60ac280047b1f93264c42b0a0011ec7e60ac280047b4047e61f01c0a0014c07e60ac284bc011ec7e60ac1c00c281f53060ac030a0011ed3264c42b00c280047b60ac030a0011ed0161f01c00c280053060ac030a12f0047b60b41c0dc2819c0060ac370a0670009a60ac1c0dc670005b60ac1c0dc6700023641c1c0dc010008160ac371e8284b80060ac371e8284b40060ac371e8280052c6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 142) (nx := stop_x_4) (rdH 214 8 8 73 118 0 0xacc2f4df980acd7fe4ed9588acc033635bef3e77be4ed00acc9db0f543d6f3d6daf1d266b6ddfaedc99adfdb3b776dea0c2b3) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := rdLv WT 10 48 0xac1c00c025094065041c00c020054064fc1c00c281fc00622c1c00c281fc0060ac1c434281fc0060ac1c00c282280060ac1c00c591fc2362241c00c281fc0060ac1c42c281fc0060ac1c00c282200063bc1c00c281fc00622c030a0010011460ad0d0a0010011460ac030a05c0011460ac030a0010013e60ac031640108d146224030a0010011460ad0b0a0010011460ac030a0560011460ac030a0010013d62c81c00c280048c60acb1070280048c6070030a001230e76070030a0012313260ac030a0012313c60ac030a0012313b60ac1c0a0012313a62c81c00d390040060acb107139004006070034e401000e7641c800a0010002260ac6f200280002260ac281fc001042260ac281fc0016c2260ac590a07f0002260ac281fc0008c2260ac440a07f00142b00c440a13800193700c440a00100182b00c440051847581c00c282080041982d070032080016d82d070370a08700182d0700321c0016d82d0700321c0008d82d070030048621582d00c282080008982d0a087000225
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 142) (nx := stop_x_4) (rdH 214 8 8 66 130 0 0x9dc5f45788f0fce1c37266acd79ab35e62215993b586fbc95ab3495abe760f11defaff559a4ad559bd7095af75864ee35a13c1f81e5664ed87aa2b3) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1 ++ stop_d_5_2 ++ stop_d_5_3 ++ stop_d_5_4 ++ stop_d_5_5 ++ stop_d_5_6 ++ stop_d_5_7 ++ stop_d_5_8 ++ stop_d_5_9 ++ stop_d_5_10 ++ stop_d_5_11 ++ stop_d_5_12)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) stop_l_5_2) stop_l_5_3) stop_l_5_4) stop_l_5_5) stop_l_5_6) stop_l_5_7) stop_l_5_8) stop_l_5_9) stop_l_5_10) stop_l_5_11) stop_l_5_12)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 624 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := rdLv WT 10 48 0x2b0702823c00020a370c41c0088f00008615c1c00c022940060ac1c00c011009a28dc2b070030a001100a370c41c00c020044060ac1c2800300440269c2b070a000c280044073e81c00c0223c010f5c2b070030088f0054a70ac1c00c010f49a28dc3107003008010f582b070a000c010f49a70ac1c280030083d0d1c2b070a000c020054970ac1c00c0223c01525c2b070030088f25182b0700323c010014870ac1c004000109a28dc2b0700223c000d02270ac1c00c0251c010f1c3107003008010f182b070a0008010f02270ac1f070030083c28dc2b2401c00c0223c3c70ac1c00c0200432511c300ac1c00c020043270ac1c00c020043228dc2b070a000c020043270ac1c00c0223c323adc2b070030088f2483270ac1c00c0223c32021c2b070030088f50c3270ac1c00c0223c01519c2b070030088f0054570c41c00c020041260ac1c2800200412089c2b07c1c00c02048a370acb10700223c12021c2b2401c00c0223c1270ac1c00c020042f511c300ac1c00c020042f70ac1c00c020042f28dc2b070a000c020042f70ac1c00c0223c2f3adc2b070030088f2482f70ac1c00c0223c2f021c2b070030088f50c2f7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 183 0 0 0x739730d680b02300b02301608c0161cc0180b04602c118135831837c19835cb98335086a0682303604602c808cb99832e600c0bf2e60cd5140058230802e0db7306600c84d6280b7b6066f2c058433a60cc05893421af181bc1181b00ce08c02ddd923465b93066dac0bee6d066dcc5183310614d57b6833429bb30861268230ab00b0178930009c05823016eed003b93066dac03ee6d066dcc518330a6af6d419853) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := rdLv WT 10 48 0x5641c00c0200400569d592b01c008010002272b01c00c020051862b01c00c020055862b01c00c010009a55dcac07003558010009a72b01c00c020044055dcac07003558020044072741c00c020040060ac03008010015560c02b0700200400551c2b070032908f0040073e81c00c2823c01001cfa07003009530040070c41c00c0200400549c310715100c020040070c41c00c010009a60c41c00c020040030dc31070030a00100183107003008280040070c41c00c020009960c41c00c280040028dc2b29c030a001000a37070a829c0300801001c31070a700c020040070ac5400c280040028dc311501c00c020040070c41c00c022940060ac1c0a0010015028dc310700323c010009a70c41c00c2823c01001c2b070a00d4020040070aca000c2800400411c2b2814f00c280040070aca00a0010002260ac1c2800200034089c2b070a000c280003470aca00a08f00400089c2b0714e00c020040070ac1c280280040028dc2b070a00a14d0040070ac1c008010009f60c41f070030080060ac1c009470000860ac2823c000202265301c00c0223c00021c2b0714b00c0223c0070c41c00c02000086
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 306 29 0 0xf0c0006600c8586300604c64c21864c20e2ec01604301610c02c15712b00610c918230268930e601608ca58230161cc55aa1845c4986b09306f82fecd8093b3602c11899a849a861c08783dc8c766d06b82dd449a10ca58230161cc0ee03704602c55a10c15e15602c1cc4183989b0bb859e31857c2fe1772e60cd202c3980b5f616706660d3589350161cc1180589343980587304602c04602c04602d4b61270d60e709f84dc1992b2e64ad43bb57609792b3bb2563bb495893025612f5a6b0ec199e592b00610c60c19849c31a073402c141cc19e0a703780bc5cc05910602cb980b3a602c123005848cf2caec3cb04acf2c12b7c605cc05a0cc0180b06620c08ca59126027c11824ec58bb01cd00b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := rdLv WT 10 48 0x2b2bc03008010002f70ac1c00c022b8000bdc2b070030087f0002f70ac1c00c020056e0bdc2b07003008010016d70ac1c5b003008010bdc2b07003008013b02f70ac1c00c02004e60bdc4907003008920002f70ac1c008010002f0b9c2b070d4008010002f70ac1c00c025ac010bdc2b07003008b00040070700300891004000bdc5707003008010002f70ac9000c02004000bdc2b07003008015a82f70ac1c00c02004005a5c1c34c03008010002f73481c00c02004000bdc2b07003008013202f70ac1c00c02004005a1c2b07003009670042f70ac1c00c020042f3c5cad07003008010bce572b41c00d66008010bdc2b07003008010bd6572b41c00c020042f39dcad07003008012482f70ac1c00c020042f115cc50ac1c00c020042f70ac1b00c020042f2f5c2b07003008010bc3470ac1c5900300801001c2b070030083a00196107003008010016370ac1c0080100022589d610ac1c008010002270ac1c00c0200400581c2b0715f00c020040070ac1c008010015e089c39070030080100195d070030080100182b0715c008010002270ac1c570030080056dc2b2401c00c0204c0072b01c00c020ec0062b01c00c022ac006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 130 58 0 0x1178531138ab4918730c6fac3184d829893c03e18c2470a6887c02e3cc298930530c689b0078634918730c60cc00ef6c3185312614c498030e60a618c29bab066beb066a26dd18330b60cc4d807d7d6b83066f6d00307fc398635f9af0c39800610c01bcb0fba1cc31a24c2984300b0e608c016eec1983b17600c3981d86340260ec0983b2961cc31a00d063) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := rdLv WT 10 48 0xac030a00100012451c2b07003008015f81270ac1c00c02004002d1c2b07003008010017d70acb1070021fc00049c2b2c41c008015b81270acb107002004005f1d7a0ac1c00c010014570ac1c00c0d00400515c2b07003004005157b75e82b07003004005c9c2b0700900c010017272b42b07003008015c9c2b07003004005c979715cb10700200400049c57070030a00100012715c1c00c020040008dc2b07003008010017870acb1070020056a049c2b2c41c008015dc0070ac030a001000123f1c2b07003008015d81270ac1c00c02004002cdc2b07003008010017572c81c00c02004123c5c2b070030083b0498ad2bc1c00c020041272b42b0700300801519cad2c41c00801048e572b42b0700300801515c2b0701b00c020057470ac1c00c020a81260ac1c06c030082a049c2b0717300c01048bd70ac1c0080104822115cc50ac1c008010482270acb10700200412115c2b0701b00c020057270ac1c0080104834089c2b2c41c008010483470941c00c020041260941c06c0300801049c2b07003009710019702bc1c00c020040070ac1c00c02358000bdc2b07003008d50002f70ac1c00c02004cc0bdc2b07003008010016f7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 114 75 0 0x10c118afd0c60460cce1843411f81311610c918731060c608c098abd0c60262a720ec4980ec18d0460c60ec04c46e0ec04c45eecc50e27f0860c687b0c6085d000c19823386fcd786bcb13b89bd401831a1ec31809883d000c1d8bb0760230c626c04c14c4989b0062ec3184d863) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := rdLv WT 10 48 0x2b07003008d50c80070ac1c00c0200589001c2b07003008010c8cc70ac1c00c022b832001c2b070030087f0c80070ac1c00c02004b5001c2b07003008010c96e70ac1c5b003008010c9c2b07003008013b03270ac1c00c0200432399c4907003008920c80070ac3300c0200432001c2b07002004320002e70ac1c3500200432001c2b07003008b60040070ac1c00c025ac010c9c1c00c02244010c800715c1c00c0200432001c2b070030080124c0070ac1c00c020056a0c9c1c34c03008010c80073481c00c0200432001c2b62003008010c80070ac1c00c0200587001c2b07003008010c8c870ac1c00c0259c010c9c2b07003008010c8f172b41c00c0200432395cad07003598020043270ac1c00c0200432595cad07003008010c8e772b41c00c02004920c9c2b07003008010c84573142b07003008010c9c2b07003008010c83470ac1c6180300801001c2b07002004000898570ac1c610020051860ac1c00c020040060dc2b0718200c020040070ac1c0080100181089c2b0700900c010017470ac1c00c0d004005d1c2b070030088f0057470ac1c00c0100174601c2b07003008010017f70ac1c00c281fc00049c2b070030087f000237
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 114 88 0 0x26c018bb0c626c3189b00614c558bdd2461cc18c5defac9184d8030298c7c62e18c30f02f9173815c29a3cc5be04f0a624c29863426c31811d2461cc18c07ef6c9185312614c498030e60a618c0a6eac19afac19a89b7460cc2d83311626c0beafad706f6d01980187300606638610d04ae04c458432461cc41813) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := rdLv WT 10 48 0xac072f0030a001001c2b0700700c280003472b41c0080100022115c2b070030082a10182b07003004402684573142b0700300440269c2b070030a0011004573142b070030a001101c2b06c280044008982b07003004400d09a70ac1c00c28004400d1c25070030080110182b070030082a0f582b070030082a0f44570ac1c06c030082a0f5cc50ac1c00c020058c73141c00c020043d115c2b0701b00c020058c725c1c00c020043d115c2b0701b008010fd82b0701b008010f982b070030043d2684573142b070030043d269c2b070030043d0d09a70941c00c020043d60941c00c020043d0d1c250701b00c020043d70ac1c06c0300801525c2b0700700c020f43470ac1c00c281fc000f1c2b00c28004000f11470acb1070021fc000f1c572c41c008010003c715c1c00c28004000f1c2b00c28004000f0fc72c81c00c020043c3c5c2b070030083b0f18ad2bc1c00c020043c70ad8b07003008010f1c2b070030082a0f182b070020043c0884573142b070020043c089c2b2c41c008010f04570ac1c008010f034089c2b2c41c008010f03470941c00c020043c60ad8a00c0200432001c2b07003008d60c8007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 168 101 0 0x12b5660cdf983b520f905e558401a5ccb1b2e66360198c18199c300334b60cc3ff3063f7559561006a3af655a006a8a3d45a6b5a6e0e0d819b1b04618304606663696c1983060668e5d554da7b003544bf2ad29606670c64e96c659c3183a5b196367bc684b011863417f81307604c658f181307634f1a386345ae00c318037e6bc3386bcb19f8cdd431a2cf00618c01829893) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := rdLv WT 10 48 0x2b2f0030a0010001e70acbc00c2800400651c2b2f0030a0010004573142b2f0030a001001c2b64cbc00c280040070acbc00c2800400649c2b2f0030a00164400725c1c00c2800400115c970acbc00c280040070ac28004000884560ac1b0a00100022115cc50ac28004000898c50ac1b0a0010002271242b06c2800400089c2b06c440040008982b06c280051808982b0701b1100100182b0701b0040010d82b0719000c02000e770ac1f2f0030080039dc2b0a0010003408982507002004000898252c41c0080100182507003004002698250700300801000c370941c00c280040060941c00c020a001001c2507003008010018f70941c00c02004000f5c2507003008010001270941c0080100034089c25070030a0010003476381c00c02004000d1c1c2f003008c00040070ac030a001000342f5c2b2f0030a0010003470ac1b0a00100034089c250700300801000bd70941c2f00300801001c250701b008010002270941c06c0300400269c250701b00c280040070941c00c0263401001c2b070bb00c020040070ac1c0d41b00801001c2b280030a001000bd70aca02f0030a001001c2b2801b0a001000227
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 335 135 0 0x522bba0cd5559aafb566a447066aacc4ac5f67e6acca4e07e6566fcc2b329b9e9a50f5470c0cca6e4ad29bab30f0d0a3933566786acc786ab31e312611287851d147d59824c958931c309301982b30ecc4acecc0066ecce183331b04983309301998312606624c198930666360c181980e18133cb25680a4df48fe7964ac25e386f8c09581993fc9de4df26b923c81e3a719f89dc398052c27b933c1cc80e39f19b89bd47fe397966018d966803524cd418d659a3f71c7aa18c458032961cc01813197899c01897d0c72ac0188b14b0e600c0980191fd1360060ec8ee00d3d803026bec8be256915c25eacc89e1cc8be52d0c72ac0188b14b0e645700604c01cab227aa8030c600c21888e04c43f09b83349597304bc4ad) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := rdLv WT 10 48 0x2b070030082a0003d70ac1c00c020a800049c2b070030098d0a80070ac1c00c020a8002f5c2b35c1c00c020040070ac1c2f003008d6001c2b070bc00c023540072c8bc00c02004003adc49070bc00c022480070ac1c1200300801001c2b070d42f002004007070bc34c0300801001cd2070bc00c020040070ac1c3440300801001c2b3401c00c020040070ac1c2f003008ce001c2b070bc00c023340070ac1c2f00300801331c2b070bc00c0231c0070ac1c2f0030082a001c2b00c020040066181c32cbc00c020040073281c2f00300801001c2b070bc00c02004c870ac1c65c0300800115c2b070020a80008982b070020a8000884570ac1c06c020a800089cc50ac46070020040073141c0080100022115c2b1181c06c020040070acb1070020a80060ac1c00c2a0009a60ac1c06c030a800269c2b070030a02a00182b070030a02a0004570ac1c06c030a02a001cc50ac030a0010013c73142b658030a001001cc50ac1c0a001000f173141c00c2800400115c2b00c28004002f44573142b00c28004002f5c2b2f0030a0010019570acbc00c28004003adc2b2f0030a001000e771242b2f0030a001001c2b2f0030a001248007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 224 188 0 0xc21ad30e620c0030c61ccc2eb4d0c72ac0183330780302600c4180b3038030e62ec018bb0465ff00604c018130165f74c600cd2e98c1980b2f7a0cc018830165e70061cc018830165df0061cc01843175c398030e600c21973c198218b8e00c0980308602cb6e00c0984300610c1196bc0181308600c11969c0184301659f0069ac018435a61ccb2e20c00e5580308602cb1e00c0980308602cb0e04c01813016577026006337a56732fa4371f38d3c50e1cc169955ca9e99dca7e53733b94b4a5e0ccb4c333995c1cc85e3df1a389fd483e3af966018cace95b72cd0635520b8f5d4aae14cc2e5972a78335665cd598336365370670ed599734b8eacca8b4e5f7419a96d) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := rdLv WT 10 48 0xdf070030080100185707003008b700182b07003008b75a98490ac1c00c010014870acdc0040008942b0700337001001a576902b0700337001001c490ac1c00cdc0040070ac1c00cdc0040068dc2b07003688dc0040070ac1c004000109a3c5cad0ac1c00c010014871242b0700300400685c1c6800300801000eb70ac1c67c030080039dcdb070030083b0018c536c1c0080100022736c1c00c0200518636c1c00c0200558636c1c00c0100099269d9c07003008010019e736c1c00c020059a636c1c00c0200440265cdb07003008016758db070030087f00182b3681c00c020040070ac1c36403008d6001c2b070d900c023540070ac1c3640300801331c49070d900c022480070ac1c1280300801001c2b070d436402004007070d934c0300801001cd2070d900c020040070ac1c3600300801001c2b070d900c02004c870ac1c00c022959d60ac1c00c022951860ac1c00c022955860ac1c00ca50009a391d9c0ac1c00c020019b70ac1c2800229400089c2b07003008a5100e470ac1c00c022959a60719900c02004003adc2b070030082a000c370ac1c00c020a02a001c2b070030082a0018f7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 197 212 0 0x12684300b0e608c016013596b0acc012b01d98330958330000056696c1992b55984ad59a96c1992b2d60ec5d83b024d0e60ec1183b01183b78606606c118001980b0000cc09ec2ad4018bb5d5b530066d74c6aa8030e6b9b003309608c00033016eec00cc219a3e59a00cd0e18c018435a61cc4186ae29700628f431cab) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := rdLv WT 10 48 0x2b070b8008016e182b070b8009b700182b070b8009b600182b070b8009b500182b070b80084c0019b4070b8008010016370ac1c2e0010009a6c1c490ac1c2e0010009a71241c2e0022480060ac1c008010004d60ac1c2e00200400135c2b071b30080100182b070b86c8020040070ac1c2e002005b160ac1c00801001af6c1c2b070b8004006bc9a7070b8009ae00400612c1c2e002004006071ad2e0020040066b01c2e0020040060ac1c698b80080056dc2b070030084c00182b628b80080100182b070b8008d600182b070b8008d500182b070b80080133182b070b8008ae00182b070b80087f00182b070b80080146182b07003008010004d712c1c00c02004006070b80089100400615c1c2e002004006070b834c020040063481c2e0020040060ad882e0020040060ac1c2e002004c860ac1c00c026ac0060ac1c00c023880060ac1c00c022dd18625c2b070032dc00269c2b070032dc00269aa72c9a907003008b7001da807003008b700182b070032dc00269a7737c1c00c022dc00637c2b07003008b7001c2b071a6008b7000227
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 234 227 0 0x3060ec5d83b04618d80e630600167470e676749830731830e61833af873001630620ec05803b0e602c5d83982ec1d860c1d8bb0198730eae6360ec0e603b1cdc39a83061cc02c08730c683060ec5d83b04618d87303b17608c63603992d800584b60660e60bb0060cc00d0e618d25b07607300ec25b060c3980587304601830e60161cc1180b09ac002c26b03300b09ad859c9d43980583980161cc05bbb) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := rdLv WT 10 48 0xac1c2e0021fc000f5c2b070030087f0009870ac1c00c020003d3b5c2b07003008e20003d70700300801000e13adc490700300801000e170ac1c01c0200400385cad0ac1c00c02004e176d01c00c0200400385c2b0700300800384e370ac1c00c0238800385c5707003008010f5c177005707003008010f5c1c00c02004000f4e972541c00c02004000f5c57070b8008010003d715c1c00c0200400261c5707003008b70003d725c2b0700200494001c2b0700300894000e771242b0700300894001c1c00c02004940009672541c00c0200494001c2b071a600c022500070ac1c00c0223c01251c2b070030083b0f58ad0ac1c00c022ac3d72b42b07003008016fdcad0ac1c00c020058c72b41c00c02004e160ac1c00c010f49a3c5cba07003008e00018ba07003008e00040072e81c00c026f80066d0ba0700200400089cba07003008014618ba0700300400269bd72e81c00c01001bc269da92e81f0700300800707003009bb0040062541c00c020040062e81c01c0300400269c2b07003008e00018ba070030087f0018ba07003008015b98490ac1c004002e49a70adba004002e542b070b86e402004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 233 238 0 0x117648d04e1cd10648d08b535873203c8834c627a70060ec00c419e7c018830163cb88b0e600d1559fdd11610c45a7b17620cfce8bb246873116a6b0e620cfbe047a116a6301d80311608708600c5d88303f88b00b0064878f501d813080ec0180cc1d813da03b7d6a0ccb9a0ec077f45d81d8bb07613dbc30c9a0764f607617601d84f60ec5d83b011863404c027b2d6006609580000198386019800e180cc05873) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := rdLv WT 10 48 0x62c1c00801000e560acf6070030080060ac1c00c3b0009a62b42b070030ec00269c2b00cf30a001000f170ac8d00c28004003c5c2b070030a03b00182b070030a03b000f172b42b070030a03b001c2b07028004003c5d772b42b070033c801001cad0ac1c00c282ac0073142b071d60a001001cad07028004003c4e57314ad0ac2800400089cad0a0010002239582b070030087f0009b70700300801001d53adc2b0700700801001d5715c1c00c020040026dc970ac1c00801001d470ac1c00c02001d439dc2b07003008f9101d370ac1c00c023e5d2101c2b070030083b10182b0700300440268f170ac1c00c28004403c5c2b070030a001001d1725dd0070030a001001c2b071cb0087f00182b070030a001001cf77382b070030a001001c970ac1c72c280040070ac1c00c0200400735c2b070030a001001cc715c1c72c020040060ac1c01dcb0a001001c2b070030a001001ca70ac1c724030a001001c2b0700700c287200070ac1c00cc10040071dc2b0700330401001c670ac1c00cc100400715dc40ac1c00cc100400725c2b0700730401001c2b070030087f0f5c370ac1c00c027087f0f5cba070030087f0003d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 204 263 0 0x17d88ef0761cc5f60ecf180760aac04c64d0761cc30b00983b0260eea1a2cc126213cf1e0c766c0c62cc19973510e9ec19b1b2e687f2566cb6ecda0c6ac6354239efd6cd9bfd429a19d2da1dd0de8acd5f69e9ab33f31333f35f63f32fb7e6078cf4c1e301b00612c0184b00610e81a12c04684f42380260ec81320ccb9a0cc4d8335f612d9730665f61cc2ec12d9730331730665cc96cd980b0665cc1da5b2f602cbda10622d3d8bb10681f) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := rdLv WT 10 48 0x2b0dc7a01c280040070ac370a001000fc60ac1c0dc010005060ac1c0dc070a0003f5c2b0700700c28000fd70ac0309028000fc60ac07090280002260ac1c00c240005060b40300828004003f1c2b0dc020a001000fc70ac03090020a0003f1c2b00c280040005cfc70ac0379428004003f1c2b0dc02004003f182b00c24008003f182b071e40040002c9a70ac1c00de30000b269c2b070030040078982b07003004007889a70ac1c00c0200400789c2b070033ec0100182b53c0700c280040070ac1c00c023e51860ac1c00c023e55863e81c00c023e40060ac1c00cf90009a74dc3107003008f900182b071e1008f90002270ac1c7840300800781c2b070033e5d20009a70ac0300801001df60c02b0700200400779c2b070033cc023d40072c81c00c020ec0060ac1c00c020ec0030dc2b07003008280ec007070030083b000e460ac1c00c020ec00775c2b070030083b7700070ac1c00cf30083b001c2b2341c00c020ec0070ac1c76c03008ab001c2b071da00c020040070ac1c00801000f062b5d90700300800395cad071d800c020040072b41c0083b000e56070030083b000e56
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 343 286 0 0x958c8d095a5bd40cc498125652697f2560cc958498330958198256c430664ad59833189a4ad17350330c61735532b312b0eec4aceec9597307764ac2e6dec2e68b612b3564ac14c19812b00cc4ac198bb4ab8ab6462ec9587312622d2561cc31823026011833096c1188b0e600985cc0981260c606600c31849583322256173000198035a61cc31a00d06348615684300b07300584301610c05bbb11be07608e746b90bb42f9f3c6ce2a7b360ec098630762ed69823435f14f81307618d15e04cf6e0c62ec458398130bb07686307604c1d8bb5a608c1d8bb44381d8bb0c6a1fc0981d84324608c0181306600c098ab43780302620ec018330460ec16686707601183b0460ec10600c1d81194b233c4983987c7046093176962c398bb073) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := rdLv WT 10 48 0x1c00c280040017d857070030a001001f071681c00c2800400616857070030a001001c57070370a0010018570700309028001857070030a00100041715c1c00c280040016dc57070031642800400715c1c00c280040008dc57070030a001001ef707003008280040017dc5a070030080100185a070030082800400715c1c0dc0200400615c1c0dc020a001001c57070030900200185707003090020a000715c1c00c020040016dc57070030a001001c1715c1c7b80300801001c5707003008ea001857071ed00c0200400770057070030a001001c2b0a0015a80008982b00dec00801000fc70ac1c00c02004007adc2b00dea00801000fc70ac1c00c02005767a5c2b07003008015d9e870ac1c00c020057605dc2b00c2800400104fc70ac030a0010005b3f1c2b00c590a001000fc70ac030a001000233f1c2b00d080a00100182b01c440a00100182d070030a001001e773fc2d070030a001001c2d00c28004003f182d070070a00100106741c2d070070a001001c2d01c280040008982d0700700c280010570ac1c00c280045260acfe798030a001001c2b3f8280040008982b070fe00c28000fd7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 380 308 0 0xacc5462032d7e2dad3d418566a0d55e96e2192b5141959aa30ab506886b47587ab9cacc25b58863864b710d67eb0756fa5ec9597b256a0c69cd12b57fab5d5668c1c92b555567aaaacd11f92569c3445901aab54fa22c7ac5d8431418219eb15622cf58bb106a8f24607325b0730adc70d17648d0e6139802676c3188b4ed87310696d5992b5439230e6b4c39863409a01c18c219230e620c09ab30f2caccf2c4acf2c4ac70df181c32e618c0cc08cb98318035f6a5b4b9aa8bd32e96752fa89d31e95f57da96d2e6a96c49819afb50fa5b1261730c64ac0499dd84ac24c5665cc499730933bb25624c9dc435060cd5f60cd41f16e21a8350b97da834cf99b4bba88506a0788633614d8b710c9daacc7769ff3367accd81dd93b336dec0cdaa83092b3732d6373444acdcd52095a9dd895ac3269c9581dda4ac49812b62192b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := rdLv WT 10 48 0x3481c0dc020040060ad880dc020040060ac1c00c710080060ac1c00c6f0080060ac1c00c240091862c9110700309002001c6e070030900200182b07003090021b586907003090020018690ac1c00c240080070ac1c3f82400800089c690700300801001849071f600c022480070ac1c4480300801001c2b070d47d8020040070b41c00c28004007d5d110b41f070030a00070b41c00c010006860ac1c0dc28004007d1c2b070377cc280040070ac1c0dc010006860ac1f070fe0dc28001c2b07003090001a19110b41f070030080070ac1c00c017c99a5e5c2b11028004000219070b41c0a0010000870b428004000202264442d070030a000021c1c00c2818c0100185a0b41c00c280040070ac371e82800400021c2b070fe0dc280000870ac240a0000202260ac600a0010002261681c00c600a001001c2b070fe00c600a00070ac1c00c241800060700300863004006070370089100400625c2b0706000801001c1c00c6000801001f171681c00c6000801001c2b0700318002000e771242b0700318002001c2b070fe00c6000800715c1c4380300801001c570a001000225
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 492 367 0 0x24c2981cc14c398230a6011824c2980460e60299db0a6a76c2984e60098198009829a0b09cc01309cc0130e60a60e6108298730a60cc95bbb41624c298430530e608c29808c14c318035ff9cb0a618d0a62fb09b336cad7ee3ed0a0c0cc26c00cd2d83325b3860cc96c19a5b0666460cc44d7de06612d8033316a930662e60ccc4c19853033273033053000cc26d058133e30acc24c3e316feacce18199e58499e5959c4313656666d7be07962dbd78e7acf2ccd9eb3cb7c6066c0cd61584d87ac009b1418226e35aab315b3895c430665867965cc1e58b5758612b7764ac5d3bcb2567962e6f8c2e60662dbd59aedcf2c2b3175e4ac5d3bcb2560796066f8c0e1a26e21aa35065cfb10c4ad39a21a62c9598b2560a710d0330a6f6c0333d613620c2ec26cf589b50e189b0e61360731361cce189b0561cd2d8035c3a0309b00622c7ac018bb50620d25611639600676c458918735578630b6f2b300b5712b0acd66eb1757babbc12b04002b3) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := rdLv WT 10 48 0xac1c00c021fc0016dc2d00c020a0010011470ac370082800400451c2b00c24008280011470ac030a00100017451c2b00de50a0010011470ac1c00c0200518475c2d070030088200182d07003008820040070b41c00c0221c0060b41c00c0200486641c2d0700200400089c2d070030080146182b070030088200182d070030087f00182d00c020040045182b070377e0020040070ac1c0dc02005b860ac1c0dc024b80060ac1c0dc024b40060ac1c0dc020052c60ac1c0dc021d40060ac1c0dc0219c00641c1c0dc020040058dc49070370089200182b070020040019582b07037008010006570ac1c4ac020040060ac1c0ddf700801001c2b07037008016c582b07002004003f524707037008510040061901c0dc020040060712a0dc020040064a41c0dc020040060ac1c0dc020052860ac1c3f8370080056dc2b070030086700182b628370080100182b07037008d600182b07037008d500182b07037008ae00182b070370087f00182b0dc020040045182b070370080146182b07003008010006571901c00c020040060703734c02004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 420 388 0 0x12da8317620d91e2ad598bb3161cc49a1cc318430460cc4582ec11362ec84d8bb1367ac5d8431418219eb17610c5060860cd41a0b78610c06604306622c5d8830118631360099eb17610c5060860418218bec219c30661260a61cc1180cc02304985301184d8bb136012626c0730461362ec04989b01cc08c17622614c5d80530562ec8985361781cd8860e6a0cd41a0b039889853039862d8be1cc0a60ac399130a644c226c2989b489829a26c398531760e644c2982ec39853049853008ce189b17612606608c0660118730a61cc92c4d87309b039892c4d82b309c0e6c430735049853008c12614c0e60a61cc11853008c12614c0e60a61cc0230664ad05a1cc31c4301304989b008c12614c0461362ec41804989b01cc08c1cc38614c5d80530562ece185324607325b0733862c7008c1984b6046033002307305d8030660068730c710c04c12614c023) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := rdLv WT 10 48 0xac03090280002246dc2b00d1a090280011b70ac1c4700309028001cb24441c00c240a00070ac1c00c240a0007f9d110700309028000e574442b00c240a000089d110ac03468240a000725c2b070240a000465c2b090280011908982b070030a0004651b74442b070030a000465c6e070030902800186e0ac1c00c240a00070ac1c00c240a06d60ac0309028001fd089c2b00d1a09028001fd71a41c00c240a00061a42b0700309028001c2b07003090280010073fc2b0700309028001c2b3f80309028000fc70acfe7980309028001c2b070fe09028000e5725c2b070fe09028001c2b3f8240a00008982b070fe090280002270acfe00c240a000089c2b2c41c3f8240a00070acfe00d1a09028001c2b070fe00c240005074442b070037f028001dfb0ac1c00c240a00071b81c00c240a001001c2b07003090280046d71a41c00c280040060acfe0902800400089d0707003008800040070700300880004003adc4907003008800040070ac1c01c0220001001c2b0700300880001fa70ac1c00c6f00880001c2d07003008281fc0070ac1c0dc020a07f001c2b070030a07f001f970ac1c00c020a0001d9c2b070031bc020a0007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 292 402 0 0xac3256daf2e60cd02999b4ddc6b0a60cc6cfb63e158299a4e961d534334e6d9713710cb0cf2c9583cb1b0eb0c95bbb256ba77964ac6b3bcb095be302b0c4dc4356184da273256b4f5a3831a7344ad561a2732567b618c7b64acbdb626d57776ce7586d4f67bac6b19ae8181e0429a35853697a732e60cda4f10e2d92b066decb9b7b12b8864ac29a62710e2da9618959dd82560eed44acb7b4198c59095adec19a6ad6f6095853066dce3585304ac4ec14c498450214c4ade592b3d600c4192b65f84192b00672c01a5b40192b00620c14c76c458730069ccf58ab1167ac5d88364b8e1a2ec91b27c399c34418f9a20c91a3b618c45a76c39883) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := rdLv WT 10 48 0x25c1c00c2800400491c2b0a0010002249182b0dc280040008924741c2b0a00100022641c2b0dc2800400089c490ac370a0010002270ac37110010002260ac370a0014602260ac1c0dc280051860ac1c0dc010004360ac374682800400491d070ac37468280040071242b0dd1a0a001001c2b07037004001f924741c2b07037004001f9c2b0dc7a004001f98490ac1c0dc010007e70ac28004003f42261901c00c280040061901c00c28004003f5c2b1e8030a001000fd70ac370a001000fd089c2b0dd1a0a001000fd70ac1c0dc01000fd1f9c640703700c280040070acfe1e8030a001001c2b3f8370a0010002270acfe0dd1a0a001001c2b070fe0dc010007e70ac1c00c240a000809c2b070030900020582b070031c42800182b070031bc2800182b070031bc240a00070ac03090280011460ac1c00c240a000805c2b09028000223958970ac240a00008982b00c24478280002270ac03800240a000089c2b00c241100008982b00c240a11808982b07003800240a00070ac1c00c241100060ac1c00c240a11860ac1c00c240a0007fdc2b070030900010d89707003090280011b7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 514 439 0 0x5662567e6acddfe07e6566fcc2b37878bafd53d303378792b5e1e5663c3536e4ed5981e1aacc7ac49845d7e9b74ecf56624c25624dd9893003305667660959d98332ecc0cdd99c306638600cd2d80cd2d90666463860663160333860019bf3256ae2c566fac95a2b3136e0c2b3033012b0006670c0330256dacf2c95a0796aeaf5cee12b4d39e5be30256066a49daa35060c6a21aa89b8862568adcde0cd34eacdccef8d59b97c95ab372bbdb276aa04d392b56f60958536e62e6139a336d38019829819939895800a676c029c6b50a6de713992b886831a738862b77c95a7369bb13539a2e6a2161a738860cd626d9f3f32560fcc4adf98626149587a60b0da4edb76261e192b0786b0d89895b8b18992b6268337762e6dcf066eec958b998992b6878337662e676603325cc198313256d070ecc5cc199766066eccb983305ccc4c5cc0ccb98334e6cff17300cc14c0332e600330b990662e66260cc76d9de00660a6066db76cba73) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := rdLv WT 10 48 0x2b070030a0014c10170ac1c00c284bc014c1c2b070370a0010020970ac1c0de080a001001c2b070370040020582b070370a06700182b070370a06700124741c2b0dc2800400451d070ae030dc280040072c907070370a001001d07070370a00100124741c2b07037004001d1c2b0dc7a0a0010020770ac371e82800400491d070ac371e8280040070ac378187a0a001001c2b0dc7a0a001000eb70ac371e8280040039dc490ac371e8280040070ac371e82800492001c2b0dc7a0a0010020570ac371e82800604001c2b0dc7a0a001000fd71901c0dc280040061901c0dc28004003f5c2b3f8370a001000fc70acfe798370a001001c2b3f8371e8280040070ac1c3f83700400141c2b070fe0dc28000fd70ac1c00c2819c0060ac1c00c2819c00491c2b0703700c2819c00741c2b80c030a001001d07070030a0010012470ac7a00c2800400491d070ac7a00c280040070ac371e82800400655c2b0dc7a598280040070ac371e82800400079c2b0dc7a0a00150c00741c1c0dc2800400395c2b0dc7a0a001000e570ac1c0dc281fc0060ac370a00100114625c1c0dc2800400491c970ac371e8280040070ac1c0dc01000746
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 273 489 0 0x12b559a4ad2d83373652d83325b3860664b60cc92e13e96c198c5806612d819bcfe00ef277ffc1dcb1dd76bbfbdf0f10d5e5e14d598330acc19a83551bc3deae886f57159833706acde0efcf50668a0acc41bc95aa0cd256ae4f7d38334256c0bdd5eea7733ba7d5af988eb95dd2f10d573b89b2560cc0025697f066dcd34e97f8860cde7e958710d06362192b2bcbe21853586fd7793bb9ddae2b37878338865660cc79a0acc0cde0ea895a819b93d3867ad518338862f97096d8868e192db10d559a4b618b707a8198930acdeae8860566546845660cd5984980662b3) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := rdLv WT 10 48 0x2d0a001000224199070b428004000899070b4030a0010002270b53500c2800400089e0d0b4030a0010002270b403110010002260b4030a00146022641c2d0702800400089e0d0b41c00c280040070b41c00c440040060b41c00c280051860b41c00c2800400831d070b4b1070280040070b41c00c010004360b403468280040082dd070b40346828004007070030a00100105419c2d00c28004004142270b4034682800400415c2d0713400c280040070b41c00c28004007f9d11070030a0010010674441c00e0a0a001001d110b4030a0010002274442d00d1a0a001001c2d070030040020582b070030a08200182d0ac1c00c2821c0070b42b070030a001219c2d070032000100182d070030a07f00182d00c280040045182d07003004001d19070b42b0a0010002270b42800400088e5625c2d0a0010002261242b07028005301f9c2b07028005301f93274c42b07028005301f9c2b0a0014c07b1f982b07028005304047e70ac1c0a12f005301f9c2b110010007e50ac28005300894490ac1c00c280053070ac1c00c28005304c9d310ac1c00c280053070ac030a0014c07b6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 577 539 0 0x56627607e63d6fcc3d6f0cf5c4bde9849d9eb17a600566a83c4ec0f0d47ad1d77171c7159c67cf58337865f666d8e78337867acbecf5a5f60cdd98cd9d9819abec0660f5abec7663367660ccbb3033766bec066506ace36e17d83350697d81985f60198cd8066bec19afb0019afb20ccbec19b8b6771a73d68336066136006693b5716acc9da81c29c432769ff3d71870a6bec19b1ac298335f626c9daf9c14e35853283c9dd53336bdf8164ec4d8198a0d7d83319b066bec00cc26c0332426cb0c26c3184226c2b31368978a0cf58066110d0338938a0cacd51855a837c7ae2f52fb506f6f0cdb85d40cc558bec4d8566ced59a2d80cc1598199598333d32b32fb13b03f32fb7e607ade19eb17a612767acf4c0cce19eb7862b33c35662a989581e1ab35f6386e2c11175664ad4b60ce21eead5982910787b8019a5b0334b606670c199c3066559a4ad2d833495b9b0acc012b07661260cc2560cc0001c303b35660cc12b0ecc958330acc7660cc12b070dd980e183305670e7256a5b066eacace1be02810d78638198e1800cd2d833) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := rdLv WT 10 48 0xac1c00c281fc00859c2b070030a0001d982b070031bc281fc0070ac1c00c281fc00105c2b070030a07f0005b70ac1c00c590a07f001c2b070030a07f0002370ac1c00c281fc0070dc2b070030a1c21fc0070ac030a00100041451c2b00c280040016d1470ac031642800400451c2b00c280040008d1470ac03484280040060ac1c00c280048c60ac1c00d3900400625c2b658030a001001c2b200280040008982b0a07f0002250ac280056e0002260ac440a001000e5625c2b110280040060ac031102800400855c490ac03110280040070ac031102800400851c2b00c440040084c2270ac030a0014611d089c2b00e120a0014602270ac03110280051860ac1c00c440040084dc2b070030a0014611d70ac1c00e120a001461e1183c030a000584428004000896108441c00c280040078402b0720f00c28001c2b83c280002250b41c00c282080060b41c00c2820801001c2d070030a08700182d070030a0870040070b41c00c2800486641c2d00c2800400451d070b60300c2800400741c2d07003004001d1c2d070030a0010012570b41c838030a001001c2d00c280040082c227
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 576 577 0 0x4ad59acaf4b710d3992b14992b8b71571f3256f874e604ae4feacd1939256c9de29ef7f713c9be69f2678a3bdddc3eab344ae492b56692b5f6a5b4b9ac4fdecee07983c4ddebedff57da96d2e6a066bec55a5b12605cdbee40ab33835e63835599c1a5440ab306640244bd59bd301bce92b00f4c70c0cdf9811272b300de712b0acd5412b092f8003861e99599e98959599e98e1bf303861267e609587e61260667a624ace19e98e180932b31260f0c56624c95afb3c3566126acce18332e69c31264ac5664ac49afb4e18498331271bf77bb71c19bb392380ccecc0ccbec0cdd99c32fb3b35f638676670c02e6eccb98330bb312646bdddedbf0665cc19973019825600e18000000000066095800001983860cc0012d83312b4c696c19a63012b0000000cc017306602e60668bf9241f197190e09b8d611368d626e40e2832b3546156a0d8abb8bd49dc7fc506566a8c55817d6acc19b8b5f6e2c56626d598337071f7506f0ccdb18f) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := rdLv WT 10 35 0x2b07003006266758070ac1c00c024547f001cef070030087f00182b0700300a251fc0070ac1c00c028907f001c2b00dec008010011470ac1c00c020040088dc2b00dea008010011470ac1c00c020057e889c2b07003008015fa2170ac1c00c020057e05dc2b07003008010021773161c07002004be089e1f8701c00c02004be70ac1c2800286cbe089c2b0700300a1d86cbe73161c0700200400089c2b070a000a1b0002270ac1c00c025091860ac1c00c0200540881e1f0ac1c00c020054070ac1c00c0200540879d41070030080146182b0700300a1d0054070ac1c00c025080065041c00c020040068701c00c020051860ac1c00c0286d1860ac1c00c01869585ede1907003004008609a70ac1c7900100218269c2b070030040085d82b070030040085c9a741c1c00c800a001001c2b070031bc800a0007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 624) (nx := stop_x_5) (rdH 214 8 10 113 622 0 0xcd95e48c398632961cc31ccbc09a0fc18c9187311610c918730265cc318198218232e618c00c31bc32ab006eec48c01bc3556eec9186169bfa9bb803064c01a18583183260c6066296076019969801980580ab093033947951a834a1d10c29c57d3992b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1 ++ stop_d_6_2 ++ stop_d_6_3 ++ stop_d_6_4 ++ stop_d_6_5 ++ stop_d_6_6 ++ stop_d_6_7 ++ stop_d_6_8 ++ stop_d_6_9 ++ stop_d_6_10 ++ stop_d_6_11 ++ stop_d_6_12 ++ stop_d_6_13 ++ stop_d_6_14 ++ stop_d_6_15 ++ stop_d_6_16 ++ stop_d_6_17 ++ stop_d_6_18 ++ stop_d_6_19 ++ stop_d_6_20 ++ stop_d_6_21)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5) stop_l_6_6) stop_l_6_7) stop_l_6_8) stop_l_6_9) stop_l_6_10) stop_l_6_11) stop_l_6_12) stop_l_6_13) stop_l_6_14) stop_l_6_15) stop_l_6_16) stop_l_6_17) stop_l_6_18) stop_l_6_19) stop_l_6_20) stop_l_6_21)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1043 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := rdLv WT 10 48 0x2b0700223d4d00008715c1c00c0223c00021c2b070030088f0022a70ac90070030088f001c2b07003008a50000870ac1c2800300800021c2b070030088f8a40870ac1c00c0223d6a021c2b0700323c011009a70ac1c00c2823c01101c2b00c0223c011022770ac030088f54c01101c2b0700300801100a370ac1c2800300801101c2b07c1c00c0223c4070ac1c00c0223c40021c2b070030088f7204070ac03008010004089dc2b070030088f7200070ac1c00c8f0043d269c2b070030088f0043d54202b07003008010f4a370ac1c28003008010f5c2b070a000c0223c010f602b07c1c00c0223c3d70ac1c00c0223c3d021c2b0700323c010000426a02b0700200400010a370ac1c00c0223e28001c2b0701b0088f0040008a02b0701b00c8f0040026a02b0701b00801000a370ac1c06c0253401001c2b070030088f0003470ac1c00c0223c010f02280ac1c00c0223c010f22780ac1c00c020043c28dc2b070a000c020043c70ac1f070030088f0f1c2b070030088f0f00870ac1c00c0223c010c9c2b070030088f0041208a02b2c41c00c0223c0104a02b0700300801048a370ac1c2800300801049c2b07c1c00c0223c1270ac1c00c0223c12021c2b070030088f0042f7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1303 0 0 0x13580b02602c1180b04601604c058130058008b0e613588b0730261358318fec4589ac39816f00260458731731160e604c5cc18c04dfd80305cc1cc0260cc02606600c2c123030b03326b2e60665cc19805f808e2e622c3984d622c09823016135831809d8b088b04d60cc0580c6002604582324608c09826b01306394600c1358330130061161cc26b01626b063004c05802611608c26b02626b06301394600c1358030026a662e60660b3829ec2cb989acb980661e60661e6000332e600334fb173015f051c0cd85973135973000cc5cc0cc14c06600604c0006002c00c0580180b006001600604c0058001aad593582302604639b008c8430462e60230330260230032e60033060235001802600db98032460006dcc00184d60c2c009a6b02704c09806601309608c26b9e6011813135804ded804e798030130062e60060cc0013033006011800602600c01980000c00b00180b033000c19811803066001809803000660006a36066097823ec2cb989acb9800665cc198798000cc01c134198cb373573764c0589ac0058230e6c016308c02c5cc05b7300b033002d06c5cc60c02d6e68364d6bdb26b373006406e602deda00c0ec19826b2e60cc0c2c00b26b0339e65cc00665cc19a0984d68269ac05a6b0167b604c1ed8b9c130764d60ec5cc02c1980b26b0662f6d3581de70c79831879863066ae6c00604c000c02c96c02c00602c918230c6dcc00d2d80460018130660030660036e60c60006ecc48c0e700586312618c7989338618c79893736003026000c05800c0164b60cc018002c00c96c0582300602c018104618ded803023000ded831801bfb0060098018130660001bb3033ce992306618d01300319604c058330c60cc00c658937365bb031c1181300a704602c08c843046031823033026023006404618db98318003004c04f80319600606300063a604c06776c081306600980198132e600984b04674c118637b776c08c00438130c6013bb600c013400c19800260ccd0c1995465945000cc02c79803033006ecf5180be74c198630160c601686306608c49863009e80b186126e6c08ed180580ae24c0017802c11805915602c3180583180581980162ac89300b0860c6dcc063023245818c24c04c0276e618db980181d8058e983306300cc31c830200c60330130c60cd20ce9af6c18ded811c830c624c18c05809801ef6c04c3ce4183b018d01606306600c60cd09833343019a135016506684d4506684c003300b006066) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := rdLv WT 10 48 0xac1c00c2823c010015080ac1c00c0254c010015083e81c00c0223c01001c2b0700300400268a370ac1c00c280040028dc3107003008010018310700300801000a370ac1c29c0300801000a380ac540700300801000a380ac1c00c022940028dc2b0700323c010009a28e02b070030a08f0040028e02b0700200400540a370c41c00c0223c01001c2b070a000c020040041202b070a053c030080100202b070a0008010002270acb1070a000801001c2b070a000c010009a70ac1c280030a001001c2b070a000c020003470ac1c2800223c010002280ac1c280030a08f0040080ac1c28003008010022780ac1c28003009530040080ac1c280020040028dc2b0700323d4d0040026a02b070030a08f5340100202b070a00094d0040070ac1c00e2d0088f001c2b07c1c00c8f0017970ac1f070038b08f001c2b07c1c00c8f0009a70ac1f070030a08f001c2b07c1c00c022dc0070ac1f00c0223c0089dc2b07c030088f54c0070ac1f070030080028dc2b07c1c280030080070ac1f070030088f669c2b07c1c00c0223e2b70ac1c0088f00008089c2b2c41c0088f0000870ac1c00c8f00008269c2b070030a08f0000870ac1c00c0223d530000880ac1c00c020000828dc2b0700223c00020a37
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1315 46 0 0x4ac21f4b70ac29f0669b9c3b00610c9182302704c29706682c1cf83648c118634001a5b201180c6003013000c13f06300035b326b12618c059c12f03bc49b9b012645624c13f8ab0930662e60cc18c798930198498330f3024c198959cd8931cdacd89ad66d3580af839b5f626c09be3184ae26c0cc24f0b9846e0cdb9838e0cce6c14d3580cdcd8530662e60cd102ec1194b04652c0ab4940934001af0187058b0730161cc0582301608c0582ae08c05823049c05801ae08c05823019c00589343980587304602c04602c04602d158bb047e08bc024c05d8b011380405873280b0665cc1989373680b0e608c02d7da0cc02cc1a6b126e6c3980587304602c04602c04602ec5845d80583326b06604c05833063000b066063a1610b9c31e60cc21f071c17f8561078332e696cb98330c6800060164b6036e282301608c0582301608c05802301608c0584300b0e60bb823001608c05823000b008c1ff02600c1980b246dcc31813006dcc0030865cc119230460fb81300604c00db9aad803de60ddd8e1ad300f3860c48c0cf017c119002462ec118330160cc02306608c1831260e60c1873046060c08c24c318ab0c68ac199730c60ccc1824d4ad35818c24c14f047c5adb980018c4da1d89b06625cc0cd4c192b3064ac1c77366e618cdcc19b730666e68764d60efbdb26b01476e64ac6e600c808c31a045c00c18e51803004c01801d701ce48c02cb983340e3837ef6c95813402db9863006dcc00c21a5b24608c01813006dcc31a0030260030160030058c183300602c01818c498630663cd2d837ee6d358332e618d01608d00602c01813006091873006026b5a603980b09ac19874c48c22c3cc1cc4580986580260cc1cc0098b980980cc06302611604c1983981301988b026033004c1983981306602600330132430c60cc74d8586301980c60669ac18c0198630670ac31800ccc2c19826b2e6033a165cc019985803317303326b0332e600332e60cc22c0983b00b01cc65813000cc4581301980b0660e604c198001301602601604c05802602c026001601301604c19802c01800b009800b2d30009ac04c0c7015c6c58073033018c04c0031160130660098330399830e604c13586302613580983180060e60b988b007302600cc0260760160e604c06622c01cc04c0198033e5cce99698b98e980091825823091a02c024612c02e62ec1180582e6013c08c00e608d42c5ce8586312618c26b285a430318b98f30c60cc0c60661358018d0ad2e64acb992b3db0c63db42b02fe4d67b69ac7b642b61626b05ccf6c0cc9ac0cc9ac1980b1169230460268260cc09a2ec1184d618c11935813049d8b17609ac02c45d823004e5187304618d01602601602602c09802c0111602c5cc02c) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := rdLv WT 10 48 0xac1f0700300813001c2b07003008130000870ac1c00c02005188fdc2b07003008010024070ac1c00c02005588fdc2b0700300a3e0040072b01c00c0200400569e3d2b01c00c020040072b01c00c020040055dcac07003008010023c7564ac0700300801001cac07003558020040072b01c00c0200400089cac2c41c00c020040072b01c00c010009a62b01c00c020044060ac1c8ec0300801001c2b0723900c02004008ea02b07239008010002270acb10723900801001c2b0723900c010009a70ac1c8e40300801101c2b070030088f8e00070ac1c00c0251c01001c2b0700300a1d0040070ac1c00c0223c01461c2b07003008010023770ac1c00c028d801001c2b070030088f0023570ac1c00c0223c01561e11070030088f0040070ac1c00c02004008d1c2b0723300c020040070ac1c83c030088f001c2b00c2823c010002270ac034682823c01001c2b0723200c020040070ac03008010023189dc2b070038c0020040089e14c070030080100182b070020040055182b0722e0080100182b0722e00c020040070ae2f00c0254c01001d4c070030088f0040070ac1c0088f00400551c2b0722e0088f0040073e81c00c02004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1849 85 0 0x3b00b07302600cc4581300330160cc1cc09833004c22c399d30e618ded88b02608c009c83076009a0160cc04c0cc0026003300355602ef000c0980302600c0980302600c09803026003019801806600060001980246006006600b9c0180980302600180cc003000198000c003301d85fe0198458006600652c1cc1d80cc32c1983b06600c04c0180ccfec0ec19800c1980301980bb00632c01800198001cf30060001983b17600c3981d85beeac3983b0b3ceac0760cc64c19801833063066fec0183b204c1d8030660060cc0182962ec55beb0001beb0ab00306632600c1d8030660c600dfd84000199300306680303b00182f70e602adc18000037061560ec00c3981d8330762ec1980185aed8c1d8330c60cc1cc0980302602c707600c19803066d8c1d94b4198398199d9806629600660ec00c1d83980330cb06652c19803013006033200ca581d80183b0e60cc5d80730331961cc0019804398000066855a01986315618c85806618c858632160000000000033400d0000033000c1980302600c0980302600c0000033000308608c0180662ec118000cc01cc0008dd9806624c1980355b0199d9806624600660460cc2460260662460cc1183317608c06601183302300cc073023006608c09315624d158019818c498631e60c60000066006001980060001988b02606608c09833026003013006000cc02603317345600c05908602c0185cc06601600c058198318335a6173069c91800b0060cc0585cc01be02c002e60018b98030660118318030660030130030b983180b980062e600c19804600ce180306600301300600660018f3000c17300604c0030b98046031800c17300602c1180180b0460cc0180b0330460160cc0582300b0e6000580306600c1988b0462e622c099730230262e60c60260062e600c0983300098331730032e6046001809803006600c7980006019808601982460198218198918019810c019ad301606648c05801980304300601992301600c0580000cc0030066008c00cc006009803033006033000c066073033022c0019803980198130066026aa61d9954d7d803de4ac1d73863b3066c2c0cf92b0b9807661730665cc066ecc00b9819973001990cd5984ace180066b6c256001984ac06600c2182300601984304600006604c018130060260198001802c15b80301604c0581986300300cc0bb000003310608602c03320985d80b00000000003309180b000000cc00000048c00cc0bb00000330e602c3980b00330e604602c0000003300610c1180300cc0bb000006600e604602c003300300b401802c01802c0180cc08602c03308602c2180b00cc2180b033065c0581984300cc00b0066aac80b000cd6980b001980160cc0012303304602c1180b00cc04602c0330e602c0cc1180b03304602c04600580cc0025b12300608600c12d9c3048c00302600c0980302600c0980302600c098003096c01c30) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := rdLv WT 10 48 0xb22b41c00c020041270ac1c00c02004123c5cad0700300801048e572b42b07003008010482282b42b2c41c00c020041282c82b0701b00c020041280ac1c00c0200412115c2b0701b00c02004121160c50ac1c00c020041270ac1c06c0300801048bd80ac1c06c0200412089c2b2c41c06c020041270ac1f0701b00c020041280ac1c00c02004120d1c2b0701b00c02004120d20b25c01c00c020040070ac1c00c020040091dd700700300801000e575c02b07003008010002280ac1c00c02004000bd9580ac1c00c02004000bce5825c2b07003008010002f80ac1c00d66008010002f80ac1c00c02004000bceb80ac1c00c02004000bce781242b07003008010002f80ac1c00c02004920002f80ac1c00c02004000bc0880ac1c00c02004000bc1e80ac1c01c03008010002f80ac1c00c02005430002f82b42b07003008010bdc2b0701b00c020042f79182b0700300801001c2b0724500c020040070ac1c00c0291001001c2b0724200c020040058e02b07003008010016275842b0700300801001c2b0724200c020040090e02b07242008010002270acb10724200801001c2b0724200c020049200202b0724200c020040056e02b07003008010015e70ac1c00c0204c010002280ac1c00c0200400905c2b0715c00c02004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1092 99 0 0xec198f18a7e1560660860198ab2418ab066055803320ec4980ec24dd5811da30761ec49878e03b04607603309303b06303b218c03b078c51f055beb023120df585583bf7d60460cc055a0ec15720c05804e73c6ecf5583b0ab0760cc5583345583b1268ab06608d0662ac4983308683312613bc4df055beb1862ae5d8ab7d62ac0e5df580184981980ab218c558e1893000e45a24d22c55809ce24c31801863086126e0c08c48b0261260e3dc1801893766870e0331260cce1a8333860ccecc033386133c05f06670c0cce180cc24c1981c31260cd024c0cc24c06602638930661260331260cc08c498330c604d066af6c18ded87b0c72ec318930c60261bf87b60c645586303300631c30060c722d00300cc03b01982ec10c006608308601983b1760ec0931361cc1d80304603304600c198b9808c198318331e600c119026003b078c5d8ab7d6041811833008681d83304306720c0580218332461ab9e37660ec10c1d8430760cc5583308626c018bb1260cd05a9066401beb0efc918bb156419a0b520cc21a06682dc18330e3d5581195584355612626c19a0b0edc19a00c2ec70c4d803e00c4186306682c83300620c018530e9c558031160cd05906600c45819a0b6d621f83300dc018098018430c600c098535419a0b0e7c0170668f30060cd006f6c00f2461cc31a906682c8330268330a624c01873506682c833200db98334160cc02724602624608c3192302614c19a0b001c19a3cc0183980cc1d8438f506686c19a1b066686033436806ea0cd0d83b06600c00a8019a230666860334460cd11a01383344606670c1992300001980bb08632c2180033010610c00cc0184304600c03317608c00cc6582300330073046001980308604c0180660398331960cc04c018458130330e604c19800130061b3a04600c1989306608c0d7c5d8ab7d61cc2180460cc5cc1980302308600c18c198f300610c8130010cb9811833421806ae0126e0c01cc0046ecc0331260cc11a80ccecc033f0c9c0cc08c0661c30198e18330460cc5d82301980460cc08c00cc1cc02301cc0188b408c019c304600c31f408c018331260cc11a1cc31bdb11604c11804d158030264218130060cc5cc19803023018c0260cc00c19bb32461939d306618c0580980b02601604c498530e60161cc11802d1580301642180b0060cc5cc19813014c01606601600c1980183300610c098030665cc098334118058636e618c04c19845a0130230060cc0183b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := rdLv WT 10 48 0x2b0725200c020040070ac1c00c0294401001cad0ac1c00c020043270ac1c06c03008010c9c2b0718400c020040058e02b07003008010018570ac1c6100200400089c2b2c41c610020040070ac1c61003008012480080ac1c61003008010015b80ac1c00c0200400605c2b0700300a4f0040008a02b07003008010025070ac1f0700300a4f001c2b07003008010001293a02b07003008010017472c82b07003008010017480acaf07003008010001280ac1c00c021fc00049c2b07003008015b81270ac1c00c02004005f1c2b0700300801000124520b225c1c00c020040004a0970ac1c008010001208a24d0ac1c00c020040004a02b0700300a4c0040004a02b07003008014601270ac1c00c0200400519c2b07003008010001292e24a0ac1c00c020040004a02b2c41c00801000123960970acb1070020040004a02b0700300801000128d602b07003008010014570acb107003008010014580ac1c00c020040004a4980ac1c00c02004005c9c2b07c1c00c02004005ca02b2c41c008010001202205707003008010001270ac9007003008010001280ac1c00c020056a049c2b07003008015dc0070ac1c00c0200400048fc80ae4807003008010001280ac1c01c02004000482280acb107007008010001280ac1f0700700c02000128
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 956 168 0 0x184304600c03317608c00cc65823003300730460006600c2181300601980e61960cc098198458130330e604c00003346775196066686066815ea0ec19a2b00600500666860cc32c19a04f801a5b06624600330e3408c018331260cc11832f8bb055beb0e6010c08c198b983300604610c1983183300602600c198018334758033031f8eb00cc08c0661c3033200ce18230662ec1180cc02306604600660e600230e681180338608c36d0230060cc498330468730c6f6c458130460c6004c018218030662e60cc0181180c60130660060cdd98758330c600c04c0183300624c298030e6000183317300604c05300001813006622c0980198030660e604c198004c118198234b60cc10c20cd0ab0a1e1000cc9181192306632c30f80cc01809803041984315603308632c198a5ebec4a745cc1988fe5cce18bbe10c470c04c2ac70c0983181306311608622c46f25b49183992301310602620c3862eb8431c37d60460262ac498198030630060c6086233beb1230030e18b9e10c70df585580308608c0cc5cc1980302324600c18c198030130060cc00c83319641997340cc218ab55610ce1bc3139d5586ae086156aac10c1980983192301306608606604602615600cc01831803043006648c08c19800c04c019c30333860ccecc19870c199c30662938e1803301dc0182180300033070c1980301300603860cc55afb043033086bec32c19a0460cc51f5f62ed05a8bb419823126aac118632e602606604cb98819811906628b84980cc06f00608600c00198cb0662db808c01809803041982312603302303304696c4066809906626b8098318030430060199230232460cc65859700083302618c19813066013cb9873163d058ade159ce1a10c470c04c2ac70c0983181306311608622c40f25b49183992301310602620c18c65833011d1730662038b9862e70d086386f6c08c04c2ac0cc018318030630ffded89180261386f6c04c018218030662e60cc018119230060c60cc018098030630060cc01906632c833246865833404c19bbb38602f9230c9c1982312648c1183302618c91813) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := rdLv WT 10 48 0xac1c06c0300801101c2b0701b008012e582b0701b00c0196982b070030080196582b0701b00c020065979602b0700300400269c490ac1c00c020040095e02b0700303c010009a70acaf07003008010003c80ac1c00c021fc000f1c2b07003008015b83c70ac1c00c02004000f114825c2b07002004000f02280ac1c00c02005180f1c2b2c41c008010003c39602b2c41c008010003c02205707003008010003c70ac9007003008010003c80ac1c00c020056a0f1c2b07003008010003c3f202b07007008010003c08a0ad0ac1c00c020043c95a0b22b41c00c020043c70ac1c00c020043c3c5cad07003008010f0e572b42b07003008010f02280ac1c00c020043c115cc50ac1c00c020043c70ac1c06c03008010f0bd80ac1c06c020043c089c2b2c41c06c020043c70ac1c00c020043c0d1cb29501c00c020040070ac1c00c0200400955e540ac1c00c020040008a02b07003008010c80065602b07003008010c8003960970ac1c00c020043200202b07003598020043200202b07003008010c8003ae02b07003008010c80039e0490ac1c00c020043200202b07003008012483200202b07003008010c80002202b07003008010c80007a02b0700700c020043200202b070030080150c320022530ac1c00c02004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1065 214 0 0x306600c003300306600c91802300cc018055625b0661c3066096c1c306600091870c198096c0cc00123006086000c0025b04603304600181300604c01801300604c00c10c01825b1c300306648c08c1980301300696c2ec19809182306624c19893066096c19800918730660398331261cc19aab0bb04625b00460cc24c1192307304605d92d82306608c4b624c08c1980e60cc0118018001980e186315618c2d600006648c018098018430060c62ac31a2b00cc1c30c65ac0cc70c0019801960cc7d719600c65803100e70d08604ce18130c6009808604c75f25b026070c009870c119c37d60060cc01863003a78030e1803196001a0cc658330030cb006f0c7b70eb0330030198000601980cae08c066000c658041186987ff0461a64e1a10c099c302618c013010c098dee4b604c0e18004c6583302fc6580319600ce1823386f6c00c198030c601b9c01870c00632c0034198cb06600619600ddd819e1d610c1d80cc5580319606600610c198f18fce02180332ed82180cd058430019dbb4218126ead6ec6af0460ec08c06608c00c18c11902601183c608c156faeed82303606a70462ac118330086976c0182180301187b73c6ecce1a08600c198ab00632c0187bf1ebc55beb067f0062ac0060cc0184308000c2180f6e0126e0c003196033b803126046ecc01a5b01989300632d4199d98331c303d3819e06624600cc08c19870c1986583338608c19a00460330460cc1e7c08c03304682c11806608d431bdb00181319bc01863080183300604c001806600180cc5d821800cc4184300330062ec0184989b00030662e604600c19831800030eb76600c10c018331560cc0189b0062ec499506600d0335f59231762ac6a7506610d0335c1aab0232ab086aac24c198cee26c0185d8e18d3e0cd13600c41863025c1980310606685315600c458d1e0cc0188b0335b58e5e00c04c00c2186300604c19815e14d066a8f30064343811e0cd7b648c39863021d41981340cd0a624c01873520cc01a066b7324602624608c319230260cc09f0a63cc01839807f2001980bb08632c2180033010610c0033) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := rdLv WT 10 48 0x2b070bc00c02004000d202b0701b008010003408a02b0701b00c010003426a02b0701b00c28004000d20250701b00c020040070ac1c2800300801000bd80ac1c280bc00c020040080ac1c2801b008010002280ac1c2801b00c2800400815c1c06c0300801001c2b070072f0030080100202b0700706c030a00100202b0700700c020003472b41c00c0200400115c2b0701b00801000f170ac1c06dd600801001cad0ac1c06c020040008a0ad0ac1c06c030040026a02b07003008011004573142b0700300801101c2b06c0300801100bd70ac1b2f00300801101c2b0701b008011002270acb10701b00801101c2b0701b00c011009a70ac1c06c030a001101c2b07003008011003470ac1c00c020051860ac1c06c0300801461c2b07003008014604070ac1c06c020065b101c2b0701b72c020044070ac0300801000402f5c2b07003008014600070ac1c06c020040096dc2b0701b72c020040070ac1c00c020043d115c2b0701b00c020043d1160c50ac1c00c020043d73142b0701b00c020043d825c2b0701b00c020043d80ac1c06c020043d089c2b2c41c06c020043d70ac1c06c030043d269c2b07003008010f43470ac1c06c03008010f43480ac1c2801b00c020043d80ac1c01c1b00c020043d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1034 259 0 0xd2461cc96700604c01bdb494f0018130060cc95f079d55928ef6c49863a5649f8f3565983bf0ec9370a60019281cd43188082f003039801896e023245c09a48db986302600db9800610cb992304648781300604c01b73241c1e71235b9a5b066a5cd83bf0ec95808612d9230e604c4b60e180264b6009838602622c5d92301312304647f81324604d2d8332e6853066dcc23dc4ac19822c1192304600618d103e04c0180c6aac45804c96c19813006023006011de08c55beb0006fac2ac1980430063fb0000610c018126eac0060ec0060ec08c96c198030000ec1180312d800c556bb303b06624c558933862ad1589338604663646f919e006fac006fac0430060cc200032e6003086023006c6c1191ae46380065cc000dc1800dc1808c003766006096c01a5b0030330060198230030006600cc6d2d822fc0cc60c0cc9180cc08c19896c85f06618d80230306219c11819811819823525b008b7053c0cc70c0cc70c00066a4b606692d800115e0a3806604b600cc60d400604ded800ded8401809803066000608600c048c1183300608600c0b98332460460cc00302600c0980302600c0980302600c0980031730060cc070c01833000065cc0183324608c01896ce1801833000c0cc01180300cc00c19803019800181980460198000180cc00c01980181981180060033003066011819811800c08c198030173033001973033000c000330001803302300600cc00030066003033006019802300030000cc00606600300672ac86f31b215df5a559f580301f5b8321fc5cc19860da4b643faab83690fefac5cc9ec0ec9ecc6c84f70620da383006038360d83b5558337068aac31b06696c199d98198306019a5b00664b60cc4b6833063606696c1980c1819a96c19811a5b0280423823e019a5b0663860000cc60d7b64ab207cf6c0180f6c60da2e6066dcc11725b045c91c1b405822f06d2460cdb9a123) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := rdLv WT 10 48 0x3142b2c41c00801001c2b2c41c2e0020040070acb106c02004002f5c2b2c41b2f0020040070acb10701b004005edc2b2c41c06e610040070acb10701b00801561c2b2c41c06c020066070acb12f00300801001c2b2c41b008010002270ac1c06c0300801561e110701b00c020040070ac1c00c020040097dc2b0701b00c020040097e02b0701b008010002270ac1c83c1b00c02001c2b07003004002684570ac1c06c03004002684583142b0700300400269c2b0701b004002682270acb10701b00400269c2b070030a0010004570ac1c06c030a0010004583142b070030a001001cc50ac1c06c030a00100202b00c28004002f582b06c030a001000bd70acbc00c280040060ac1b2f0030a001001c970ac1c06c030a00100202b06c280040008982b0701b0a0010002270ac1b00c2800400089c2b2c41c06c280040070ac1b00d1a0a001001c2b0701b008019780070ac1c06e5d00801001c2b07003008010025c70ac1c6400300801001c2b07cbc00c020040070ac1c06c0300801669c2b07002004000d02270acb107002004000d1c2b07003004000d09a70ac1c00c28004000d1c25070030080100182507003008010003470ac1c00c02004000d0bd8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1650 304 0 0x2ec118198008c19a7b17655624c118636039811863612617608c1d8230662ec01183304632c1180033007300230bb00930730046126023096c11806608c1982306608c06602300663862ec08c32c0230660e6008c96c08c06604982376608c198bb046033008c1981180660e604600cc1180cc96c5d8023096c39823019808c1981183317600460330e604603304603308608c0cc11806601180660260660230bb008cecc1260e6008c24c0cc11824608c00cb9800d2d82300625b0030198023001833008600006648c10c41843019810c0198118333b300cc9180cc018218030000cc0048c19bb32460cc0182ab0199d9806624606648c0660460cc2460660aac0988b00cc0130000cc009803309331b2618ab237c8577d602ac24c198b98333860662ac3cc5590c61560cc70c0ab049a2ba568559730930669ec558126c6c4986312618c79a9597991ae4278049b8301266360c18199c3066ecc00cc24c0331c313ee0cc31b126033024c0ccc184980331260cc9ff1260033966523946ec6d59b1b5667d62ac7d696604678fadc1957e0cc5cc1989b0334b60ccfac199730a630ed0a60cc96c19cb32afcab729bca2f1370ed2afdf592e60ccb990664f6bab27b289d8dab3636acdc18337060cce0c498e0e1d85387614d0ece0d5988c71c1a5b06626d87655794ceeaca1f56612d801d9a5b06600b987665cc198bec19896c019802e60660ecc000abec00ecc96f122e5ccecc4b60ecc0333b325b12625b0033451fa5b0332e60000015400cc91fe96c0000005503325b019bb306670c000967490f40334b60334b600cd2d8331360cdc195f696d055566003b3066acc89df257c0f7920e4ac01d9833386003b30662b33860332ecc25670c2ecc06360664b6000cc060c22fc19876606696c0664b620cd2d81992d83301599c3001d98025670cecc1c303b3006624c386ecc31b00664b6019a96c0198c1819a5b019896c06615980667660cdd99c3000198256019870c0066aac098033009801981300662ec0260000660130330098033096c00306600c2e60230060cc18c000308604c018004b618c04c19a0130060cc073000984302606600608c0981981300cd0260663cc1980e604c1980130032e60034b608c01896c00c19803246008c0060cc0184ef983796ab63063d3899e039c275ead931e066386079c9180001831761cc1831e7c4c70460e6273c5d81cc0cc24c046183a5618c4986322dc847a5618c8ac3189c71560c60cc5cc198f30330318331c3066f6c006306698325660c959ed8631ed92cc8f708af07b6bec4d84dbc3b261c4d83317306614c0cd2d8333db066dcc1df0664b60cc4580188b0e600622c39a52d0e652c3180188b494318730c652c00302600c0980302600c0980302600c09808a7220fd0061cc0194b1e5c01863097e80068730c6800c0980320dc18c00d15800c0980302600c0980302600c09803026000c1cc96f5f64ab8019237b618c018137b600c19801813) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := rdLv WT 10 48 0xc50ac1c65803008010020b23141c00c020040073142b07002004003c5cc507003008010004579a02b0700300801001c2b071cb00c020040070ac1c00c0299c01001c2b0700300801000bd1160c50ac1c00c02004002f602b00c0200400998bd70ac1c00c0200400994bd80ac1c5cc0300801000bd80ac1c00c0200400561cb20acbc00c020040076381c00c020040066382b0700300801001c2b070bc00c020040065602b070bc00c02004003ae02b070bc00c020040039e0490ac1c2f0030080100202b070bc00c020049200202b0719700c0200182b0719700c020040070ac1c2f003008010001e80ac1c2f003008010019480ac1c2f003008010004583142b070bc00c020040080ac1c64cbc00c020040080ae642f00300801001d8e0701b00c020040070ac1c2f003008010019280ac1c2f003008016440080ac1c65c1b00c02001cc50700300801000e570ac1c06c030087f001c97070030080100045725c2b070bc00c020040080ac1c0080100022115c2b0701b00801000221160c50ac1c008010002273142b0701b008010002280acb10701b00801001c2b0701b98c010002270ac1c06e6200400089c2b0701b008012f82270ac1c06c0200518089c2b0701b008014600008a02b2c41c00801000457
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1213 352 0 0x865cc01843046aac11959e00c09801b8304306608600604306617610c9ec5d82ac2193d820c02193d855800c218932b1c00183b0060ec198046636058b849957e000c87f0930660430064a3000c006600610c118030230003300000610c1180300cc218230001982302600c0980301300033000c1980302600c0980302600c1980302600306600604c018130000c5d956e00c21aab7d62adf58018b9a00c19803010c11955e5c78432ab70624dc1800c11819800c06624c198b5f00696c49bb30664b606638603317306608dd989ee0330c600c0cc00c198118000c00066000303300345600c1980bb08606610c00cc098bc70860006605d8000006604180669ec2ec418000000001980176000198010600198bb0062ec11954e00c398334b60cc01a50665bba00c4183b2a7c0181306696c1980310600610c05952e4f38031160cd2d83300622c04300602600610c39951e5df81300604c01883016543a00c458334b60cc8034b680cc04580661cd35873116006603980000000001980308604c01803300e60066045806600e60001980310629fc398030e6a0cd2d833006819968e10c0184304653b8030260cd2da0cd05aa00c21aab1765378b3f006fac00610c0194086bec0184355608ca6700604c01b8304300610c0182181d94be00c45801819a00c03304600c033001813004300003325fc10c41843019810c01980308602ca5702600c09a8334b649383341680310602ca4f00601306600c09803204c458066009800066004c01982304f607301193d84983304627b251803002184b648c3981312d838600992d80260e18aac24ca47039801190de1260cc11801896c11801891873004355604655610d5582328fc418730a37636fcd32c47798d8f7e2779558bb02ab2c5c0cc70c6ada24606658b945efac91a58baab03327b1c30a27636f0d56ca58aacc6c7b7139d15582302287d55ae0c1183317608c06601183302300cc1cc08c01982301995580ccecc0331230332460199230199230330556066386ecc19870c48c96c1c309300cc6583305560333b300cc48c03324600cc5560ec1992300661960cc09180b0662ab0281d2d870c48c00cc08c0cc2460cc766246033031b0730230c6c7af137c0bb0330931764398bb023) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := rdLv WT 10 48 0x36c1c00c010009a636c1c00c0200400265d9c36c1c00c0200400736c1f0700300801001cdb070030080100008736c1c01c0300801001cdb07003008011018b236c1c00c0200400736c1c00c0200400395c9736c1c00c0200400736c2b0700300400269cdb0ac1c00c020044079b82b0700300801001c2b070d900c02004006560970ac1c364030080100202b2c4d900c020040070ac1c3640300801000eb80ac1c3640300801000e781242b070d900c020040080ac1c36403008012480080ac1c9b40300801001c2b070d900c020040007a02b0700736403008010020b20ac1c00c022940070ac1c00c0229400395c970ac1c00c022940070ac1c00c0229400089c2b2c41c00c022940070ac1c00ca50009a60ac1c00c0229400391d9c0ac1c00c022940070ac1c00c022940066dc2b9b01c00c022940070ac1c28003008a5001c2b07003008a510182b07003294010009a70ac1f07003008a5001c2b0700700c022940070ac1c00c0229401101c2b0701b9ac020040070ac1c06e6a00801001c2b07003008010026970ac1c6640300801001c2b0701b00c020059d70ac1c00c020a80060ac1c00c020a800115c2b0701b00c020a80073142b07003008010013c8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1741 381 0 0xcc498ab12678c033339c2aea1806678c24cf180000000000cc1d8830e60ed7460ec039999e74603b00b0660ec4183981183b0660ec418330860ec19811802d3d821833421803980ab6d603b58b04181cc021b6b0ab0760860ec02c0731961cc0033b161cc06602c1981cc1990e6000198830e613d8bb0e608c0584f606c398f1811d8b0761cc21ca308609ec198058330930660460cc08c1982308608c1d83329608c1988304652c0936e624c08c1987314b039808c058236e6008c12601982308608d3d8000019a08740c0334f60469ec000000006601d80cc05d84319610c000cc04190860001983b013d810608c4f615608c27b0660760cc24c19d8b01610c8730010c08c2ab02306696c21808c2ab00937060073046aac0046e0c24c000cc498ab12670c498ab12678c318ab0c63cc54300000000330118430469ec00cc140c00000cc05d843000cc04184300330062edd58330069419aaac08caac21aab046e0c118330046006600c41ba306600c4180372600c4583300622c00c04c00c21b6b325c01813696833200d2da00c2181300601980e6006622c0981981cc098330009b9b0061cd41980340cd24602624604db992302606603b019805d8cb1760006604c0581301762c8bb0000cc1d809ac1cc22c08c9ac258bb1d304613583303b0660c60cec580b17604e5181317602c1980984d60460cd358bb01698049b8300398011b830460932d306604606676601992330dc00cc1d85d83b02300661960cc9183301602602c06640992306617608c1d8230662ec01183304632c11800330073208c00003312674c499d300cc623863a8601986312618ce980000000000cc1cd7260ec00b08b016185e72602c0980b06602c4583311604602c198318000b4d60260cc458bb007300c6dac02602ec583b187e0730026dac18c0cc05a0cc0584d600cc0160ec2ec0581301648c08c0581980b0cb06602c03300b58b00b06611604c1d80580e632c098006622c0980cc058330730260cc6138130003302608b0260ec19a6b0260cc45904601618db98630130660069ac01301600c04db992301306300cc11a6b0469ac00000cc813a0601981304604d358000000330c62ac31a2b00cc318930c63cc54300cc318930c674c0000003308b0260ec02c07319604c003311604c00330160cc1cc09833204c000cc09822c0983b06648c0983311608c9182300b0c6dcc3180983308b4b6004c198130160230136e648c00983306303308604c1981304600c50300cc098230269ac0000330430003324610c0cc218019821808c00033073046066023006612d80060cc0185cc04600c198318006010c0cc10c0180012d86304306684302600c098030430060cc018330032e60034b608c01896c00c19803246008c0060cc00c10c00c10c018732cdd69960e1cd6980304300657f915de8630e618d69800310600c4180e6031811ce444fa00c398035a63e38030c6141d000c2cbc5d8ab2b9c001912e15600308600c2180308600c2180308600c218f30000317ce2d9cb2703995ee56f86310111e00607304ff0218232b5c0183308600c11aab70624dc1843) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := rdLv WT 10 48 0xac1c00cb70009a60ac1c00c022dc006a9da90ac1c00c022dc0070ac1c00c022dc009d9c2b07003008b7001a770ac1c69803008b7001c2b07003008b79d40070ac1c00cb700400269c2b0700300801001a770ac1c6980300801001c2b07003008b70000870ac1c01c03008b7001c2b0726a008010000470ac1c00c010014860ac28004000102260ac1c00cdc0040060ac1c9740200400011c2b0700200400010f172b42b07003004000109a80ac1c72c0200400011c2b07003008ab001a740acb1070020040079d02b0700300400269e740ac1c00c280040072b6740700300801001c490ac1c00c020067300202b9c803008010004079c41c00c020040060ac1c00c029c00061242b0700300400969c2b070030040068582b2c41c00a280040070ac1c00e2800400269c2b070030a2280040070ac1c00c020059d061c2b071a000c020040070ac1c00c021fc00061c2b07003008014601870ac1c00c0200558061c2b07003008016681870ac1c67c0300801001c57070030080100018736c1c00c0200400679e6f36c1c00c0200400736c1c00c02004003c5cc536c1c00c0200400736c1c00c0200400089cdb2c41c00c02004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1886 413 0 0x616535806636dc31b0b00cc6cf8634d60000000000cc1cd7260ec00b08b0160130160cc0588b06622c1cc05833063000165cc04c1988b401cc031b6b00980b8260ec05883039804c1988b0e613588b073002704c222c04c198b983300b03302619618c0130660d6f013066b9b0e60160e600b8260ec500b0662e60cc0980b0660c600160cc22c0983b0665cc098331164398058636e618c04c19845a6b0073004c1993580b01cc0583b0161cc058330161cc198130160cc18c000b06618c5586345601986312618ce18632e618cb9806618cb98632e60000006624dcd87300b0e608c0168ac0180b210c058030662e60cc0980b0660c600b03300b0060cc00c1980308604c00c9181306622c1198304601618db98630130661169ac02602301600c1980306622c3984d622c09823002704c222c04c198b98330160318198010260458130760ccb981306622c399730e601618db986301306611648c00983300e6009800cc0430660119058330460e608c0025b2f325ac4b60cc3865e6349c01981c316b01ee0cc1c30660000e18330ecd5983304ac3b32560cc56600cc2560cc2b31c30357dd9804ac70dd980e1bb30000000825b0aacc25b0330d0d2d959925625b02495800003430006617603301320b066004c0184334bdd5800600464b600469c34562ac499158ab2019800603300320b06600180025b12300608600c12d9c3048c00302600c0980302600c0980302600c098003096c01c3000c012d8bb2ab093096c1cc48c023000096c318ab0c63cc559798331265e600ab4b60ab0096c056625b2b3066e0c199c18ab1c1ab30a714c256706acc19b830667060060cc0192d801843006055608c55b8300001b830ab24600c04c00c219230c6dac018132e60cc00cb9811801980184304600c0000033000c1980302600c0980302600c00000006600610c11803000000cc00306600c0980302600c09803000000cc000602600610c01809803086001891800c04c00187b00301300668fb6b00cc1c301997992d60198386001983860000000cc096c5d87300cc4983992312d873002325b0c62ac31a2b0665cc318198930c60cc3196b4b618c0b58318b58634b60018c95896c959b98631b989b4531360cc5cc0cc5cc0ccdcc19ab325612d9b984ac19b730666e6033011833023198e10c06602318be04c08c0000cc02ec003345d81300604c018198012d8730130e1aab1161cc65f84307312d8730133860c61cc918398139460e62461cc21823006608c04c003355600c118cf708600cc1180300cc1192300608c62b8130118006604633bc2180cc046313c098118066023066046335c2180cc046309c09808c0182180300cc0730033439800cc073000cc096c39809870d5588b0e610e5184307312d8730133860c61cc91805bc1cc48c3983304f601983b337c001983b5560460ec0661960cc1d8330160e602c066b1607603301d80cc05d84319610c000cc0418cc70860001983b1760ec0937561cc1d82307602303b0460cc9ec024c19d8b087300460cc4f60460cd3d843008c018cff00937060073046aac046e0c24d55a0cc08c0ccecc03314b00330760860ec08c0198658335560cc0583980b0199046aac1982308608c1d8230662ec01183304632c11800330073208c00033) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := rdLv WT 10 48 0x6a4ba0700300801001cba07c1c00c020040072e81c00c0200400021cba0700700c020040072c8ba0700300801001c2b0700300801001bd72e81c00c0200400395c972e81c00c020040072e82b0700300400269c2b07001000b92698490ac1c00801000b970ac1c9ec01000b960ac1c2e0020040058dcb20ac1c2e0020040070ac1c2e002004009e9c2b070b800801001b076d02b070b800801001c2b070b89e4020040070ac1c2e0010009a60ac1c2e002004003adc2b070b800801000e771242b070b800801001c2b070b8008012480070ac1c2e0020040056dc2b07c1c2e0020040070ac1c2e002004006bdc2b070b8008010027870ac1c698b800801001c2b070b8008019dc0070ac1c00c02004006c1db40ac1c00c020040070ac1c2e00200400655c2b070b800801000e5725c2b070b800801001c2b070b8598020040070ac1c2e00200400089c2b070b800c010009a70ac1c2e003008012480080ac1c00c02004006bdc2b070b8008010000870ac1c2e00200400079c2b070072e0020040070ac1c2e00200543001cb20ac1c00c022dc0070ac1c00c022dc00395c970ac1c00c022dc0070ac1c00c022dc00089c2b2c41c00c022dc007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1917 440 0 0x5afb04306622c017602adb580ed04c1067a78bb10604303b04307604f64160066193406602c1980b27b000cc20c27b05d80b17602cf6d0769ec8434f60ec1997d83300b0661560cc2ec1982181d82183b066bec5d8330833262ec02d6e62ac198ab06617613d82ec0584306610c06603b01980bb08632c2180019808308600660ec5d83b024dd587307600c1180cc118030662e60230660c60cc79803046409800ec04f6041811833010c1181997d83307605583382611060400860cc218335f60860cd2d802ed7d8bb0156e0c00830218000cc498ab12670d7d855afb0c62ac318f35f6156bec000000665e63c5cb580000660000e1800cc00070c0cc02d2d8334b60cc68c658331960cd6d603b12307602c98db58336d60cc0012312d833001968331960cc12312d8330000065833004b60660024632c06603b3b5c0cc18300660ed0230760330cb0660ec1980b0730160cc207603301d80cc01760cc658bb000cc03062ec00cc1d8bb07608c31b0e607608c0cc118e4f4b60118198230cb126210e608c05833071b80760466362ececf7d61cc7478bb008c1992d83303b0661260cd0162ec87317602c1981182ed2d81183345d80460ec11b1b00937060073008c03b0118330762ec198bb18d83b06624c1983983b0161cc05808c198230066449b1b00cd8d8ec73060199d0e12660c000000000198c187318d83b00e60760160cc96c1cc08c1d8330930730760cc08c0e63060ec0c18bb0058730160cc96c2ec08c058330930001696c1cc1998317600e624c1cc19adac07602cebf07602d8d81cc118330460cc1cc60c41d80b0bb07602c1992d940590460160cc24c0002c18d833002ce5f03300b07617602c1980b408c0581980b0cb06602c033080581d8bb0e60ec02c0398331961cc00cc3061cc06602c1981cc00664399830e6bdb1761cc1180b04602c08d0761cc8bb0e60ec1992d83300b0661260cc08c198118331830e60161cc1180b108bb00b033016379d2d808c0581980b0cb12600583306ef80b02ec1183b06696c1183317608cc18126dcc498118330bb40e602301602306630602c3980b0230160ec058730160cc058730661cc058330161cc000b03b02331b1762adf5810601180317306607606608c10c198318331e600c21902600219730230669ec2180460ec11b1b0093706007304600c1980303b1760ec1186361cc0ec1183304652d82303300126421cc081183300604600c25b07308b01184b60cc0ec198498334058bb21cc5d80b06604612d8118334b62ec023066011803046aac024dc1801cc02300ec0460cc1d8bb0662ec4b60ec198930660e60ec0587301602306608c18d8330230333b300cc18300cc1d85d83b02300661058330160e602c066411a5b06624c558934560198934b624d2d801986312618c79a5b0934b6000001980e602ed02300696c08c0588b0e660c398637b622c0982300268ac01813210c098018b983300b033046018c0260cc00c198830e612d8bb0e608c0182300604683b0e645d825b0660160cc24c198118330230663061cc02c39823016211760160cc0594b602c0cc00498080b02ec1183b06696c1183310608c9180230660936e624c08c1985da5b039808c01808c1992d80b0e602c08c0583b0161cc058330161cc198730160cc058730002c06603b03301358cb2e60006604c05813016c2cdaf0033076026b07308b3eb0730662e60cc0ec19831833405a6b204d3580b06602626b2e60e60cc9ac0730761cd858730c60cc3183336fdc1800e604c198130666160cc1cc0ccecc0334d66c38198c2c1d83980330cb0665cc1980b013016033204c30b0e60ec4d601cc0cc658730006600730033) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := rdLv WT 10 48 0xac1c00c0200400731c2b071cb008010000870ac1c01dcb00801001c2b071cb00c020068400202b071cb00c0200400a0e02b07003720010009a70ac1c00c2872001001c2b0700300801001ca70ac1c7240300801001c2b0700700c027200070ac1c00c02720010025b8a082b0700300801001c970ac1c00cc10040071242b0700330401001c2b0700700cc10040070ac1ca040300801001c970ac1c00e7f0040071242b070039fc01001c2b0700300400a0182b0700700e7f0040070ac1c00c021fc000f5c2b07003008015b83d70ac1c00c0200400385cc525c2b07003008010f602b07003008014603d70ac1c00c020043f001c2b07003008010003e725c2b07003004000f49a815c1c00c02004000f5c2b07003008015a83d70ac1c00c0200494001c2b0700700c010003d26a02b070a001c03008010f60b22b41c00c020043d70ac1c00c020043d3c5cad0ac1c00c020043d75e0c52b42b07003008010f60ad07003008010f4e572b42b070030043d269c2b07003008019f98ba0700300801001bd72e81c00c02004009f5db42e81c00c020040072e81c00e7c00801001cba07003008010002272e8b10700300801001cba07003004002698ba0700300801001bc7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1601 490 0 0x8b0e618d11604d3581304601300608600c198b9833006046031804c198018331061cc25b176002642181303300309301302181303310608c9182300606611260bb4b601301180302180304302300610c08c0980301300604c018130230c62ac31a2b00cc318930c670cb98630b986300000332e6003313689626c03321ae867a5b00cd3ec2e6863800199830934000c198b980302600c198318000184302600c199230260cc45823003218c04c1980980306600c1984302606622c11973046006431822c91809819813006023000604c01809801813006025b0860232fb04618c08c1992d803980306600c198012d80ed2d85f632c198cb0664b690a70165ed7da5b427dc18337060cc01734853a5b4c6bec658331960cc5cc0762e60ec05898cb9b6b066dac5076096d01731960cc658336065cc12d80b4b602db98336e60cc0184302600c005cc3180983308b4b600985cc018330060cc04b610c02317d8237060460cc96c0980302600c21afb4b608c018330060cc00602600610c0180980308600602600c5cc0062e60030130006012d80002e600000000001980308604c01825b0465cc1180186337301306604cb9a5b009808c00c1980306612da0981304b6aaac45c131e4e10d11602625b1c4e1cd2468318c0e48c41a373c09a20c12d9f5b8317306641b7d63c7c21beb00312301f592d83b00a96d0f975f5833006fac21823400c5cc1981d8198237d648c198318331e600d1b9e04d0060cc00c0cc86f4f60ecaac10c08c199d981981317d80cc018198b9aab0060cc7b3843066003123066387c1180199230060cc6e381306600c4b608c0198232e608c0184304600c00006600c04c018330460cc10ce08c0cc11802fb00331732fb0217d2d83317300608600c000066002e6066427af30930668ac559c312742cdbf096d409825b41355622d1e7e10d11602625b1bfe1cd2468318afe48c41c131aee04d10604b68362e6066f6db99ed80189181ed8d6f026f6c20a96c05a5b0168ac01a3cfc21a0062e60cc02c0cc11bdb2460cc18c0cc01bdb013401807faf6c0183300606608fd0b3cdcb583183338624c7986300b207d35891803b06613dafb06600c98335f73cd7d8335f6000cc9ec1da7b03b3e3dd5d9301d8230eac03b03301d8b983b7060ec61180ec019c183319704d5f583b40183b013d88265f608c07d60664f60ccbec82602c9ec058beb4f60198909e9eca3664cbec1991580000330096c00000cc001730000000cc1d82ec0ecf5f7562ec0760ccbec198430760cc2ac19c130162800ec04f604180860ccbec1981d8198430cb15610c19c13088308602c1983c7c021afb0430669ec01ede2ec055b830020c0860cc0bb076009ec1d8331560762ec1d85d801d93da0cc2ec0ccecc0331930330760860ec2ec019865833032602c1066bec1980bb066017606632c5d80019819317600066855a7b00ccf570ab326019a7b1e6e64c0000000001983b083076ba307602c1d80b0bb03b00b0660ec418331060ec4183b0660ec4183308601d80b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := rdLv WT 10 48 0xad0ac1c00c010009a3c60ad0ac1c00dd60040026a0ad0700300400268e572c8ad070030a001001c2b070030a001000f172b42b070030a001000f182b42b070030a001001d78314ad0ac1c00c280040082b42b07003758280040082b41c00c2800400395cad0ac030a0010002272b42b00d1a0a001001c2b070030087f0004070ac1c00c020056e101c2b0700300801001d5725c2b07003004001009a825c2b070030a0010004080ac030a00100040089c5707003008010004070ac1c00c020056a101c2b0700300801001d470ac1c01c03004001009a80ac1c01c030a0010004080ac1ca180300801101c2b07003008f91018ad0ac03008011025672b42b76c0300801101cb22b41c00c020044070ac1c00c02004403c5cad0700300801100e572b42b0700300440269cad0ac1c00c280044070ac030080100040959c2b0728500c020040070ac1c00c0200400745c977401c00c020040077402b0700300400269dd00ac1c00c280040072b5d00700300801001cad7401c00c020044077402b07003008010025b80ac1c00c020040073ddce0ac1c00c020040070ac1c72c0200400395c970ac1c72c020040070ac1c72c0300400269c2b071cb00c280040070ac1c72c0300801248008
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1395 542 0 0x559c34560ce85a0ab1260cd158ab1261565f628591589ec0558330ab1260ccbeca1642c1560cc055803317d819827b5f60ce85afb001983260cd7d819afb019afb00664f766d3dd9b4f656675624c756b36225e0eac4da7b019bab13606685cd066e0cac70667560ccb985318c68530665f646dcac7465d2dafb0335f70ad4acce0c19b0ad8767d6bec19958e8cfa31eacd2da9edd5889ed1875f678d7d9e33eb1563eb10acfacbed3d8fac0cc9ec1985f67d70acc993d9930664f60660289d56670d5f678cbec03b30154cecc5f603b302fb0337662fb0661599c31e300335f60003321992b266acc0331598033096c218134b60134b60260218134b604c48c0991170e60268318013025b0032e6003066000d2d811800df5803004b68434b6802182303317306600c08c2183306306600c04c01833003033235d798498334562ace18932e60cd7d833231d599107066bed11f4b687f97d80662e60665f6117e96c0662e62fb06670c0cd2d800cc2e600665cc0cc5cc0cc12d84302696c02696c04c04302696c0989181321ce1cc04d063002604b60065cc0060cc00696c08c006f6c006024b6813046004c018218030662e60cc018118130660c6009819801819829e5ac18c199c31263cc319730665cc19828e4ac8678334b686f973431c00c19800c00cc00c0006600608600c00000cc00300cc8034000003300018230001801d803076003019808c018330460018001980184306627b086019308704c08600cc9ec21823113744bd6ac08c7560460330462e6023204c008c04f73cc1181b011a7b011beb0460cc10c118332fb27980300218332fb019891ae9eca6664d7d91581991580001997d80cc48c74f65f6000cd3ecc9afb0332fb03309b0019800181d819800c1d81980308608c01806610c118000cc1181300604c018098066001b1b093449c0030662e604600c198318006004606608c06696c21804600c11afb0460ab447c041823003000cc498ab12670d7d8ab0c62ac318f35f62ac000000334883a5b2bec0006712c29c4b0a689600033001803301180300cc0006003300180cc04600c0cc0006019800c1180308608c018118034f610c11855a21e04180460cc5cc198030230860cc18c1980301300219730230660093441c0398230060cc01833003096c3984308b008c0cc00c24c219026010c0cd2d843006066011803046aac09343fc0398230061262ac49a2b04b624c0330c624c318f34b624c000033289b096c03324b600006687790cf0a696d0df000cc3985da04600d2d823) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := rdLv WT 10 48 0x2b42b0700200400779cad0ae91070020040072b42b7641c00c02001cb22b403008010025672c8ad76c0300801001cad07003a40020040072c8ad0700300400601cb22b41c00e8f0040072c8ad0700300801675cb22b41c00c020068e72c81c00c02004003c5c2b070033cc02004003c602b2341c00c02004003c602b070030083b00182b070030083b000f172b42b070030083b001c2b071db00c020040075e02b07002004003c5d772b42b07003008ab001cc50ac1c00c020040095a0c50ac1c76c03008010020c50ac1c758020040072b41c76c0300801000e582b41c00801000f1395c1c00c02004003c4e572b41c7580200400395cad2bc1c00c020040072b41c00c021fc00395cad0700300801a34e572b41c00c020056e395cada301c00c02004007314ad0ac1c008010002282b41c0080100022395c2b62c1c00c0200400787c2b0700300801001cad07003008010028b72b42b0700300801461c2b07003008010028a70ae890700300801001cad07003008010024b72b4b10700200400395cad0ac1c00c020055870ac1c00c0200400a21e870ac1c00c02004007844ad0700300801001cad0ac1c83c030080072c8ad0700300400269c2b0700300400268f17
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1467 573 0 0x660ec91a0eca580760033002ab03300230000cc1d81183b1760ec046066046003300130033076026487c1d8019804c0cc04c00cc0ec0860ec2183b00430760cc007606600c0ec06610c1983b08606610c0ec0198aac5d83b004f652c5d80315593d8330f18330cb04322b02183305d81060218330bec0ab06615610c06604306610c0660bb04300660830043006608600602ec2185f6083008601980ec1980bb043019820c0430066013d8a584f610c3f38a7e05d819815624ef62c5d82183b1768ef83b06608c1997352470762ec49bab475c1181da7b066046c6cb9a47e10481c58b07608d698235a60ec5d8630768f79239e81264b160ec901cc06300ed13f0260ec099f6e0ec0231f7c0983b02629b83b00981d8bb076049a38e1cc1d82307602307762c1a0e0ec481260c608c79873000ec04c0ec5d823013241e0ec1180ec04c1da3ce8df8013003b01307604c1d84324608c0181348bc19a0b82691bc1b1568db81192d80302600c0244e08c00696c401843015582301568d38000033ebc2ac21a00c0edc189370600d2d803086aac1180302600dc1800c21a00c0ec118ab467c0181daab04620d0234f60cc21b04c1183b055a32e0ec02307608c1d81197d888304602183b04600613d8930730464f608c126087302313d962c398bb07394617608c13d83b0460ec02307608c1d802183b04606613d8556003262fb0335f60ccbec7d714bc21809ec08304327b0ab32fc21827b1fd88300860ec13d84182193d85580ec08602304f620c08c4f615608c4f64a3006010c0019808c018019873046006023001988ef463d5581d88c3afb3c629617d8f1a3fe0ecaac1d82315580d8005560760660762fb04600cb98334aac0ec118330760cc1d80303b06618c1997d94b07604c7983b00683b02600c00bec0f9e0ec00cb980183300610c0118030c60060ccbec00180bec2ac5d8432fb020c2fb0ab0330bec2ec086fec0180218330032e60060cc01843004600ce18018332fb00003246000601985f60060cc5cc0230060cc18c000600ec5d83b02303b0118030660460760460ccbec0980302600c008cb9808cbec10608c2fb0ab06608608c1997d811803021804605f61cc1181b017d823147c017608c00cb98018430118bec0032e600018019aab07606652c1d800003324608c0183b00cc018098030000cc011803000cc00060000019805d800660106010c0001980130155800660130003305583315606613d8ab0c985580cc5580ce158ab001993d8ab1262d9a26e7c79a5e09375609338624c0661260cc5cc1261e624c8630930664560498ab) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := rdLv WT 10 48 0x2b0700700c240a00070ac0300828004003f1c2b01c020a0010002270b41c01c0300801001c2b070fe00c020040070ac1c0dc0700801001c2b0700700c240080070ac1ca7c0700c020040080ac1c83c030080060acb1070020040002dc2b070030040002c9a70ac1c00c020040002c9a80ac2107003008010000b80ac1c00c280040002dc2b07c1c00c020000b73bc1c01c0300801001c2b0729e01c030080100202b0714f01c030080100202b070a001c030a00100202b07003008014601970ac1ca740300801001c2b0729c008010002270acb10729c00801001c2b07003008014629a70ac1c00c0200400a6dc2b07003008015629a70ae990700300801001c2ba601c00c020040070ac1ca1803008010029780ac1ca180200400089c2b2c41ca18020040070ac1ca180300400269c2b07003008f90002270acb107003008f9001c2b070033e40026982b07003008f9001e070ae9607003008f9001c2b07003008f90029570ac1c00c023e40074dc2b071e100c023e40070ac1c00c023e5d2001e940ac1c00c020040095a02b00c020040095a9370ac1c00801001de60ae91070020040060ae910700300801001c2b7641c00c02001a920addb00c02004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1723 593 0 0x21589b0669732565cc0cc95a15a5cc959732560a656625b4e60cdb992d8334b614d2d853373063495b73066dcc958333732e66e60cdb983337302fb096d7da96c98b823401734c3d0263f7a8abe0cc17319618c5cc3185cd54ce1bbb386acc12b38607762e6accb99c305cc01dd92b02e624c0b989b0431360cd7d8bb06610666c05ddfb6e62ac198ab0661765063d60bb0a610c198430666e600c218130060cc918098198458233160230c6dcc18c04c198130661169cc026023000988304648c05d8231360cd4b60460cc011833049b7302341612602306617696c00e600460458334b980983308b0e65cc3982984592300260cc039831b734160c6013066000260cc9181306608c918236e618d0583302648c098066002461cc45801980e600000000006603475ec0d187304617603302320b12608c1cc08c68e9d96b28b16b0930634561568ac198b981984981983183306337324b58332d60cd2d68336e60cc18c1992304600c098030668032d60cc18c0cc3184acd192b3732d6373ae64aca2c4acdcc12b1368a626c198b98198b980cc5b992b03325b066dcc9580180145873026ad601983981320b0c60098430260ec1994b0260cc4182329608c02c31b730c60260cc098a5804c046026dcc0260cc18c04c019230260cc11923046dcc0992308b1760260cc9181306608c918234b5c099230265cd12b0664ae3191ee9ac4ac066004c01821806604c91811813006001300610c1180300cc5d823003319608c00cc01cc0011d6323600cc0e180660460198048c1183317608c066011833023003301cc118019801806600c01980304600c01992309678000c0cc018033000c00033000312300301980180cc00c0cc018230963800060330018001980000c218230060198bb046000330073000237660198930662ab0199d98066ab600660860460cc5560665560cc2181183317608c06601183302300cc1cc08c019823024c558933860198ab12601986312618c7980000199698330730333b300cd69a54e006600c10c0183980330cb066b4c1980b003016033200d6983300608600c3983317601cc0cc6587300066010e60000332430ab48601986315618d2180664adc31a52e00000000000cc20c19801694f8033005803043001ad307301606602c32c1980b00cc02cfec02c1980060160398cb006001980018330730060cc01cf3006000660062d30e618ded803073000ded831801bfb0800c199858030160318000d7361cc02c1cc0168a79cd80b7f600c05908602c0183330b0660060cc18c0160cc00c19800361600c1980321cc02c31b730c60060cc00d00730036e6001831ad6c0580e600608600c1980b0e60cc00c19831802d14735b00580306600c198430760330c600c0ec1980034a3c1d80000cc2460ec00000330000001230330bb0460ec000000330762ec3983b01cc00000003300610c1180300330bb0460ec000033001cc003308b0260ec0033104c3983b01cc00000000000cc401806608c00604c01833) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := rdLv WT 10 48 0xac1c0dc2800400021c2b07003090280000870ac1c00c600a001001c2d07003008010000870ac1c0dc0200400021c2b07003090020000870ac1c00c6000801001c570700300801002aa715c1c0080100022615cb10700200400615c1c00c02004007bdc570700300400269857070030a001001857070030082800400715c1c00c0200400705dc015c1c00c02004007aa41c00c020040060ac1c00c02006a860ac1c00c02006a8001c2b0700300801002a77a981c00c0200400615c1c00c02004008a5c2b070020056a0002270acb1070020056a001c2b070030056a0009a70ac1c00c280056a001c2b07003008015aaa500205707003008015a80070ac1c00c020040005cfc80ac1c00de500801000fc80ac1c00c020057660ac1c00c0200576001c2b0700300801002a470ac1c01c03a8c01001ea2070030080100182b0700700e610040070ac1c01c03008008d5c2b0700700c2800400a8602b00c28004003f182ba80030a00100182b01c280040008982d0700700c280040070ac1c00c2800400141c2b070fe00c280040070ac1c3f80700c280040080ac1c01c28004001f9c2b0703701c280040070ac1c0dc0700c28004008
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 2171 619 0 0x8861c32e69ed8e192d910c85303db0537e21825b0660a60ccf6c19b734b60ccf6c19a15a5cc959732568569cc29a730a67b618c7b65cc1ed829af0ad3989b0662e60cc14c0cc9cdb9a7303315577b69cc0ccf6c19a21a25b386bec4d8a77c4344d8331730660a60330f6c70c96cf6c4b688696c29a5b0a6f6c19bdb066b730662f6e21bdb066f6c1987b61063367ac5060bb0a62ec2987b689b3d6527c219eb1360ccbec198298330ab0661760cc10c198830e648c0e64b60e62ec3982300608c019ed811a26c39948f176096c198298330930660460cc08c1988b0e65cc3988b02608c0984e600270ac28fe22c04c198b98330a604c19801303302641618c009833270c4b670d158034a4f8434018331730660a606608ded80096ca70c299c30a604c19bdb006813006f6ce180306600c1987b64b608612d82188b08648c5d821c930e60ab06308301300860155815074b638600091855612d83860918000000096c1c30bb5560000000bdaab0bb556012d8ffe3862c782f670c5d80ab52bc043496c2ec1cc2188b08301300860012d8e186315618c8184b638618cbcc2ad7984b60e19030632060ab0c696c00038618c00825b12aacc70c125b0000c2b256519d447566012daa90ac959c312d89c356638618c04b6aac45a421a22c18c1225b8563864ac0992385620d4098831fdc70c587204c57f5562ec55a010d0270ab013496c2ec1cc2ac18c2192310610c81300434b6026aab08602ab17602ad004c00c021809a03e15622c10c458024618c10c4580b9824604181310604c4180e603180860b980386009803043006009180304300602e6091800604c0181300604c0181300604c0181300060b98038602e60018b98030660118030c600c19800060b98038600b9801973023000185cc0230060cc18c00060198730431160000019810601980e60000001984b61164b60e1801308604c4584b600e1805bc0260a1fa5b3865560663862464b638624600012d8bb0118198930461cc1184b608c56f0e608c25b4561568ac198b9833070c1983183325b1c306312d801c344b670cf6ce183db13687626c025b0667b6066f6db983312d8f6d2cc96c00610c9182300604cb9803025b010c25b0070c01304325b070c0134c9d2e60cc31940f06645cd4c7c1980181986306600608600c012300608600c05cc123000c0980302600c0980302600c09803026000c173008c803405cc0031730060cc02300618c018330000c173008c803155c01730032e604600030b980460660c6000c022c2e602606611608c05cc3180983308b4b6013011802600cc0bb000000cc08300cc24617620c000000330bb04626c2e604606617608c5cc0460b9809305da5b039808c29808c1988b0265cc08b04602e604c22c0992d833013011804c12b1734b6004f1cbec26ee4b60013571730bec1540004000004ac2e6000000cc00012b00000003300275f54d5984e3c4ad59817338604d3c2a9ab300f792b0776004ac40005cca26c19abec9dafb033276a99b27666c9d90adb9dfb373066dcc199b9b0ac14185350614c6e60cdb983337345b0959ab2566e65adb989b792b6e716c9594984ac2989a3b7325626d16c4d833095973095814cb98199b9825696c198958198b732560cc4da2189b06612b2e6066a21a62c9598b2560a66e60c64acdcc8864e6bdb4e614d398531b98336e60ccdcc12b0664ac14c4ad35f4e645b136096c2566e63864ac19b73066acc9584b66e64ac19b730668b612b2e64ac14db9a5b0a6096d10c2565cd22189b066a5b25696c0cc95814db98198dcc24c495b73066dcc9583344325b429c430a64b6373066dcc199b9895a5b0660a6dcc25614c958334b697325b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := rdLv WT 10 48 0x25c2b0703700801001c2b07037598020040070ac37008010002260ac1c0dc0200400089c2b0703700c020049200202b0700300801000fd70ac1c0dc0200400079c2b070370080150c0072c82b0700309002001c2b0700309002000e5725c2b0700309002001c2b07003090020002270acb10700309002001c2b07003090020011b74442b0700309002001c2b07003090020011970ac1c00c24008007f5c2b070fe00c240080070ac1c00c247f002001c2b0700300801001fd72cab40700300801001eb30ac1c00c020040070ac1c7d80300801000eb80ac1c7d80300801000e781242b071f600c020040080ac1c7d803008012480080ac1cac80300801001c490ac1c00c0200400ac602b0700300ab00040070ac1c00c0200400abdc2b072ae00c020040070ac1f070030922c001c2d07c1c00c280040070ac1c00c28004001a1c2b07c1c0dc280040070ac1f0700309028001c2d07c1c00c020040070ac1f0703700801001c2b07c1c00c02ab40070ac1c00c010019a269c2b070030a0010019a70ac1cab00300801001c2b07003aac020040066a02b07003004006697970ac1c00c02004006697980ac1c00e2c00400669c2b0a0010000808982d070030a001000087
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1804 689 0 0x1768234b602306696c5d80460cc02300608d55808d058024dc1800730011805d8118331362ec198bb1c31362ec4d89306624c1981cc298730a602306608c70c4d8176070c3b30661cc5d87325603980003b306608c198230660e1833000070c1180c8c03860cc3b30334b60cc018b000cc4d85d89b02300664163860a60e614c0664119c30660e63cc1cc9585322602ed02300670c08c2988b0e662c398637b622c098230009a2b00604c84302600c198b983300604c0cc1180630098330030660930a60730530e608c098046845d81183304652d823033008c0981982320b014c0230661c30a61cc14c01cc298730a60cc298730661cc05306608c70c29808c19823019822c0cc04e604c298130a6c4d6574165cc00330b98003311609cc1cc22c9cc9583eb0730662e60cc22d0a676c8133b614c19831819809876cb983983327301cc45873626001cc318330c6c16e0c1cc098330260cce0cc4c0cc2e63b6b178333b300ccb9800cc62622c1cc0cc298098530199058332e6019902618987311627300e60cc00e682c3980033073000660e622c05308b0a784c14c3930a60260cc2988b06622c1cc014c0cc04c0a65cc04c1988b401cc01385622c09883039a0b0630130660636d6000988b0e676c3988b0730261398009c2b088b0130662e60cc29804c0cc099058630260661026073053073029e1b05339b0a70ac458a0a60cc5cc1981300530330130660458334c3cb980981984590e60a61169cc01cc18db9a0b06301306604c198002614c01cc298730a60cc2987306604c14c76c00530e604c198131db0a624c298730530e608c0980468ac01823210c118030662e60cc0980a60cc0182303302608c0183300300cc0860cc2180cc1760860033041843000033017610c6584300066020c218006600c4189b0c60cc0188300614c558031160cc0188b003013003086dac31ac3e00c098531e68330068e1a00c2181300601980e606632c09803311604c0cc0e604c19800136d648c018098018430c600c09819800600019800606600c06600301980302608c0018000cc000060012d86300306600192d80e1811604c1980e622c00983307302682c0980cc098330004cafb1360cc0506bec198afbafb006666d019853033283000198b9833057d80660aefa5b0332fb06614c0cc96c0f3573c198f300198bec4d829806612d8b98000ccc8d2d89b066114b603352d80cd2d83332300c5a000666265cc4d83301399730666260330a60664e606697300665cc001989b04313614c198bb5f62ecf5afb066416006619b406614c0cca0c000cc398bb0e626c2983300e64161cc00330e63161cc06614c1981cc000cc4580983304602600cc4581301980260cc1cc09833000997d84b60c68ac2ad15806670c24ce180660c60019973000665f612d8198b98bec4d804b601980b980308608c0183324608c1984304600c4b618c08c1982302600c098330460060cc01833003066006bec099730261cc09822c2ac0985cc099c30730009819a04c0cc5970260cc18c0cc01800330260330260cc0262fb026096c1cc0980cc002615a702b302aee2e62b30796019f1730541d5980ab78e19730287e3860800002e6a0d4cd9eb336566a8cf58f6e15aa0c29a830a607b689b14ef54189b0665f60cc14c199ed8336e6a0c199ed833) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := rdLv WT 10 48 0x4442b0700309028001c2b07003090280011970ac1c00c240a0007f5c2b070fe00c240a00070ac1c00c247f028001c2b00c240a0010002270ac03468240a001001c2b07003090280040046602b070030a001001fd70ac1c3f803090280040080ac1c00c0220001001c2b07003008281fc0070ac030082800400451c970ac020a0010002270ac1c00c020a001461c2d07003008010020b70b41c00c0200400419d070b41c00c020040070b41c00e0a00801001c2d07003008010002270b4b10700300801001c2d07003008010010574442d0700300801001c2b07003008010020b70b41c00c0200400395c970b41c00c020040071242b07002004001f9c2b07002005301f982b07003008014c182b07037008010016372c82b0703700801001c2b07037008010020770ac1c0dc0200400491d070ac1c0dc020040070ac1c0de0600801001c2b0703700801000eb70ac1c0dc020040039dc490ac1c0dc020040070ac1c0dc0200492001c2b07037008010015b70ac1c0dc02004003f5c2b07037008010020570ac1c3f83700801001c2b07037008018100070ac1c00c0200400491d070ac1c00c020040070ac1c0dc0200400655c2b0703700801000e57
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 2200 725 0 0x2997306642b531be9cd856a09b0a60649d88742b1b58631b5c2b36b066dac199b59415398534e614cf6c318f6c9583db85626c54e626c198b98330536e69cd5577b69cc0cc5eda73066b1ac2989cc029e1b014ce6c29c2b136282981985342b2e614c19b73005303339b06651360cd35725cc0cd555414d10c1398534e614cdcc31934746e710cdcc19b730666e625614d139853136409cc0299db0014c199ad853066d6c19b5b0a6154d7d8271e4ad85f3861d985532aee134f2562e60330b98003b303302e6ecc02e60665cc1990cd5984ace18001992b066433025600330958000cc4ac0532570ad4436e60cd12b0531260538d614c4e60531cd8535f626c6358298198530b9853066dcc00a60660530667360ccb983352d82992b7b64431360e1896ce1beb38612d833006fac2182340cc5cc1984d8198237d6012da9c34098f3401acce8130061f580306600c199c312d9c342b386acc70c318096d5588b8565e3c21a22c18c16af225b470c95813246883599d02620c8171c3183c813181c2fb096d7d9787086a5b2d4e08d002e6901ea2ff83305cc6586317312600acc70d5997d9c307865f6aa64ad7dbc31c300786acc05f624c1c3066bec199c306670c066070c19aab0060ccbcf84300cc48c19969f04606605cc198132460cc01acbe0cc2e60663860cc80306626c17604de4b1362ec4dbab04d8332fb06610c09b0670ac298a26c2983304306610c1eb17610c50604180218332fb06626c2181984320b15610c19c2b0883043066102f0e10d7d8218330860cd41805e9c5da0b0ab04306602adc180106008605d84d8331362ec1984304d9eb009b17626c2ec26c5d84306610c7ac4dafb1eb40cc5f60667660198cd801989b04313617600cc82c19819b0a608335f60cc05d83300bb0661760cd058bb0003303362ec003311610626c20f2189b08614c218530bb74626c10c14c1989b1060cc4189b10609b1060cc10c198218330435f60860cc45802ed058558218330156dac20c21a15820d5c717620c010c4d8bb08604989b07302300608c06608c018331730118330630663cc01823204c118030660060cc218230435f62ec218a0c083010c19808608c0ccbec1989b0860cc219058ab0860ce158441800218331086bec0860cd2d802ed7d8bb416002adc18010600860a696c19a5b06635670c199c369b6d609b12313614c98db58336d60cc0012312d8330e183304b60cc12312d8330e18330aac4b60cc3860cc1230096c001230660004b608c19803043006096c1992302306600181300604c0181300604c0181300604c00192d80301980e1803066001819826d7474b603312d862c006626d02313603320b09b0530730a6033208c4d80cc136033005d9058bb0003317603162ec00331362ec4d804989b01cc1184d8230330465b3d2d804606608c82c4988439811833082304d8119918bb33dbeb0bb0e65c3c5d87d60460cc96c1984d833093214c5d90e62ec2983302305dad4e08d2d8118330460cd17601189b046c8c04682c24c08c19824dc1800730011805d8118331362ec198bb24b1362ec4d89306624c1981cc298730a602306608c92c4d8c581cc92c4d87309b00e63a30e60a60cc96c0398330930398330230660bb1130a62ec2989b03162ec29b9317644c298730a60cc96c2ec08c00a60cc08c0a696c1cc1998b17600398930736636d601cc29ae7e26c29b2303982306608c199b583992b1130a644c226c2985d8730a60cc96ca14c8230014c0d2c118330460cd2d83312d8c8c1980a6b6f801989b0bb0a60cc29a04614c0664160a600664118530668733161ccce6f6c1cc5d87304614c118533db02344d87322ec1cc1992d8330530661260cc08c1981183304985303982987304614c023422ec08c0cc1196774b601181982320b014c11833082302ec1189b06698ba5b0230330bb04662c024db9a0b09302306608c19817681cc04614c008c398898530e60a600e614c3985306614c398330e600898530118330460cc218119918bb156fac083010c08c198b983300610c0cc118218330630663cc01843204c00430465cc08c19823066a0c21811810c11b230230c60460cc126e0c00e600231362ec21804989b01cc1184d82306608ca5b046066008c0cc119058931087300460cc018118032460bb25b0bb07308b0fac1184b60cc26c1984990a62ec87317614c198118bb) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := rdLv WT 10 48 0xb41c00c2800400395c970b41c00c280040070b42b00c2800400089c2d0ac0346828004007ad82b07028004001f9c2b07028ad4010007e70ac1c0a0014c07e625c2b07028004001f9c2b0a0010007e08982b46828004001f9ab60ac1c00c280040070ac1c00c28ad401001c2b070030a0014c18b20ac1c0dc280040070ac1c0dc2800400491d070ac1c0dc280040070ac371e8280040060ac1c0dc28004003f5c2b070fe0dc280040070ac1c00c2800400491c2b0703700c28004004921070ac1c00c2800400741c2b0703700c280040080ac030a0010002260ac371e8030a001001c2b070370a001000e5725c2b070370a001001c970ac1c0dc030a00100202b0dc280040008982b070370a0010002270ac3700c2800400089c2b2c41c0dc280040070ac37468280040060ac3700d1a0a001001c2b07037004001f982b070030a001000fd70ac1c0dc030a001000fd80ac1c3f83700c280040080ac030a0001782260ac03468280005e62c82b0700309028001c2b0700309028000e5725c2b0700309028001c2b00c240a00008982b07003090280002270acb10700309028001c2b00d1a0902800182b07003090280011b7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 2529 813 0 0x13650626dcef5f67ad7d9eb2fb1563eb10ac0fac0cca0dc1a830332fb0661360cc5f5a830660c2b50614c199f58334b6a0c19b8325b066ab35f60cd7d8335660cc96c13696c4da5b739d7dab35f6559b83066e0d598332fb156383010ac7060cdc183338306606b9d0895982fb03b3005530003b300bec0cdd98bec19800000acc00330219ab3000033012d959896d598337060cce0c70c8b612b3835660cdc18056625b566e0d2da2d92d9b98e1916c4d825b095833373066acc9592d9b984ac19b730668b64ac4b64adb9a5b029804b60cc1a18331c3066acc92b12d83306860ccaacc25b4198d0c19949581ca704b670c19b43025b0660096cacc4b6acc19b8306670638645b0959c1ab3066e0c00acd7dab370696d16c96c3b35660cc12b0ecc9583315980330958330acc70dd980958e18394eecc0386bb3000e180000067a4c0cc04ac00000003300e1801980005665cc199732b312d89b12d8330159896cacc19b830667062ac706acc29c5b0a622d9c1ab3066e0c19a2d92b12d92b3730c63731368b626c1984acb984ac0a612d833373066acc95896c29a5b0a66e612b066dcc1980104b670c19834306670c0d0d2d9599256012d8343066556612da0cc01a1833292b004591b86e96c19a96c019a5b06603160cd2d80019a21b85e6bdcd77b23705cfaf3d9a977d622181f5b8370bc1992d83309b06696c0621a14c199f583370bdf5b63ea5b06696c833214436b9cd6fb23703db07470624cd47b830110c7060cdc18333835500337660019e936a1c0aade7add3a00000000066886d3b9a573169ede73348ef6c8866e5c2981ed8310d1360cc96c198298333db066dcdb970667b60cc88626c19a6ee52d819a8869c79a2f3168299b989326de9a1f6e615d76e5ca218531b98336e60ccdcd10daff35eec8d59b235667d62acfac22181f5b836dbc198b983309b019beb4b60cc96c199730a6310d0a60ccfac19c436dbd59b6cf10db176bbdaaf6a5c26c19910d6dbdf59599730665cc83328304da83136a0dae7646acd919598e0c499c1a2185388614c4431c18337060cce0d2d833136c43566daf89b6cde21b5bed53ab36a3c2fb1c3003b33860cc005cc000ecce18033005cc066ecc002e60cca8ac0cc70cb65ed87a0337660cce180330350e70c033697cd1b8f31587537f40003313710d13612da7d63864b622181f5b83096c1984d8333eb0660c434b614c199f5896d56696c19a5b066acc1992d84d8337065f60cc89b8862b35f6aacdc1833706acc199c184992d80886383066e0c199c1a5b06626c19b8322b31364b602aab307660acc9a77695c9c7b45e4ac000001d98331599c3019976612b386176603230334b600cce1819a5b06603160006632312d819e5b0660c58530419a5b06602b33861d981c3066004ace1800766006624c38664696c4dbb30c8c0cc96c03352d80cd2d833018b000332ab3003376600199c300199599349e689c958000000006602b33860199d983376670c0660e1800cc012b38600006625b1559825bd26419ab324ac4b6691cd0f92b0001a1833004b60cce1819812db43066096c0cd10d3164acc592b3db0c67b6221935f0a607b6bec4d8c4344d8331730660a60337b696c1992d8336e69c38333db0664ad549c3936788682981992d833256942992b53872aff10c55312b00000ecc95803300173766000b980cdd9800025600665cc00000000033004ac00660256019826c0cc04e65cc19a2e614d89b2ce0cc97300199730006626c33be2732570ad9574e6c639f59db1f592b07d6e0d3983317306613685315398530667d60667d62735619730665cc19ac30664e609b4e626d39b3aec4d61b1358698df0a6cc3c2b64fd8bf7060cdc1833383c163838567060cdc183338325618cbfb29ec4d937320ec5bb14e4ac007660ccb9800003b30663132e6033497320bb3018981997300cc5cc19a7362bc00ccb98003318985cc0cc29973429a0ccb9820cc3132e626dd986260662e60668b98534e6c4f819a5cc019973000662c32560066ecc198cbbb28eb0cc7fb12e4ac0000006625600000019c2b544d8298c4d92f029e13014c3930a6dac298331730669cc80298199c9853) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := rdLv WT 10 48 0xac030a00100114625c2b070030a001002ba80aeb900c280040060ac1c00c28004001d1d0725c2b070030a00100202b070030a001002187314970ac1c00c280040080ac2800400088e5625c2b0a0010002260ac03468280040060ac03110280040060ac03110010002260ac031102800400089c2b00c28004be08982b00c280051808982b00c28005180002270ac1c00c440040060ac1c00c440a001001c2b070030a00146182b070030a0014600070ac1c00c010004360ac1c00c280040010dc2b070030a00100158700d1a0a001002b8684403468280040060ac0346828002b760ae0f00d1a0a00060ad1a0a0010002268441c00c280040068442b070030a001001c2b0720f00c2800182b0720f00c2800400700c28004001dc22600d1a0a0010007760b41c00c280040082dc2d070030a00100106741c2d070030a001001c2d07003828280040070b4030a0010002260b41c00c2800400089c2d2c41c00c280040070b403468280040060b41c00c2800400415d110b41c00c280040072c82d070030a001001c2b070030a0010020b70b42b070030a00100106841c2d0ac1c00c28004008
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 2813 931 0 0x741cbec363e4b600067bc5cc2fb096d541730010004b60cd7d92dab35f6005660665cc0000019800056600000006654602b36761cff566e0d79b831b07566e0c45b38306696d51a5b0665660cc5665cc56609b5f6066706acc29a2d8530331706acc0cdaff50615984d8acca6c159b33566706bcc7075cd599c185660cc96c0cc5cc0ccbec0662e0d59829a29853706acc19948e9ed2da56718c5661cef2fb0033be25611875f60fcc12b01edf0005f6040495808000d739598739c0000cebd532560a272b317d83c32a992b56600f6b800bec0e180199730000033012b070c00000000331269c34499c3224d7d80cc00ecc19b95e70c3b312670c1985f64b9ab6e70c9ef8932e68499730000001d9833002fb386359e1260002e617d8283c70d0937660b98070dd9800017d80cc3b33860eebafb766bec3866b3c49bb3386002e6cdfbb32e6003b317d97303302e60f4fbb302fb1c3003b33860cc005cc000000ecc05cc066ecc05cdd9800773cbec358e38600066dc5cc2fb05038e195d982e6070c405cdd985f61d98b99d985f603300ecc1982e617d8140e70c0ecc05cc0cdd99731d9833000bec96c1731260cce182fb05cc49833766019e5b093000017317d833025b13fe24c19a1260cc2e60cc0bec0ccb98930198bec4d80cc2e60cc49800cc1db75f601992d819e5b1260660000b9b34e0ccb980000cc025b05cce183b5ebec198e18357e96c198000667cb98330bec173766096ca0cc0b98003317d89b05cc000661730a62fb0066ecc0cc4b600cc2e60cc00bec70c000017317d803304fb9c30661730660e183300001c30665f60cce181983b2ebec0cc06adce181980b9b31e0ccb9800cc5f60e18000cc0b985300ccb9800332fb096c0cc5cc5f626c0003301733860001980e18000000066056600cc0005663cee70c00000cc00079fc4ac000000033070c00ccb98000000000660025600033000055982563cbe70c000000000000cc1e775f600003305cc1e5f0665cc000000cc01730665cc0cc0012d8066096c83338600000332b324ac198025b00000003315980cc15980cc00159800019ab30a70cc2990cd7d8334b60001992d8332b324ac96c066020025b00000000000332e626d0cc4d83312b00ccb9804b6000664332e60cc256033025b0000cc3b35660cc5532b300001d983302fb766002fb00cdd980002fb0000cc0acc0000000330acc00660056606650626d418f03bb1e13792c1371ac4d8eac13606626d0ad7d89b066e0c09b0670ac298a26c298333ab09b0eff8a0cacd518ab1f5bafeeaba834efc0fadc1a830665f60cc26dd177d6a0e15853154185303317d6141ba0eafb066bec83328304da83136a0ddf7771ddef767dd8773fd70710dc18ab1c1a4f3c29a21ab5e9db8e0c19b8306670609b5063d626c0a0c1367ac01d4f13642986c626c19b63066d8c4da94f5afb01d99d773a8e569c4ebc9d99b0000007660cd2bec0665d9866d7d85d997d8335f60cd41a066bec066bec01980cd8001989b22fb10660cd8530419857d89b76628340ccbec0cc57d8033019b0003349eb00337660ccacc000199d6f3a7e09d9eb0000000003319b4a13790c09b0a626d0ad3a703a30530665f60cd419026c19b6b1360cce8c19829afb066bec198cda4f3d41aa8856dac558dac136057fd59f85636b066dac199b5819826c0cc0506bec19abec19afb006603360cd7d8001994189b50613656613624c1371ac4d8eac13606609b0331361731360cdc181360ccb985318d626c298333ab013656670710e15a0cd3eb5f60cc09b73dd59c43) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := rdLv WT 10 48 0x9707003008010024b725c2b0700398401001c490ac1c00e610040070ac03984010002260acb10703798401001ec20ac1c00c020040070ac1c00ec1008010015880ac1c00c02b0001001c2b07003004005617b70ac1c00c02004005617b80ac1c00e6100400561c2b0700200400afd82b00c0200400afd82b00d1a98401001a11070030080100182b0700300abe001a112c41c00801001a108441c00c02004007a1e110700300801001e110700200400089a110700300800adda100ac1c83c030080070acb10720f0080060ac1c8ce0f00c02001c1c83c0300800ae1a110720f00c0200182b0720f0080008982b0700300801462bd70aebc0700300801001c2b072bb008010002270acb1072bb00801001c2b07003004006749a70ac1c00c7f0009a60ac1c00c015b800269c2b07003004008609a70ac1c00c012f89a60ac1c00c014609a60ac1c00c0146000269c2b07003004005609a78441c00c010009a68442b0700300400269c2b0720f00c0026982b0720f00c010009a70ac1c00c2800400205c2b070030a0010019d70ac1c00c800a001001c2b070030a07f00182b070030a0015b8007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 2290 999 0 0x8cb9808c12d81cc046025b04610c0e60bb2e608cb98118330464b62ec0230bec0930230664b624c0073008c19805cc5d800e624c1cc1986336b01cc2985f60730460cc118330bec2ec03b30460cc0173073000ecc118033005cc1980002e608c1985d823136ecc11833176008c1982341608c06608c1980730004600304300306608c00c10c0197d80001833003173000c1980302606600c098198030260000c5d8232e608c0e608d158558230b980231e60c60230334118198b6e08c19831819803019811801982306602301982313617608c000660a60e6023000cc005cc000000330bec003305cc03302ec498331260cc012301cc198930e60cc118330460cc04600cc118330460cc2ab048c19849833048c1981183302ec00ccb980198002560398000000001981760000198001230bb1060000000198730431160000019810601980e60000001981760199230033000005ec0000000330434b60860cc4584300918bb0156f3784184312308326317620c086003300600bb000cc083003021800003cee033048c00000330048c1980002460066091800000000066001231060019845a5b0130664c601312311604c41813009181cc031bcce01306600030301cc00332e600000000033022c03300300660073000cc0260000cc048c00000000cc0055622c0003300048c0330123003cfe00000000033048c000f2f8000000cc1230660000918198030066043006648c08c19800c04c10c00c1980308608c0180662ec11806632c118006600e60008c70c0066ac694c03304302301980e18430230662ec1180cc02306604600660e6008c2ac25b173000cce18499c31e60c63cc2ac003300096c70c318ab0c65ac25b070d1d855a3b096c3862d60c65ac15618d2d800070c3192d83315624c0cc5cc1983863cc18c798558096c00e194d8fd999d3b5e61561260cc2ac0cc5cc0cc24c198f30631e624cbcd3832bcc19af3066af3401983860000b980000000000330b9833070c0001730bec2e60cc1c305cc3860ccb98001c30668ac2ad15800663cc18c798bec019870c1981730001997d8198498b9a2b0ab45600198f30631e612600019838600ccbcc2acb580660e18000000000000cc01c30330c62ac318f35f6156bec000000330c65ac3196b00cc1c300cc070c0000000003306315618d158019838618cb98632e601980e18000006626c0cc4b65cc1983a6e8ac0330717d2d819802e6d078332e600006613601984b605cc2980665cc001997d84b60662e6019804b601980b989b0f7b896ce18199f5b8340cc5cc1984d80cdf5a5b1d17886fac70c96cfac4b6110cb9c430a6cffb10c2983eb066fac199f5801eef012d8743e15ab31c306c9c96c8564ac4b60533fe92b215ab3012d954a4adee712d9c33eb3860fac19beb7060cc025b0667d60a687614d2cc4b63eb25b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := rdLv WT 10 48 0x2b070030087f0028d70ac1c00c020056e002cd80ac1c00c021fd6e001c2b07003008010001745202b07003794020040045202b07003008015f982b07003008015f800725c2b07003b3001001c2bb2c1c00c020018970ac1cb2803008010020b207003008010021870ac1c00c02004008609a80ac21070030080100218825c2b072c900c0200400825c2b07003008ea001c970ac1c658030080100202b0700300801002c870ac1c00c0200400b1dc2b070021fc0008982b070020056e0002270ac1c00c02b180060ac1c00c02006c560ac1c00c02006c5001c490ac1c00e630040071242b07003008012f9e1c07003008012f82270ac1c00c0286cbe089c2b07003988012f9a1c07003008010002270ac1c00c0286c00089c490ac1c00c020051870ac1c00c0200518881e1f0ac1c00c020051870ac1c00c0200518b11c2b07003008014614070ac1c00c0200518879c2b0700300a1d0051870ac1c00c0200400881c2b07003008010021e70ac1c00e630051860ac1c00e620051860ac1c00e6300518001c2b07003988014600070ac1c00c02005182f9c2b0700300801002c370acb1070021fc0060acb1070020056e001c2b2c41c00801002187
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 1911 1015 0 0x96c04325b070c20c197e043096c01c308602620c10c00308648c11803026025b010c25b0070c01308604c96c1c3004d7df4b98330c6811c19917357d706600606618c1980300096c018218030025b000c0980302600c0980302600c09803026000c173008c803405cc0031730060cc02300618c018330000c173008c85f7000c0432e608cb98118330464b610c02317d84981183325b003980460cc08b000332ab0e622c073000000000000cc0865cc08c96c2182355608d0583370624c00a6c00c5d84300cc2ec219058ab086ad6086e0c1983183300610d558230060cd006bcc1983181986302197302325b08608d558237062d30232d308602d30093706007300237061260432e60464b610c11aab046f7f8830e6019801800cc023006033000180660006033008c0180cc0006015581eef4b638600091855612d83860918000001ee74b670caac0cc70c48caac96c70c48c118048c4582188b0048c3182188b0173048c08302620c0988301cc063010c1730070c01300608600c012300608600c05cc123000c0980302600c0980302600c09803026000c1730070c05cc0031730060cc02300618c018330000c1730070c0005cc048ce18333860cc72c318dac13614c17d9558dac19b6b06600b980918cb06632c198b980ec0582fb2ab6d60cdb5833036b5568332ab0333b300cc52d5580033076aad0760cd5580330cb066052c05bf8e0cd559698331230333b300cc91a00199230662d30760cc9180330cb06648c1980b24680b7efc1982e60cc1230b9833001960cc65833000048c0000000658335568330bb0333b300cc52d55800cc1d82183b0bb00661960cc0a580b07f1c19aab0665a60cc1cc0ccecc03324680199230b4c1d83980330cb06648c1980b0130160333f7e04c9183300180980184300602600c21801809803173001891800c04c000181197d800317d9fff0018430060cc0182300610c018430060cc918400065cc00c19803086008c019c30030665f60000617d8037fdc0cc00c0660001806600c918195c1180cc0030086066046026a00ccff7bfbe00c10c01992302306600301300670c198b9800c098b99000d558400302600c0980302600c0980302600c0980182e60018b980306601180338600c19800c04c00c2e64001808cbec0018bec2ac00610c018330060cc0184300610c018331e610006246003173001813173063000d158400302600c1980306600c0980302600c19801800b9833000e183302e603860cc02e60cc03860cc2ab0b983300e1833048c0002ab01733865cc00001230aac1730070c12300cc55626c0003309185315580330918033005cc199c34561568ac5cc498330070c798318f30aac1730070c1230aac198118199d980662462ab07600003309180b55600c19908600662460cc11803003324600c1990260cc0b9801973023000185cc023033063000180000000c0c096c399230e648c399230c0c025b201c70c5df2460e648c096c5d808c0cc498230e608c5d823096c2eb82300199d7b55605d80cc08c82c49823073023) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := rdLv WT 10 14 0xac1cb500300801001c2b0700300801002d370ac1cb480300801001cb20b41c00e8f0040070ac1cb440300801001c2b07003b40020040067602b07003004006758070ac1c00c02004006758080ac1c00e8f00400675c2b0700300801002cf70ac1c00c021fc00b39c2b070030087f001f970ac1c00c021fc0070dc2b07003009c21fc007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 1043) (nx := stop_x_6) (rdH 214 8 11 409 1038 0 0x30000330006033001800cc1180030001980000c0025b0c60060cc00325b01c3021833086033017610d0584306610c066020c218006600c2181183300608c199730460cc01896c3181183302600c098030130060cc018330030660219730862ec21973008617306670c24c21883063021819a10c0cc61f0860cc18c0cc0180066086033086033086019825b0bb086019802e60065cc08c0006173008c018330630006025b022c10c09848c39809c930e6018c002648c3998170c6004c45821813496c07306300099230e618df4702684b8318026aac45813210c04d25b01cc063009848c398637cfc04302696c80e6031803123039804d08f0630013) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1 ++ stop_d_7_2 ++ stop_d_7_3 ++ stop_d_7_4 ++ stop_d_7_5 ++ stop_d_7_6 ++ stop_d_7_7 ++ stop_d_7_8 ++ stop_d_7_9 ++ stop_d_7_10 ++ stop_d_7_11 ++ stop_d_7_12 ++ stop_d_7_13 ++ stop_d_7_14 ++ stop_d_7_15 ++ stop_d_7_16 ++ stop_d_7_17 ++ stop_d_7_18 ++ stop_d_7_19 ++ stop_d_7_20 ++ stop_d_7_21 ++ stop_d_7_22 ++ stop_d_7_23)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11) stop_l_7_12) stop_l_7_13) stop_l_7_14) stop_l_7_15) stop_l_7_16) stop_l_7_17) stop_l_7_18) stop_l_7_19) stop_l_7_20) stop_l_7_21) stop_l_7_22) stop_l_7_23)
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1118 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := rdLv WT 10 48 0x2b0701b00c020041275c02b0700300801001c2b07003008010002f70aeda0700300801001c2b0700300801002d970ac1c9080300801001c2b07003008130040070ac1c00c02004008fc2280acb107003008010023f80ac1c00c010023f269c2b07003008011023f72b01c00c020040060ac1c00c02b6001001c2bb5c1c00c020040070ac1c00c02b5801001c2b0723900c020040070ac1c00c0223c01002d580ac1c00c0223c010002280acb1070030088f0040080ac1c00d1a0088f0040080ac1c00c8f00400269c2b070030a08f0040070ac1c00c02004008c5c2b070030088f004008c602b07003008010022770ac1c00c0223c010022780ae2f0700300801001c2b8bc1c00c0223c0100202b07003009530040070ac1c00c0223d530040080ac1c00c0200400541c2b070030088f0040054202b0700300801000a370ac1c00c0223c01000a380ac1c2800300801001c2b070a000c0223c0100202b070030094d0040070ac1c00c0223d4d0040080ac1f070030088f001c2b070030088f0000870ac1c00c0223c01101c2b070030088f0040010202b0741c00c0223c0100202b070030088f0043d70ac1c00c0223c010000480ac1c06c030088f0040080ac1c00c0223c010f1c2b070030088f004127
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1118) (nx := stop_x_7) (rdH 214 8 11 4769 0 0 0x48b20cca89391644983312670c499c30669c344983306861a0c03436830686d0624c1989160ce45a0cd400f89391670c24ce1b433418027f86860cc38648c006860199730760665cc21819c83076421907648c2678432460ec920c45d8331960ec0cc658032986860cc558331560ce4183b1e690610c7980090617620c01a183b0660760cc0ec00cc2183308600cc21833086055003320b019834300664162a82a83310581000800001c0cd158400cc9184019deb000cc7984000665cc0cc5cc0cc0025b0660b98000cef583301a180000cc00001730000000003300096c0e183304b60cc48c198012312d83300e18331558033123066123003309183305560096c0cc34306648c19832c0012301a1891819a1760cd1591768234562ec1982325cc11819817608d3868230198230d061a183319624c1982319608c198498330230330e62ec90e60cd0e63cc2438231e601cc0001a18230660460cc08c00cc118330460cc120c3988b21cc1986230d0c1986306618c19a2b120c09a2b0160cc099730165cc0983301648c09a02d02648c058330260cb00044483016000000068602c1980583300b06602d52c198398199d98066246006648c0cc020fd4b003300fbc91801992301980354b0060e600cc32c1992306600c04c0180cc803246033048d00648c06600e498730061cc19c9300e606632c3980033008730000cc3980ccbec19841717621cc0182e608c00334b61cc1983e7046006608c0660285806618c798631e60198631e618c798000198f301980040fa16000199c301ef80ce8580000000019813cc01800001980060cc0181300604c0181300600000198031e6019804079e60001eb8019cf3024aa5066086860cc658331960cc003fb0040000d0c19813cc018000019a2b13cc00cc9184000cc018004f300600cc018f34f300000000cc0031730331730330012d8030660b980019803bd60cc06860000cc00000b9803000660343000000198018004b6070c01825b06600aac48c018331230065cc39800cc19600000024600c79803000000034300185d80345625180345600c1980325cc0181985d82300608d246823066010d0c198cb1260cc018cb0060cc24c08c19804a30063cd28c018f3094608c01802000001a183300181982300cc118bb046aac033008c0334db033023003301180cc01821819811806608d2d80b00cd2d80300cdfd80304640982300b003016a960cc11806de5cdd9b51952d5585cc19804fe095c918331c3066b4c2e60db82460cc2e6025c06f00dc2460cc9183300608600c08c0cda1833246c4618c918334058246803002de24604dfd891b4301648c80324602c0184304600c48e49802306608f118230c6046d0c11833173c560462ec11afb41180305cc41180b1730460cd2d809dc02312608c198732e682302600c09bfb0b981af07302303341180301600da18230162e6002f023039806608dfd80306642183300608c48c06ce00664035560198246106602d06600c0066b4c918198918137f60cc01a0cc098000cc2460330142c198b98330142c0cc2e618c0cce182e70abc26f0c670c22f0003fe034e2858f3066142c09f8039c057808f06603cc198142c19b430311863066c4618c1980188c0cc042b0668b9a0cc1a1833a160343066021581982e60660bfc2df0a9c267093d2d844e06860660007dc067c42b2e600004dc000d0c1981730332e600cc00c218230060000066001806604c0181300604c0180000066001a2b13cc00cc9184000cc01cf3001980061ab8330060330046019800c04c0180198000180b008c0330065cc03bc00cb98018000bec198025b06600005cc058bec0580f7004b6019800b05f60012d923016d0c1997306632c05deb196005cc058f30160ccb980b1e602cfec05ccb0602d06600c5cc02d2d82470160cc80b61601e72e602d35805812f2e600670005803043001923023016d0c1980b6230c602c00cc016fec02da18059fd802c5f62e600d1580025b05cc019230b982306600c10c01deb2e632c3183300632c01b432e60cc05cc1986302306600181980980302600c0980302600c09803026000cb9cf3017306604600c01980006016011e2306300368600c198b980060cc00c2e600c327066008c18c01833003066003013001cf300317306300030104c00000cdfda2b0609800cd2460a00019904c058033041301600331e602da18336860000000003320980b041982f7047e02c0337f600c05908602c00692301641180330165cc02e0980b01df066065c00b7f602c01b4300b024e00cc0163cc01600da1802c0660012d891803043006096ce1824600181300604c0181300604c0181300604c00184b600e18006fec0aab09180306624600cb98123046d0c199230c632c01deb196024600e51848c118634001a5b214f82300624608c031800c04c003037c18c000dfd840060cc5cc0180b006d0c198036230c600728c027c00e518018b1605d82324608c9189317624dcda24dcd8935cd812600075c063c162c1cc0587301608c0582301608f82301608c0d70160538043802f82301608c0270016fed158362d1768ac058334b980b2e683301728c2370460cc498cb01632c498330163cec580b06602cd0d0163cc058330163cc05bfb0160cca08c0582301608c05823016811b804602c1180b0e60161cc187046002c1180b0118002dfd80301642180b0060cc5cc0580183306301648c02dfd8059a18002c0182180345625180345600c1980325cc0183340184304600c11a48d04648c237b1608c01821803431b730c6b7319618c1980319600c19809300039e202ae25180302600c0980117006dcc01819edcc48c04600c02b8007db9800032e600c19a08c02c8630030660401a48c2043e08c031800c03b804c003031c9180183180018000556096ce1802ab1230160cc48c05973024608c1982319602c6580000009180b1e602c1180b04602c1180b04602c91803f808c058230163cc05833016fec058330016a08c0582301608c0582301648c202301608c0580301608c0182301608c05808c0582301762c0e60161cc17f046002c198016fec0580304602c0460000b000fecb98734d61cc45816f10e60ccb987306618c198630668630134841986306618c1987f61160330132d0c09833026973026419920e604d0586341604c1981306604c19a04c19809a021e00bf06604c19813009e0017066003fb04622c11a48d04648c31bdb0c622d0c69ac31af6c318119230fec22c09a6b2502ae41180c604ded8131160838134d604c0b77b604604c0238003ded8027f625358133fb0e6063026686881306604c19a204c1981300608600610c118030465cc1183300608600d090981183313cc00645cc01a0cc902300684c01833002227980302600c0980cc0019a183301180368603368600cfee798019730063cc018f39e6200c7980cc00320cc0180cc011806600301300030330036860cc04600c019800c198000602c02300cc01bfb0060660065cc01819801bfb08000300b008f118030d0c033000c1980182e60060cc00c5cc19803019802300cc00c1980060cc0060260039e600198001808260cc5cc19821a18331960cc65833082602c1982e65280b06619602c008882602c003430173cc001a180b173016fec79868602c7980b24608d686000d2d80306641180312304600670c018330018098006d0c118018d0c0000c198b98031a1833006c4618c00dfd8031230039460063cc00dfd840000cb9803066823168618c00c1980034b600c199230031e600728c00dfd84208c00c498030660030268006fec026001b430018343000182180184304600c823066188c34306618c08c198bb610060cc902300632f1186860cc0088bb600c002003430667f632c00c0798cb00319600c798030120ca0ccd0c31180d0d88c31833120c3180b06602c3180b0c680b43180b6860cc19788c3180088048300200343066079802c7980b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := rdLv WT 10 48 0xac1c06c0300400269c2b0701b00c280040070ac1c06c0300801002de80ac1f0701b00c020040080ac1c00c02004000d1c2b0701b00c02004000d202b070a006c030080100202b0701b00c020040002202b0700706c03008010020ad0ac1c06c030080100202b0701b00c020044070ac1c06c03008010004080ac1d0701b00c020040080ac1c06c03008010f5c2b0701b00c020040470ac1c06c03008010000480ac1c00c0100010269c2b0701b00c020041079602b0700300801001c2b07003008010025770aedd0700300801001c2b07003008010000470ac1c00c0203c01001cb20ac1c00c02004000f202b07003008010003c3960970ac1c00c02004000f202b07003008010003c08a02b2c41c00c02004000f202b07c1c00c02004000f202b07003008010003c02202b0700700c02004000f20ad0ac1c00c020043c70ac1c06c03008010f1e540ac1c00c020040070ac1c00c0200432001c2bb701c00c020040070ac1c00c02006db001c2b0718400c020040070ac1c00c0293c01001cb20ac1c00c020040004a02b0700300801000123960970ac1c00c020040004a02b07003008010001208a02b2c41c00c020040004a02b07c1c00c020040004a02b07003008010001202202b0700700c020040004a0ad0ac1c00c02004127
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1118) (nx := stop_x_7) (rdH 214 8 11 4611 187 0 0x4b60cd2d8334565449a2ba560664b65cc4981989338624ce18334e1a24c03314ac1992d8332a9ca6f1e609bc498f3a5670c24d4ac4fb89bf0493833038606670c0ce95808f066683066d0cd0624c19b418930660006830334b60cd2d8335f70ed557dc3b0334896d20ce1d915296d06601a1833d0600034306621d83325b06654f94ce5ce1d84ce51f97387696e1d944e96c0026dc34306612d8000d0c1981394604c458332e60cc0980000cc0026066013006600c10c0065cc0980665cc0181988730264118033000980308604c00604e518131168130065cc04cb98804c5cc04d06604c12d873033d0604c49809b430260cc96c318098339460098030660265cc073c07302728c804c01b4301325b01303982cf809928c00c918730061cd24687324600ded8630068637b618d7b618c3986324600251803287c0980302600c09809af006f6c01923ef6c01873006201c0b2ef6e51803b801bfb4560ca3401a2b0060cc019730265cc018330263cc01833026d0c019230260cc018cb02632c0183302728c25f00612300728c0183300064a07350c6006f6c94604be001813122e006073058f0039461000c098030263cc00604c0181300604c0181300001a5b0060cc080347988087020049800c09812f803251804c00c90f246002300612655604c4584b648c399230e604c4b60e18bb02624602ae01304600c25b004c1c301394600c099086096c09d8b013003066126001300610c0980302648c098330bb02622c099730268f302600c19809ca302600c9182ec11923010024c0989184098246026023013241c91804c0192300118130930034b60060cc0184345600648c00e51801bfb0800dfd800d7d803066820823016862ac00c198000003686003068600c10c4800ca5b2e600d06600c2182314b682301982300608600d09118018334b60460cc00302600c098034045c02600c0980302600c098003343066a80197300648c019234411923006d0c066d0c0001906600c0000cc0006066006d0c198006000cc00060664018198019730060662104600cc0000c0660018330032460065cc00c19800cb983300600cc08c00c0067a0c01868600198000647f8033000c019a5b06696c558360cc25b06706c894b60cc021a18331960cc658331960cc65833106c1992d94067b06d2dc1b52d800b4306625b49180001a1833006086000c0025b12368648c11803043006096ce18012600181300604c01801300604c0181300604c01825b048c019a18138602460000c96c0183324608c1980312d9c3003066000192d80334304600c03860003096c0186860cc01b41893000300cc1c300cca465ac033070c0033038600668ac11ae001983860663cc118e000000006612d85d83302ec96c11833012304603309306624c19825b06624c08c198009187306600398331261cc19825b0280e182460cc118330460199730760cc1197304606696c1d8334b6000055608c1980021a183305560ec79a398231e607648c10c9183b0664b60cd558118830068608c19811819823003301180330460cc118330096c199230000198119559246012d80003304b6000668ac0cc96c06609180ccb98000cc7981992d8000ccb98198b98198004b60cc17300cc91800677ac1980d0c00019800002e6000000000198004b608c19803043006096c1992302306600181300604c0181300604c0181300604c003006648c198918030033000c1558025b06600c34306648c198cb0077ac65801230063cc01b4324600c458334b60cc048c118330434306618c08c19a2b11cc48c058331230165cc0048c058330260cb0260cc05aab048c0581312d8048c05800000068602c1980583300b00cc00603304610c119c3bb610c65843000330bb60084f08606610c01984319610c06600c658430198035f607ff086006696c2ec06620d76c06600c088f386fac5db083f08608ce184307d6010c7df25b086070c218835db0218118330868330030661960ceed8030864098430060cc208606608632c10c65821833010d02306776c21804600c44f823196046c66e0c0bb608c018330827010c0460e0c118cb02306608c018cb023066010c118fae4b60119c18231060e608c3868330230333b30660e190be0cc83708173860066037aab0fde00cc074f3860199230e4e03300608600c08c0198658e183300602600c0664019c300cc6583324632c199c301980308608c01823066802306608c658230006608c0980302600c8870460cc0101e08c00cc11afb0bb04632c1181982300632c11800cc11a5b03a38230198232e60e602300610c09800c118099c319604c0033bb604c0662ed813019813006604c198004f013116bb604c6581303302600c6581300198134b60e606604cb981c5c009aed9386f6eed81304602600ded81338604c3180047013116bb604c7a725b026070c002776c01813210c0980306604d0660060cc32c0260cc202606602632c04c6580983301300610c09803204c19ddb208c00ef9b731960260ccbb60130118036e604c018330057008c09863002622c2ec098f2e2e604c6580983302600c6580983300466e6001303320060ceed803210c01a104e0464bb600c82306794c0d0c194c3430662ac08c1980176c0181300604c0181300604c0181300604c019fd8cb00304560076f001a1833000608624200c1980308608c018234e1a08c06608c3418686d0606861260460cc00302600c098034015c02600c09803001d9c3430077af418cb00319600c9180324600d0c19800c06600cb9819610c19803bb600c843006819610c91808bb0660000cb0d0c198ab0662ac19ddb032c018f3005db0bb00600000000cb06600302a800330686015415403345610033246100677ac00331e610100080000fc001960661960660012d833032c000677ac1980d0c00006600000b9800000000198004b608c19832c19825b0cb066000091832c1982ab0658330659730460330065802460cb0460cc11803302460001960cc11deb0cb0460cc11a1760cc432c11a2b1760cc119730cb04606605d8234e1a08c06601961a180658230661260cc08c0cc398bb243983340cb0463cc0398000000032c1982306608c1982ed87300643983301961a18065aed86580345600c198132e619604c198432c0992300cb00bb600d02600c0980302600c1981300604c033000000006580301980ec066869738720c6cf1978ec0033c7610c033c76024180330bfe2ac175c033483500ccb984300ccbec198587086006696c2ec06620d20c0660ec1c31a3c218e1beb1c3120df59c37d617bc55beb1c308615610d20caadf58577086fad558abe4b6fac9185d92304310690620c2adc19c306670d0660760cc70c32c70c198320ce180b03317d670c0661c3086beb01c3434b83390680ece183b3863638d0e32c1982306632c118cb06610d8cdc181180241b8306624c198b7e24dc18330ab09304612608d20caadc18330460cc4cf046e0caac19aab0435562ab92db83556046aac08c418398830e1a0cc70c0cce18333b300cf49870c61706670c198bce0b5e70c00cc03755615bc0198097e70c033246125c0660ece1a0ec199c300661963860cc059c3405820cce1806648c199234199c3019941d9c3280cce180cf2d8cbcb6000cc11e5b0460cd0c3e02c64f183c19e5b0bbe00cc2d3893003300bd7d85d940332e608c003325b06612dc11819811973073019920c1d805a187ce1a418cbc06000cf01a4180cc483181c09b018332418059f0066005c31833116906500ccb9813000cd2d83983301317306611fc09806690670d7b6386f6c70d20ce180b386120c70c1ed800f0c6f6c45a4188b149c96ded923073246026246f6c23b8137b648c18c190670c1d83338683300b0663861963860cdb99c303317b670c0661c3026bdb38606604c9060eca0cd20d402db9af9b731960cc0983319604c65833023241a1c30241b7306618c19803e18db98330930260c604c18c4585d88b145c5cdb9891b7306604c19890e04db989183324604648c04c9180992306303303b0ab06720c1d915641d85bf1560ec920c1d94198d0d94c1a1865301a1b298ab066000002418ab066115805070001a1833) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := rdLv WT 10 48 0x2b07003008019cc0070ac1c00c0200400b8dc2b9c81c00c020040070ac1c00c0200400b89c2b070030040096982b07003004009680470ac1c00ee100400011c2b0700300a280040072c82b07003008010001880ac1c00c0200400060e5825c2b07003008010001880ac1c00c02004000602280acb107003008010001880ac1c00c010009a061c2b07c1c00c020040006202b07003008010000806202b0700700c020040006202b07003008011001870ac1c00c0200404061cdb07003008010018db0ac1c00c020040070ac1c3640300801001c2bb801c00c020040070ac1c06c0300801001c2b07003008a500182b07003008a50040070ac1c06c0300801002df82c82b0701b00c020040080ac1c00c0200400115c2b0701b00c02004001160c50ac1c00c020040073142b0701b00c020040080ac1c00c0200400999c2b0701b00c020040099a02b0700300801000bd70ac1c06c0300801000bd80ae640700300801001c2b9901c06c030080100202b070bc00c020040070ac1c06cbc00c020040080ac1c06c0300801000e5825c2b0701b00c020040080ac1c06c0300801002d580ac1c06c0200400089c2b0701b00c020040008a02b2c41c06c020040070acb10701b00c020040080ac1c06c0346802004008
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1118) (nx := stop_x_7) (rdH 214 8 11 4519 368 0 0x96c0cc9180000199559246012d80668ac0cc96c00cda192300ccb98019deb0066d0c0663cc0cc96c0033004b6000006600c10c01809182306600c10c01817306648c08c19800604c0181300604c0181300604c01813000c019811803006600182ab0173033046d0c1992306632c01deb1960048c134e4bb82fb0b9a2b00096c19817324605cc9197d8333860cef597319605cda197306602e60cc3860cc000002e60cc5f60ccd1f02e60cc804b600cc2e601980184304600c0000033000c1980302600c0980302600c00033048c00cc0037f605558033091833046d0c0330077ac033006fec0923006625b06696c2ab096caac9230664b6048c0011de0021a18330e189183338600cc0025b0460cc00302600c0980302600c09800600cc918331230060cc118003043006096c1992302306600c04c01982ab0096c0009180323bda19230077ace180012d891803043006096ce1824600181300604c0181300604c0181300604c00192d80319648c6589180300cb000c155804b624600c34338601230063cc01e8324600d5ad2d803008918036e618c01a18d2d8635b982468ac56b1230060cc48c01973001230060cc098cb00632c09833006aac12300604c4b6000246000696c01b730061cc01837324600c19803946091804f80181980ec066017632c5d80019858b22ec000cc5d803345d80665cc218066bec5d8331d8e10c00cc2180332e620c391ec580660ec04b61231760464b62ec10c386aac1d7e0bb12d8bb0433861562ec0e3f2462ec48c5d823096c1981d83309306762c058bb21cc5d80b0660460ce518bb096c08c19a5b17602ab00937060073046aac023066023706046049aab02306608c19ca30230aac5d8231d6e10c08ce8f25b0093046fec1c6e1cc08c2ab06604606676601989181992300660787aab00332e3c918033038bc9180660ec2ec1d81180330cb06648c1980b073016033208c918b9f06648c2ec1183b0460cc5d802306608c658230006600e64118006608c019afb07838bb0d5704601997304607438330462e60cc30dc11806608cb98389c398006624ce18933860198b660199c30933860006670c000000006742d1581dfe757800067a0c0ce858f30387cde700001983b1761cc1d80580e632c398006762c3980cc0583303983321cc00330e600335f622c3b9ec5887300ccb9813000cc0980332e61cc198ddf0260cc1230e612d8bb0e608c0584b61cc04c38604762c1d87322ec12d83300b0661260cc08c1981180edf5560e625b0e602670c18c3992300af8398918739460e617608c1d83324608c198bb04648c0936e624c08c19873123039808c058236e648c023066023026049bfb076b8bb023393c5cc1192302306604c19ca3023066024c18c119230e608c6eb813008c03304696c11a5b000003316ac0334b604696c0006648c00001d9e7538008ff000def373c06612d85d83301230460cc498331260cc12d833001230e60cc07306624c398330096c198230d0c19802460e608c3431760198232460068611ce48da182348334ebf6c59419821a18331960cc658334d8b06649b160080001a180665cc1d81997308606762c1d83322c583b24610e5184324612b160ec19aab1760cc00010d0c198ab0662ac19d8b0763cd62c218f300162c19aab0bb106000008001a18330860cc218033456100334a5b0806648c6ab800660d0c0002a80198f320332a5b000000000332e60662e60660012d83305cc0330b98019deb066034300cc1a1800cc000017300066034300000006600c10c01a2b128c01a2b0060cc0192d97300606600c2182300608cb8f24661b8230198230d061a183319624c1980319600c198498118330094600c79a518031e602600c098030023fc343066091800d0c19800762c19a2d8b28330434306632c198cb0665b1650660af856ed8b0040000d0c19962c198732461cc458332461cc19821a18330c60cc318334562c581345602c198132e602cb981306602c91ac580b94604c7980b06604c19604c1980b02c580b066100af8562c05800040000003430160cc0580306600860cd7d83308600006728c10c41819810c019843066006bec218066bec0181988bb06641180198030130019800c198030668430065cc10cb98821afb06bb810c198b98219a2e0cc218096c5d819e8308624c10da184306728c2192d8ab04306604a30431068430060cc01b43010c96c10c1760862eb84a30c6705d98aeaacc07176aac0b7f156fac5596aefac558bb156aac0000946142e13de00df5803257df580317600c4178173df584a3359c018330065cc219730060cc219230060cc21b4300648c2183300632c218cb0060cc21bfb1e60ca34018f30060cc0192300728c018334a30d670351c65b862782ecb772d3c55801beb0012ae0060bb05c70018430060cd15800c1180308600c2180306728c2000c359e518032e68330065cc01833651803210c01b62c118c77251803046623aab2ffc11aab19624c1980319600c1989300608600cb6f126e0c49968ee0c09394600c79a518031e6094600c0980302600c0980302600c0980302600caac04f380370600c94f70604600c413816fdc18001a5b00306600c21a2b0801ca30061a7e32bca0f030fc00b3f024c0000d558251c01180309301980184304600c0000033000c1980302600c0980302600c0000033000d15840400198031e610066000cd3706600c0000cc00303300180330018198032e612ce08c033000696c00cbec012d805f60cc059b97376612d83300002e60cc5f60cc4bf8025b00661730660bec004b61736860cc173bd632c0017306604d392ee2e606608655f6833006017de96c118330597a5b76690660265438a572e64efa5b006096c19a5b06640f8b6e00c10c00600cc171e4b6d0c19a5b68312696c19803013006d0c19a5b133e00d2d83317d8b980345600b980308608c0181985cc1183300608600ef597319624c1980319600da197306602e60cc49811833002e600c7980980302600c0980302600c09803026000c80b983302300600cc000325b000c19800c5cc01993e0cc0183312d808f41849801b430060cc96c49801833002ebc00c96c0118030930819bfb4560a0033462fa5b0177e00cc918336860cda1800164e000154158e019bfb0663cc9019928bd2d80000000019821aa820cc01ca30060cc84306600325b05f38330460b8f06648da18330460b1f000330a7f4a4f409ca306600d06604c4eb806696c1992301980368606696c019aab0810c25b0060918bb08625b070c02462ec08c96c043070c1184b60cec582180183309306728c01843204c2180306600612d8118334b610d158230060cc08e51823006aac210c119558430234b608d015580162e0498001cc11aab011803556093f002309302ec96c19823006608c000cc073033011803300608600c4b608c0332e600c0cc30dc11806608c018098034b604600d2d808d2d8334b62aaab03325b0333860cce18b67066ecc0ccb0f2c1dd98331c30663860ccab648c1992d8ab729dc13f948e48c198e183355627fc4e7824dc19848c81702d7833246025c198aac976e96c06689c30246d0c833246a0cc1558331730662ab05dba5b0460660aff4b600e18024625b02460cc1c300608600c08c019b4306648da0c4992306600c04c01b4306648c4cf8032460cc0bb4b61760ccbb72e3d2d921760330232d0c11833046a5b04641989306624c19a24c08d16be0af706682c4982341608c198731761ccc180e60cd2d873066557813b8398331261cc1982306608c19a08c19811a138e092f0664b608c80f02d38330460cc1183300610c1180312302ec0330232e608c01b430118b9811a0cc17608c14b608c19808f41849811b430460cc96c0498118330001cd011803686046096c0118498556003304606728c01833210c198030465248c15de000cc0918139460cc01a0cc0980cc2460cc24603300648c033) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := rdLv WT 10 48 0x2b07003bac020040070ac1cba80300801001c2b070033040100182b0700300ae90040070ac1c00c0200400ba1e920ac1c00c0200400725c2b0741c00c020040080ac1c00c0200400b9dc2b07003b98020040070ac1d0700300400b95c2b070039fc0100182b0741c00e7f0040070ac1d0700300400269c2b0741c00c280040070ac1c00c0200400b91c2b0741c01c03008010020ad0ac1d070030080100202b0741c00c020044072c82b07003008010003d80ac1c00c02004000f4e5825c2b07003008010003d80ac1c00c02004000f42280acb107003008010003d80ac1c00c010003d269c2b07c1c00c02004000f602b07003008010003d02202b0700700c02004000f60ad0ac1c00c020043d70ac1d07003008010f5cba07003008010018ba0ac1c00c020040070ac1c00c0200400101c2b07002004002e582b0700300801000b970ac1c2e0020040060ac1c2e00300801001c2b07003008b700182b07003008b70040070ac1c00c0200400012df80ac1c0080100004089c2b2c41c008010000470ac1c00c0100004269c2b070030a0010000470ac1c00c0200400012de82b42b07003008010000480ac1c00c02004001000480ac1c00c020040075de740ac1c00c02004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1118) (nx := stop_x_7) (rdH 214 8 11 4626 503 0 0x25b0660918330b980aac246066173003860cc12d833012303319600000123000001a192300330918334b61760cd1592d8bb411a2b1760cc1185cc11819817608c2e608c0661260cc4983304b60cc6589306608c658230661260460cc398bb0e65cc12d8731e64c1c118f300e60cc4987306608c1982306696c00d0c11833023066046006608c198230660beca5b0662e60cc658331960cef586860cc658331960cd7d905cc19a5b25cc000006860b98330e696c3988b1730e60cc318330c60cc0b98330c60cc318334562c1802e604c1980b2462e602d02648c058330260cb0260cc05afb002e604c05a5b05cc0581301604c06602602c0980b2e6000068602c1980583300b00198018218030000033000c06600d2d85d8030000000cc0062e60006648c0ccbec000663cc0ccbec000198025b05cc0192304600c218230062e608c19deb2e632c5583300632c01b432e606600c10c0181730662ac08c198000001739e6000c0b983302300600cc0030432e608c018330460ccb98230060cc010c025b008c0180235f608c65811833c6608c49897f8237064b604c0181300610d7d87302310696c004625b046019817600000198731761ccb9806603980000000668ac0cc96c000665cc000cc7981992d80000cc12300cc055600198246000000cc0000123000000000198231730331730003300610c118030660b98198000b9806600c0980302600c0980300000006600da18000003305f652d8331730663430677ac0343066bec82e60cd2d92e72e6000003431730331730003300610c118030660b980019803bd60000cc00b9806600c0980302600c0980300000003302e60662e60660012d83305cc0cc000000b9800000019b4300000332e60662e60660012d83305cc0cc2e600200019800002e6000000000330034b61cc018000019800601981300604c018130060000000661730331730001992303317300033173000660262ec0988b17300610c098030660260b980983301304b6008cb9823003be604c3188136e62e632c04c198132e6009a5b009808c02617302600c198030660065cc018198019730060660030660030660065cc01800198008c00c019e530061a18066000001cf3000331730006600c218230060cc2e600000006600b980cc0181300604c018130060cc018130006d0c000003301d8198096cb98331965cc00330017306605cc0cc49dd7d819825b1739e65cc1997d83323be10c03325b066465c5d80198214e5cc033076025b01257826fac21825b4132ab7d6473c21beb55608625b21fe2ec0fac91883109f826fac4192db834b60cc5cc1981d8330cb0660c134b602c0cc5f5a5b019896c21afac096cb98332e60cc96c07696c1da5b2fb1960cc658334a9dc180826e0c19b830664a7ae0c19a0982325b38324fd04caadc18330460cd10f046e0caac19955b83238e10dc1aab0232ab70643dc1181c1bfb106e0c84b87370620c0bec0ccb98199d980660b997d8330126e96c198b98243ebec0330439d2d80198211e5cc0cc17d85cc01986583302e602c10665cc833005f60662e606632cb98001980b997d83302e606608c0497a5b0662e65f60cc90b8bb0334b983302325b0662fdc1180198b9833210e1cc0cc05f652d806651b2e6019a5b250e5cc249e000493800e7033a168ac120f46fc00668db9c3045bd0df00ce858f3041fd0470000000000ccbecb983b066025b2e60cc6597300330bec06602c1980b25b0332fb06605cc0cc09825b00bf2e60cc11f75f60673ccb983301325b06644fc3980198b983303de04c033413096d04d2d80b4b6413026096c02de09bdb55622c47be09bdb11602625b218e1cc0f6c48ded902f026f6c9192d8304d2d83b0662e60cc02c198658336e696c0cc5eda5b019896c09af6d2d81981320983b0662e60cd04c5cc02d6e632c198cb066826096c209813173373066dcc19819eb73066dcc9074137f622db991e7176dcc45809891b7306604c19a06e04db98918331236e642dc1181b9891b73204e04db985cc0665cc1d8332fb41315f64929e83b24130760ccbec198021a18331960cc658330000104c198658332fb076fed1586860ed158339e60000343019800096c1985cc0000000cc00005cc004000000ce0991df2a9419821a18331960cc658334c13066498260000034300ccb983b0332e620983b06642183320ec91910f08648c1d894130760cd7d8bb066000086860cc558331560ce0983b1e682610c7980020985d88300006860ec00cc2183308600cc2183308601980184304600c00000cc00004f300023fc00cc4f3003456279801992306ab800198031e6279819803096c19a5b066086860cd5592460cc96c1980000d0c198aac25b066d0c199196048c11eed0c00aac025b01c3066096c198918198cb000048c070c198aac019848c1988f7246d0c918019848c1982ab004b60661a1833048ef58cb00048c068624624aa439cbf7066086860cc6583319655283355000001a18334b61760cd1591768234562ec1982325b2e608c0cd248bb06652d97ee08c0cc021a183319624c1982319608c0cc6589306608c658230330e62ec39a0cd2d8730668731e640dc118f32490e6000000d0c11801982306608c19c130668b04ca0cc10d0c198cb06632c1996098338260f783355000001a183304130e622c199730e60cc10d0c1986306618c19a2b104c09a2b0160cc0985cc0983301648c09a02d02648c058330260cb0260cc058104c0583300f784282602c0000000003430160cc05803000cc0086000cc82c1984306620d5ac0430660062460cc823003300602600cc9180300cd7d84306604b60cc3860cc0807a5b3860cc12312d8330e1833155800330918330aac48c1980048f499c3009185c78096c00123066048c00cda180096c1983860cce18330012d8332bd923012d8198e18330460cc118330460cc08c000cc118330460cc1fae0012d83341608f2da0b00f870c3700012d83329d96b12d8330e19798fef006670c19870c198b580af0668ac1f9e0096c0198f307bf870f4181c306696c000070ef58470c00104b670c19834306670c0d0d2d8332b992b0096c01a183304b60cc96c00d0c19afb07e38025b033002d0c96c0ccb983ddc4b6d0c96c019803019809833116ad604c00330264160cc001300608600c12302641180330009923006019973026019801a5b00306600c21a00c015582305a180000368608c00c686fec00c91801ca3003246006fec1f7e0030665f600c6860cc01b298ab0000c0330030660118000606600c91841180330000181f5e0cc0180330064160cc023fc00c198019230d1f00600012d891803043006096ce1824600181300604c0181300604c0181300604c00184b600e18006aac9180306624600cb98123046d0c1992315632c01deb19648c55833006fec08918031e600e51824600cb980306610cb984306600d2d80308696c0000255632c0183308632c21833022ad2d8ab5c182ab0063cd5ac018f3015ac96c01aab0bb006e0c2ac01aab0060cc01ca30aac400696c01b830062ec0183830) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := rdLv WT 10 48 0x2b07003008010025672b42b07003008010025682b42b0700300801002938a48ad0ac1c00c020040080ac1c76c0300801001cad0ac1c76c03008010020b22b41c00c020040070ac1c00c02004003c5cad0ac1c00c02004003c60ad0ac1c00c020040075e0c52b42b070030080100202b07003758020040072b42b07003758020040082b41c00c0200400395cad0ac1c00c0200400b560ad0ac1c00c020040008a0ad0acb107003008010020ad0ac1c00d1a008010020ad0ac1c00c010009a72b42b070030a001001cb20ac1c00c020040010202b0700300801000403960970ac1c00c020040010202b07003008010004008a02b2c41c00c020040010202b07003004001009a70ac1c00c2800400101c2b07c1c00c020040010202b07003008010004002202b0700700c020040010202b07003008011029a72b42b0700300801101cad0ac1c00c020040010202b07003008010029377402b0700300801001dd00ac1c00c020040010202b07003008010025b70ac1c00c020040096c4080ac1c72c0300801001c2b071cb00c020040010202b07003009c80040070ac1c00c027200100040825c2b07003008010018f80ac1c00c010009a63dc2b0700700c020040063e02b07003008011018f7bb02b0700300801001c2b0741c00c02004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1118) (nx := stop_x_7) (rdH 214 8 11 4488 613 0 0xbec198025b06600017306603b0664ffc012d80330b983305f60012d923076d0c1997306632c1ddeb196002e63cc1d8330b983b3fb2e60ec0335abc0180599cbec1da5b579c1da7b03b20ccbecb060ecc980760cc50dd7d8215c1d803301dbfb03b0035560460eda1833076ca62ac1d83300602600da181d9fd81d83310060033004600c00cc0001800ccb989e7803033008c0330006bec00cc00303b2e600cb996870060cc018430004600f29855801b430558018332fb000039e6000617d855841301997300ccd0c0066413076020cc91920000000cc8260ec00cdfd8331e6419c130330826000000000019a00c198b2f83b0665cc1d8337f600c199a183b0660062bfeaef95cf076419aab41982300019841307604dfd83300683302601d850bc033456033006d0c0066086477da18433fb2bec19821a066559c4b1786bb85d8335f62ec19a2ac10d06682c5583341610ca878539c198ab0662ac19801fd8418332fb0669ec2ec418330ab06684306608681997d843509c24ee0cc21833086213c0bfe0cc218330860cc20adf8b160ec11aab046aac1d8bb1260ed507126eac49a9beeac0930058b00e624c39bab00ed41f0460ec11a4de0ecff70a0f08470460ec118bee0ec1183b0460ec91d8b0760cc119a19e3e0ed158230669730465cd06608e519ade08c1989319608c6589306608dfd8f306c5a1cc7982306608d158237f608c1980760460762ed5f70d6f0232b8e0ec1180ec08ca7fa9ae0ec08c1d8bb003b02307602307648c08dfd8030466860ec118030665f608c00c198558237f600c119026004600696c4018434018055608c055a99e00000d2670ab9461f7e0060ccbec08c01b4306600d94c55801bfb0800e518019230a17000d7d80183344018430d6f0aeb82b0e08c0055a98e00006aac0001a4be15600002ab1230760cc48c1d973024608c1d85d83b04b670c1231960ec1982319600000012300ec1183b0460ec140e1230460cc11bfb0460cc08c1d82307608c1d82300ec08c0ec5d8232462046adb83b011d8b023006066046fec0181183b0460cc0181d81194f752fc1d81181d81183b1760ec0980302600760460ec00460ed3d8a863b902355fd55aa7e08d55829de2ad3d8ab52ddf58ab0235560007f608c41beb0ab106556505c11a7b04692bbeb011883f02f7beb046fac118833433afc218c770460cc559ca7b0867f62ec15610c09fd843066843208c19843000cc008c19823000cc136c04600334b608c0334b600c0337f600c11908603302300cc118030130033017d8188e885560cc08c199c306670c198a57afb766d5602a58aac1985f6aac9ff20dc5e741daab24600c91a00c09558437f6556046066d0c19aab653156aac19803013006d0c19aab200d5580ccb9881197310230068430237f602fb17655608d2d85ff845d8008c198231260460cf29823156046d0c118332fbcd608c39811973176bec0980302600e49808c176404600da181197d808c5df000cc0aac06608d076019a00c0337f600c1990860cc018232ab00a538019900c9194b55604dfd83300683302615580001997d81997315606742d1591560cd4e18b6f15670d250b4560ccbec1980000285822b033456281e124f1fde27dc19942c19e531560cd94c558330ca62ac19b4300065300665f60665f60670ac57d833525a3a96d242b5f60cd2fb41980034306742c06860cc000010ac1a18330bec0501c0000d0c06600306600c096c21a0b0860019805cc2180305cc0a1384300330860cc21c1302183302180334b617600cc2e6033006025b13cc505c218234b60434b610e7980434b610c48c2193a7176086fac2ac218834f30218118331730660060cc82c19cf300610c81308600c198410c0cc10c918821833010cb98118334b610c02300608d7d8234160460cd48751fc09e608c0183309e7010c11a5b00473cc11aab023066275e0460cc1180355613e7086046e0c11aab09cf808dc18498231060e608c2fb066046147700cc5ccbec03309cf4b60cc5cc5f60332460334b600330b980cc0182180302300664160ccb983300602600c066265c01973255e0ccb980308608c01896c011882c118003304605cc1183304600c1730460330138e08c0cc11afb0bb256e08c0cc08c19808c00cc1197307304602fb296c03329997300cd2d94572e6140f00026fc009f819a2b09ef80199c309cb80cc7984d5c000000000660beca5b2000003327d97300cd2d944f2e600501c0009b700009b819afb09eb8019a5b09c78000ccb984d3c00cc0184302600c096d0581300330b981300b98130198130060b981300198043c04c5f604e0981303302696c1cc033013066013066009a7984b73cc098230134f302696c02696c020e02622d3cc09a5b02624604c9bb8730137b60c600139e600c09908604c018331730660060cc82c0260cc202606602648c404c1980980308604c018332e604c19cf30465cc11801aa0b0130669e696c01313cc09973009803066022e011804c4585d8136e604c91809833133f01306604c0192309b78230136e60c604c9184cdc00980cc00c10c0180000198013cc0180cc01a2b000006600c279800400cc19e600198034bec019730068339e600c84300684f38119279803046bec1190d80183300608600d090d8118330027980302600c0980302600c0980302600c098033fb9e60065cc01a2b0068ae7989e380345600cd0c19808c01b43019b4300803000cc0118030033000060066006d0c19808c018033000dfd8030330032e600c0cc00dfd84f3c0180cc02300cc003000cc00c21823006000006600183300604c0181300604c018000006613cc0199230800198031e62798006600cb98030332e610c19801833043066401923275e10c918039e600c8430060cd7d8bb06632c018198cb0860cc01a0b0060cd05843210662ac198ab0673cc018f34f30063cc00004f30060cc019730060cd3cc40180330060cc0180330018006600610c11803023000cc000c0cc00cb981006006600345600300198034efc2ec0330001805562460cc01c3066096c0e180009181c306608c198230066048c96f04600cc118330460cc155848c19848cb982300330918cb000918330269c97724608c1982308608c01982301306608c198098f04606608c0184304600c000cc018098030660997023066aac8066023003304648c9978355c08d2d85d83345645da08d158bb06608c96cb9823033242ec1992d82300cc24c198932106632c4983304632c11819a0b12608d058230661cc5d873419a5b0e60cd0e63cc99f8231e6441cc198930e60cc1183304600ccd1f0460cc119730460cc7f384b3823006608c1982306600c218230060198430460003304604c018130060260cc11800665cc04c382303304685d8198232460230006608d07301182798730060ccb987306600c198632106618c198630668ac4f30068ac018330261730260cc019230268034099230060cc098cb00632c09833006279801833027980340980302620b026033000c01980306600c019cf30060cc019730060cd3cc03bc0180cc00306600c0980302600c0980306600c09800c1980181300604c003006600c0cc00cb9800ff000606600d07300cc018f30018066001804b603b4b617d8cb06632c1992d80b06e0c19b8306696c1192d955a5b06608c19a64e08d2d955833556086aac08d55811931f70696d8cc4992d883073383004b60000b980000000001982fb0012d802e6025de0332c183b0b983358301731960cc658336065cc12d82e61b98336e60cc4585d88b0131232e60cc098334c1c0997312306648c08c987b732e6be618c5cc918099b98025b00000330005cc0000006617d8025b0005cc491c19800005f60ec91932708648c0ed2d817d8bb06632c1d8198cb000bec198ab0662ac19afb0763cd60c218f303b2e602fb06696c2ec41803430760cc0ec19802fb06610c19843006610c198431730331730003300610c118030660b980019803bd60cc06860000cc00b9806600c0980302600c098030000000330) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := rdLv WT 10 48 0x2b2c41c008010000870ac1c00c0100008269c2b070030a0010000870ac1c00c020a00100008815c1c00c0200400615c1c00c0200400021c2b0700300af60040070ac1c00c02004008a9c2b2401c00c020040070ac1c00c0200400bd5c2b07003008010022902202b07003008015a80070ac1c00c020056a0000880ac1c00c0200400a85c2b0700700c0200400a8602b0700300801000fc70ae480700300801001c2b9201c01c030080100202b072a000c020040070ac1c01c0300801002d580ac1c01c0200400089c2b2c41c01c020040070acb10700700c020040080ac1c01c0300400269c2b0700700c020040030e02b0700700c280040070ac1c01c03008280040080ac1c01c0300801002f480ac1c01c03008010002080ac1f0700700c02001c2b0700700c020000870ac1c00c020040002dc2b0700700c0200400bce02b070a001c030080100202b07003008010001908a02b2c41c00c020040006602b0700300af20040070aef10700300801001c2b0700300af00040070ac1ca700300801001c2b070030080100022a6a02b2c41c00c0200400a6a02b070030040026a9a70ac1cbbc0300801001c2bbb81c00c020040070ac1c00eed00801001c2b0728600c020040070ac1c00c023e4006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1118) (nx := stop_x_7) (rdH 214 8 11 4776 727 0 0x2498005cd24ce1aab0005cc4931730e63cc1cc79800926aac0173221c70c64f00d780c9bc9304b605cc198e1a0b0e682ce18732e60631d2d8730142c4b61731c3142c318f325b0c63cce18f31c3050b5e612d838601a700649e858012d8330c62859c30c60cc317e038618d2d800001c30c60cc31808561012d8615ab31c30496c21597304b65cc96c04215ab3012d83db00cf80323f0ac0004b60cc225b8564b60cc316e25b42b0e19731c37b670d598e1863012daab11630aded88b0386439bdb12da159c30a670c29bdb1c32e604c91bdb246bdb026003db0645e159c31360cc5cc1982981984b641612d819870c09af6ce18198136e670c199ed8a5b0aac4a5b1386aad38696ca1c3246000fec70c919555a8de4b694f8f3728dc43f8e18c8e3fb2460155812d838618c45825b38601558002461cc0632ab02622c25b0070c02ee3fb556025b000e1824631ae18a70012d8199230000019a2b03325b00337f648c0332e600019936c91833004b600cc25b00000000198055600e186311602e601558009183980c655604c4582e600e1923016f0137f605558173048c39b4306648c318cb0277ac6580918136860cc14000005f64b60cc0b992302e648c17ddeb2e632c0b9b432e60cc004b617d8005cc012d80b985f68173066012d88771c318fc02ce2e60198918731160000019811601980e600000019bfb02aac019848c006617bf2460033055612d92302648c0584b60e180a780995581311612d8038648c02be004ec58555825b0660160cc32c12300983301394602600c10c00c2182300608d24682324600c10c01a70d2d9c35ed92302324600181300604c0181300604c0181300604c01a2b128c01a2b0060cc0192d9730060cd1e600c1982368600c9182306600c70c65803066f6c79894600c198146700696c01a52ef6c9181180324621bc0c6ef6c4a3003055612d92302608c01855604c4584b600e192300ab804c96c1c30147004e51803026421825b01c3009833009824602601985d8231160000019811600660398000000668ac4db00332e60006696c0019822c09848c04c0cc22c1192301198570c60260cc09891804c04600983304581324604c1730460318134b60026017d848c017d8184f2fee5cc0000048c2fb05cc08675189c12305f60b980091b43066091deb19600091b430660a000002fb004b618c5d8631177acb98cb0c60cc098cb026d0cb983300b981260017301cc0630262ec0988b41730260cc0b9804604c31861f004c08b123022c19804c0918458239b60465cc0477cc1063173018c22d85f0134b60130118001300cdfda2b06018033012300660123066fec48c001847000cc0024600cc017bf002460000000019817625b0230330bb04648c02312d89302306617696c00e60230660bb04612302306604c19805cc1260c608c9187304604d2d81300230152c48c19812354b386aac0c1f97ef2e6123386246aac00b9848c02a5aab05cc04fe24642f8e18c2e02a585cc00000091a498005cc4930bb06608c79811bfb2e648c0b982306624624c5d893606000b9a0b12608d05849b0300000b9a5b01730462ec11b03005cd7b7027701189304630782e617608c4589181760cc1181305cc1189181185cc08c918330176023048c0477cc10931730024c2ed046091839825b04617307300008c02858634565ac198630b98630665ac50b12670c4985cc499c30142c7986312d8631e60e180285a8ae2e6943af5e5ac19826f0c60ccb59c3093386050b0c70acbe618c19af98630660002f98632e189b02e606658d70c1733861730c62e682c19a0b066c0cb9825b0a696c29b73066dcc1988b0bb1160c624682c1981306682c09a0b12306648c08c91c2b6e65cc918099b98099730042b5f64ac19a973256173419895842b25b4b992b0b992b4b6030adb997cd2560cdb9a833256a5b6e6a96c2158b9896c5cc25b00210adb9a89e2e6dcd7972560cdb984cebb783325696c5138373021589b0669732565cc0cc95a15a5cce197338610adb9af98631730c682c95a0b066dcc19a0bbe682c1992b06696db9df34b6fec45b7322edb988b0631236e60cc09833409b73123066246dcc8236e648c5cd0ac96c38608565cc099236e648d6e604cdcc19b7306601b981160cc9181306622c119230118636e648c18c098330260cc09891804c046001304581345cc0981e608c18c099c300260bb04626c199230460cc5d823246049b732461260460cc1183304618c0e6246073011853002305d8233862e608c918118330260cc65811833008c2461cc1181338604c008c0001fd845814b648c12d8130662461fd80004b60fec3188b00096d0586302682c18c25b3fb02622c025b5e3c073c04c25b02618c098c0e01558091855604b60918230c62ec3188b04b670c00930262ec0988b096c9180ab80980386fed558004b604da181230e6063002600c10c0180448c0182194adcc123ad6008048c0181300604c000db98036e609180306e6091801a2b15ac48c018331230065cc0048c01b4306624632c01deb1960048c018f300728c9180308b0260ec199230260cc4582324608c02c31b730c60260cc09891804c046026dcc91804c198130660c6fec222c04d17302728c04e51823018c6eb804c0458132e604d00610c0980302648c0992306608b04648c11d8b02300320031813123143e02ae02602301349fc2460132460260c6a960cc1cc0ccecc033048c00cca9600cc17572460199c3006622d52c4583980330f306648c14c04c2980cc813246033048c798332460330e724c3988b0e60ce4980730331e61cc0019801cc19873000335f61760cc7987300cc79823000cd2d8730665d3c1180cc1cc01980a16000cc1a1800cd158a16006648c200cef5800000000f3000000033003cc0cc3cc0cc0025b0660798000cef583301a18003300000003cc000000000cc0025b0e60cc1e60cc12d879833005560f30660f32e61cc066000000000f30e600000d0c0f307306734c2ec198f34d30f30468ac5d8330465cc3cc11819817608d24682301980798686000000000f307300000006860cc118330460ccaac1985d8199d98066a96aac001980304300617600cc32c19aab06600d52c0180cc803155803305c5d55801982dff52c03312300cd55603300bb066017606632c5d80019c930bb00724c2ec1188bb0000cc45d80665cc118006696c5d8332e1e08c00cc5cc1996f70e6003322b0ab456019800a168ac000000000019d0b00033386170701980b77d0b00001989e60cc0197313cc00cc9e600c019803246400000019800600cc018f34f303313cc01800000001980065cc0cc5cc0198012d8030660b980019803bd60cc06860000cc00002e600c000660343000001980060155812d80aac48c018331230065cc5d803300617600c12d8332461760cc6580303319600000918031e600c000001a18030033000617600d15894600c9180306600c97300606625182300608d556823066010d0c198cb1260cc018cb0060cc24c08c19804a30063cd28c018f307302300600a238000006860cc00300feca0cc10d0c198cb06632c1987f65066aa00a1f80001a1833) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := rdLv WT 10 48 0x2b070030902800182b07003090280040072c82b07003008280040080ac1c00c020a001000e5825c2b07003008280040080ac030082800400089c2b07003008280040008a02b2c41c00c020a00100202b00d1a008280040070b41c00c020040060b42b0700300801001c2b07002004001f982b07003008010007e70ac1c0dc020040060ac1c0dc0300801001c2b070030900200182b07003090020040072c82b070030080100020825c2b07003008010002080acb10700300801000208ad02b0700300801001c2b071f600c020040070aefb0700300801001c2b0700300aad004007be82b0700300801001c2b0700300801002b170aef90700300801001c2b07003be0020040070ac1c00c01002de269c2b070030a001002de70ac1c00c020065e001c2b0725d00c020040070ac1c00c02006f7001c2b07003008010024970ac1c00e2d00801001c2b07c1c00c010017970ac1c00e2c0040060ac1f070038b001001c2b07c1c00c028b00100202b07c1c00c010009a70ac1f070030a001001c2b07c1c00c020a00100202b07c1c00c020040008202b07c1c00c02002de70ac1c00c0200400669c2b07c1c00c020040066a02b07c1c00c02004008ae02b0700200400020227
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1118) (nx := stop_x_7) (rdH 214 8 11 4990 818 0 0x8560cd1615954199615833856cf38335506860cf0180d0c19c2b000001a1833010ac19a2e6833042b5f614c0cc1730334b6a14d82752d85306860cf0180d0c198021585306619e70cbb85ffd0ac298066856d0cb9800000000686019826c0cc04b65cc82cb983302e601997d819905819e3b033096c19a0b0668acb98332fb033c7610c03325b0666e3c5d81980002e60cc41b57e0ccb980000cc4d838625b1c37d670d7d8e18ab012d955beb377e10df5aab03866c1c5dbeb12d8856fac70cfac91beb106d5bbeb856003eb70670c198b983309b033096c82c25b0330e18435f59c30330860c2b38614c199f5870d5665cc19973066acc1992d826ce189b386e0bafb386bece1a0b56682c19b8306682f19a0b066acc1990ad7db1989325b12696dc1e334b6556e0c19823066d8b8237065560ccaadc19bb7086e0d55849955b8335fe08dc1896c00856e0c39bfb70620daaf7061cce0c19b8306601c1843867661c35f6d26038600ecc19835de70dd99c30662e60ccaa65cc2fde386ecc1c3000000003b3066000e1deb1c30ecc0038602fb0332e60335f60cce1833386066012d819a0b3860660df3afb03301ae7386066001730332460cc91b54e0ccb980000cc5f617300661058332e6033cb60cc1730a608330becb989b38617d8198b9819afb06682c19a0b2e60cc0b980cd96c0cc12d81990581997d83337be2ec0cce197301992d83304796c1181980002e6d4f8330e60000330001c30331c303301c3019deb00000cc0e1800cef5800cc8664ac1c3001983860000000000ce15b1d954a0ce158686c761a19058334160cd30ac1999df32ce5f9e1580000034300ccb989b0332e621589b033c7610c19913648cd8b84324626c4a1589b066bec5d8335f632c4d8198cb042b5f682c4d819a0b086becc761a18331560cc5583385620c79a158431e600085617620c00000001a18330860cc218334b60cd2d8330d261a183355649183325b06600003430662ab096c19b433499c30246168600556012d80e183304b60cc2466931c30000091800034324600661230660aac012d81986860cc1231960009180b43123120cd54d77b5ce032d8686cb61a1954b3ae0cd54000001a18334b61760cd1591768234562ec0e19730477ac19e5b0669245d833046a38796c11833386033046196c34306696c034332da5b41624c1982341608d2d8198731761cd06696c398334398f32fbe08c79995f25f5c873000000006860cc118330460ce1583345856506658560ce158aa180c34320b06682c19c2b00000034306608561cc458332e61cc19a2b10ac09a2b0a60cc0985cc098199230268535f7c099230a6180c34306618c198630665cc6585306604c6580085614c19a15853c0619570be7a1585300cd0ad0597300000000068604c03304d80cc02ece18bb000331760330ba62ec00333862ec0332e610c0335f62ec199a5f08600662ac06620d74c019896c08c19a5b176023070c119c3093023066093706126001cc004670c08c1982306632c08c198231c317604670c218119c304670c09301cc02305d82313608c198bb046033070c118006608c19801cc001182ec119c30460198cb04606608c70c1982317306608c82c1181980e600199731360665cc21819dd3136421833000000003861a18331560cc55833ba60e18431e600ba60cce185d88300000001a18330860cc218033456100cc0000e1800660d0c0677ac0038605500331e640386000000000665cc0cc5cc001981c30332460cc6580661730033bd60cc068601983430006600000b9800000000665d306600070c34301c35d31c30268ac298330265cc299730260cc1c30a60f30a60cc098cb0a632c00ba614d9cf0260cc1c302614c00000000068604c0332e626c0ccb98430334b626c19a5b00002ab1260cc6589303319600c661a1833055620c79a3d8431e610648c10c918830664b60cd558498830068610c19808600cc2183308600cc218330860cc025b06648c0019834300664160ccaac9230096c000000334560664b6033048c0665cc019deb000cc7981992d8000ccb98198b98198004b60cc17300cc91800677ac1980d0c000019800002e6000000001988b06696c1980918730668ac47b1230a60cc48c299730012305f30d0c1986306618c198cb0a60cc098cb026066aac1230a604c4b601230a600000068604c00cc0130285a5b00000b980006605cc0cc5cc0cc0b98198b98198b980000000000cc0215a5b173000001980005cc000000cc0b98198b98198173033173000331730003300aac48c19803860cc0b981c300001230e60cc155802e61cc00cc24632c012302ab00662462b9c3980330123066401734931730468ac05cc1183309261761730460198498331260cc0b983319624c1982319608c0cd0589304682c118330000017307306624c398330460cc11833041730460cc7ff856f823006608c1982300cc00c21823006000006600001730331730001992303317300cc01deb00cc01b430660173000000660b9806600c00096c498bb126bec096c09300136c0e624c399230462ec11afb096c0118930cce08c398232468ad36c96c5da2b012d8330462e608c1989319608c6589306608c798730664b61cc7982b5c96c1183304615582461cc2e602ab0918330e6173002ab04b670c048c1987319602ab00000bdf801230aac25b012306640386021712317d8b981345600096c17302670c017d800b98f304b60e65f604c45b34e0b98131960096cb981078098bec31b432e780c5cc0006030130c6042b4b60cc5cc198d0c19deb00d0c198010acb980000034306602fb000012d85cc398330c60cc31833bd6c0602e60cc318330c60cc2fb000b9825b05cc31a04c1981306604c19b32e0b981300330260cc0980332e6040e0265f618c4d812d86306618c19e030c60cc17302600cc318330c60cc318330c60cc65863006618c198630661730c601730c604c60306604c19813180c198130000198bec5cc31a2b0004b60b986338600bec00b98331e6096c5cc5f60cd9c705cc318330096c198b981ff0c60cc5f60ce15973c062e780c25b0630660c60066005f60000012d82bec19d0b25cd80c14b60cc2fb000b9825b025cc198bec19b37e05cc19804b600cc03ee5cc1997d9731360cc25b1733865cc19afb06682c19a0b2e60cc0b980cd80c0cc25b06682c1982bec0cc3cc0664b60cc8730330bec06614c0cc96c1984160cc05cf018330260000330e62ec3989b0a60cc1cc118e1873000cc3980cee987301985306607300033116ba60cce187300ccb9813000cc3180ccb9873066409801980025b0e622c073000ccb98000000000331730336865cc00662e600006600c10c00c2182300608cb982306600c10c8419a5b0230660000279800c2e60663d1c11957e00c01989e60068ac4f30068ac0181982e60cc0192315ae41192300606632c018cb406627980305cc00c2181300604b6910260cc2e604c02e604cb98135f604c1730099730261cc038e0262fb0260cc04c12d8398130660c60330131730130bec0983b025b19604c00cc2e604c02e604c0660260b981300cc037e01306604c19cf302600cc0983302600ccb9807bc009805560663cb99c32e61558009185560b9838601b7123064fd55848c1980070c2460633c0aac2e6000000246fec123) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := rdLv WT 10 48 0xac034680200400b55c2b07003008010002270ac1c4680200400089c2b0700346802002b770ac1c83c030080060ac1c83c0346802001c2b0720f00c020040070ac1cc0c0300801001c2b070030080100022af602b2c41c00c0200400af602b0730200c020040070af010700300801001c2b07003c00020040070ac1caec0300801001c2b070030040026adf72c82b0700300400269c2b0700300400268e5725c2b0700300400269c2b070030040026ad570ac1c00c010009a089c2b2c41c00c010009a70ac1c00d1a00400269c970ac1c00c020040030e02b00c0200400088c370ac03468020040030deff0ac1c00c020040070ac1c00efe00801001c2b072fd00c020040070ac1c00c280040060ac1c00c02bf001001c2b070030a001002df72c82b070030a001001c2b070030a001000e5725c2b070030a001001c2b070030a001002d570ac030a0010002260ac1c00c2800400089c2b2c41c00c280040070ac03468280040060ac1c00d1a0a001001c1c00c28004001dd82d070030a00100182d0ac1c00c280040070ac1c0a0010007e60ac1c00c28004001f9c2b070370a00100182b0703700c280040070ac1c00c280005e6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1118) (nx := stop_x_7) (rdH 214 8 11 4892 920 0 0x9180198002460398000000001992306608da1800003300aac48c19801c30660751cb980e180009181c30662ab00660b8f24600cc2460cc15580b980cda1833048ef58cb00048da18330269c97700055580007a9c0066000405e24600000019802460cc91833686000048c00cc123006648c19bfb02aac019848c003d6e0000000000330005efc48c0019a5b06696caac9230664b60cc556405e52d82463860cce19fb70f478332460cce18330e19559517006648c19a2462e1c001980024600cc040aab0019bfb0923000f578000000000000cc458332e60cd15880624622c198130b981230e622c1985cc00918730c60cc319faf0f4383319618c1981319604c198318330c60cc20189188b06604c4b600048c398330261c302606604c19813006648c0983306fe04c1980983302600cc918130660ddc0980330068ac2a4e0003300610c11803000cc918036860000000cc003006600c79837f03301300604c01800019824600033000caac1985560199d98066a9601989b04313617600cc8ac70c14d52c29820cc38600cc2017386066152c01989180668ace180cc02ec19805d8330bb019a2b1760006724c2ec29c9317600198930668ac5d80665cc118006696c5d833401e08c0332e60e600cc0045601981158019923210580198343019deb000022b00331e6a16066142c000000000ccb980cc65803317300cc11583305cc00019deb0660343000019800002e600000000198045604b62ec19822b1231760cc2465cc03861760cc12d8332460cc048c0cc6580000048c00001a18bb003309183301158bb19608c918bb06608cb9a2b2e608c19822b0bb0469c341180cc08ac34306632c4983304632c118330930660460660134c22b0463cc039800000034306608c19823066002fb00cc00a165cc00000000019973006670c0ccbec0663cc0ccbec000001980b9819a2b000096c00000041731560cc5f6543c55833012d8330b98338565cf1d8558330ab0332e78ec25b066173006696c2ac8ac0096c70c000285a2b29de2ad1584b60e1942cb5815696c0003862ae85804b60cc55801a163863cc55833080386012d8331265cc498335e696d158ab4b62ac1158933862ad158e189317d89338600000a1624caf30662dbc498335e68ac2ad15a90e4b69539c3093386285e331260cd8cc498330c662ac49c2b0003198930096c199c300664eb2e6012d8000000000334560664b600665cc0cc7981992d800000cc02fb1c306670c00002e62fb00660b673860cc2e60cc3860cdd472e6038606617300660bec05cc19800b9a0cc141edf38600000bec96c0cc0b98333860000017317d83341731260cc04b62d7c498330b983317d8337bfcb9e5b173cb60cc498330930330b980033070c0199c306742d1582800ccb9819944cb980660e1819d0b0663cc900000000f9b800000033096cb98332e60cd75896c13696c0bece1a0b06682c19a5b1264b602e1b83066e0c19955a0b06608c19a0b04682caac19aab043556126aac08d55c2b70696c418399c181182fb000e183300173000ecce18033005cc1980b98cb0000bec1981c32e63a8e70c000b9833bd62e6038600665cc0000332e5973070c000000000cc1c303e6e0006600002fb082c2192309b0431360000020b0662ac198ab066bec20b002fb06696c2ec418330ab066bec20b0860cc043006610c19843006610c1984306625b0660918330b980aac010580cc004160cc918330123033196000001230000068648c00cc2460cc10592d9058234562ec19823bd620b070c19817608cb99c317304670c066004160cc6589306608c658230661260cc08c0cc398bb0e65cc12d841608c79807306624c398330460cc1183304b610582306601180330460cc118330215a5b066ea38b9be6e0cc1a1833bd603430660042b2e6000000d0c1730661cd2d873116000020b17320b01730a632c0981992317320b02648c2983302632c298cb000b981306604c298130a60cc14c0980660260cc0980330260cc0980332e6105813066004c0017d800000cc002159730000000662e600cd2d81997d8000ccb981997d800198005f60000096c19d0b20f0fafb066c760ecba5b0660000001cbf102e60cc14e75f60cc04b600cc2e60cc17d807d1c04b61dff856bec70c1d3725b00000e5b814b7856bec04b60fac21580025b066112d80c2b096c198412d95664b60cd25b55983356696cbed2d80bec96d7d896df3f5f6accbed2d8ab3066e0dd57419ab30efbc2b5f6633771d2db8374bdd274b60000001caf856e0d5660cdc1968e83356642b5f6a3f92db834b62c5c1c190adc18012d800000664e32e6012d800000019a5b03325b0f9b80ccb98001997303325b0001992accf3fafb766f27bbdebeddbf386ecdd1f743ce1954ccc78c1f92b2e6ecdccf394ee2b9735f6ecd4af5f68079c3161e57f83b32e6ecc36f2e62fb2f539c3541735d9940017d84b61737a9c199c30791d7d8331c30745d2d83300000393e5cc198bec19a8ee0b98337660583a5b00661730660bec05cc198a002e6d0c198280003a8e02fb0012d83c7ebec19a4b9b2d83a0e96c198000001c972e60cc5f60cd02e60cc00af74b600cc2e60cc111d477a9cf3bab33c6eef383376dce19cff73dc19deb033bd60664330124ac0cdcc7256e47b89e0cd5994a706670c577800332560d9c19a5b03325b03300825b0670ad7d82800ccb980000003321997306612d819825b0338560ccb992000000000006697da0ce8580d0c1980856000d0c0198010ad7db43000856787caa550670acd0f1d80d0c19a61583333fe661cc1bc2b0000001a180665cc4d819842b1360ccafb06644d9755d4b626c4a1589b06697da0cc42b5f6d0c4d819afb033c760343066000002158000000000d0c19a5b06696c198343067a4da1833116c1992d833000006868b6476fc96f4983339ded0e2d94b6168612da2d840825b4199c30660d0c198e192d83339de96da1a5b03322d92b025b8b6605c4b60000000d0c19afb081d4704b77ac199c30661a192d9730896c05a192d819c430668b10ce8fba2ee83a0cc1a1833cb639de68622183333de4c430000001a18334b60cd2d8335f710d557dc430334e87896ef59066886a5b588696c1995296d20cc034306796da18330a5b68696c0cd2d81988860cc96c19a973886c13a5ce21b2fe96c603d80788696c0000000006860cc042b0668b9a0cc1a1833a16000034300660042b2e6d0c042b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := rdLv WT 10 48 0xc525c2b07003008010020970ac1c00c0200400b5602b0700300801002ba7a302b0700300801001c2b0700300a380040070ac1c00c0200705001c2b0700200400088e5725c2b0700200400089c2b0700200400b542270ac0300801002d5089c2b07003008010028b79342b0700300801001c2b2c41c00c020040070ac1c00d1a00801001c2b0700398c0100182b0700398c010002270ac1c00e6200400089c2b0700300a4c0040070ac1c00c02004be60ac1c00c02004be089c2b0700300801000be08a02b070030080146182b07003008014600070ac1c00c0200518089c2b07003008014600008a02b07003008010024b79282b0700300801001c2b2c41c00801000e5725c2b2c41c00801001c970acb1070030080100202b2c41c00801002d570acb100c0200400089c2b2c41c00c010017b70ac1c00e610040060acb10700398401001c2b2c41c00c029840100202b07003008010023570ac1c00c0200400561c2b2c41c00c020040056202b2c41c00c020040098202b2c41c468020040070acb100d1a00801001c1c00d1a00801002b870ac1c00c0200400c11e110700300801001a110ac1c00c020040078441c00d1a00801001c2b0700300801002d57
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 1118) (nx := stop_x_7) (rdH 214 8 11 4827 1037 0 0x198633863b821a5b023555811955843b1608c02ab000937d3c000e608c5560235560234b1c24c12d8118330464b62ec04612d81260460cc96c00e60118334b60460cc118332e60460cc1192d8bb0234b610c119558235f6024c0730046006605d80000066041806603980000006696c019afb000331e626d800033000000004b62ec198cb15606632c21819a0b1560cd05843066096c198ab0662ac19cdb096c218f309b6106096c2ec418330ab06684b610c0ce6d8ac7843006610c19843006610c1984306604b61cc458330b987306618c19863066096c1986306618c19a2b4db25b0268ac0025b0e65cc098f30e60cc098cb0c632c0981989b6116004b60e604c41604c0660260cc0980330260cc098033425b0260cc09cdb03cf02601980184304600c0000033000c1980302600c0980302600c1980302600d1581992d8000cc9180ccb9806600ef5806600da180cc7981992d81980030025b0000cc018055607d1d2d8e1800091855fcaac25b070c123456012d800246002ab066001c301008091bfb0246002fb4b60aace1955801f3f382ebec0002a58e19230623955805f644f8e18d8e54b246aac005f601558a96015580066002e60000000664b60003305cc0033000002e6414e0ccb983302ec498331260cc012301cc198930e60cc118330460cc04600cc118330460cc17608c5cc070c0000000209f4b605560024605580b9800001230ab106aac559c10c1730070c48c21883556173048c5db4306648c558cb0877ac659231560cc21bfb0224620c798436860cc1401558330865cc1558432e600001558cb1560cc218cb0005f60aac418f354b0863cc000152c2ac41aab0860ccab7800bec2ab0862ac218d7ea9610c4180000bec2ec0cc0b98332460cc498331260cef597319624c1982319608da197306602e641624c11a0b0460cc000017307306624c398330460cc11833347c1730460cc096c30dc1180330460cc118033048c019923066fec1047aab0066123000f9b8000660001230337f617bf123000000000331730665cc2ab2460cc5cc70c199c30677ac01a19c32ab20b98123000001a183300aac48c19801c30660751cb980e180009181c30662ab00660c2f24600cc2460cc15580b980cef59c3001236860cc214784dc002ab1232e6005560751cb980e18000024615582e60c2701c3048c15582e6048da19c300123869c658427f097824602a58091aa586311602e6091a2b152c0173001230e60cc098cb0c632c098330c6aac00b9800123152c0988b05cc12302618c098d6e48c09833077e00b98332e61559230662e60cc1fe70d0c198cb06632caac82e6048c0000001a183300aac48c19801c306607c5cb980e180009181c3066155600cc183e48c0198491833055602e60336860cc1234658012304d3c24e1558331230333b300cc48c55600cc0c1f24600661230660aab003302e3c9180198248c0cc15583b06648c0198658330024709383324609770662fb2e615592d8b990139c3556fef9c32e67bbdc0f0e1955905cc1232ece38648caaac9971734afc7ab933e470d292300608600610c1180304648c118330060867f5c3dce0cc91811833000c0980302600c0980302600c0980302600d1592ade00d1580306600c2e600c01982368600c9182306600c70c658030331e641df8031e600d5597472abe00d558997006173257e0cc918f570464cf80324608c8970061c30d5e0cc91846f076e00c9180300155891973002ab03e1e5cc070c00001230aac173060b80e182460aac1730204e1800246d0e1270aac1982307c1cb9870c48c2ab0b983302e3c60783860cc1230aac1730305c60781c3012300608600c1184270c9183300602600c20cc00020ff0000bec558bb15696c0002498558830aa3817d84317610d2d84315610c69f49308620c017d83308648c5d8332fb17648c2183315632c218cb1560cc218f34932fb1063cc2aae5f610c198bec00004b77acb98cb1260cc118cb046d0cb9833015602e6049800000082e608c19804305cc0118930d2e08c398231060000bec0025b000092638648c2a7e5f6012d911e386347924c91afb004b60cc70d058bb41670c5d8324c0425b1768ac118330237f6aac002fb066046aac005f682c4982341612600017d800493005f61cc498732f685ff8118005f608c4986870461cc1197b0bb2e60460cc08cb9811aab011a10c119558bb0465cc1197302355608c96c5d955808c25b176011aab12d849811833c66107b84992d81260000e60001180173003300005cc073000000003325b0336865cc000660b980066015585d97302ab041ce5cc070c00001230aac02305db80e180246d0cb9848c0000000017d85d90580b99c3000002e60e617dc17e0b982319604b617be0460b9afb0bb126d0cb9e5b173000196c08c4982fb296c19c1ce2e704b8331a1833bd6006860cd7d905cc19a5b30ce5cc000006860cc001017d80096c1989306624c19deb65b0096c4990460cc000017307306624c398330460cc1183382bc1730460cc096c2f5c1180330460cc118332fb12626ce1896c04983309306624c19e5b1260cc004b624c19823cb60498331260cc6589300cc82c4983304796c11819805cc498331261cc0cc49873000019809261cc458b987324692618c4580b98630e618c91892602e60617c049302622c1730261cc0992302618c098cfe039f0b9a498b988b456017306604c798730662e61cc9181306618c6581319618c19801d78b981306604c0182180184304600c119730460cc018219fcf0f678334b60460cc00302600c0980302600c0980302600c098b9b953700185cc0cc7a78232ebc01803308be0e5c00d159557200d1580303305cc0198d5704648c018198cb00632d06600c7983af200c17300308608c01896c0118332441183312d82302e608c5d82305cc0465cc179e0461cc11afb0bb0460cc08c2e603302325b02306612608cb98398230bec1183b12d802306608c658230006608c0b98230660460b982303305e382303302306608c199a3e046096c17ee08c00cc118330460cc000103fafb019a5cc0019973000006600b980409e0ccb980000000066000052d81231260cc498330296c0cc000001230e606624c398330460cc118330011800330460cc118019923033091807b1c0003300091819bfb101f891800000000cc0208f2ab00660918006605d800006600048c2ec41800000066aab019848c000cdfd81246000cc25b06696c2ab2067296c70c199c33f8e1e9f0661c32ab248c1992d81230663860cd559006648c5d380332460e3c1982ab0332e60aac0cd2d800055610c918bb0662fb1760cc658ab03319610c0cce18ab03338610c7efc3d2e0cc1558831e680610c79820184324620c1992d83355617620c1985583355610c1995270aac218332a3e10c00cc2183308600cc2183308600cc123006648c19bfb5560332067246001ebf0000cc000102f880dc48c00000000006605d83324600000330e62ec3992300cc0730000000cd1581992d8019973000331e60664b600033) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := rdLv WT 10 29 0xac1c00e6b00801001c2b0726a00c020040070ac1c00c0200709001cb20700300801002df70ac1c00c0200400939c2b07003a40020040072c82b0700300400601c2b07003a3c010018b20ac1c00e8f0040072c82b0700300a8f0040080ac1c00c0200400675cb20ac1c00c02004006760b20ac1c00c0200400a3a02b0730800c020040070acaf0700300801001c2b070030087f00182b070030087f000e570ac1c00c0200400a34e580ac1c00c020056e001c2b07003008015b80039602b070030080100114725c2b0700300801002ba8928970ac1c00c020040080ac1cae40300801001cb225c1c00c0200400725c1c00c0200400395c970ac1c00c0200400c1e02b070030080100218725c2b0700300801003068
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 1118) (nx := stop_x_7) (rdH 214 8 11 2817 1089 0 0x5561760cc00aac48c5d83309197300e185d83304b6070c1230331960000024603860cd5585d803306e382460cc8bb0033091833000000017d82300cc00bec198cb1260cc118cb04606682c4982341608c19804930bec118f309260e60cc498730660085f608c19901f0dbf04600cc11833046006600610c118030000033000c1980302600c0980302600c1980302600d158198032e6000332460665f6019803bd60198036860331e60665f60660bec000000cc018000000004b617620c000000336865cc03304b6001982e60019809b6012d89317624d55812d81261cc5d87302e601cc498732e608c5d82355612d80231261c3c118730465cc918bb0664b62ed158096c198231730460cc498cb04632c498330463cd36c96c398f306db92d82306608c015592305d85cc0411eaac2462ec198bb0b980155825b38602460cc5d8cb000000024616572ab096c048c19900e1824641601730868ac00096c2ec0000008afc17308632cbec593c10c025b17308620da1973c7615682c10d058ab2e6000c760862ac085696c198b983306860cef5806860cc008565cc000006860cc005f60004b61762e62ec19deb63b2fb15642183302e60cc558331560cc0000008abc1730860ccbec591c2180330860cc2180330860cc2180cc13606604b62af1d8ab06602fb1560678ec2180198ab0662ac1984162ac0cf1d84300331560cc5583300b98ab06615606615600003300608600610c118030465cc11833006086801c3f3e0cd2d811833000013cc0061730331ede08cda700600cc4f300606627980345600c0cc17306600c918db7208c9180303319600c65a0cc018f313cc0182e600c0cc0060cc01812d92210c19afb086000b98163f0432e610c5d8432e610c00665f6086096c2ec218330ab06617302181980ec0cc096c218cb0860019805cc2183305cc163708601984306610e79843066bec23be10c00cc2183308600cc2183308600cc96c0ccb981992d819804b606648c0066fec199230332e60000000cc9b648c01984b6066096c0000000033002fb0004b60cc0b992302e648c17ddeb2e632c0b9b432e60cc004b60000000b9856bcbed02e60cc025b117e38637b82e67f696c2ab21ef422e96c919fd9c3556fff9c34b67e3dc270e19231fd923496c123238648c7f6aad49f25b4b7c7af98de22dc70c6ef29230556004b6246055825b3860000048c2ac41aab15a7043096c01c312308620d558096c0038624610dfd889fc44de24610c1d8096c123159f04325b070d5583afc08612d8038624610c41810c25b0660760cc32c19d8b0824604306608728c10c0182180184304600c11c3ce48e10f04648c018218037fdce1a5b386fc3beb24604648c00302600c0980302600c0980302600c0980345625180306600c1980325b2e600c19a48c01833046d0c019230460cc018e18cb0060cdf58f3128c018f30946292e00d2d8034b5df592302300648c45781b9df5800c246006025b048d55831dc08612d8038624610c418acb8430464b60e1821823096c070c21ca300610c81308600c19810c000000aac0fbf9c1f04b600002e6155804b6453a8dae0b982ab0012d85cda183305cef58cb0005cda18330501558234b608c1982306696c2180aac024df77003980460cc25b08608d558235f6024c07300460cc83fc1182ab2e608cb982355608c96c21cdb002317d823c660804992d8001cc002302ab0660208f55600cc0aac019aab006648c19bfb2ab0007dbc0033001558019bfb0663cc83380602ab000000000cc1047a5b55604b60cc10d55804b648c5dafb0004b62ad058ab08682c2ac0096c000007f615620c222f0d770430096c218ab0863679fd8431060aac096c48c09304b670c000048c0e620c3988355618ee04612d8038608c39823106d0d55812d82462ec558498437f648c000aac08caac2180aac11aab0930460cc126e0c00e60023070c21823496c11a2b04980e6008c20021072ab0060867fbd2fabb830aad5ac55600c0980302600c0980302600c0980302600c2ab001b83006e0c2ab0060e0c003055600d15803066aacb98032e6015582324600da18332ab19600ef58cb2ab06600c798ad600c798039460aac08caac2180aac024dc1801cc11aab011833011b830939461d6e10c11a4b608e518093046fec21cc023) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1 ++ stop_d_8_2 ++ stop_d_8_3 ++ stop_d_8_4 ++ stop_d_8_5 ++ stop_d_8_6 ++ stop_d_8_7 ++ stop_d_8_8 ++ stop_d_8_9)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 461 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := rdLv WT 10 34 0xac1c00c0200400b7dcb20ac1c00c020040070ac1c00c0200400395c970ac1c00c020040070ac1c00c0200400b55c2b07003008010002270acb10700300801001c2b07003468020040070ac1c00c0200400af5c2b070030040026982b0700300801000c370ac1c00c280040060ac1c00c020a001001c2b07003008010002070ac1c00c0206801001c2b0700300801002de70ac1f0700300801001c2b07003008010000870ac1c01c0300801001c2b07003008010001970ac1c00c0200400a69cad0ac1c00c020040070ac1c00c0200400101c2b07003008010018f70ac1d0700300801001c2b07003008010003d70ac1c00c0200400011c2b07003008010001870ac1c06c0300801001c2b07003008010001070ac1c00c02004000f1c2b07003008010001270ac1c00c02004008fdc2b070030088f004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 461) (nx := stop_x_8) (rdH 214 8 9 3675 0 0 0xe4f03fb5f60ccbec82c19a0b06771e2c3c82c19a0b06600003fb02678ebc0198393c7f657deb783357de138336860cef5833bd60cda183301fd83368667720cda1833e4f008fed7dad2f65794b6369dfd825b37af1db432e77acb9ab4347f78edfdafbb87c765cd60f4de9f7c7696c000001fd97356865d72e6d0d0e9efed7db6f8ade43f3a74b648ec7638e00367cfecd4f653a5b2467f670d55dbf9c34b6affa670e1923000000e2efed55b6b92dab390dccfc47e38637e0fef67d55ad2f296f09c919fd92368670ef5923bd670da19230127f648da1a91e48d5a1923d9f7f65adee57aaab08047f6d77d4764fe4baabbd6aada1b7af19b435563fb5576eeb4f57bd2fa7bf19aab0000000fed5564e3d686aac7f66cf62f5cf55f21799baab2376331b70fed2d8334b69b65a7fa6ec8f4b77fe4160cd05833b6f15de4160cd05833136c1992d8334b736e19d2d83320b4db38780334b632f006736c1fe0cdfda5b419a96dfd833d17bff68fe47a5b6860cef5833bd60cda18337f696e25c19a96dfd83368637f20cda18332fb2e62555952de43973bef2efce1aabb6738768e5cd5cf5bf4af49fa4c70f499c324654b05cd20e42f9233f78e19233dfb83aab6c71735574c721399398f88bc70c6bc28e1ee48dfd92aadfd9c872e6df79235a1a70ef59235eb4e1b43246fed18e491bfb246b435477246aad0c91bfb2bed2e6fec190f7ee5f69591f80e4b0ff0dd2daedf2dafb37af2db432e77acb9ab436d7f2d97356bd2393cecb696c9264b9bfb43f9737f605ce3fd2da15e13cb9bf3b2d9733dbb7fafb568635f2e6d0d6bf153d2fc83e62e61e96c89d96c69c27e1de5cd2d8334b6155affd7de54b67f692aaadfd9419a8e1833386b5759f959f58f47e0cc3860cef58336860cef58336860cc80648c1992d81238b70665fd95246fec0cc70c19aab37b8033246307233833686419b43006648c1ce0cc07f68aca0cdfd83435eb0d0c19a2b0668ac198007f600000d0c1983fb108426860cc03fb00343066514aa133e94747ba11c7af6ef35bb13acfaa3a5ba0b97f93f84dc37e85858f8002f582fb296c19a2e68330bd60d0c82c19a0b0665c305cc19a5b41f973000001a18337f613430677ac421343066fec2006860cca2955585656865eb52b43099749fa3bd06f0ada1a542b3739abcb2e4af17b8343856d0c35d0ac19a2c2b2a833856686bd66865eb1a185eb3435eb3430667f60a3430677ac505034306621583349ba39d05f0ada18bd61a18337f6d0dfd92000000006860cee9833574c9c306670d06617ac3435eb06860cc5d306774e4bc199c3ba703e70c000001a18337f61084d0c19deb0d0c19bfb0801a18334b60cd2d855612d8330bd601a1af5b43386fec2109a1833bd61a183323d9230664b6048c1a18337f640000000d0c19807f60cc5cc82c19a0b0668482c19a0b0660249c000fec094e2ef00660007f64b9c4b8334b9c5b8336860cef5833bd60cda18337f724e5cda1833c8336860cc0000feca31d0fe412d8fed7d9bd780da1973bd65cd5a1ae032e65380d2d8124e2008171fd980c1fdafb56860af2e6d0d6a714fc81e5ce96c87d80c67c027801fdaab1296c919fd9c35569c34b650e1923000407801fdaab69f25b537203963885c70c65c0238024fec9296d2467f648da19c3bd648ef59c368648dfdc07923686847923568648c007f654a92307f65292301fda6f9adeb246d0dbd77cda192337cc91801203c4000feda5d87d61d4bd24641bd6861ff95f92320f5f318f000feca0cc2f586860cc798331e60cc000fec00000d0c19803fb084213430661fd8034306601fd9419821a18331960cc6583300007f603478001a183307f62108400d0c1980bfb00d0c5677575d508a91e9c7aa43fb55bd794cd0ef5e533431fdb43729b43ca6b43ca6d0f29b4300000001fdb433fb1a1d9fcafea4e49f15b881c0c3b431fdb439e60cd16799482c19a0b0668482c19a0b06627983324cf30664169e694c2ed0caee0cda1925cfdc55e54e00ce7989780fc0dc19bfb9e683357f60ccd0ca6fe5467066d0c19deb0677ac19b43066fee7986783357f66075770660beca5b0662e60cc10d0c198cb06632c19960c17306696c9730040001a18337f61088421a1833bd61a18337f6106860cdfd973419a5cdfd8332e60ccb98333432fb296d0668ee35f2e68198b98335f60cf4583337ac19b430677ac19ab432106696c19e8b06649b2e68337f60af2e6fec17306696c973066d160cd7d92bba83906628fb4306696c53e00ccb980bc19c130668b04ca0cc10d0c198cb06632c1988260cc9304c0202029700013b430667f60a08a0a003430667f60a06860cca5b0aac4a5b1c368670d55a70d2d9c35a1870c9195ac91a4b6048da18e1923556d0d55692d8fbc28f2870343246d0c07c91bfb2555bfb24a5b49185a1a70ef59235eb4e1b43246fec11e491bfb24678e51e50f62c19a2d8b28330434306632c198cb0662c583324d8b00408000d0c199fd828210803430667f60a06860ccb28dfdca3557f655552ca35551a1ca3687a0da1ba0da1e835a1debd066877af419a1e83687a0da182651abfb9460debfb2651b436834a32528a3c95ca1d427707fc0bfb4394601768696c19a5b0aac25b066086860cc658331960cc8e648c1992d81230000401a18337f61084200d0c19bfb0834306776c19a2ddb28330bd61a18331960cc65833176c19926ed80400800007b43066fec2108420d0c19bfb0834306720c19a2c8328333430bd603435eb1960cc48306649906d0cbd60400800003b43066fec2108420d0c19bfb0834306601fd9419821a18331960cc65833000fec01000343066fec686005fd82108400d0c19bfb686000aa3fb686e2368788d68788da1e2368601fdaaaaaaaa9a1debc477af119a1801100fecd0c1fd94a490b4307f6d0c3fb) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9 : 34 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := rdLv WT 10 1 0xac1c00c02004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 34) (nx := stop_x_9) (rdH 214 8 6 62 0 0 0xa2bfb5537adfda4a6f5a0925fdabd62bfb555557ad2bfb) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6872436953579389166
def wit : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.not, [16]⟩, ⟨.and, [14, 17]⟩], 18⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 9) (p2 := 25) (p3 := 29) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127154__k13

theorem PEqualNP.Outside.V_meta_127154__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872436953579389166 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872436953579389166 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127154__k13.upper, PEqualNP.Outside.V_meta_127154__k13.lower⟩
