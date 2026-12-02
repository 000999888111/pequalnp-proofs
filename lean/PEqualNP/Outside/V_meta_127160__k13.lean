import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127160__k13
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

def WT : List (List Nat) := [[0xffff0000ffff0000,0xcccccccccccccccc,0xffffffff00000000,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xfff0fff0fff0fff0,0x8888888888888888,0xffffffffff00ff00,0xcccc0000cccc0000,0xffffffffffff0000,0xcccccccccccc0000,0xffff0000,0xcccccccccc00cc00,0xcccc0000cccc,0xcccccccc,0xff000000ff0000,0xff000000ff000000,0x3330fff03330fff0,0x4444444444444444,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaaa0000,0xcccccccc0000cccc,0x3333000033330000,0xffffffffcccc0000,0x444444444444cccc,0xf0f0f0f0fffff0f0,0xffffccccffff0000,0xfcfcf0f0fcfcf0f0,0x8888888888880000,0x8888888888008800,0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xcc00cc00cc00cc00,0xccc0ccc0ccc0ccc0,0xffffffffff000000,0xffccffccff00ff00,0xaaaa0000aaaa0000,0xfff00000fff00000,0xff00ff00ff0000,0xccccccccccc0ccc0,0xaaaa0000aaaa,0xffff0000ff000000,0xfff00000fff0,0x3333000033ff0000,0xfcfcfcfcfcfcf0f0,0xcccccccc00000000,0xffffcccc,0xff330000ff330000,0xfffcfffcfff0fff0,0xffffccccffffcccc,0xff00ff00000000,0x3330333033303330,0xcc44cc44cc44cc44,0xcccc4444cccc4444,0xaaaaaaaa00000000,0xbbbbbbbbbbbb0000,0xcccc0000,0xffff0000ff00,0x33330000ffff0000,0xf000f000f000f0,0xaaaaaaaa88880000,0x2222aaaa2222aaaa,0xaa00aa00aa00aa00],[0xffffffffcccccccc,0xcccccc00cccccc,0x5555555555005500,0xfcfcfcfcfcf0fcf0,0x8888aaaa8888aaaa,0xf000f000f000f000,0xfff0fff00000fff0,0x3333ffff00000000,0xffff00000000,0x3333ffff3300ff00,0xfff0ccc0fff0ccc0,0xff000000ff00,0x2222222222222222,0x44444444cccccccc,0x7777777777770000,0xffffff00ffffff00,0x88008800880088,0xcccc0000cc000000,0xcccc,0x8888000088880000,0xf8f8f8f8f8f8f8f8,0xfcfcfcfcf0f0f0f0,0xff00ffffff00ff00,0xa0a0a0a0a0a0a0a,0x333033303330fff0,0xaaaaaaaa0000aaaa,0xbbbbbbbbbb00bb00,0x3333333333003300,0x4444cccc4444cccc,0xcc00cccccc00cccc,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xffff000000000000,0xccccffffcc00ff00,0xfafafafafafafafa,0xfc00fc00fc00fc00,0xfffcfff0fffcfff0,0xaaaaaaaa,0x3333333333330000,0xaa88aa88aa00aa00,0xccccffffcccc0000,0xfff0fffffff0fff0,0xffff000fffff0000,0xffffccc0ffffccc0,0xffffffff33303330,0xfff0fff0,0x33303330fff0fff0,0x333f0000333f0000,0xcccc0000cccc00cc,0xcccccc00cccccc00,0xf0f00000f0f00000,0xffcc0000ffcc0000,0xffffffff0000cccc,0xffffffff00ff0000,0xff00ff00cc00cc,0xc0c0c0c0c0c0c0c,0x4444444444440000,0x5555555555550000,0x8888888888808880,0xaaaaaaaa88888888,0xcccc0000cccccccc,0xcccccccc88880000,0xcccccccccc00cccc,0xffcc0000ff000000],[0xfffffffffff0fff0,0xff0000,0xaaa0aaa0aaa0aaa,0xf000f000f000f00,0x3300330033003300,0x8888888888cc88cc,0xff550000ff550000,0xfff0fff0ccc0ccc0,0xffffccccffffcc00,0xf000f00000000,0xcc000000cc0000,0x22aa22aa22aa22aa,0x4444444444004400,0x7777777777007700,0xccc4ccc4ccc4ccc4,0xf0f0f0f0fcfcf0f0,0xf0f0fffff0f0f0f0,0xfaaafaaafaaafaaa,0xfff00000fff0fff0,0xfff0fff000000000,0xffffffffaaaa0000,0xcc00cc,0xff00ff00,0x888800008888,0xf0f00000f0f0,0xf0f0f0f0c0c0c0c,0x3333cccc3333cccc,0x4444444444cc44cc,0x888888888888cccc,0xaaaa8888aaaa8888,0xeeeeaaaacccc0000,0xfff00000ffff0000,0xfffffff0fffffff0,0xffffffffcc000000,0xffffffffcc00cc00,0xffffffff0000,0xf0f0f000f0f0f0,0x5500550055005500,0x7770777077707770,0xaaaaaaaa2222aaaa,0xc0c0c0c0c0c0c0c0,0xcccf0000cccf0000,0xff000000ffff0000,0xff000f00ff000f00,0xff00ff00ff000000,0xff30fff0ff30fff0,0xfff0fff0fffffff0,0xffff00ccffff00cc,0xffffff00ff00ff00,0xffffffff0000aaaa,0xffffffffff330000,0xfffffffffff00000,0xcccc0000cc00,0xccccc000ccccc,0xccc0ccc0ccc0ccc,0x33ff000033ff0000,0x7777777700000000,0x8800880088008800,0xaaa0aaa0aaa0aaa0,0xbbbbbbbb88880000,0xdddddddddddd0000,0xf0c0f0c0f0c0f0c0,0xf300f300f300f300,0xfcccfcccfcccfccc],[0xff30ff30ff30fff0,0xffccff00ffccff00,0xfff0fff0ff00fff0,0xffff8888ffff8888,0xffffffff00aa00aa,0xffffffff88888888,0xcccc00cccccc,0xc000c000c000c,0xf000f000c000c,0xcc00cc00cc0000,0xff00cc00ff00cc,0xf0f0f0f00000c0c,0x3030f0f03030f0f0,0x3300ff003300ff00,0x44444444cccc4444,0x44cc44cc44cc44cc,0x7777000077770000,0x8888888800008888,0x888888888888aaaa,0xaa00aaaaaa00aaaa,0xaaaa8888aaaa0000,0xaaaaaaaaaa22aa22,0xccc0fff0ccc0fff0,0xcccc000ccccc000c,0xcccc8888cccc0000,0xccccccc0ccccccc0,0xcccccccc00008888,0xccccccccffffcccc,0xcccfcccfcc00cc00,0xdddd0000dddd0000,0xf8f8f8f8f8f8f0f0,0xff00cc00ff000000,0xff00ffaaff00ffaa,0xff00ffccff00ffcc,0xff770000ff770000,0xffaaffaaff00ff00,0xffff0000cccc0000,0xffffccccff000000,0xffffffff00cc00cc,0xffffffff22222222,0xffffffff33330000,0xffff0000cccc,0xa000a000a000a,0xf000f000ff00f0,0xfc00f000fc00f0,0xf0f0c0c0f0f0c0c,0x8888888888aa88aa,0x8888aaaa8800aaaa,0x8888aaaa88880000,0x888a888a888a888a,0xa0a0a0a0a0a0a0a0,0xaaaaaaaaaa00aaaa,0xcc000000cc000000,0xcccc0000ccff0000,0xcccfcccfccc0ccc0,0xeeeeeeeeeeeeeeee,0xfa00fa00fa00fa00,0xff00ff00ffffff00,0xffaaffaaffaaffaa,0xffccffccffccff00,0xfff0f0f0fff0f0f0,0xfff0f0f0fffff0f0,0xffffaaaaffff0000,0xaa00aa],[0xcc00cccc,0xf0000000f000,0xf0000000f0000,0xf000c000f000c,0xcc00cc00cccccc,0xcccccc00c0ccc0,0xf0f0f0f000c000c,0x3030303030303030,0x303030303030f0f0,0x33330000333f0000,0x33bb000033bb0000,0x7700770077007700,0x7777777777707770,0x88aa88aa88aa88aa,0x88cc88cc88cc88cc,0xaa88aa88aa88aa88,0xaaaa8888aaaa8800,0xbbbbbbbbbb003300,0xcc00cc00cc00cccc,0xcc00cccccc00cc00,0xccc0ccc0cccccccc,0xcccccccc0000ccc0,0xccccccccccff0000,0xf0000000f0000000,0xf0f0f0f00000f0f0,0xf0f0f0f0f0fff0f0,0xf0f0f0f0fffffff0,0xf0fcf0f0f0fcf0f0,0xf500f500f500f500,0xf8f8f0f0f8f8f0f0,0xfaf0faf0faf0faf0,0xfcfcfcf0fcfcfcf0,0xfcfcfffffcfcf0f0,0xff000000ff330000,0xff33ffffff00ff00,0xfff00000fff000f0,0xfffcfffcfffcfff0,0xffff0000ffffcccc,0xffff0088ffff0088,0xffff8888ffff0000,0xffffcccc00000000,0xfffffff0ffff0000,0xffffffffff550000,0x33330000,0xaaaa0000,0xcccc4444,0xff000000,0xffffff00,0xcccccccccccc,0xffcc0000ff00,0xffff0000fff0,0xfffff0000fff0,0xff00ff00cc0000,0xf00ff000f00ff00,0x222222222222aaaa,0x2a2a2a2a2a2a2a2a,0x330033003300ff00,0x3330fffc3330fff0,0x3333333333303330,0x3333ffffcccc0000,0x55550000ffff0000,0x5555555544440000,0x747474747474f0f0,0x8888aaaa8800aa00],[0x8a8a8a8a8a8a8a8a,0xaaaa2222aaaa2222,0xaaaaaaaa00008888,0xaaaaaaaa8888aaaa,0xaaaaaaaaaaa0aaa0,0xaaaaaaaaaaaa2222,0xbb00bb00bb000000,0xcc00cc00cc000000,0xcccc000000000000,0xcccc0000ffff0000,0xcccc00cccccc0000,0xcccccccccccccc00,0xccccccccffff0000,0xcccfcccf00000000,0xccee00aaccee00aa,0xccfcccfcccfc00f0,0xeeaaeeaaeeaaeeaa,0xf0f000f0f0f000f0,0xf0f0fffffffff0f0,0xf8f0f8f0f8f0f8f0,0xfafa0000fafa0000,0xfc000000fc000000,0xfcf0fcf0fcf0fcf0,0xff00ff000000ff00,0xff44ff44ff44ffcc,0xfff03330fff03330,0xfff0fff0fff0f0f0,0xffffffff0000fff0,0xffffffff00cc0000,0xffffffff77707770,0xffffffff88880000,0xffffffffaa00aa00,0xffffffffccc0ccc0,0xffffffffcccc4444,0xffffffffcccccc00,0xffffffffffcc0000,0xfff0,0xff00cc,0xffcccc,0x88888888,0xccc0ccc0,0xccffcccc,0xff00cc00,0xff330000,0xffccffcc,0xffff00aa,0xffff00cc,0xcc000000cc,0xffff00008888,0xc000ccccccccc,0x88aaaa0088aaaa,0x88cccc0088cccc,0xaa000000aa0000,0xaaaaaa00aaaaaa,0xcc004400cc0044,0xccaaee00ccaaee,0xcccccc0000cccc,0xfc00fc00fc00f0,0xff008800ff0088,0xff00ff00880088,0x2aa02aa02aa02aa,0x500ff000500ff00,0x808080808080808,0xc0c0c0c0c0c0000],[0xe0a0e0a0e0a0e0a,0xf0f000c0f0f000c,0x2222222222aa22aa,0x22ff222222ff2222,0x3030303030f030f0,0x33000000ff000000,0x3300ffcc3300ff00,0x333000003330fff0,0x3330fff033f0fff0,0x3330ffff3330fff0,0x3333000033ff00cc,0x3333333300000000,0x333333330000cccc,0x33bb33bb33bb0000,0x33fcfff033fcfff0,0x4400440044004400,0x444444444400cccc,0x4c4c4c4c4c4c4c4c,0x5050505050505050,0x5555555500000000,0x5555555555000000,0x55555555cccc0000,0x5f005f005f005f00,0x7070707070707070,0x777477747774fff0,0x77770000ffff0000,0x7777444477ff4400,0x7777444477ff44cc,0x7777555577ff5500,0x7777777777ff0000,0x77ff000077ff0000,0x8888888888008888,0x8888888888cc0000,0x8888888888ff0000,0x88888888aaaa0000,0x88888888aaaa8888,0x88888888aaaaaaaa,0x88aa888888aa8888,0x88ff888888ff8888,0xa0f0a0f0a0f0a0f0,0xa8a8a8a8a8a8a0a0,0xaa22aa22aa22aa22,0xaa22aaaaaa22aaaa,0xaaaaaaaa88000000,0xaaaaaaaaaa000000,0xaaaaaaaaaa00aa22,0xaaaaaaaaaa220000,0xaaaaaaaaaa880000,0xaaaaaaaaaaff0000,0xbb00bb00bb00bb00,0xbbaabbaabbaabbaa,0xbbbbbbbbbb000000,0xbbbbbbbbbb00ff00,0xbbbbbbbbbbaa3300,0xc8c8c8c8c8c8c8c8,0xcc44cc44ffffcc44,0xcc44cccccc44cccc,0xccc00000ccc00000,0xcccc00000000cccc,0xcccc000ccccc0000,0xcccc0088cccc0088,0xcccc4444cc004400,0xcccccc00cc00cc00,0xccccccc0cccc0000],[0xcccccccc0000cc44,0xcccccccccc440000,0xcccccccccc44cc44,0xccccccccccc00000,0xcccceeeecc00eeaa,0xcccf000fcc000000,0xcccfccc0cccfccc0,0xcccfcccfcccf0000,0xccff00ffcccc0000,0xccffccccccffcc00,0xccffccccccffcccc,0xddccddccddccddcc,0xdddddddddd00dd00,0xf0f0f0f0fafaf0f0,0xf0f0f0f0fff0fff0,0xf0f0fffff0f0fff0,0xf0fcf0fcf0fcf0f0,0xf3f0f3f0f3f0fff0,0xf400f400f400f400,0xf4f4f4f4f4f4f4f4,0xf800f800f800f800,0xf8fcf8fcf8fcf8fc,0xfcfc0000fcfc0000,0xfcfcf0f0fffff0f0,0xfcfcf8f8fcfcf0f0,0xfcfcfcfcf8f8f0f0,0xfcfcfcfcfffff0f0,0xfcfcfffffcf0fff0,0xff00ff00cc00cc00,0xff00ff00cc00ff00,0xff00ffff88008888,0xff00ffffcc00cccc,0xff22ff22ff22ff22,0xff22ffaaff22ffaa,0xff30ff30fff0fff0,0xff330000ff000000,0xff33ff00ff33ff00,0xff33ff33ff00ff00,0xff33ff33ff330000,0xff44ff44ff44ff44,0xff77ff00ff77ff00,0xff77ff77ff00ff00,0xff77ff77ff770000,0xff88ff88ff00ff00,0xff88ff88ff88ff88,0xffcc3300ff003300,0xffccff00ff00ff00,0xffccffccffcc0000,0xfff00000fff0ccc0,0xfff0fff033303330,0xfff0fff0fff00000,0xfffcccccfff0ccc0,0xfffcf0f0fffcf0f0,0xfffcfffcfffcfffc,0xffff000033330000,0xffff000088880000,0xffff0000ff330000,0xffff0000ff550000,0xffff000fff000000,0xffff00aaffff00aa,0xffff00ffffff0000,0xffff2222ffff2222,0xffff3330ffff3330,0xffff3333ff003300],[0xffff3333ffff0000,0xffff5555ff005500,0xffff7777ffff0000,0xffffcccc0000cccc,0xffffccccff00cc00,0xffffffff00008888,0xffffffff00880088,0xffffffff2222aaaa,0xffffffff33003300,0xffffffff3300ff00,0xffffffff4444cccc,0xffffffffbb000000,0xffffffffcc00cccc,0xffffffffcc44cc44,0xffffffffdddd0000,0xffffffffff30fff0,0xffffffffff770000,0xffffffffffffff00,0xaaaa,0x2222aaaa,0x4444cccc,0xcc00cc00,0xcccccc00,0xdddd0000,0xffcc0000,0xfff00000,0xffff0088,0xffff2222,0xaa000000aa,0xccc00000ccc0,0xccc40000ccc4,0xf3000000f300,0xf8f80000f8f8,0xffcc0000ffcc,0xfffc0000fffc,0xf0000ffff0000,0xffff0000ffff0,0x2200aa002200aa,0x22aaaa0022aaaa,0x30003000f000f0,0x30fffc00f0fff0,0x880088ffff0088,0xcc00ccffff00cc,0xccccc000ccccc0,0xccfffc00ccfffc,0xee00aa00ee00aa,0xf0000000f000f0,0xf000f0ccfc00f0,0xf000ff00f000f0,0xf0f0f00000f0f0,0xf8f8f800f8f8f8,0xfa00fa00fa00fa,0xfc00fc00f000f0,0xff000000ff00cc,0xff00aa00ff00aa,0xff00ff00aa00aa,0xffccff0000cccc,0xfffff000fffff0,0x2020a0a02020a0a,0x3030c0c03030c0c,0x3030f0f00000000,0x700ff000700ff00,0xa000a000a000a00,0xa0aff0a0a0aff0a],[0xa2a0a2a0a2a0a2a,0xaaafaaa0aaafaaa,0xc000c000c000c00,0xc0cff0c0c0cff0c,0xcccfccc0cccfccc,0xf0affaa0f0affaa,0xf0c0f0c0f0c0f0c,0xf0cffcc0f0cffcc,0xf0f00000f0f0c0c,0xf0f0f0f04040c0c,0x2222222222220000,0x22222222ffff2222,0x222222aa222222aa,0x2222888822228888,0x2222ffff2200ff00,0x2222ffff2222ff22,0x3030303033333030,0x303030307070f0f0,0x303030f0303030f0,0x30f030f033ff30f0,0x3232323232323232,0x32fa32fa32fa32fa,0x3330fff00000fff0,0x3330fff03300fff0,0x3333330033333300,0x3333bbbb00008888,0x3333bbbb3300bb00,0x3333cccc33ffcc00,0x3333ffff3330fff0,0x333b0000333b0000,0x333b000a333b000a,0x333f333f333f0000,0x33cc33cc33ccff00,0x33ff333033ff3330,0x33fffff033fffff0,0x3f003f003f003f00,0x44440000cccc0000,0x5454545454545050,0x545454545454fcfc,0x54fc54fc54fc54fc,0x554455445544ffcc,0x5544ffcc5544ffcc,0x5550fff05550fff0,0x55550000dddd0000,0x5555555544000000,0x555555554444cccc,0x5555555555505550,0x5555ffff4444cccc,0x5555ffff5500ff00,0x707070707070f0f0,0x7070707070f070f0,0x7474747474747474,0x7770777077f077f0,0x777777774444cccc,0x7777888877778888,0x77f077f077f077f0,0x77ff777077ff7770,0x8888000088cc00cc,0x88880000ffff0000,0x8888888800000000,0x8888888888888800,0x888888aa888888aa,0x8888aaaa8880aaaa,0x8888cccc0000cccc],[0x888a888a88008800,0x888a888a88808880,0x888f888f00000000,0x88aa88aa88aa00aa,0x8a8a8a8a88888a8a,0x8c8c8c8c8c8c8c8c,0xa800a800a800a800,0xa8a8a8a8a8a8a8a8,0xaa88aa88aa88aa00,0xaaa8aaa8aaa8aaa8,0xaaaaaa00aaaaaa00,0xaaaaaaaa22222222,0xaaaaaaaa88888800,0xaaaaaaaaa8a8a0a0,0xaaaaaaaaaa20aa20,0xaaaaaaaaaa88aa00,0xaaaaaaaaaaaaaa00,0xaaaaeeee0000cccc,0xaaee00ccaaee00cc,0xb8b8b8b8b8b8f0f0,0xbabababababababa,0xc0c0c0c0ccccc0c0,0xc0f0c0f0c0f0c0f0,0xc0f0c0f0ccffc0f0,0xc4c4c4c4c4c4c4c4,0xcc000000cccc0000,0xcc00cc00cc00ccc0,0xcc00cc00cccccc00,0xcc00cc00cccccccc,0xcc00ff000000ff00,0xccc0ccc0cc00cc00,0xccc0ccc0cc00ccc0,0xccc0ccc0ffffccc0,0xccc0ccccccc0cccc,0xccc40000ccc40000,0xcccc0000ccc00000,0xcccc0000cccc000c,0xcccc0000ccee00aa,0xcccc0008cccc0008,0xcccc000ccc000000,0xcccc00cccccc00cc,0xcccccc44cccccc44,0xcccccccc3333cccc,0xcccccccc4444cccc,0xcccccccccc00ccc0,0xcccccccccccc4444,0xccccccccccffcccc,0xccccccccffffcc00,0xcccceeeecccceeee,0xccccfff0ccccfff0,0xccccffffccc0fff0,0xccce000accce000a,0xccceccceccceccce,0xcccf000f00000000,0xcccf000fcccc0000,0xcccfcccf0000ccc0,0xcccfcccfcc000000,0xcceecceecceeccee,0xce0ace0ace0ace0a,0xcf00cf00cc00cf00,0xdcdcdcdcdcdcdcdc,0xdd00dd00dd00dd00,0xddd0ddd0ddd0ddd0,0xdddddd00dddddd00],[0xe0e0e0e0e0e0e0e0,0xeaeaeaeaeaeaeaea,0xecececececececec,0xee00ee00ee00ee00,0xeecceecceecceecc,0xeeeeaaaaeeeeaaaa,0xeeeecccceeeecccc,0xeeeeeeeecccccccc,0xeeeeeeeeeeeecccc,0xf050f050f050f050,0xf0a0f0a0f0a0f0a0,0xf0c00000f0c00000,0xf0f0f0f00000c0c0,0xf0f0f0f03030f0f0,0xf0f0f0f0ccccc0c0,0xf0f0f0f0ccccf0f0,0xf0f0f0f0f3f3f0f0,0xf0f0f0f0fff0fcf0,0xf0faf0faf0faf0fa,0xf3c0f3c0f3c0f3c0,0xf5f0f5f0f5f0f5f0,0xf8f80000f8f80000,0xf8f800f8f8f800f8,0xf8f8f0f0fffff0f0,0xf8f8f8f8f0f0f0f0,0xf8f8f8f8f8f0f8f0,0xfa000000fa000000,0xfaaa0aaafaaa0aaa,0xfaf00000faf00000,0xfbaafbaafbaafbaa,0xfcf0fcf0fcf0f0f0,0xfcfcf0f0f0f0f0f0,0xfcfcf0fcfcfcf0f0,0xfd550000fd550000,0xff000000ffcc0000,0xff000700ff000700,0xff00cc00ff00cc00,0xff00ff00ff33ff00,0xff00ff00ffccffcc,0xff00ff00ffff0000,0xff0a0a0aff0a0a0a,0xff0cff0cff0cff0c,0xff0fff0f0000cc0c,0xff0fff0fff00ff00,0xff30ff30ff70fff0,0xff55ff55ff00ff00,0xff70ff70ff70fff0,0xff70ff70fff0fff0,0xff74ff74ff74fff0,0xffaa0f0affaa0f0a,0xffaaff00ffaaff00,0xffcc5544ffcc5544,0xffccff44ffccff44,0xffccffcc0000ffcc,0xffcfcccfff000000,0xffcfff0fff00ff00,0xfff03330fff033f0,0xfff05550fff05550,0xfff0fff00000ccc0,0xfff0fff000fffff0,0xfff0fff03330fff0,0xfff0fff0ff00ffc0,0xfff0fff0ff30fff0,0xfff30000fff30000],[0xfff50000fff50000,0xfff5ccc4fff5ccc4,0xfff8fff8fff0fff0,0xfff8fff8fff8fff8,0xfffc0000fffc0000,0xfffc000cfffc000c,0xffff0000fff00000,0xffff000affff000a,0xffff000cffff000c,0xffff00ffffff00cc,0xffff333300000000,0xffff5555cccc4444,0xffff7770ffff7770,0xffffaaaaffffaaaa,0xffffcc00ffffcc00,0xffffccc4ffffccc4,0xffffff00cccccc00,0xffffffff0000ffcc,0xffffffff0f000f00,0xffffffff3330fff0,0xffffffff33333030,0xffffffffaaaa2222,0xffffffffaaaaaaaa,0xfffffffff0f0f0f0,0xfffffffffcfcf0f0,0xffffffffff303330,0xffffffffff30ff30,0xffffffffffccff00]]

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
def s0_d_2 : List (List Nat) := rdLv WT 10 1 0x482
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 3327647950551526958
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 4369 65535 s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_d_2 : List (List Nat) := rdLv WT 10 1 0x28483
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 4369 65535 s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_d_2 : List (List Nat) := rdLv WT 10 1 0x28483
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
def s3_d_3 : List (List Nat) := rdLv WT 10 1 0x28483
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxHeartbeats 0 in
theorem s3_n_3 : 1 = s3_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 4485090715960753726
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
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 7 5 3 4681 32767 s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_d_3 : List (List Nat) := rdLv WT 10 1 0x28483
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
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
def s5_d_3 : List (List Nat) := rdLv WT 10 1 0x28483
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 7957419012188434030
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (240,3,[0,1],false) := mkSlice (w := 4) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(240,3,[0,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 7 5 3 4681 32767 s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_d_3 : List (List Nat) := rdLv WT 10 1 0x28483
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 16928163402653428460
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(3855,3,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 63 10 6 18300341342965825 1152921504606846975 s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_d_4 : List (List Nat) := rdLv WT 10 1 0x328484
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 2 0 0 0x0) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxHeartbeats 0 in
theorem s7_n_4 : 1 = s7_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 642335698118641898
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(52428,3,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1127000493261825 1152921504606846975 s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_d_4 : List (List Nat) := rdLv WT 10 1 0x328484
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 2 0 0 0x0) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxHeartbeats 0 in
theorem s8_n_4 : 1 = s8_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 9849522676848167088
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 17600780175361 36028797018963967 s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_d_3 : List (List Nat) := rdLv WT 10 2 0xc2407943284e4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 0 0 0 0x0) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxHeartbeats 0 in
theorem s9_n_3 : 2 = s9_d_3.length := by decide +kernel
def s9_d_4 : List (List Nat) := rdLv WT 10 1 0x328484
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (rdH 2 1 1 4 0 0 0xd9) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxHeartbeats 0 in
theorem s9_n_4 : 1 = s9_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 4389950722111454444
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (20560,3,[1,3],false) := mkSlice (w := 4) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (43520,3,[1,2],false) := mkSlice (w := 9) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(20560,3,[1,3],false),(43520,3,[1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 127 9 7 72624976668147841 (ofL [1152921504606846975,7]) s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_d_5 : List (List Nat) := rdLv WT 10 1 0x328484
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 32 0 0 0xc2c18b001ac) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxHeartbeats 0 in
theorem s10_n_5 : 1 = s10_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 503847896420845310
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (3840,3,[0,1],false) := mkSlice (w := 8) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(3840,3,[0,1],false)]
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
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 127 9 7 72624976668147841 (ofL [1152921504606846975,7]) s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_d_4 : List (List Nat) := rdLv WT 10 1 0x1947bc485
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 3 2 1 1 0 0 0x0) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxHeartbeats 0 in
theorem s11_n_4 : 1 = s11_d_4.length := by decide +kernel
def s11_d_5 : List (List Nat) := rdLv WT 10 1 0x328484
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 1) (nx := s11_x_4) (rdH 3 2 1 28 0 0 0x26b2) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxHeartbeats 0 in
theorem s11_n_5 : 1 = s11_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 471196300898600586
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3084,3,[0,3],false) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (3840,3,[0,1],false) := mkSlice (w := 8) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(43690,3,[3,2,1],true),(3084,3,[0,3],false),(3840,3,[0,1],false)]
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
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,7,9,10],[0,2,4,5,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 3 3 2047 5 11 17600780175361 36028797018963967 s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_d_2 : List (List Nat) := rdLv WT 10 1 0x4373013
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 3 2 1 0 0 0 0x0) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
set_option maxHeartbeats 0 in
theorem s12_n_2 : 1 = s12_d_2.length := by decide +kernel
def s12_d_3 : List (List Nat) := rdLv WT 10 11 0x5098f917410434301454e208684508a591745043421d433ab1211410d067d1410dc45d14a8421b90ca9c48415210d0e4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 1) (nx := s12_x_2) (rdH 3 2 1 4 0 0 0x72b) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxHeartbeats 0 in
theorem s12_n_3 : 11 = s12_d_3.length := by decide +kernel
def s12_d_4 : List (List Nat) := rdLv WT 10 16 0x142086863eaa10434117552a1104342a8410d05cd4ca1208baa8410d052d4ca1210eaa8410d01fd4ca120cfa99426c68550434390ca086872994242175328482e6a61522421854890e5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 11) (nx := s12_x_3) (rdH 3 2 4 51 0 0 0xaedcfab9a5ccb94efcb7114e428b0e4cb19322b) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxHeartbeats 0 in
theorem s12_n_4 : 16 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := rdLv WT 10 9 0x28480828a10434219420868532848296a650901fd4ca12057a9862a84853284804ea65090e5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 16) (nx := s12_x_4) (rdH 3 2 4 221 0 0 0x5898b04c0164c00bcaa0b4c05815d38eb4e465ccc1cc64c96309a34c193259726164d618b130c2c131802e6030058353182c60a0b196353412b0cb) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxHeartbeats 0 in
theorem s12_n_5 : 9 = s12_d_5.length := by decide +kernel
def s12_d_6 : List (List Nat) := rdLv WT 10 1 0x328484
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 9) (nx := s12_x_5) (rdH 3 2 4 26 0 0 0x132d994594d292d) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
set_option maxHeartbeats 0 in
theorem s12_n_6 : 1 = s12_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 642599580909369578
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1347440720,3,[1,3,4],false) := mkSlice (w := 4) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (2852170240,3,[1,2,4],false) := mkSlice (w := 9) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (13107,3,[2,0,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (3435921408,3,[0,2,3],false) := mkSlice (w := 18) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (65535,5,[2,0,1,3],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceD := [(1347440720,3,[1,3,4],false),(2852170240,3,[1,2,4],false),(808464432,3,[0,3,4],false),(3422604288,3,[0,2,4],false),(13107,3,[2,0,3],false),(3435921408,3,[0,2,3],false),(65535,5,[2,0,1,3],false),(4294901760,5,[0,1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,6,7,11,12,13,14,15,17,19,21,22,23,27],[0,2,4,8,9,10,16,18,20,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 8 8 65535 16 16 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_d_3 : List (List Nat) := rdLv WT 10 6 0xca448943088294942ae48d42435b75090ca14834017d2f684
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 8 3 1 0 0 0 0x0) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxHeartbeats 0 in
theorem s13_n_3 : 6 = s13_d_3.length := by decide +kernel
def s13_d_4 : List (List Nat) := rdLv WT 10 54 0xca8c4820ea61208394952aea1203caa8484d61e54aba845890a654622c485508b12135a98458905254ca416d12ea6520b6a035317f50e54298bfa917a14ca110512ea6046a11055328441501a9948bc4415406516d20aa0317f51055312350898a9891a872894c48d42406a6246a45e2501891a8b6a80c5fc91a95424109292a650e51365517ea120a4a9942448f5317bb2e24280c5ec52054c394bd890a6509121d4c55c481dea0317b40ef52faa1221fa82dd97d5094bea84812ea017e5f5485315711514280459514109501ad3a90a65093789752aea120a5a984869e4c54ca1cae5d0b78cca1214fa9575090a6509122d4ca1223fa984815e5256e899424298483ca525411a84865aa6521918975
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 6) (nx := s13_x_3) (rdH 8 3 3 26 0 0 0xadf4f7b39eaefaa8c3b5961c6ae3) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxHeartbeats 0 in
theorem s13_n_4 : 54 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := rdLv WT 10 64 0xca1168bc486019482daa032845a0b6b00c5fd485018bfa845a180650882a80ca116220ac03123509406246a11626046a12084a99439448212c0508b12084b00ca152d4300ca121b5019426caa2fc11a848517e650e512180612246a80c5ec48501945ec48600bf508b1218ca12077897630903bc98a80c22c481dec017e652077b00bea8485018bea848605d35090a6508a8a04bb18454504c540611622a28601945450425806509131d80650937a80cab0625328482964c58ca1ca2414b601942434f60194843aa0329cba1406b2624280d69448501941ad0a032ab9a14fa9942413163ea650e512180655951218ca120578976302350902bd807d4ca10af60191ca8486028488cea03e2a12140652254a80ca6da85328483ca25d8c08d4241e5601942432d601948646a032ac2a14ca1ca7bc486019560448632848709760194242176
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 54) (nx := s13_x_4) (rdH 8 3 6 354 0 0 0xb5aaf3783b1a606397bfc6c256a7277ba8065500b550d5466e3168c37186e78cee0eb36031603175a5c62d8cb46d8b0d7ea31606175a29db42cd71a9cd865871a68f2d5a9d60c4c36b0d5b65c75a6f43b189a1c20d8eb8ca6185830ce5ab4c0c4d05677171d6968663062c982c0c57275a993d164c175a2c0c2c062c18b00635ac75c69b65d6b1b5c69b60602c182c18b060b0cb03b683cb8db58c19b01d61a32db) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := rdLv WT 10 16 0x32951890a650905254c55d42429942426b53284820e25d8c08d4241076328480f24c58ca1ca240796019422c486019480d2a032822a14ca1162409763023508b1218ca1162413163287288b1218ca116242036
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 54) (nx := s13_x_4) (rdH 8 3 6 101 48 0 0x35f87ce357a7bbbbdbe8c4e17eeb46af3f8fce356af3f97c7f97bfa3ecd79b1f6d79b1f75c69b618580c5832dedd3cbc3c6bbd68dba3969d61c7f1f1aff5c69d7c38bd9eb9fc3d63) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := (s13_d_5_0 ++ s13_d_5_1)
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append s13_l_5_0 s13_l_5_1)
def s13_x_5 := toC16 s13_d_5
set_option maxHeartbeats 0 in
theorem s13_n_5 : 80 = s13_d_5.length := by decide +kernel
def s13_d_6 : List (List Nat) := rdLv WT 10 28 0x3284812ea6046a1214ca12098a99439448501942410760194240796030ca121806508b12180650904258065090105802fcca12180650821a1806509083d80650903bd80617aa121806508a8a1806509052d80650900fd807d4ca12180650901fd8065090c9580650902bd80618aa1218065090795806509009d806509026580651ef1218065090e6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 80) (nx := s13_x_5) (rdH 8 3 7 960 0 0 0x97c89c0abb68f808708e5b6581f988003b672b8b87c99c6dbb661cb08db8db8c16ccb8c3f83f2db2e349e1c2f5a758a788ba67389f00d3561a3baf300ec91c383d19c7db36bcbf9306234cdf12e019986981f2832c13079c61bbac8fc0980629618d960f38cb775821b0583eeb079c60580c2c824c1543161c7d9af38d0634eafa8e87b6a9ab69830b50d4b0cdb1b75a41b41cb15b64d06d8b436c96d862c996098bce32ddc61604c05f758bce30b630bad4b0c49013f6c059b131626da6da6d82605865866c9b609864db4c1b26062c34c6092603ce30ddc62864b04c03361f7583ce306c066c098034c60a4c188d34589818a61a99618a161c6acb1065a9965b016032c062c3ce30ddd616421885b02fbac5e71858a18b62d300772cd8b018161961960196196182c18b00cb0c0b032c32c508309e7186eeb068b026062c3eeb079c6212c0c58824c580196a00e3561a2c0d4c32d80c593160c5a618460b260cb061b062c18986159b160196062cab2e302c322c06982c34c363062c19b130c8c34580658) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxHeartbeats 0 in
theorem s13_n_6 : 28 = s13_d_6.length := by decide +kernel
def s13_d_7 : List (List Nat) := rdLv WT 10 1 0x328485
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 28) (nx := s13_x_6) (rdH 8 3 5 44 0 0 0x19aed66bb4ab9bb2aaae6ef3555555) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_x_7 := toC16 s13_d_7
set_option maxHeartbeats 0 in
theorem s13_n_7 : 1 = s13_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 471468979782352522
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,2,10),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (1426085120,3,[1,2,4],false) := mkSlice (w := 8) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (13107,3,[3,0,2],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (202113024,3,[0,3],false) := mkSlice (w := 18) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (251658240,3,[0,1],false) := mkSlice (w := 24) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (2863311530,5,[4,3,2,1],true) := mkSlice (w := 1) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (65535,5,[3,0,1,2],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s14_B s12_B s12_L (by decide +kernel)
def s14_Z : List SliceD := [(2694881440,3,[1,3,4],false),(1426085120,3,[1,2,4],false),(3233857728,3,[0,3,4],false),(13107,3,[3,0,2],false),(202113024,3,[0,3],false),(251658240,3,[0,1],false),(2863311530,5,[4,3,2,1],true),(65535,5,[3,0,1,2],false),(4278255360,6,[0,1,2,4],false),(4294901760,7,[0,1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(6,[(0,0,1)]),(6,[(2,1,0)]),(6,[(2,2,3)]),(7,[]),(8,[]),(8,[(1,0,1)]),(8,[(2,1,0)]),(9,[]),(9,[(0,0,1)]),(9,[(0,0,1),(0,1,3)]),(9,[(0,0,1),(1,2,4)]),(9,[(0,0,3)]),(9,[(0,1,3)]),(9,[(0,1,3),(1,0,4)]),(9,[(0,1,3),(2,0,4)]),(9,[(1,0,2)]),(9,[(2,0,2)]),(9,[(2,1,0)]),(9,[(2,3,0)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,7,9,10,11,12,13,14,15,17,19,23,25,26],[0,2,4,5,6,8,16,18,20,21,22,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 26 26 131071 15 17 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_d_4 : List (List Nat) := rdLv WT 10 12 0x2e18c75090a018ea419f530bd1217da82374aa121463aab521ca018ea72f9504631d487298118bd18ae530a9b5a24298548911954d71c54890a61522447b5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 26 5 1 6 0 0 0x2b) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4 : 12 = s14_d_4.length := by decide +kernel
def s14_d_5 : List (List Nat) := rdLv WT 10 44 0xc7556a1214031d4242f9600c750914358118c75090a618eaad424300ceac48533ad50901fd8031d42407f60194244cf635b950901fd80617aa419f601955d44860468e54242811ca8410d0c65090bed4c7c6daa848601f150821a180650912ad80618aa1117632a912107a80c3144a054c08c5e8c51218c2f554890a030bd3e22431811a8409c57b1811ba75090c033a55090c60462f548730063a90e501863a90e60194874e76302318aa13980618aa086e60185e8c572823509085d40654e24280c2a448530a91204ba98118a91214c2a448882a61536ac48501854ba91218c08c54a8486019d4a8486
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 12) (nx := s14_x_4) (rdH 26 5 4 212 0 0 0x2b232b07edd11959181d70230ac17918ac460b0064606362b88d0c6d0b0159186cae790c36860ac06365636263604c1613016231b0b4e0346c0c3609818364745e9cac46a018ac23030468182b4b034e5623018ac8d0018ac0d2c2302c060b0306c2c918591b48c46c08c3626160656364636062b) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxHeartbeats 0 in
theorem s14_n_5 : 44 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := rdLv WT 10 64 0x329508821a1c0650940a80ca12140b00ca15295302350903bd80650912158c08c5ea848633ad5090a018ea12140618ea12180617a24107601942450f601942426f601ad4a848601942421d601942407f1dee030bd50901fdc0647aa12180647aa1203fb80ca120cfb00ca1203f99f70195624480fee0329142d4065579429811a84815ec0309041c57b00c22c4815ec0328410d02bdc06472a12180650911f580650a98a18c08c62a848632a95090a031f15090c030c550821a1c06509b6a180618a2420f60185e8c51218c08d42402760194204e2bd806509b1a180674ea1218c08d4240996019410d0265806557b1218c08d47bc486019561c48630235090e60194243883b80ca43884b00ca08687300ca43877b00c2f5487300ca13857b00c315427300ca1210bb00ca120b9b00c2432f501848732f60194242fd601854890a030a95090c030a9121cc030a95090e7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 44) (nx := s14_x_5) (rdH 26 5 6 1830 0 0 0x28c2c6c2c1b0000002b001180585f811801604601646165f8985802300b118580c2c11858000000002b00460560231b0ac06c8c6c56163646160560980302300cac00c051cac8c0ad4c6c8cac8c1b005636563676230b2dc87230a600000460656072f000040008c5600023206801fc2308ac08d4c800462b023002b032b49c0c2c0c2c8cee2b01958060ac0181580980180b00604601607e03008c01580460160118058188c6c0160130001600c6c46016230b206164603230186c460646065685a88c2c8c0e1e462b03118191a98d81802b004c0cac0062b48c0c56d60db586d0b01b3311819180c8c0b1181646360b00000158000004636000000002b0046005613e7f82c00561636230b02b0182c0062b04c030ac0b0302301666460646162b230b01182c0dee5636463640c4ac16231b0032303230b48c2c8c6c058005636230581311818ac8c1b131b0181b13158d823016118002b531b3b05918d918d96e01585958ecce8531b032303230323031b131b1301b638af0983311818d80189818d80ac8d4c6d018056df231b231b2b5381802b0302c463656918d95a031b2317d03231b131b130180d898ac6c0fc26460184606162b09a36260ac262b1181301a1608d001a3620fc06560099580188c2b8981918da7cec6c2c6c2dac560365636972b0584681918ac46160182335836231b019180c8c6c8c16030591958185908c6c0c5686c0c8c00980031182c46360058d8ac0460b08c0b04600c15b182c2302c00008c6c016118ad8c6c5636119582c1b0b1b0b118c60000463601958180b1b0b0da1c2cce0d89e0b0ac1b15858ac1783c1b02c0c2cac032b032b02c262b1182c230d80c0b23831b02c4616360317c1666360162b0595818ac6c2c231b018ac8c6c0c1180018234140c3606460057018ac8460611802c062b23059180c4c1600468101098ac08c4c8c060b46c2c360588c6c164603230b118180586c460588c2c818360580005608c02c0000023005808c162b0d85808c7e16460b08c162b20980b48c2d1b0348c0d1b030b0340d8982c6c098185818058018581859023531b018ad11818d818581918004c00302e2c6c1603098184c0c1b00b118580c231b00604c460b) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := rdLv WT 10 10 0x6520b6a80c5fd4850194220aa03284820ac03123509406509086d80655aa12180655aa10434380ca1208bb00ca104341177
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 44) (nx := s14_x_5) (rdH 26 5 6 336 44 0 0xac000008c6c0ac00118000015823002b000000460160118161180580461602b0180461600ac0cc0ac011998000004602c02300b00118ac08d4c6c0c046061b031180c015804c00188c6c232b0d91818ac163602d9e0d88c162b1180c8c6c4605d586c1656) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := (s14_d_6_0 ++ s14_d_6_1)
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append s14_l_6_0 s14_l_6_1)
def s14_x_6 := toC16 s14_d_6
set_option maxHeartbeats 0 in
theorem s14_n_6 : 74 = s14_d_6.length := by decide +kernel
def s14_d_7 : List (List Nat) := rdLv WT 10 19 0x6046a121406509041d806508b121806509042580650821a1806509083d80650903bd80617aa121806508a8a1806509052d80650901fd8065090c9580650902bd80618aa1218065090795806509009d806509026580651ef1218065090e6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 74) (nx := s14_x_6) (rdH 26 5 7 1496 0 0 0x73002b0b6a62b533bee79585b5315a993f41c6795e4b90e0000000d78004dc2b0189818fe0000ac8c3ae1599845c0000002b0000008446001592f01248ccc02305b000232b00004616c007700235b000211998469b2305b015918ac011856462b08cac6d4c6c231b531b02375c6d41586c463616c939de46365388c6f1b331b53343f1b0000000ac230002b06f808c000ac00a08d330040004656000231b032b0361c00670008cac20046660270211b9810235b2b050040008cac000046065606bf9981035c017c8c000002b008c00056011800ac004689998460b6005632c2d9580cac0c2c0c2cac0cc2c00c2c0c2d4c2c8c0c8c6606b6661646332064606859181918cc0c02d80158930b652b3315859985856662b0b330b330b330b4982b530b19858ad170b5230b5230b2343f0b00560000046002b233300230002b0102460664606bb12b046818581a046261640981858185818560b230cc0c8c638185818ae16bb046a642c2b0b40c6644c231309c0c4606b312b33037323331181aa619819584cc118191819199dd81823132b246330323244260cc0cac00660646009e660015800002300b02333046160005600023bb23036188d1b11818d819181808c6c8c6c8c06360046606230331b531b08c2665606563303231990323037b331b0080001001180581199800108cac00046f602000011958400000230000cc04666467b230b46c231b416048c168d92461b1180591a169985998d8466646a636118da990b2b0b2b21692342d548c2c6636230b) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_x_7 := toC16 s14_d_7
set_option maxHeartbeats 0 in
theorem s14_n_7 : 19 = s14_d_7.length := by decide +kernel
def s14_d_8 : List (List Nat) := rdLv WT 10 1 0x328485
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := levelStep_fast (nl := 19) (nx := s14_x_7) (rdH 26 5 5 42 0 0 0x20e696d0e696d550e696d5555) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_x_8 := toC16 s14_d_8
set_option maxHeartbeats 0 in
theorem s14_n_8 : 1 = s14_d_8.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 9 := lowSearch s14_B s14_l_8 (by decide +kernel)

def stop_T : Nat := 8607579848673578176
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,26,27),(1,4,6),(2,2,6),(3,2,10),(4,0,16),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (67555025202708480,3,[4,1,0],false) := mkSlice (w := 36) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1407396358717445,3,[1,4,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (45036683478958240,3,[4,1,5],false) := mkSlice (w := 5) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (723390690314813440,3,[1,5,3],true) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (167774720,3,[1,4],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (3377751260921868,3,[4,5,0],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (13245679143948,3,[3,5,0],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (876173328588,3,[2,5,0],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (17294086451893370880,3,[4,1,0],false) := mkSlice (w := 44) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1085086035219578880,3,[3,1,0],false) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (71776119061217280,3,[2,1,0],false) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (578721382704613384,4,[3,4,5],false) := mkSlice (w := 3) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (2290649224,4,[2,3,4],false) := mkSlice (w := 3) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (11529390970613309440,4,[4,5,1],false) := mkSlice (w := 13) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (2694881440,4,[1,4,3],false) := mkSlice (w := 5) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (202116108,4,[3,4,0],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4026593280,4,[1,4,0],false) := mkSlice (w := 12) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (361700864190383365,5,[1,4,3,5],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (23925738098196565,5,[1,4,2,5],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (47851476196393130,5,[4,2,1,5],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1085086035472220160,5,[0,1,5,3],true) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (2863311530,6,[2,4,1,3],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (868082074056920076,6,[3,4,5,0],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (723401728380766730,7,[4,3,5,1],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (71777214294589695,8,[4,2,1,5,0],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1085102592571150095,9,[4,3,5,1,0],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
def stop_Z : List SliceD := [(67555025202708480,3,[4,1,0],false),(1407396358717445,3,[1,4,5],false),(45036683478958240,3,[4,1,5],false),(723390690314813440,3,[1,5,3],true),(167774720,3,[1,4],false),(3377751260921868,3,[4,5,0],false),(13245679143948,3,[3,5,0],false),(876173328588,3,[2,5,0],false),(17294086451893370880,3,[4,1,0],false),(1085086035219578880,3,[3,1,0],false),(71776119061217280,3,[2,1,0],false),(578721382704613384,4,[3,4,5],false),(2290649224,4,[2,3,4],false),(11529390970613309440,4,[4,5,1],false),(2694881440,4,[1,4,3],false),(202116108,4,[3,4,0],false),(4026593280,4,[1,4,0],false),(361700864190383365,5,[1,4,3,5],false),(23925738098196565,5,[1,4,2,5],false),(47851476196393130,5,[4,2,1,5],false),(1085086035472220160,5,[0,1,5,3],true),(2863311530,6,[2,4,1,3],false),(868082074056920076,6,[3,4,5,0],false),(723401728380766730,7,[4,3,5,1],false),(71777214294589695,8,[4,2,1,5,0],false),(1085102592571150095,9,[4,3,5,1,0],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(11,[(1,0,2)]),(11,[(2,1,2)]),(12,[]),(12,[(1,0,1)]),(12,[(1,0,2)]),(13,[]),(14,[]),(15,[]),(15,[(0,0,2)]),(15,[(0,1,2)]),(16,[]),(16,[(0,0,2)]),(17,[]),(18,[]),(19,[]),(20,[]),(20,[(0,0,1)]),(21,[]),(22,[]),(23,[]),(23,[(0,0,1)]),(23,[(0,0,3)]),(23,[(0,1,3)]),(23,[(1,0,2)]),(23,[(2,0,2)]),(23,[(2,3,0)]),(23,[(2,3,2)]),(24,[]),(24,[(0,0,1)]),(24,[(0,0,2)]),(24,[(0,0,2),(0,3,4)]),(24,[(0,0,3)]),(24,[(0,1,2)]),(24,[(0,1,3)]),(24,[(0,2,3)]),(24,[(0,2,3),(0,4,5)]),(24,[(0,2,3),(1,0,5)]),(24,[(0,2,3),(1,1,5)]),(24,[(0,2,3),(2,0,5)]),(24,[(0,2,3),(2,1,5)]),(24,[(0,2,3),(2,5,4)]),(24,[(0,2,4)]),(24,[(0,2,4),(0,2,3)]),(24,[(0,2,4),(1,0,1)]),(24,[(0,2,4),(1,0,3)]),(24,[(0,2,4),(1,1,3)]),(24,[(0,2,4),(2,3,0)]),(24,[(0,3,4)]),(24,[(0,3,4),(0,0,2)]),(24,[(0,3,4),(0,2,3)]),(24,[(1,0,1)]),(24,[(1,0,1),(0,2,4)]),(24,[(1,0,2)]),(24,[(1,0,3)]),(24,[(1,0,3),(0,2,4)]),(24,[(1,1,2)]),(24,[(1,1,3)]),(24,[(1,1,3),(0,2,4)]),(24,[(1,2,3)]),(24,[(2,0,1)]),(24,[(2,0,2)]),(24,[(2,0,2),(0,3,4)]),(24,[(2,0,2),(1,0,3)]),(24,[(2,0,3)]),(24,[(2,1,0)]),(24,[(2,1,2)]),(24,[(2,1,2),(1,1,3)]),(24,[(2,1,2),(2,2,4)]),(24,[(2,1,3)]),(24,[(2,2,0)]),(24,[(2,2,1)]),(24,[(2,2,3)]),(24,[(2,2,3),(0,2,4)]),(24,[(2,2,3),(2,2,4)]),(24,[(2,2,4)]),(24,[(2,2,4),(0,1,2)]),(24,[(2,2,4),(0,2,3)]),(24,[(2,2,4),(1,0,3)]),(24,[(2,3,0)]),(24,[(2,3,0),(0,2,4)]),(24,[(2,3,1)]),(24,[(2,3,1),(0,1,2)]),(24,[(2,3,1),(0,2,4)]),(24,[(2,3,2)]),(24,[(2,3,4)]),(24,[(2,3,4),(0,2,3)]),(25,[]),(25,[(0,0,2)]),(25,[(0,0,3)]),(25,[(0,0,3),(1,1,2)]),(25,[(0,0,3),(1,1,5)]),(25,[(0,0,3),(1,2,5)]),(25,[(0,0,3),(2,1,5)]),(25,[(0,2,3)]),(25,[(0,2,3),(2,0,2)]),(25,[(0,3,4)]),(25,[(0,3,4),(1,0,1)]),(25,[(0,3,4),(1,0,2)]),(25,[(0,3,4),(1,1,2)]),(25,[(0,3,4),(2,0,1)]),(25,[(0,3,4),(2,0,2)]),(25,[(1,0,1)]),(25,[(1,0,2)]),(25,[(1,0,2),(0,3,4)]),(25,[(1,1,2)]),(25,[(1,1,2),(0,0,1)]),(25,[(1,1,2),(0,0,3)]),(25,[(1,1,2),(1,0,2)]),(25,[(2,0,1)]),(25,[(2,0,1),(0,1,3)]),(25,[(2,0,1),(0,3,4)]),(25,[(2,0,2)]),(25,[(2,0,2),(0,2,3)]),(25,[(2,0,2),(0,3,4)]),(25,[(2,0,2),(2,3,2)]),(25,[(2,1,0)]),(25,[(2,2,0)]),(25,[(2,2,1)]),(25,[(2,3,0)]),(25,[(2,3,1)]),(25,[(2,3,1),(0,0,1)]),(25,[(2,3,2)]),(25,[(2,3,2),(1,1,2)]),(25,[(2,3,2),(2,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[6,7,10,11,14,15,16,17,18,19,20,21,22,23,24,25,26,28,29,30,34,38,42,46,50,52,53,54,56,57,58,60,61,62],[0,1,2,3,4,5,8,9,12,13,27,31,32,33,35,36,37,39,40,41,43,44,45,47,48,49,51,55,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 136 136 1073741823 34 30 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_d_3 : List (List Nat) := rdLv WT 10 5 0x2001331423019859483019859405710a28406ec12234
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 136 8 1 0 0 0 0x0) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3 : 5 = stop_d_3.length := by decide +kernel
def stop_d_4_0 : List (List Nat) := rdLv WT 10 64 0x8ec13291bea4010fd03d508ec13590eeb006e240b1506e650911ac01bb040cd4800c623beb0503305e13d60a0660bc10a9180cc1784f5a4180cc17ad202430f580180cc17a9180cc1782152308c859e2819a07a17d48012ba07aa40334cdd480113704aa11c02652095480ab2804aa50c029b2095600dc4804aa400867a7350081488f04aa0609ab88f506206089ba83100814825580192066a5140c1071523041c4b7ac1703041c542381820e2a060ac2d5680609b3a818216a29548010b504ab0002704be506206085aac00c1177508e01a627290034dc20d480609d106a11c6ab04e520d563841a84703028b948063905a84703048654806219106b48247139423818213ab00304d0d480602d07aa40304ced41b9cb609ca406ec7209580376081da84706ec139480dd8e106a40063718d508e00c627290018dc20d4800c60f78a0c40c103d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 5) (nx := stop_x_3) (rdH 136 8 3 5 0 0 0x3a1ec05823) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := rdLv WT 10 33 0x405e1103b521940cc2cac0ca06616548030998a84760514213508e060511eaa40307aa0b5200288f59dea403e730f5580043c458a8182b369580124881dac0021e62c56006589cac00c06633560065819ad00c1223580180cc5bac00c136b52019a066a46081585952018266ab003340cd60c102b0b2b0008428b1580182642a40304ce5600609a0a8188b440a54238028a034ad0dc89015d46c819a07aa11c07b4485
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 5) (nx := stop_x_3) (rdH 136 8 3 17 1 0 0x3ebcf38234fab80b425a26c05813) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 97 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := rdLv WT 10 64 0x4030427410b100c1fae52019a08ae62018274f165760609c085a00669de68018207be620182720168004e1baa0dce5994273401b9bf509cc406e653904b401bb04e5203761bf139a00dcca103b6203761840ed880dcc6f440eda00dc11a84e608e0dcca139880dcca7083680370304e620376023139880092a718d6200318ff1398800c6207aa11c061562731006156e106c40063046273100610eee3100cd3b8c403040f78d00302ebb8c40063092ee310012540f78c403024bb8c4006333b8d00304e14ac40305207ad02004e04ac0c4065081eb401881827310060722076c41ae063820b508c0c22731652018273100c133d2e2c4031de89cc403016b850b100c7aa273508c38a273421201827311269940b5cc4018505a873100606ae33ac40181a86d73100c05ae07ec95480609cc40194e05cc40194dbdcc403035bb0d420181adcc40303594d520181addc6201920d6e6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 97) (nx := stop_x_4) (rdH 136 8 7 80 0 0 0x461ec0582301609e24c3988e408c3d87e06e87e8930e61b85e0ac1180b509c1f40f0f60460c603e0ba82303d00b0460380b04601c802c0cc02c08c02c098005813) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := rdLv WT 10 64 0x204008138256201e7881382568019204fe6200c09c12f981880ca10b568031030409da0032845dd88061845dd88030391177680185e448608e03121139880312170836200c282d729007e4c213ac4019427441b100ad4c213ac40181a881db1006502d076c40182d881db00ca944e28ed4804d509cc11c065084eb400a103b09ec4002310e2734006509a1b1006502d07ac401942676c400d3046273100c122573100c046213ac4030427427b100c2b2213ac403040ec27b106ab01189cc40301185173100c0a2e2e6c40302884373100c0462432c4030c8adcc40184e4cec4004d305173408048e2734004944e581002344e68100c05ae6a418270756a402ab04e680182b39a900304275a9003040eda840aac139a094c0c139a90609c15d88fd40c139a90604d1398b3c00c139a04031c5ad8800aac111b6a400c111b62018207b86a100c103d62018207a1d58800aac103d6a400c103d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 97) (nx := stop_x_4) (rdH 136 8 7 76 10 0 0x35d35c11a678134c731d0165f96e0cc0d615e08c398de338be2ba8de8deaa18c1189b504626c770118058be823100589b002c32d01608d0f680b04600b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := rdLv WT 10 64 0x40181c88f0b10032452052d02004804ac40181c8819b10060732066c40090c754a18064890a403040cc20b10024025256c403052356c460611590c4030308815b100c0c226bad000e750815b40039d426bec032841ed95b400c27a243400c11b14310067622076d003248136c0c40650a7136c40181c8a7136c403241fc4db118240590a6c4031c4890c40304ded0d003043ed0c405d910fb4310067662076c403348172c40081382507ec403104d41fb10056d4e890c6248012012b100c138343106bb086890c4008d106b43100c05a1ad0c403048636c400835a012b508c1210ab145019420e2c432841c4b7b417019420e2d0002350838b400a107151ac11c0650838b400565420e2c03285616ad4019426cec4030118838b100c10430e2c403041c546b100c2b220e2d00305604ed003041c569003041c5a806085aa818216be52019a04fc62018216bc60194216a295a00608138a562018290b56
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 97) (nx := stop_x_4) (rdH 136 8 7 100 28 0 0x8c0180581981580181980b04600c058118018000b00608c02c1180b06602c00c00b45d0f41c3fc499ee3bcff54ff0460acf70160118cb0169de0119ce83d8408ce70f60460cc7382339d0cb19e6f823) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := rdLv WT 10 64 0x400814825581002052095880716240256200c210a0958759002402562004898a095823804804aa11c8012012b1452004804ac405db12012b100240258dec4009009636b10020fec9c12b2bf2004804ac403cf12012b1017bc4804ac401915a012b41f2004804ac41aa612012b10175c4804ac401828a012b100614dd04ac4031c5890c400a40a412b14300900954a19002402562004804b16da0012012f9a001490375a00105d40256803760a48620373090095880092242736200318851a18800c6290cf62014219ec358800922402562018290cf6200c2427360305205223da0012047825602840a44799b62860609023d806509ab88f62012289009581880ca11376062060b486062060814a83103048052d0030564303103052052c4009009534b4018804804ac401849ec12b400c1483db10056c520f6c032a40cc33b400654819b100c34819b00ca107b4eec0c4ca107b0eec40090c7412b2b92004804ac11c0324485
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 97) (nx := stop_x_4) (rdH 136 8 7 90 35 0 0x80582340582b005823202c04600d3f49c11a02c1586b80b046a780b53c82351c00c11904301604610c0589f8230068934dd4bc1980e1ec25801a0382300b07b49c01901608c0580347c0da3e80b02b003033) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := rdLv WT 10 64 0x201860660bda906081582f6a418344486801820560bda906081482f6201830c49fda9060c312188060c31029623040ac178216a418235a862018211213d880618288896a400c108961d64030422588651190b3c6200c21c1ef188cd202cf18806688cf18806681ef18806089bf188062b3d21a001206ef18800c7a4718800c6219fc620031bdb12188060867f18065681e85f620650184383d6200cad3376030485d617d80c12166a81826b617d4e5818242847009081d423804a890b48095121690609512180cd202fa90025748520182574862019a43156206503340f580c10290bea400951029520056890c4d880324111e16200ad89024d8802b6290296800928a486801834448680182902b681002431162018214621588060a44dd880608148936201821460a588015a240256200c2431362004804a13d8803087982568004804a245a9000900958801690095a04008428256
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 97) (nx := stop_x_4) (rdH 136 8 7 126 46 0 0xcfb2ea80b0461ec4d823200b63c0f63d01e08c3d80f01e00d870461ed7702b000c1ec04b02b00302b04b01602580b05602c0012c1360f6c3826c1ed7f136a403d80b01184301608c0582300580347c0580325eb7808c02c023002c1180b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := rdLv WT 10 64 0x4018a98514340054c481b6c4030a98814b5200608f1b10008cf6890c4018f68a81b400cb0454352013441150c4004dd04543100cd04507ad4830481bec403040a46fb047609037d423918240df608e35d8242c00cd03df3400f844852019a07be6200ca076c6588032ad3ad8b28048322a11c024191520087e90a204806681eb10043c40a540676a268b8608e01206ea9450090375480120b78dd608e6509ac877608ec1203ba837396c121480dd8242096803760ac86203730902c5880dcc16c40ed8a28376090b006ec11a95803732840cd880dd861033608e0dd8242901bb048106c11c018c7f890c400ff12228b10018c4831ac400631202cb100125423bec42223fd424310012542442c400631681eb04700631214800c6240836200318905bd886503305e13da0a102b05e13da903281982f6800ca0660bd8803f230c486200cedc49fd886503305e085a0a102b05e08588c102b05e13da846181982f6a10c2430f6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 97) (nx := stop_x_4) (rdH 136 8 7 151 54 0 0x4600b408c12c08c12c11880b056016009605612c0582b0161ec09602c1580581580180560060561f7402301608c0582301608c05823016f782340cc012c2788ef381fa0460096136096011bae1fbaea00960dc2f09c11b9e863046001804c1f05dc76ddc75af6fd9f0f608dbf65d6dd6bda7) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := rdLv WT 10 64 0x5200608eeb1002345a43100cd02d43100c16815b100c154f431670305a43100cd20b5b508c1202cb118240590aec40305a3bec405f11690c40305a442c4222c10a3431002d2188b100c11190b2c4030428c8cb100c103d0b2c403040f4b4b1088818207ac4030428c1eb1002d03d9d2c406051681eb10091c5a43100cd0e143400c16815b520c1202cb400c15842b400c136152018210a1658800aac110b6a400c110b62019a216a4008d102952018205a0a588060ac0a5880608d782962ce060814a900c10292d6c4030438414b400c15814b500c102916ec403047ac14b100c10290b2c400902c410b100c1033042c40307eb3f52001185140696200c1447a8696200c8ad01a5880356f121a0065901a5a00638f121a90120348576203480d215d8806681e8696a0186e448601b91206da9006e4480aec4030dc8a80b0197b44851b2060a8eae330304851b206690a3640c10295
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 97) (nx := stop_x_4) (rdH 136 8 7 159 65 0 0x580301608c5f4ce80b03300b2e781180b09602d8f0472f813082300b00472784b01600d02602c19a08d8bc0030f612c62f046869a18c08c0582317c0182301604601600608c02c08c02c25a04602c04602d97104612c02301608c02c11c2e26d078230170b81980b04602c11805811901626c05802301608c05808c0580060ac0589b101180b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := rdLv WT 10 64 0x2004688f3a900c05a822ec4030469427b100cb2041b1450305643100240b1326c50c0c1590c460ac82decafc0c1590c401843c458b100924c2076c403040ecc9b100240b109ec401843cc58b100c3589cb100c5622066c403040cc27b100c303319ac4030d6066c11d84fc48508e3558242906ab048106c11c0c122943100c4528106c11c0c4275508e0605142900c0a28416c460230a28426c4030c1467eb100c0461447ab10060a23d4a6b100c0a23d4b9b04703041450c403028a041b100c12105b100c0a210c7ab04703046cd0c4030d9a041b100c1222bb10269828a109b100f9cc1450c4004d30511ead482471216900304695a0012058ac002b2058b4009245643400c15878b400c1581db0470305643520012058b400c15879b52006089cb400c1033580182056335a0060ac0ada9003040cda0400902c5a0403040cda00609bfa1a00609c3a1a00608158b7680188b44868100244af6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 97) (nx := stop_x_4) (rdH 136 8 7 183 78 0 0x1180582300b00612c0580980582300bafc11ddf57a02ea70474fb6f4bd1e02c00c00cc00c0cc00c5393e04c00c05604c2e70970f800d6fdae08c25a510470f80306612c25c0980584b23c118a301658e08d0030118ee48e02c1581e7afc05823017578235a7c1f80b68f04602c04ca9c0582369f01634d4ff2bb3e8f8058d302652e02c08c05803a3c32d5af04680b9bc69805823101682301612e2700b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := rdLv WT 10 64 0x200c2076bcd880305b127d6200c20769f588030ac9f58893cc16c40ed880bba2b03b6200c16c1d8336200c6f6c0cd8060b6207786200c16ec4e588030819c936200c0d440cd880305bb0336200c16c40cd80654a26ea8600c1305b103b60182d881d86760195606619da003f22b21a007462b21a003022b2180650acda5a003eea103b6800c16c40eda0056a2b21a0032ac4e5a0062840cda00562a103368014206613da00328198cd6800cab0336a00ca12236800ca0662dda003284dad88032b40cd8865081585962194244b76202310e240596200c21c477d88444118871218803087122162111046a103d6200ca13356201e28b40f588004621c40f5880bbe2d03d6800cad033681942056165a003284c858803284ce5a003284d05880046ad10b601948b440a5a005081982162014e4c40f58238092890a514049448508e01a624290034c48106c11c0c10f943100c1f28106c11c0574485202fb890a4008d1fa85
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 97) (nx := stop_x_4) (rdH 136 8 7 90 94 0 0x20462ac0d8231c624c1180b0a601608c02eb704757813abc1180ba7ce3d2f47d0f3fcee1ce6fbfe675cf97c08c0f60461ce57bde4f63f8de2f04622c39c4e12dbf01180b04602c1180b04602c00c5f96e08c0180330030033) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := rdLv WT 10 10 0x8030a0b69fa18805091305a0f80c08ac86200c0da9aa18803022b0f16200ca7c40ed880311f103b6200ce8440ed8803022b03b6200c2b5276
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 97) (nx := stop_x_4) (rdH 136 8 7 16 97 0 0x2300b13606c04638c0582315606c11893) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1 ++ stop_d_5_2 ++ stop_d_5_3 ++ stop_d_5_4 ++ stop_d_5_5 ++ stop_d_5_6 ++ stop_d_5_7 ++ stop_d_5_8 ++ stop_d_5_9)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) stop_l_5_2) stop_l_5_3) stop_l_5_4) stop_l_5_5) stop_l_5_6) stop_l_5_7) stop_l_5_8) stop_l_5_9)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 586 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := rdLv WT 10 64 0x40181c89c4bdc80609cbd58861c0c13810b900650a76b5080323b139c8032816b850b9006509d14dc807aa6509ce40304e14387a100c13850b900c114d142c40304e143c72018293850bc0d2018273508714ca139e109006509ce4030e289cc40194274357224d3284ec391269942939c80302d4383cb9006502d70af7200ca05ae346e40191882d439c80303505a8739006538cee1c80303510b3739006502d166e7200c0d448346e4030c0b50e72002ab04873d2006090e720182176873abb030c24310060728771c8030391383eb900c43820f1c806061121ce40181a89c14dc8032816b829b9006072270537200ca0daec39006506d725b7586401941b5ce401940b5c0fdc80609c0ff0f420182703f72018229a0fd880609c0ff8e403052703f731240304e64aa40194273900c21a2731006509cb6dc803284de5ce401941add87a1006506b73900c0d6e5201820d6e6200ca0d6ee3900654835b9c8060902878e40305240a172018714486
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 382 0 0 0x42c02301608c0b608c016076016c05821c19819c0983302603f85b06602701608d0b60cc0585b202c0ee01f0000b82b005801e06602c11800e0cc0160cc1180581ec11802c04607701606f0b602c19a0460cd0058033002c08c06e0ac88b01181cc81181300602c0ae046803046008e0ec1180304600b046002c1180587b09608c00b00604600c011800c04602c2160760460058230160278330460cc85833016811811c0980301380b04685b06602c2d80b1a602c03e00017056001600c01e06602c11801c19802c1982300b0f608c05808c07e16c05833401603300b013404e02c1180b013403e504604c0581301604c0581301600d3004c0580206180b02602c2d80b07b0b608c00f0b600701602602c1ec0cc00b02b00980b026480b04602c0980b01980b0460cc098023003005806604c016033) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := rdLv WT 10 64 0x80370194273901b9811a84e72037030c2739001254272637200248ff509ce400630922731001254207ac40302489cc40185589c25dc80302315627390018cc2731006569dc7200ca103de3c080609dc720186718fe3c006505d771c806182ebb8e4004953b8c40049329dc7200c2addc6800ca13852b900c309c295c80309c65d88061c31398803284e126e401942903d78100c149ce40184e04ac40188f89cc401940b5cd006203284e70624030c273831200ca103b7200ca1481dbd0803039139c80309c765880192613981890060722739006072ee35080609c105c806045704162018e083c620182712b6200c2720d639a40304e6a1030994273965200ca139c8060611398803284e5bae40184e606c40304e22ac40191b89cc403045ccb8b10065099e9717200d6bc4e62405030c273900c7a6273100ef4ca139c806184e5c2e40304e5eec62c80609c085c8063d1139880303513897b9006502d712f7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 484 17 0 0x560461770af80b4855c1189343981da08c0582342d80b04622c119b30a3823116873011a03fc4d81184d804fc1187b0408c1ee07304622c023033007789b02309b04618608c05808c459093823116873011a039c4d81184d81183d811845c39a087a10741981be08c1980b08385b41ce0ef07626d0839811839c89b407302306f880b04602c11819809802300581980580d70460c701608c0588b03302fc19e08d01683302b00b02b00b05b00b02301303b01cc08c0bf40582301682301608c0582dc0d85b05b8198011819823007608c1d824d03b05b0330260cc4d85b1960ac0a70118802c01180b02d83302b0660560160460cc32c15833008c1982304d82318602c02302b001182b046002b04602c0460a704f85b0160cd015a04602c0cc05632c05600b02303305602301980460ac1185b0160198230160230330230b602304b8c305b0230160b604c61902303301180b0b604606600b602c008c05811823c058230b608c05802306608c0b608c05901181980b01d805811813c39823) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := rdLv WT 10 64 0x4030c145cc4030c20a2e720186121962253030c27391861382be1e846184e0aee40184e22615dd5b900c309ce4030c2366e7a118134c27390120026984e72ce4030c273900c338b5b4080609c1d5c800aac139a040055609cf00304e122d020182761e900304e6a4080609cf00304e1b6d00309389cd020182705778100c09a273900c169cd020182d39e04030446d8806081eac0806081eb5080609c085c8c1381085762018270210aee4604d13810b100c13881b0eb2018273100c10bb73100c134d702178100c104573900c1045702175824030c273906b8186139c850406138a6b900c138a68217030c2a0ae657606184e62619030c27380c0d44ef34006569de7800ca103df3c00a13810f9c803284e402e4040c309de780182779880609c087ce03035105d73400c105d7310061386eb11861383bb10ca05ae0eed006e6509cc406e637ea139c80dd86139880dcca103b606e6509d86
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 731 47 0 0xafc046826c08c5be1ec4023136204602c008d000b6013382301604be08c1d823163805823056808c05811893c4da08d13608c05891c2d80588fc19801602b00b14b885c1980b208c137819832c1981180b0066016051e08c6588dc41e066004670c11a02c09b0460160cc44e08c059c3411a26c198659c3196046906601625f127837d09b432d01622f10383d808c65a0f632c43e02300b02300b008c02c02300582310158118058046805a08c05811a00b289b016045c0f784d819826c0580230c32f602c11875c0584d83d97b02404603d82318608c0f614008c05823016008787b06b80b02301600061805811202300587b0232f61cf023032c08c8cb3a60cc05802300b0460166ec08c02c11802c02300330460660118198230b602c20cc04630c058006600e3823016008c0cc11838e06600b008c00b411800b04602c11802c1180b02300582300b057808c05811877c05823405811802c00007b402b04605b005808c07604983ae1cc39e16c05838e26c2d80b03321ed02313602c1be26c02c08c02c19a023033009306624c08c0cc20e26c00cf857c1186fc058136008c058404602c11802c0004603b0460ec08c00ec01cc80d7819f0230e6023063c398416f0cb8231268730761081180c383d8118e311568398ab406c0ec38c008c033) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := rdLv WT 10 64 0xa10060b62739006046a109d7200ca109d09ee4018aca84275c8032840cd88032840ef0e40194207613dc8032856076f4200c6f440ede84018de89ce03284e28ed40194207619dc803f66139880329cbc5880339f1398803284385ce43284e0eb8781006502d73d206509c1d5e900aa6509cf480142704f7a400c509cf001942b39e900194213af4800ca103b7a102a994273900610e273100610e2d39c80618446d880328446c3ab900154ca111b7a40065088dbc080046a111b7200ca103dc3d08032840f5c8032840f43ab900154ca103d7a40065081eb90065084e8217a400a13810b900a169c085c8032331398803287eb988032351398803284a5dceb14803284e7200c8fc4e620092984e620069984e620182b44e620046984e6200ae984e62018605ae620182704f6a100c13827b900c30ace720186109d6a100c3084ebd08061840edc85840c13988c27e61398835586139883540c309ce4030c272657
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 393 94 0 0x831b78731ab8c5ca1878d5c60e16d032c06c016a1a78bfc1cc05a06c1184180b03b01b06682303b11604601980981d8398198118718118098a7c398cdc52e28f1a79016287046227f101627713788b408f89b022c04c4d88b0161160231960016c01188b08dc6588bd04622c39889c0582301622d0e621f405885c1180b116107840e0ff8cb3a622c39811833007dc023001d808c0588b04601608c05801d802af01180b004600b0204603d8023016013601604602c54e0cc01616c05600b002303304600ec1183b02307629f01980ec0cc1ec10e0ec002301610460c3c5fe02c198a1c1180b02301608c0583d87fd005b023513f90162770b604607606602c01d80580460ec0230001d823076017b81180f6023016408c05823) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := rdLv WT 10 64 0x1001558204ed48018204ec40305a04ec403042d54806085d8276200c09c34857620026982282762018608a09c6fb906b818608a09dc835c0c30813b80c0d4409fcc032842d7cd0030409fcc40195a04fc7200ca10b5e3c08060813f1c8061822827e3c006508138a5720186102714ae40194290717200ca1027126e40194290b578100c14813b900c348228277200c204e095a0032a409fce4030d204fe780310194204ee0c480618409dc8032845dd8189006508bbb8310195204fe7200ca148bbb9006073204fe706240181c8813b900c0c2204ec401945e440edc80328bc8815b9006509127de00328bc890e4030c5e4487a400c1204cb900c732243100c12183b1cf0181a890d039e06090c401942449d78100c37624390034c5689cc401811921139c80309c75d880302d7079620186502d739006502d70a57200ca05ae5fae40191882d73100606a0b5cc40181a9b773100606a271a37a100606a273d08032816b9c803284895ce40182d89cc40182d8ace7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 552 115 0 0x8c198230d30460cc08c0d8033008c19811869acb0023066011903d09b1410dc008d09823084e26c02303309b002313608c6197b0100042f011841f0f64070000002318602303301181981300230660011802c08c00581180b01180581180160004600002c02300b04601604601608c02c1d81582302b0460ec08c0cc24c198930217811905c3981181981189b1f78804626c08c09903c4d8011909c19883e417046a0cc40f04602c1180b023207a19681302319606c4981b2038231ef8d30231163ef0330f5c7fe08d01608c0582320f9c0ec02b402c158118158058fbca08c098f5d1e78230268f1c11915680398ab1df81b12681300118005604c08c15808c3b70163b704600c11802d00684c00c0cc00460cb0161360660060660118058018066012c01804600301600c13606608c018c3032702301ec232704622d0e60cc02303303582303b0330ddc39835823083b033035823007603304181301d800ae20c6fe1cc6ee31f0231c626c04980b10636f) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := rdLv WT 10 64 0x6c8182403f6201854c4807ee47fa060900fdc80609037c1fb906b8182403f720182403f3a6e401c960900fdc8021e2403f6201822ea0ff8e403100bc1ff1c0c1201f85f62004a8900fd8801201283f620052402507ee4030522ea0fdc81940c9201fb90065209a83f7200648a4807ee40324807fc7200ca7448332e40305241ff7200ca154b43900fcd8243100c13854318920182921c803284e0d0f420184344872018434480aee954806090c4030868822a1c80610d123ce4030485cec40194270287201826e286200ca05a1ad0e4019426de87200ca1218db900c106b461e8403041ad0e403041ad015dc80604d106b43900c0d680d2c403041acbab100c106b471c8060a41ad0f06c806090d421942421572018242156200c16c5604ee401811a841c5c80328410c38b900650838a8d7200ca1071076e4018aca841c5c80328560e2e4019421c209de003285604ef0019420e2d4800ca10717a00ca10b562004698409d8806185604ee4030c20e2d42018610717
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 477 138 0 0x8c0580183301605b002c0982302601608c1982302601608c05813139c11809808c02c1180b00306602c0b602c28381582d819816c2180180f601616c0582583301605b080593dc19898e002c1183300b046507405813104600c0582306608ca9800600b019802c06602580580181980230c30f60460c301600c11a27780301180304602c1181318608c01808c0182300068230030c300601180fc19a02c04c01803300304600b01300b00dc08c0cc02c0181981300461860cc0580cc05935c02f133c0cc04e81342d803204c0192fc098c300f8058130b6002c0980b004c0058118c300b004600986182b00983300781304681306608c09801c00c0cc11803008c0182300618600c0f64bf201980180980582300b03301624c118dbc09927c11923c8de06c49873233823501b12649722f82340d8930161cc06c49921c11923c8ae06c49806c4981b04602c89e08c0991fc0584223811873008d19602d243f23b810dc08c82e8399004602b04601581180b113c1182b02302602c111c20411a32c05921f823) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := rdLv WT 10 64 0x200c0e49e890e401942907b7200ca27a214ef03fa06090d001942362872018611b1439006762236287200ca11b1076e4030e3891c7201871c5243c00c1204db4006549026dc8061a48136e0c406549026dc8030399204db90065485389b7201820fe26d88032a41fc4db90ca1202c8537200ca712243900c169014dc900c0c12188c120178210a6e40303089014dc806090bbd880308daa03cb900c308daa1c8061c112017b900c3822921c803035106d439006502d0da87200ca1225ab9006509bda1e0403041b50e403041b50085c8032836a259b900c106d40417201820da85dae401941b453f9c80328da86d43900650913cde9003048096e40305a404b780182404bf3831019420de12dc803289e8825b90065482589b78129030486800ca10fb43900610fb407972018610fb43900610fb44a37200cecc43ed0e4019421f60edc8032843ec15b900656902e5e0403048172e4019520de2e5c80328368b96200468900fd88060816a01fb900c15900fdc80608d7a01fb900c1201f96b7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 361 162 0 0x602c0181b0e6008c002c2595dc4d84b01186584b01604b023196577080581180589315bc02d0e606c2580b02308602c08c05953023136567004632c04619626c08c0982580118031365671153c058230e655f2ab8930e680b43980b03604607b2a78008c6181183d801181ed2a38a7e08c8a6e832c04b023002c2582309653700b02580b04b04632c1180b0460158046015804600c1180b04602c1180b02300612c04f01194dc01808c018230964118030cb02319608c2981304632c11832c11802c08c02c1183301651713600b00626c08c0580d8030c3003033046052f00180b00619600c08c6594bc1180582301608c01a08c0581180582301684982328f83980b40d87303602c0181b01651706620cb06600604606c0ec1180b00306602c00c9be004726b82302608c0581180b02601604c02c11813) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := rdLv WT 10 64 0x80311f1203eb9006502d407d720182407d22ae40191b8901f5c8030901f4ecb900324c2407d720650181ca03eb900607280fbc72018f0c5243900650819841702840ac3384162004689010588060ac8082e403040ac20b100c79a243100c1222cb10013422a020b100c08a81be105c835c0c08a8082e41ae06090105c8060454041e3900c9045404172004804a10588060a48256e403f16090c403046ad48032852356e4002312106b00c2420df31cd03048f310309942b21c800c2650815b900184ca135d72303089186a118184486a100c0c2243900c1216bb16520182431652018184487201818448f391818448e31181845243100c0c2242e57200ca14d16200739942056e400e73284d7de007bea121a0017ea102b6a40039d4243ac780073a8487019424093196f00305240cb780182406fe380ca1203789378018292037b831030c2406f7062032841ec37b83101942432b70620303912037b831019420de29dc803039106f14ef001944f44872018627a2439006513d107b7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 434 175 0 0x581300608c05811803171c1cc000c0ac01815823003002c4d82305604632cb5e00c11805a32c2d38230016011801580580ac08c00ac02300ac0046002c08c0582301608c02b0460af05608c1581b01604601604616fc15819801605608c01a08c0cc5b70008c0580330160330001180b00f60965b70000046061904600604600304600ac00c1180ac04600608c00ac0b5e08c10cb4e59f03304600cc11819808c00cc0118410c11829c19811a015801823002b00b003011803046000cb98230030c3006027c08c1980302340860cc0180ac2183304600cc0ac10c15808c01981580b008c0581b2cb80b00658f016010c1cc0430730597008c00c08c07304600d04600d01600608c0582309601604602cace2bf8118030862c3a04cabe2ab82315fc01a08c) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := rdLv WT 10 64 0x401942b07b7062032841743db831200ca10337062032852052e4030524269780310305243831200c2402570620092a1490e0c406509053dc1890056c48601942907b0cef001942907b7200c2907b0f2e4030c2907b7200c2907b332e401952066c40194290337200ca907b066e4019563e41edc18900654819b80ca1213bb031019424277706203284a443db831328480eec0c40f7542431002402522ac40304804a455d5c900c1490e403242ed0c40305243557200ca12049b900650a547dc80306a14814b90060722056c11c0607224310032411890c400c91043431002b41c8a487200c90452439006072344487200c0e452056e40181c89024dc80303914814b90060722951b781003245243900612012b100324c240257203730391490e400490722921c80305b1490e40181ca09ab10060722414f7200c0e456438310181c882ea1c803039107b6200c0e4480f6e40181c8a41edc80120cd9d962006488f4a18a180c0e448620024aa48e390061572471c8030351203eb90065209a87d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 334 185 0 0x4b01600c0d82301661f08606c19bc1cc0184309600ccce08c01984d997c01a64f4a02c09b08606608c1581b01980218026c2582308608c0582318610c0584304d80b18fcc9e00c2180b00663703602c01a02c10c0198bc0da00d40da0e62ef80d80b0730365e700b0361cc0ec0e66274c3e10c0ec39a06602180c1e01980b175d06602c00c118032046003302301604602c1180304600cbee08c2180304610c0030832f382dc303801815801819880182300300cc04c0660060cc00c01d8023110602cbbe5f716600610c02c0cc118032f7a02d0660560160560160460160cc018118930860460760cc0d8930460260b706610c19800620b710602d0332eb80181585cf0060664018033026100302b003033023) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := rdLv WT 10 64 0x1002086804ac40184864e095f16900612012b930d80c240257200480fe095880309009c12b9006ad6240257c4e40184804ae4015b12012b100612012913720240184804ae428203090095e040304804ae40304804a085e0400a4804ae4008f4a012b1006b162402578100c137343900c3488ea1c8061ab3890e032848127e780182923ce40184804be7019420ba8126f00304176487200c29206eb9006105d4025780373285243901bb0c2921c800c6124524390012542430d720024a8428d0e4004950a433dc8060491490e40194290cf720031985243900c3209ab100641358eec40194826b26dc0650a40a447bc00c149023dc80309023c12bc00a1204799b782603284811ee403047a5023dca180ca12047b900c48a2921c8048aa120cdb90061222fb1017e4c2431017f4480e6c40188f89053dc8032816a0a7b90056c480e6c0c40650902cdc1880ca1690e0c40650814b03101942402978031030486800ca1590e4030c2b21c80305b1590e0c40c3082ea1c188024a8486
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 405 206 0 0x2d0660056002c11879f01682340582340582340582b00b4198158016046143c15805a08c1d9dbc05a08c77705684301683302b00b02b01608c10c1183302300ac08c005823076a0ad40582306608c00b411800b04600c0ccd7e65f4118a066015802c11880b04601608c0197bc02c11802c1187270063ef13600c8f9c1196fc059c3ce3e7170cee82300b04683b38380b36f82301600ce1e14c08c59a81185304610d0dee6ef37382308682308608c21a08c21a04610c118434118199b5d04610c05811843408c0182581981b141c00ec1980d9b1cd6e0462cc018199afc11a00d01669f0468933578435408c0184300cc00306600304602b00b02b01601980303300302303300602c08c01984301980b02301980b0231a3c1984306386870030e612c418e67f00319600606608c100667713612c48030cb00602c7ae0bf33b82300b41180b02300608c0589304604c6de08c1d810c1cc043073) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := rdLv WT 10 64 0x18240210bec4009512010b100c12a24021720301b0c2439032818623a87200c0d444eda0403044ed8806089d8216200698ad1490e4019208d1121c803286888f0b900650a4785c0650a40ac33bc00650d1121e0032852056e4018438a48720011a848126e4018481261e5c8061848126e401848126665c80328421449b90065085188572018a14814b9006148149997200ca1489bb9006508148937200ca10a3052e402848126085c8024a61490e400d330a48720182b45243900c30d1121c8060a4809ee4030c2902b720d56185243900c356d121c8061828c90e4030c244b972018614944b900c3563121e0060a48122f480182921e0060a481b6f0030938a48720182d490f0201824093720182146868100c10a343c08060a4215c8060a40a5a0403052052e403052402972305240210aee3ac8060a48720182920d3b906bb0c2921c80309009448bd0803090095c80309009433b9002402525ad02004804ad0200c2402572004804a085880046240256
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 430 248 0 0x1580cc0560330a60cc05301603301603304b00580cc0002c1180302300604602c1180304602c0ec033004b005809b09618612c01604601604609600b019805a04600c1181344b80b406c0597fc0d80b00663f43b805a1bc0182301600cc6e06c00c11a85f00604600c1180301604600604612c05823401a15c119a5c6581188b42782300684704600604600d0fe02c08c05a0dc08c01a0fc08c87701604600c1180b41780182343780b02300662f3b781180304602c118033af81180304602c0181180b02300604600d03e08d41984da05c01a02c00c1180b0230060cc68f407823096035d09e0cc0182301986580301980b001980582300690be847208c01a01c119530f60961ec08cd8e34380333781ecffe02ce8e0232fb80b04b41ae08c0582301688230067f702333f80b02301608c0582301608c018fbe08c0581180b04600b40f82325205d0160465ef0562f780b066056002c118016066a5bf4e4e7174a07fe0cf4eee101608c201980b1140cc05600b02b00582300b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := rdLv WT 10 64 0x200cad03de3900610e2471c8032844df8f003093891c72019a47188060b48e3900c1029e3100c12014f1c8ffc0c1218806188ea38f02018acc487801820ba8e390061206ef1c800c612448e39001255a471c80092a10cfe3900125eda848720024a8482d2e403024891c7200ca10cfe390018cc2471e0060902958749017ec486202ea98486202fa984860184832fe6200c2428532ee03f261202fb00ca1217585f70194242cd60191e89017d806509ad85f601ad189017d80673a2405f639603284860181a89017d880b920d44860195a405f6200cad218ab903280c21f48720650195a07ae032840a42fb047018483b6c060231202fb0182407f0bec0609017d65b0182405f5aac0609017c96b25103011890c4002312103b104a9848c3508254c2431002544825ac40095046243100254480fec46095309187a118254c2439204818243400c1202fb5201958243408012a24340806095121c81940cd21881940c10296
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 722 276 0 0x25bc1ee82308f8030469670e610960cc4da53d412be12c19808c12c42708b843c198230961ec421e009602c08c059e309602c08c02c08c0580cc32c0180cc08c05803301603300608c00b04600d01612d2ae10706608c01823405929e94707fa4fc83dc83dc1184341184304610c25a4dc1de0cc11a0e700608c0cc00c4d84b003207837c65804b067700632c05800c03600608c0d8003000cc1180304602c0cc11800cc00c19800c1180ac02c0ac05819803033006005600c917121e01580060158907003073001d802b011fe08c09605600606608c001806610c235c00610c258030e692f00345f811803023136927408d16e1cd4457801839801815a3dc0180660405680180560cc02b00610c00184d825801826c01833006235c4d80310f600300ac19800c0f600602b06600303d8003041182b04600ac1180ac400c1181580980ac04b06600f603b00047382981b02989b02987b0a61360960ac0584b0160cc00ac02c0a600b212c0cc02b00b02b0160530160ac05825833002b00591be0012c08c15809b02309626c2586184b01613606608d700626c4578030f6136009600608c0180b009608c011ce46f812c4d82584d809604d808258016233c25826c45384b00b04da008c7016800909681989b01ed209600c11802582309608c42580b07b02587b04612c1180b04630c2580b07b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := rdLv WT 10 64 0x8030ab12041b90018c11890c4006310434310061562416f7261d01855890e432840ac1784f7a10ca0660bda8432411a2243d08650d111e17200ca0660bda9050900bc27bd2065081582f7a40ca1a2243c0065081582f7a40ca102905ee4002350c3121c8061861890e4019db8c3121c8032861893fbd20650c3121c80328618814b90ca102b05e085e9050900bc10b900a186240217a1182402f09ef4230c20560bde8461868890e40304805e13dc8061840ac17b900c3051402f720186128905ee4030d594487a4182402f6a400c12017b900c102905ed0201820520bdc8060c3121a0403061890f42304805e085c75900c12017b900c176805ec40304834e0bdc806188ea017b900c30912f5c8c308d6a30f4230c235a878100c11ad43900c11ad402173a203035121a07440c121880303510896200ca05a225880328422427bd2003284225e04028422410b8eb200ca10897a100c30844b90120186108972141030c2112f020182112c4030422410b10cad202cf1c803087d238e40195a233c7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 383 305 0 0x53384bc400c118100130938297c00608c00613604c801a93d42ea570361cd0361cd48e507806c3981b07303607351fa89c4ff81b0e606c39a93d4fba9ef50fa79d04601608d3be1cd04600c3980b02300608c0589b08608c09a8bd3ae1cc05a0e69cf4e381180304602d43e9bf485308614d42e0cd4fba9ef535e0464f3a6fd00608c0582309b0064d382300608c05808c0181180b06694c21ed3be24e7936e026c0cc25a8774cf82307b09601ec118018233c61ec0581180b04b18602c3d808c3d80b538e0461ec1180319608c26c00c0cc13602c2580f618680b09b40184d83da08c65a0cc0183304600d32e046003301608c0582300608c058230060234dba0002c11801806600606608c00604600304d800760669af267c058734cba02d33e16c0589b216c0583300b033136802c01ec19600b023016019a00b019805a5fd31e94f4c392ee823) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := rdLv WT 10 64 0x2048032b40f5c8030815933608e030904cd880046241916200878904b588021e08c486200878901fd8806243121a04010f121840900cd21840900c102962008789008588063bf121880303510f76200ca05a3dda0403043dd8806087b8216019daa991230e03294c89a2e1c0155820ba86800481baa400231206eb100208681bac460821a03bb11824077616c11cca1203bb11808c480eec0dce5994243401b9bf5090c406e65090825e00dd8242901bb0df890d006e650ac8720376185643901b982d8ac87203732856076e406ec10434314506e65090d006e6508d4b101bb0c2352c406e650819b101b99423520edc1b981a891868037046a121823837328486203732848106e0dd861230d006e06090c406ec046243100125421c28708e00923fd42439003fd424263720024a84831ae400631fe2431003fd42d21c800c62d21880092a1202cb90888024a848720024a85a07ae4006310cf520183fc4862018219ea4018558aa8a1c2380c2ac486
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 956 334 0 0x2d1c1180180e6006056006056b570100304601580980ac01804602c046000c08c00b000608c00060ac02c0ac058023016023000608c02c001823000ac02c0560060660b4f00626c167e00c0584d812c200c04626c00608d004b04600c118200c046006002318600c0583d811819801802c0cc118058030330060046016066006019801819801819823000c13600c118030c300602c018008c00c01606608c02c49acdc08c75a01180cc1188ff06602306608c0cc0023255c159c7c0000df8000041180b04605602c04600581046405808c002c008c01d82301d80662c3c118330460330161e02340cc411833046033046033000583823009608c36e0a60118930a608c1cc04b06bd5fe1a7040001189b04b57b8000ad700067c1182afc14c08c0d9029808c32eaf70a60462cc18f50230a60c3823126ae715687303608c15be0298230a608c0a613604609604602588118530460258398258118258ad70230a6008d59e18f04053011853011853563861c0d839a401b03980d87303624c08c12c0cc02300cc49814c02312614c1183980960bb80abf046012c16f55b859c1183b011814c1180ec1181d802308ff04b0023066001180333b89b04b387808c32c258011857c105302303640a602ae08c15955e08c21845aa7c29e29bc844dee00a3823116543873116253c4d8118a9737b84d804613604fd4ee48230760e6941188b0e600004604a387b37780000027e04619600c1981180b006602c06600023016049b87b36b8000008c0c301629bc003026137) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := rdLv WT 10 64 0x213f30822a188031ed12188031ed104543900671a243100671a208a87a10269841150e4005560822a1e9003041150f0200268822a1c8066822a188060b41150e4030411414b10268822a010b100c104517687a11861206fbc080609037dc8c046240df620d709a61218835d808c48620186154d43900c311d44bb72018623a887ae4c3e06188ea1c806188ed4543900612256b100c78e24300c241d7f300c0d416a3cc0303512059f9c07ecc2479a0032b40f7ce03233123cc03235123cc02ba6123cc5840c123ccc27e6123cc00aac123cd003026891e78018816fe68019a479a0060b48f3c00c1085f3400c1029f3100c1029f3018247881b100c12100b400c1045479e0063e3121a006090b4588032ac0efce403e13090d049606090c403348f310065681ef9c80608d5f98807720d4486200d674486201dca816a188032ac8632e2048032ac0edc80328536d880508158ed62ca050903b5880486241916
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 783 363 0 0x2300ec08c07608c03b00303b02303b001181d808d016009b011826c0202309b008c0584d808c0cc08c0ec08c03b00460760460ec5e382305304601608c1984b00b0462f1d00b5d784b01604680b2efc11812c05804689b04602584d808d13608c05808c3de02c04602c08c058008d74e09600b008c0160046016046016011802c0230160232ebc05833513604600c5005600b02b00b02303302980b04b066005601605602c040a6005601605601608c00c1180b04600c1180302301608c0182300b02300602301608c05808c02c004619600c15823002b00b0066023001819800060198018230065c3873003033023003b004600c04600c1180ec00c08c00ec08c1d801803b04600c1180ec003023000cc08c0180b00626c00613608c12c04604b00304d80468096006026c0eb8230e789b04604b00183d823012c008c12c0061ec011873c658025804602c00c0118030230060f6012c018002300300660460cc0000c0230e380cc018008c058230058018016000602c004602c00602c00c05804602c04b00304600582dfc0a6005601605602c0042580b04b026c12c02c26c01804600c4d811addc04b008c39a02c01823003007b009600c0011800c0330230330030335b7a800600e6001815801815ad7c0400c11805600c1180ac01823) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := rdLv WT 10 64 0x1480182d21e04030480b2f020182d03d72002ab04215a90030421588060b4215a04030442d88060814e1a8403040a5880608148576201813440a58806089ba900c10290eac4005560814b520060814b100c102916ec40305a052c4008d12010b100c1590085c80608158216230488e615d880608d7a010b90268900842bb500c12081b100c1fa85201821fa86201823cea3ac0c1230d064806090c0609008569b100c134b042c4030d6406972018671e243900612034a657200c14501a5a8430901a42bbab7200c240697a400c12034bc00240691b6d0200480d215dc8066901a588060814869620186e44862018244c360194d89015d80c046a6c4861b2060910adb1a8d90304861b20609008586c81808c4861b2060901fd86c8182412d680d9030486200c54c481b6e404803153121e04030a9890f42018611e378100c11e36201823c6085880c1661218806181684543900c30aa0a1c8061ac1150e4030c244bf7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 1262 380 0 0x2e609600cb9b4dc2589b208c40e0cd68fb2bc4d81180304632c08d70e1ec0582314608c3d811809608c34c12c008c2582309685f01a2e08c0186980096000d0f612d0060687823012c142f8230c60118d070f60231865ec048082307b0118c30460f6008c0018230f612c11889c00c119003023001a0f600c0460060230030230000c3d801a08c0187b096008c61803010f8023002c023016008c01683d80b0008c02c02301640180b02300582301643d80b0004602c000230259c3da15c000008c618010b801180b09601180b41ec25808c025811865825801180b09608c3d825a11c004620f00619600258001965f93be12c01865803008c40e41ec08c12c02307b0230cb07b04682587b002318602c3d804602c04b0023412d08e146000232f60118c32f602c0cc000c1982300b0a6408c658330530460169bf0a68cb003002c2982300b02602c00c02b04605608c1985300604602c02301580b04602c08c01803300303319600c0cc00000046019800002008c033008c0180cc004607dc1981186183300000460198000023030c05800c0066023000606608c00c16c0180118018118030c300602c0cc1180cc0181181980230060023005819823016637808c01b19c08c0582300608c05820dc046813610460bff09b004613662f82408c62fa02c11a62380309b5f38008c016c3f04617ee02c118016046002c118b15c05986e04602cbde208c4d811a303c26c12c1189b046136023016008c02c02300581180b301c0180b046bef04b0058118c300b0141046016046066004d80230c340584d80460660060660023005802301602301608c02c008c15805811802c023101608c05602c04602c00c1580b00306600302300b004b00c0f00626c023100602c01826c02303300300581982300b1003046000c1580581580b000c1180b00604600c04600c01180b003011803008c00b0012c0200c4d8046200c0580304dafdc41b823503304600cbde823016be70b600b033046802c09b0230c304601600008c01606608c0580118002b04602b04603b023006bcf04614c08c01823) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := rdLv WT 10 64 0x8061848ad0e401846bd044dc80602311b343900c11b308687200c2426762002698484cee4004d305143100134c20a287200c244496200469848620186138743c08060870a1c80609063580155824091680092890b003043e50c40aac1230d020046890d02018205a87a418240756a402ab0486a002ab04868018f94486a400c12066bc00c1590d480182b21e9003043cda0060815ad20060815b520060900ade840aac121a040305643c08060815b4129818243400c12171b520c1202bb11fa818243400c12164b4080608d7a1e90604d121a9003026890f0004d1206db167801824316780181344878100c120b5bd20060902dde0403047ad0f0201823bac40305a461e840305a43900c169015dc80604d1690e4030480b2c40305a4059720182d20b4b90888182d21c8060b428d0e40305aa7a8720182d119620182d2182b900c1681eb100c16900f5c8060b480eae4005560b487
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 989 424 0 0xc7f00608c00c2cf0460ec15a80b200c0230260014c08c298058e08c14c0230a60004602982308531368230a6104613608c14c4d857e046007608c0760cc008c00601180301180b70f82301604600c1180b6a382306608c01b33c03300302300b03300b006608c6583301183300000460ac2582b43f800000118abc058198118258118258002309b0118018033003023000c0cc018df719fe023153b7bc0182b00302367b8a7c0030118a5c04b40184b00309b004b00313612c00c0a3c023006609606602c023000c0580301600300ace4f33b84da08c0cc4d82589b637af3c1597313602357ba5016006d2f663913c50e865a02c19a09626c9ccee470462770061a60025800343d84b19600c208c04b000602c0180b70b8d3f4f3825a1bc0580180b1a600040cb0160018cb0012c000d14fb84b02300344ee02c11800c023000608c4de00c119730062677823196025823003006f382300304600c011960046000d02b0046267000302b00182b0016018be003011897c04b00184b09b0161960096011801612c1184b6ef802312b800c02c02301632c00c04601580319602c02b377c118bdece7001802300304b006bc709b003011893c0580304b023016008c056023005823005804602c0186580302300606604dd700619600c337c04624701600602c118016dcf66b88fc15801823056096b2fd006136dff04603304600d02365b805819823401604d81186182300b011825833113a08d136012c19973006dc7046887d8aedbf0160968aefd1360cc01650151c06600606601608c06608c6180b097f066a976c7b5fc1184b4d77411b51c0ec11812c19b67c11ad6f0669bdc1197341184b6c3b59c13604602c4bb87b0504618c02301a0e1ec118c32f604602cbdaddd68e96f45bb13d76e08c32caa14609f82353b80b14004602c11863042e82341989b2e604b03304b06604620f) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := rdLv WT 10 64 0x10034c410d0c4030489d0c403011887ca1c8011a2412d62004682312188030a234486200468821a188011a2407f6200468909758802ba08c486200ae8821a18802ba2425d62004689040d88060fd461880608f3e1880602d086862018244a862018240cd09ef42018611a57030c2b2033b900c15904b5e006185643900c0462b21c8060ac10d0e401848162c40185640b1720124985643900c159064dc8060aca3d0e403056407f72018615878b900c30ac0edc8060ac809ee4030ac8ac87a100612058b900c30ac3cde84030c2272e4030c2066c403040ac27b100c308158cd72018615815bd08061840cdc0c309051da85840c121880609bea188c27e2086862309f8231218835586137743906ab0410d0c41aac046243100c309bba1c806023122943900c30aa4a1c80602342756201808c28a188061828a109b900c3051a8e87201860a23d58806023105143900c0a210d0c4030414421a1c8061841447ab900c309bfa1c84fcc240576
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 822 476 0 0x5300181184d81300183300b0a601184d805a84300604602c046000c02300b000608c00608c05601605602c00602c002300180580180b001180b003066000c2d802b00b006023016023001804601605602c00c04602b00b0405c00c11801801980980cc00608c00c19801803b0260060033400c11a01e00c0cc04c06600c0cc803401c1987ff8011800c006600608c801808c0198030023001800cc00c119003011803300602301d80183300018230664003033006018f8fef04600c11803405ba9c2d80b04600b33b82301604602ccee08c01823005b9dd04602c08c04c058230165f8e08c04c058e9f71b994e05601605600581183a5d5defd73edc0589b3a3c1180b04600cfaf2046fa72d789b02980b006a10c1181301608c0581180b4118037439023026f8f39fc30e5016f6f04614cf9f02317f83300339dc218230160460264e6f7cb80b399c8118037c780b0231a6e5f216c395dc5e64f8cb01b4ff98bc02cb8e196805803046006a170a6f7f17f8003046003046016e4f7bb80304602ce4704602c08c01bdbc119196e3f550781181981b01d82301d85302307608c1d823007608601d80181980b001d805801801d800c007604c0060cc2003000cc04c06676f023014c00604613604c200608c200c0bdc1180b023006a12c04c058230801823004c00ac0980a6200608c00cf270a6c8f200c3c5dd8e82313600c8ebe04600c3adc2321c773a2046b23c80306614c82ef02602c05313600c0a600c4d8018231dce04c01813604616f813016c871023016046e2700b023006046001d82301d80460cc02303b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := rdLv WT 10 64 0x14800ca11dd7200cad02d439006555f121c803285a056e4004d50b487a10ca1202cb900650b477dc865090164b4b900650b4885c8444ca10a343900f145a4310008c43890c401843890165c803087120b4b908880c21c487200c21c428d0e401942232165c80328428c8cb900c50b40f5c8032840f42cb90065081e969721110194207ae4019421460f5c8030b40f584b900610e207ac4018438b40f5c807aea1681eb90061681ece57200d6cc5a07ae40195a1c287800ca16815b90ca1202c8757a40ca1202cbc0808d4240597200ca10e110af001942b0857800ca13616200ca10850b2e4019422161d5c800aa650885bd200328442de04002350885b900656885b1006508168297200ca15814b9006508708297800ca15814bd006508148b77200ca11eb052e401942052165c8032840cc10bc00a1590085e0050815821620142d03d042e4029c98b487200ca1facfd8800468d4486200ca12979f2e4019421c7465c802b621c68620011a3f12188024a08c486200928821a18801a608c486
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 436 517 0 0x6ff80b6f7866e08c018230161cdbce00e1ce06c1180b00681301608c45873046dc75b6ea8f0170cf04686fb69d4fe02e17e04602db3e404b008c0cc26c02309b0461870a701600608c00131a3aa9704600d02600c11833023204d37b80304606db1e98f0470af6c38130230261cc08c058458d7f04606daee08c0588b04602d6b7ad6704601608c0588b04621160f6409f845a61d24e1ec1161ec45802353b87b1160d5704602c4580234059aae22c0588b04604da8e0e6d3f04708709600c1180b0068130160cda6eb4bc1180383780230d270030e612c01860ded1f102311668b8d3687a08c45c19c39846838118730231161cc33dc118cdd9de00c1180302300608c05b33c1180366382300b65f84b4cb704600c08c01995e08c0582382bb27d44e12c118cb053143e12c11919604600c0230a622c1187382788c97008c00c118018003b01622c08c0580300d80460ac06c19808c01d808c05800198208c0582300ac05808c05820530058023005880182308026327) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := rdLv WT 10 64 0x2015a98564380c16c56461c0650ac3c70e03285607787a10060b62076e40182d8ac3cdc8032ac4e588032853358803081987962018650819bc15200ca10337201589942066e40181a8815b10065081682b7200c16c40ad880305b15815b900650819e1c8032840cc27b9006503319ac401956066c401942b03370195289051d806509baa0a3b8060982d8ac8700c132856076e0305b159019dc0650ac0ec33b80ca10330cec03285605619de8032840cc33b900614aa890c401fb104343100c3094aa1c8035c1129543900c30870a1e00046a10f943d2003284695e00046a1590f00285641077800c2b203cbc00c50ac8780142b2138bc007dd42b21e0030ac8422f00182d8ac87800ca15878bc00650ac0edc2380ca1590f002856404f7800aca85643c00650ac3cde9001942272f003142056d001942066d002840ac27b4006508158cd7800ca15815bd20032840cde0401942066e4019438502dde0032840ac5bbc006522d121c86508f5a03ab9006508ee8757
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 415 542 0 0x113f04602c04c058db1271bf01b071c6fc0da38c4181b12608e36e36f02638c1ce26e38df1e0730e341cc08c003032c06c19689781b00b40dc49df0e000c498830971a71bf8231bb803126001841801c65c6de20c4980b8cf8131b7873036c47defea5707388b9eee01b0e645de21e06dede0e61006c05839806d016046126367231e12c4984b630e81b12717f0e602d8bb8658c7e1cc0cb0e608c058038bb8873011803008c0018011800cc15803011800cc00304600c0cc1180b02300610c08c0189307304675380b43981180b04602ccee08c02ccee00c1180585301602602d74782300714f046016ba3c598038a3ba1c11813626e73f863c80b621ee7704600c1180b01301612c118d3c01a04602dcce08c01c4dc058d372fa02c00602c00180b00600580301600602c018225e02c39a0ae1cae32d87fc23d47e6370731a604c65a016293c25911f1a7800c023006e4f88b82300b391c1180304602c01c43c465b8fd548e08d38bc39c3bc6981370b9046016b83c1180309705f01608c0588b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := rdLv WT 10 64 0x8032840b545b90061440b50c403bb06a243100eed40b50c40181a8943b1006502d50ec40181a89a3b100614480e6c401acf890c401955550c40181a89053dc803035120ceb9006502d419d7a00c0d448166e40194234a13dc80339d1590e401f930ac87200cab2041be2501942b21c80329f121880329f1590e40195608a8728a03285643900655a2b21c80311f1590f04c0650ac87200ce8c5643900650ad41dc8050909c4c9b90067422b21c8032856a22e401f750947a1ca180ca1590e432856416f7200d6f456439006045643100604c2b21c8030ac85e6e40182d8ad32dc80305b159a8b900650acd45d5f80ca1590e40191e8ac87200c2b0f10f2e4018561e2845c80305b15878b90060b62426d7200c2b03b0f2e4019420761cdc8032840ecc9b9007dcca103b7200c2b03b422e401942076bfdc80305b103b6200c16d42076e40182d8ac0edc893cca1581db90061581dce37200c6f456076e4019560760cdc80305b1201db900637a2b21c8030351590e40195605a87
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 371 568 0 0x1cc6ee00c00cd04600604600cc1180b023016039f06605f04602c1180b0000003b000cc0181980181181980301604600c08c0cc00c0ae1fde08c0581180b8b78230160267f380b02300602c00c08c26c00c09b04604e44e06c7ef82300b04602c04c0584b04602721f09602e2ce14c2180580980b0a602c0182301610e48e04600d21702308608c05803086bf3c2580308602c04cfc70160a608c04c05833104d81b08004d83301604602c06c26d22f04602c118c390780b13715f04602c1180b02301608c0582300647fc1180312608c6de12602c36f12602c01823016fbf04601608c0581180b04638c0582302608c7180b51e712608e40f1b71b78dbc5581b046405a3777d3873314f016faf0262ac0d82346de8731b7c6fe30f17f8a3afaf1061c61071df2c65e39e08c41ab9c05b19f0261cc05a06c118ab03608d0dbc2fe02c6df1c702606c05a1cc06d01624c1189304602602c12c08c15837f046377) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := rdLv WT 10 20 0x400d312274304701890890c40189089020dc2380ca10f943900650f94083720157a87ea1a0880c0d4486200c2a5e86200c0d4486d880309129db1480c0d44862001ad771218803035150960181a89051d88055e241d7608e030351218803281684543c1101940b50c401940b50db1006502d41177
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 586) (nx := stop_x_5) (rdH 136 8 10 114 586 0 0xa600c1185302309b023206e001875f02f1d3c09c11c07c00622c0180cc00c00cc08c0cc00c0033000c0000ec03302303304b00ce01e101700600cc00c0cc0060660060e6ff7) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1 ++ stop_d_6_2 ++ stop_d_6_3 ++ stop_d_6_4 ++ stop_d_6_5 ++ stop_d_6_6 ++ stop_d_6_7 ++ stop_d_6_8 ++ stop_d_6_9 ++ stop_d_6_10 ++ stop_d_6_11 ++ stop_d_6_12 ++ stop_d_6_13 ++ stop_d_6_14 ++ stop_d_6_15 ++ stop_d_6_16 ++ stop_d_6_17 ++ stop_d_6_18 ++ stop_d_6_19 ++ stop_d_6_20 ++ stop_d_6_21)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5) stop_l_6_6) stop_l_6_7) stop_l_6_8) stop_l_6_9) stop_l_6_10) stop_l_6_11) stop_l_6_12) stop_l_6_13) stop_l_6_14) stop_l_6_15) stop_l_6_16) stop_l_6_17) stop_l_6_18) stop_l_6_19) stop_l_6_20) stop_l_6_21)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1364 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := rdLv WT 10 64 0x100606a2439c803035121d88200ca05a8739006502d43b10401942166ec41006509068f1140194243b114200ca102b7450803284807704019424383ac100154ca121d14800ca121d0401942176874100650871a1d04030c243b11420186121d1020182439c806090e042e4030c2414d720186121dc8201861490e8200c0e4487390060722921d040195243b904019429383ec100c121c105c803290e083c820030994243a0857c065090e8200ca1393cb90fe80ca139c80329c26d8803284e0a788200ca149c14e0b19006509ce401941b5cc4019420dae7a100650825ba0949006509ce40194e172c40194270b97200ca1381fe228401942703f820182703f6200ca1381ff208032852703f831240194273900434ca139c8fdc06509ce401941adcc4019420d6e7201f799424398b20186121c8061848342e40194234214de0590065090e430e0618487a1006509029e15e90065090e40191d890c403048142c40194240a1e4100650a481430401c5328487
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 1902 0 0 0x8c418093019e22c19800458130330230030460cc12c198030230060cc00c1980981989306612c05827e20c12f08b06608f841803411700063873066027c3983b21cc19839823066201cc1980182300600a049c1cc20cc0180b50e608c00c1184b01683301616c0d83303604606c3980180b0e606c018e30e602c3980b07301b00604602c4580b02300b05b00b043c1180b04602c1183304b010700b0460161cc2580301fe04602c1180b01180588b02301608c05808c04b83b0460ec2982300602c08c05a16c0581180582d80304602c10704602c1180b023ce18230b600602c3d85304600c208d00580f604630c04630c04632c04632c04632c118cb001189b00118c304602c118cb00602c08c0f609632c008c26c004632c11833001183300230660a60cc008c0cc08c0584118c3008c618118c3016001180b008c05808c058230160010e004600b02301640180b0460ec14c05830c02c00118cb0016037c07f0764ac1d853005c1d80b04602c08c02c08c02c08c0580ee0ec8582301608c0582d801e0ec1180b04602c08c0ef0b604980bf0b60cc004585b0260cc024c198db0b60cc018218030660060cc04c0cc0581de42c07385b0660b604c6d85b066802d833016833085806f85b00118cb0460ec00460ac008c1d8cb0b60ec008c0ac035c11801630c02318604630c058011a0ec06c08c80b04602c1180b0460ac0581b00611604602c1180b03616c06c0582301d8007304600b02300cc058001cc04606582301608c0588b01622c05865801cc06181cc18601cc11819602301608c05813609301624c0581960160073030c00000001cc05816e0cca16c1180b41981b10b0b60cc02c2d8330230e304602c1180b11602c4580b0cb000073023238c398032c058030c05819601650e616c2160cb0160c301600000019603985b1c616c8586585b01605b01607304605b06602c08c05816c01605b06602d8230160cc0582303616c0581b01603980cc032c4580b11602c32c03980c300e601b06606c19832c0583301b0160c3006c05819602c16c0585b01616c1980b0b606c000b0330360cc00d80b0360cc01b00b02d833016076039801d8330160330160e60cc0d80398330460660ac1180b023016033002c08c0d80b03604b808e00c0582301622d0b602c34c05811e16c058d301634c05807e00ca004602c1180b07b0b608c03f85b01dc0581180b0040c301608c0037802f818602c798003700bc00030c05a01383301634c19901608c0588b007c1980b1a60660230d30002046001cc023066801180b046019841d801980b0b608d3008c0582301608b01622c0586582b1a641980b0b602c2801180b04602602c0980b02602c0980b04658c3001a6000980b000000119616c1cc2d823216d01604601602602c0e608c19871833002d802c0b604c01180b02602c00c1180182300304600c1180182300603b003304b04602c1180cc0a60060ec011803032c01804600c008c0181180181960000f6019803d83b016c07608c00c11802c08c058cb03b02303b00608c0ac118cb0160ec08c03b03301601cc16c0cc8583318601b00304606c000060000e600a601608c0582301609608c2981960298005b0a60ec0cb0a602c1d80b07600b602c1cc0d800c1180180cc000030073006061803003989300306600300ec000c0580301600c118012601980000008b030c058000046005c2d801e0000023030c0000e000231a6008d06606c1181306640581184306636c098231a600000104600cc0d8130046033) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := rdLv WT 10 64 0x2018613b8e40194175dc7200ca13852b8e9200ca139c803866509cf4200ca149d10200ca149d04030c2939c803284e0e6e0c4803284e706240194293a0803066509ce40181c89cc40181c8a4e7200ca93b8f4200ca13820c100a1381084172018270416200ca7041e39006509c4adce69006509ce400613284e7200ca1396fb90af80ca139c803284e22ae4030c271717200ca11732e2e40194274f5724050194273900f4cca139c803284e5c2e403ef3284e7200ca1397bb98b200ca13810c18b209f019427418b20186139c86509cccd8803284e666e449e6509cc449e03284e7201eba84e6200d6c44e620186138d0b900f44ca139c803284e25f88200ca149c4be080328468497bc0b200ca139c803284e5eae430e03284e0430430e06184e7a1006509c29e080328429cb8b90c380ca10a7757a4019427390064762731006509c287114200ca13850c100c13850b1006509c2879040194293850c40d200ca139c8038a6509ce449a03284e7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 2198 44 0 0x7680cc0dfc1056e01d82d834e0ec4ac1ab83b04605602c08c058cb01a3803b01608c1d80b066209b406605089b00073066018b8730660460cc44da00e60360660e602c08c02c22c058731c630c058e301cc058330e6006608c05823016806616c1980b03b00c5c1980001cc02303304602c08c1980104600330b604602c08c13617785b0bdc32f408c198230c3c6581188b0b683b4066003b0460ec30704605680b0760b7c1183b00b09bc1183304632c03b05b067c1d88582301616c076007301980b02301616c210330160b606603980cc1180b04602c809b4001cc1180b0b630d003982306609b0b5c2da008c058230660460660230b605be0460001d81180b0460ec08c49906622c1d88b00ec1988b06622c0199222c19802cf0f3003b00cc20c2d89303fe16c0ec4585b0760cc4585b06611616c0ec033126400ec1985b02cf03305b10b03fe16c0761cc01d88198002d8330460ac1638730b632c1582305608c2971c606601182b008c0ac1182d81180cc1180cc04616c0460ed002305608c15802b701e610560f616c1183b19616c1d82b0230560157829f0230a1c158230561378231e60460b608c32c158c305608c158c30461cc083b1e600e60cc0ac1983cc1d81b07605602c0cc058118330cb0560cc046a8c408c0e6008c19871801180b0e608c6180b04605b004605608c2d80008c15a01185b04001581181580b0560230668230568118000415819805632c00ac0585b016046066001182b00230160ec1180b0460ec05905608c1d8e30230b60ac1180b00cc201585b0000ac2d81580b041180cc008c15808c2d8403304602c16c02319600b608c05b196012f8230b60460160ec123804602c65808fc118016c208c16c0468c305b0462ec008c2d81318604603b00039808c0581180b0b610330164ac0cc00073002301608c0581000b60e302d8718008c718230660231960082300005b011816c08c0730b6117801cc1182d80b02301605b0160001cc06608c0582300cc0760039800b604632c044e08c005b00118330e3046000043e82d81183b0460ec1183b00b416c1d82301608c05a16c0cb0b602c1ed196000b602301608c0b60008c05819601600000000e608c05811806602c000e604602c11806603b0000e608c01604601980b00039823032c04602c1180b012602c4980b032c02c00000398186000007304606582301608c0582301608c0588b01622c0589301624c05865800730186073030c01cc008c0582301602301622c0588b016065805800000073030c000e6004602c1180b01180b11602c4580b032c02c000000e60005804603d806600f60ec001ec11802c08c058cb03b042e08c00b60ec02300b0460cc08c0cc01023000039816e02d41cc05a0cc06c0585b21616c0ec0cc05807305b06630c1e706630c02c2d8330b608c38c1180b04602c4580b11602c32c00007302319601f704602d8008c058618230000b607bc05803d80582301608c0583da16c04658002d80ec0583b005b0160e626c1df03619603985b0cb06185b1860161c60b630c0e602c076085b006603602c073019806588b01622c05865801cc0618007312641988b01622c03b01622c0588b00cc0581960161060cc49801d83301603301616c0585b0160cc0585b0001611616c1bf0660b7808e02c1180b11685b0160cd0160db85b01687180b063c71807e5002301608c0583d85b046069c2d833e02c08c0580206180b0460065c05fc0c30163cc001b805e06180b4198e3009c058d306640582301622c0b3803e0cc02780460cc7180010230000e6023066823066801180b04600661076003301606602c2d80b023238c11a38c04602c1180b04580b11602c22c32c1580278e341980b0b600b023) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := rdLv WT 10 64 0x50803284e0771400c13284e721610194273d006509c19dc803155509ce47f203284e7200ca1383abc0803284e0eb0400553284e78100154ca13a2003284e122f0200ca13b114800ca139e90200ca13a0803285a73c0803285a7410065088db4080328446dc8032840f5a040194207af4200ca13810c4080509c085c803284e206e3ac803284e7200ca10bb739006509a6b810c1006509c97de119006509ce413e0509c085c80328438dce4030c2709172018613b0f420186139c80182c309ce4030c271137201861386db90120186139c806127309ce4030c272057201861382bb90a08186139c80604d309cf02018273100c13810b100c309c63dc806184115ce4030c2714d720303b0c27380ca13b1e7800ca13bce4019427021f4104f80ca13bd04030c2779c065082ebb0f0019420bae720186105d7390ca1383bb1006509c1ddc80dcca139880dc06509ce40049509cc400493284e7200c2ac4e681006509dc8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 2619 115 0 0x1cc05807309b40d88e3001d819871802301d80b023066046019803138118003b02303b004601638600730cb40e604607606670c39823033039811807306602301604602c1180ec1985b1001066000039801180b04602c11602c45808c70c0007301b1dfc38c16d808c32c04602c718398231c602c2d8438c8158e30160b602c1dbc118b2e38b8dce0cc0582319604622c1cdc198230660cb066004602c118066058f076001980b0b602c0231d9c7182319604632c5871c3c6df033011adb057f0230e60230e6008ce182319602c01cc11805a0cc5770e637b8cb02301670c6581188b4398330cb38632c08d20cd01670c058730d8e056f38686be80e6865a02c7071b5c07301180b04632c71a04632c2b38731961bbc3986bf029f9b3136074e0e608c1cc08c0e608c198718330009b222d011839802301616c6197b07314dc121c1182b0160e604622c3997b02303980118cb04632c002000000000016c0890080297811801cc118c304601cc2801180b04602c04602c4580b11602c052719630c02c01cf8730cdc0581180b000000c30160224004632c0147c08c3981197b11fc11807300b0e604622c08c1d8231b1c5174659d30330118e30844770118cb0118730008c65808c07303304f7046066011819808c2d8420cc1182d82b02318602c11816c01180b0e606600013bc08c23782b02301616c04609ce0ec19811819823011bc1982303305601604602c0660046066137c058000ec008c0582306602301616c208c00ec0583b04602c08c38c08c38c008c15823216c1185b02318608c058023006604616c000ec046403b06602c08c16c0583b222c1d801180b0b602c1183b015fc046b6c08c07b008ce19081180b196104609b02b04602c16c08c0bbe0762bb80cc00760f60df83b0233860ec08d0160ec82307601627b82306608c65881d87980ec0582d80ec0460ec1183b04602c1180b175c5b7504602c118cb38602c15bc5670a2e70c06ae426c2c7386a16c0585b19680b07b06dd09802307608c0ec004606608c6588046000ec1180b0b60460ec0173c0235e6046000f604601683b140236e608c26c0ac1180b05b00230160abe023002c08c005802301608c00b0b600b19602301608c005881183b00118b5e26c0119cb0231e608c1589119c1189b0233968230b604632c11802c3d811a2b004601604602c1d900aae023002c658058f3000ac08c001601183b004606608c01d823076004602c046d8c07605608c0582d950160ec054f143c507000ac005808c05a04600b1960161e60056002c02300b004602c1d808dbd808cdd81182b04641d8119bb0b604602c4b70233f60460ed01680ec08c05a0460058a8e27f833001616c00b196040ac798056000b04602c32c89ee2a5408c2d8118f311104689b0abc119422f822381cb832f13608c26ba1ec61811a8658231960f632c1ec6587b1961ec08c6580460cd01411a08ae0cc11803304cf04632c21f0460cc6583de0cc4af023196090230cb0663cc04616c80cc26f04619608d18601182b01180e3c002b02305600460ac1182b04605b02300582305602c4d80b0762802c08c02bf02b00b04640583b202c05b0058cb00b046002c08c00583d80b41ed002b01608c00d7801608c421ec02c1d90160c300b0f300ac058002301608c0581180b002301630c00581180b04602c118000b02303b007300ec40660b60660b606603981981cc0cc39847754613608bea8c4d840400e60ac0586be03980b02300b44570330460ec87300ec08c0ec444d9546136000f604603571360ec05811805855e08c4d82319602c4d81180b05b0160760661cc0407066001cc008c406601cc1982d819808cd98088e046070e0e60109c3ff04632c0580398230b608c2d81187301180583b02023366006fe26c08c26c10dc1d820b87de203af02301632c078e08c007b01180b0b60009b204600000000e607604601982340007301d82300cc0760660000e602301604600c5c0cc00203807310118e30468004d902300000040073008c0660439833007341180b04602c118e30468009b4001cc2d80b0b630c71800398082340026c8118037700000040730004638c1183300466cc119b301185b03af04604d8808c36f000e616c1185b02318608c001cc0411a00136408c01b3800000000e5c870e1cc2da0cc08c7186be08c65823) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := rdLv WT 10 64 0x80328409c52b8e9200ca10277a100650a409e20401942902782018614813b900654813f9c80328409c39b831200ca1027706240194290278200c0e4409d880303914813b900654813f1c8060813841620030994204ee42be0328409dc8030351204cb9006502d40997200ca1224bbd08032840ac4cc10065179121e8401945e4488200ca1204c8758a40065090266080329cc890e40194243077200caafe243d08061848133102018240997201824099042e4030d5f448739e032848c3c0e780ca121ce7900c3090f4200ca3762444080328dd89104030c6ec487200ca12217bc1d200ca121e0e900651bb1220803284886ee47f606184872018f0448620056a84e620056994273900624227300ca13848e1c803e66509ce40181a89cc40181a89d87200ca05ae6200ca102d739006502d761c80328dbbb0e40194271a3c45006509d87a1006509d88200ca13827bd0803284e09f0401942b39e8401942b3a0803284275a840194213ae401942076d4200ca103b7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 2214 247 0 0xd839a06d07301b00e606c19806c0981181304602608c3981b04607df001b04606c1180d82302608c0988b06604c118130460cc1181d80019800e606c0e606c49a16c94f24dd02306608c9271a604622d0b60ed019892f0103b0460ec91f04620ac1d808c1d82b0260460cc118d300ec10b07642c1d82321608c19884241c09b23dc003981b07304606c03981d801cc06604c08c0982303308b006607301982305606c06608c09823026404da00a0003981b06682306609b23bd0b609306608b00ec04c19813006604c1180126019800008b000263cc4585b03b40198932007604c1180662160cc10b01d8066006c1980d82306601b000008c03b00000231e60047380008c69800008c0002005606c09808c0ac0002300d808c06c4581b008c0002b001b05602301981303312608c19889f006006600c08c019809beb11603b0330230030330060660c5c3980ec03304600604603608c01811801981180301604602c1191ae00602c71803066118e26c8bf04600608c0580d83300604600c11801823001cc1180b04630d03983307340187182301622c0581b422dc05a00d09808c658457801183301b066001187300046032c0e6114e08c06608c00c019800008c066004602c06c19800008c07608c05916e08c05a00602c0182342601606608d005813604618600461368231360046089709b04644382589b002335608c4d8046066023006600466ac1183302300581980231066008c05808c05801183b053005811805865802c08c05800023005803036001801985b000c11810018158030160060b6012c000c08c044b80182b01180304600300e605300307600c11800186580300808c018008c0182300600230061361cc2d8c3221d02306608c0185b1860ed00cc1180182300581180b0060460cc32c000ec1860ec1180b04603b00300cc01819800304600611601980301180180b02300182300301980000601cc2582300608c0182318600c0e608c0cc2d8c30360030033003046036000c11801845806604600c0581180304600608c02c1180b04602c12c11833032c19803033036000ec1180b04606180ec000004606580008c03b00230658000004606580b03980118e304674c0026c811800000001cc00118e304602c0118e304674c04616c19fc1181360cee023000000e6004638c11a0013619fc08c00000000e601181d80d83300e606601180cc3d787301d802301608c19811819808c2d833381180007604602c1183b023126209c1988b07622c03b06622c1988b0066433388b066123c4d833113c49800760198020f1060761160ec19845833024c01d8198106126413801d8330b6107e0837019905e1060cc39833207c1cc3bb80760cc13601981da197d10661cc42f0330e600760198010383983303ae1cc1d90e60cc1cc1985b029e07603980cc39800ec03300e600cc1180b0230160066001cc01d80cc0e608c40f801d9080cc029e0e60cc39803b000e600760ac2d84062e066007304dc05a0a787306602c1cc07603307183980d839803b00cc0731f5c26d4398118e3032b808d09801180b0730023205608c0582d80b1c608c75f193c7ef1f3c058330e60cc1d3c4d8c8e0731c60003983301604602c136445a0e3007304602c2d8c31f1c058331c601368731f1c0d8e3001cc6cf0e34000c7e00000000002d8e30e607187321c68731d1c0718c6e00e630c7180e606c3eb8e30e60032c058030c05819601601cc718730bdc32c3980b000000430c81c61cc87180b1e9c73f01c63178731c6401cc38d01b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := rdLv WT 10 64 0x40304805e0fdc8060900ff8e40194805e0ff9003284807e17dc81940c1201fb900c14900fdc81940654900fe080306a14900fe080303914900fe08032a4807fc8200ca149112e0803294e8a4882018241ff6200ca14907fe0807e665090e40194270a873124030486312401942922284010d3284884aa40194243900c21a243100434ca123d040194242e77200ca15534390065090b6dc803284de50e4030485d2c4019426e287200ca106b462284019420d688201820d686200ca106b472080328520d6888364019424390065090855c80303510276200c0d4409f0e40194205a09de80328409f0e401942b0277a100650ac09e08032841c5a84019420e2e40194204e1d5c800aa650813bd200328409dc803285a04ee40194216ac40194217609dc80328438c13b900c30813e1e84030c204ee4030c204e15dc80604d30813bc08060813b100c1027042c4030c09c34b100c304504ec4030c208a09dc0650813e3cf00194204fe7201861027f3c080328409f904030c204fc7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 2489 303 0 0x3d976e05b02b05b04608608c8585b01604605b1860b604601ec0cc05b02b02608c2d8231a616c098bb705b2dbc92b01fc12c0cc6d81b2a9c01703b04608608c16c0581180b2165b780b0230160460cc34c0983325bf85d782180301b0060b60cc06c198016c0ac21803010c0182342185b08608c07b0b64ac1185b046216c058170e16c1185b04602c118c30b602c0ac16c12c6985b02608c098230b608c0cc05b02b16de5c385b04608608c16d016808cb770164acb6f242c07704602c1180b2d7cb3f0331e60cca9f003c6983302608c0982306608c0ed4b7701608c2181982340984304604c21813066811843204c0002301601ec12cb5f00000460618169e000b47004676c208c00c08c01833208ca980000208c019802301988118096001183301b066000230c30e6023018602306980000011869804601ec12cb3f000000001bc82300304600c08c018232cbc098c3006008c018230000b1f003056006823006008c618030019c11833401190260cc234c0231b6069858783304600cc04d160e00000034c0983302602f8c34098030e6107600cc1180181180d82300604600c1180182301301604602c02301b0008c1580d83300011830c02301607602c0d800604602b80182301b0000c81580300d301b04600608c1580d83300604600c11801823069809e08c058230160000118066000008c0c300118d3002bdc0040230330008c1980d81300011861833008c06602cad706612c04704604c08c09a16c099159e80181304600ca8f03604c61807e28023204d07b0b608c5538a9f42d80988982a5c2a1c0d302616c0d302608c0004000dc02f0034c61813419802703604c08c8130230260cc6d82302608c00f8330030360060cc11803008c2d803008011803002318600c0e6441d803304600608c04c018118030460060460ac0d805833011833016093002302608c04c19813006604c11809af04982300cc000045800137d611608c0cc04601984983309306604604c08c09823003304980ec39800ec1181b06604600cc118130230260066062e07303301b01d80cc00d833036002303301b066147e26ca1703981b0001cc1981302302609b08b026806c01cc618f8e01cc1183303603980d893293c398e300eb0a3701180da00236283c1181b00e606c4b387302340d8930e606c3ac0d823003608c80fbe06c3981b18681b1d600d82303608c06d1d6517801b281c3981b21cc0d823000d8e3008c06c08c01b1c6002302606c008c06c22c06c81581b00118330230d30460cc00013fe08c00660230330230d359600460cc11813596011acb09f702325dd03994144e0011a13008d6184f781184cb839800230660360cc1cc0023022c04601cc118c32f600400000279c04d3808c263c3992ae0000000118c304ef8046066001183301b02600011833004606601180d800460ac06c198008c22c0983b001183b002303b004606608c01d81181d80460ec08c1d88230760004634c00ec04607601183b00004634d65827dc046b2c12de426c046b2d400023426004602b008c04eb8015804602c008c05634c0ac08c005600118158008c05601180ac004634c09cf000ac008c05802080000084cf808c261c4d929e02000000466ac000002300cc000002335600118d30040000040004613d8000001181e608c03b01608c1e600463cc00020011857600232405879805822600000000460ac0460ac008c4bf89471e6056001191302b008c1d901580231a6056004602c01181d87300cc073008c406601cc1981b07302305606c0e606602355604cf808c1581189370e6411800398230264bb81cc008c1d81011aab004d925e04613601189b046096f1360ec00118d302626c008c987066a06c1981181b25dc118d30460ed0330360207609583b25625bc1d82301581182b1a604c19811803b04632c1d823) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := rdLv WT 10 64 0x5864019420da88200ca106d42ed8202f499420da88200ca106d14ee58c8032841b51040181a89012dc8032856404b8a4006509012e0803285a404b8200ca12270bd080618480971020182404b720182404b042e4030c244d57800ca12025fa08061848097e820142404b1dae4018480964cdc80328489bee03284809617dc80509012ccab9006120259db7062401942404b8200c0e448096e403048096105c8032854950e40194244d37200ca106f097c8200ca1483784b8200ca104b136e4019cd890c401942aae87252032848c3c09480ca121c94900c3090e4019421f6872524019421f68825240194292208032840ad894900650815b90065087da025c40803284817304030c240b97200ca40b905ee40195240b97200ca106f172e4019424429782a4019424390065085c92f7200ca10b90a6e4019420da12dc8032840b500fe08032856403f820182403fc3d08060900fdc8060900fc2bb900c09a2403f720182406907ee4030411500fdc80608ba83f620182403ff3900650900fce9c100724ca1201fc08120182403f7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 1912 376 0 0x4b04600c3985b18605387346582319608c0580182319616c32c1181da03307303300b030bc0cc05b42582300302300630c04601984980cc0981982300304602600c08c001984b06606c0588b03602c06c1180b036196e02c11995e0cc0d82301622c0d80b311c3981b01606c0580d81181b0cb04600d8cb00004600640ac0d811801b04602ccb704602c08c01805819902653811861808c32c04612c04632c0118c304602c046321c018cb0011987e13632c12c0580cc08c0cc08c0cc001180330460cc08c01606608c61808c30c0580023016023002c08c058008c05800460c300b023002b0194e01600c39a08c0182300b04602c0189b0060cc04606604606608c00c0006608c19801180e603302606608c00c11809803023006612c1981182b0060ac0760e601982300300d80304600c08c0182300300b02303602c1180d82301603b006c0cc06c01833036000cc06c3981b06603600c08c06c08c0cc08c0d8000cc06c008c1cc03604c0cc0d8018330130060cc0d803301b046003602cc9f0460060330230330930198130331260060076000cc45833008c0ec08c0ec0011803b0460ec08c19823002c18602c008c06c008c01b0000ac08c0ac002300cc0001180180581581b023000d839823405893323c986e08c058db0cb0ab0cb08398230cb1861cc30c3980b04601b00b1f7c0d81cc118018011803046000602c0180b00602300304600608c03300000011606180b03b00603300304600604603608c0181180304600608c00c1cc1986183301608c1982301980b01b000c06606c00c0cc11801806c00180b000c30c00c0cc1180018118321c18fe00c11800c058030cb00604632c018023006004600c0cb0061011800c1580198de08c00c0cb00600118cb0660e6a80181b0003983300604600c08d08b00682300300e608c0582318680b00607301b0061ccc4f03630c3980183303600c6d81b003046065808c06c000c05803016065808c00c1181b600c08c01800000fbe06180b003001b00000c39880d800c06c6183303602c4581b01603608c0581b187e0cd0360cb06604606c018230060460ed03303603b00b03b25632c0ec6181d86583b01608c00c1181d82b04602c08c058cb0060cc0460cc00b02307608c0583b06606c03b073000cc6180b001d806606cc370198001b0460cc0361961561961cd006c1cc00c08c00b1f7c3981b0e601b000c07300600d8000608c398031860006c00c1181b000622c003046001801982300608c00602c00c03b006c02c39806cc2f06606c1180d81d80360161cc03661783300d82301b00ec2583301b02301b00b100cc16c06660f823027caef06604c11813182e08c0581181304602c09823026023008608c1ec04604b801833056b823006043046410c02301682d843004634c09803023021808c10c00230b610c83d802318610c023023c69843002cbc159e0011801601180b0b2705638004600b416c05802300b0d300b0046016002300582301642d80b001180b02306600b1a602c02afc01180b0046016011802c10462401604630c02c00460cc05855b85b0004634c05802301604602c008c90058011802c0118c30160232c5c05822600b1a602c00000023177e0acb8f000008c0c3000055780011821802308602307b0b0f01187b04600607b0861ec2180008c6981300605eb8230130465e781304604c20868230421808c10c004630c21808c16c69843002300306608c0b608c) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := rdLv WT 10 64 0x8032841bd41f2080328548d0f00194292037c100c30a480df00c40650901bdc1880ca14901be080303914901be08032a480dfc8200ca148378a78200ca27a2439006513d149104030c242797200ca1227fbc0fe80ca121c87f40c3090e40194236287201871c486200e3994247208038e650a488800ca1204db900c309026dc8032a48136e4019420fe26dc8032848992e40181a89014dc8032840b5014e0803285a4053824030194243c080609014dc80609008429b900cbe66121c8050903b429b90061209985372617019424390ca120178210a704030c2402f0a704030c292029c1006072240537200c0e452405382018240410a6e40061328480a7040194242ef720073994240538202f3994243900650aada1cb1900c3090e40194236a872c640194236a882c6032848f3963200ca1491040194236a80a704030e0890c401c13284805f0401c13285244100650836a3110200ca106d44100650836a010c100c30836a1c8032836a3ce2048032836a1c8032841b50106080328484b6e4019420da84b70b0c80328487
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 1675 411 0 0x3602c1181d806608c00c08c06c118030230060006608c01823016727a08c0581188b0b608c059b4e385d04672380b02301678c1180b1b6e6cf81d8e0f011826d010e664f801887303304307300604d9c5e0e67139b2e06624d04624ce1f363c0cc499bfe0cc1181b0661cd0169b0e37bc39986e08cdf7226d04600608c1580d83300604600c118018230064b87304600c118c340e606c13690e68011819823007602301d800011865801d808c076006608c00c08c01982300604600c00cc0581180b0008c09600c12c379c118259bbe1cc14c0230cb09602c09604632c0001008c0cb014c06c158531bae26c298230a608c0cb0a602c0a60118cb226d0e606c0007306600c08c01826c22c80db03982301608c61a02c00000460658008c06df89b36dc008c19600000231db008c0cb01684b01604601641184301604601604610ca9808c6581b5e0118da70e60118cb01186587302302612c0e608c01803982023196026cd9f00b09b0118cb035fc04619626c01183b05307600118658031360023006211026d06478d770e618683981b07304606c0398081181cd004630c0230730008c0e607601981183300300cc0181180304606611600cc0581180302309624c4184b0660260cc45819e08c00c118098030230060cc00c68b81984b0330460639a1e0cc1180b046357d03608c0588b03602cb982333fc80cb00960001aae08c12c1182b0960accff004604b01609608c6580258016425811861801182582319682580118cb00602c0008ccf709b09608c258059a9e14c0460cc118cb023002c2980002333bc0cc298198d30530230160011802c04602c04602c0cb001580b04602c001180b09601183305b0023002d81584b033008c16c1980983305b01180182301300604600c2d81584b03300605600c118018118030360cc1180304600608c01823053005b04612c1180b00660b66a7823202c1180b0460acd2721602c08c0580ecd1f0b60460b60cc04c19802fc09301300608600c198018858198db0330b602c0cc2d802307608c6586a3823005800046337c0ac6581d81a7e08c65904620158004600015808c02c4581b0160000008c016c0cc04602c0cc08c06580180d8230030460ac06c1980302300608c00c118018730c301cc06180b006004600030cb0060011800c1586978030230060008c65a8000e608c0181180304600608c00c1cc1180b04602c0060ac0181184b00608c00060ac00c1cc2d800c03608c0180b00608c00c08c01823006198e1cc1180b04602c000004606580008cd27053347c008c1960000011819640581180582301608d01604601604610c25833016e08ca16c1180304633dc25a208c00c1185b0cb19de08c6582305302608c2982328cb05b014c02ccdf19608c00c1182b02307602c08c05803046335c0cb00b03b085832c0582321608c0581d80b029825814c1cc04b0e666782580d8230160e608c0580014c812c30c2580b0330b60cd05608c6582300608c1582300307300306603600018230e600c03980302bc39998e08c00c1180183300000c01cc1180304600c118c3006073) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := rdLv WT 10 64 0x40304808387a100c12020b900c120208577201813448082e403101a420b100c08a8082c403041150105c806090107ce403048083c72018292020b900c12095b100650a482570403f1328487200ca11ab6200c2420d639a403048639a032848f390309942461e840c265090f42003099424410065090b5dcb290065090e594800c2650910403030890c403030a848720030994247a08184ca1238e40c2650a48720030994242e58201818448082e40194242dd7215f32848c3900612181b10af9942921c857c0c12020b900c1208ab100646e243100c121a9b1017acca121c807be65090e400bf32840adc06509185b2f88c80328487a10039cca12208032848862eb1c8032848758e400e7328488201f498486201f48e73090e400e73284889b148005fa8487810039d424390065090fe1e840194243ef003048196d00194292065c100c30a4819700c406509032dc1880ca149032e0803039149032e080328524427880182406f6800ca12037f2080618480dfc8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 2449 459 0 0x2303b023007604607600677b833004600c023076208c1d808c00ec076f82300604603b008c1d800460ac21909b0046210c08c2c7421801dde773804606c0180046000ac118158231b602300b0008c0056008c2056008c0ac004603dfc00ac04602b046056008c8180b002301600000002303cc11807602c1183cc00000118f3000040232405879800000000000460ac0231ebe3d5c79815800460ec80ac011815f82b002302b0463cc04600b19602c01180583b008c0ac0461361e2e1d8e02300602301d8431360ec0004632c1180301180302056e0ec0df0963afc01d81b01d802e08c2183b04602b02305603b0231960460cc4ec003b41182182310560ec046007608c658231e8e3adc01d83303b1960cc1582305608c076007800046026c12cf47000000abc0f3f000119730f370041180181180306636c1986d8233cbc2d8000008230019808c066000000804601cc12d00000004606180010f1f008c03b000000a9c0000001dbe00000008c6580f17008c03b000000029f04600c1185b0046404000ac1180030023033077b8230019823066023019802308b0066023000eef021a1cc0d8218230a5c198ee7046876f801580182300180118018458015803011801802300608c0003b5c00c1580197304600c0118c3006051e0460cc118031d9e411a0cd400460ac08c15823415a804636c158119030ec705608c75f875b83300564ec0ac6582b01a8e08c1980231867578231860ac8e70460ac14381ae00004622c1981188b06600ac1180005600460198030468430660ac01873080158430198230066200560860ac08c0cc15808c1982b08b00cc0ad04602c0008c00015808c05600460560460015802303600c046001804613f8018000465cc0ac018011800076036008c22c1180ec0d801823000c06d80304600608c03b0000009dc45800601b00301180181b00606c013006001582181d80ac22c1583b01b02b00004708c000ac008c0ac08d2180ac08c02b00000118066000001378008d218118f30008d4580000000001180660000000133800002300ec00000460618004606180046061800000046006604600c19808c0580cc001d1e0004622c2180460039802318610c0e6008c0d8e9f0e87000230030230061cd04606c0581b18608c05839801806608c00308b00302b003011800c11800c01181b000622c0180460018006602301606608ce7f03600c11a0060198018008c00c22c03302b006023003004600c118000060073096008c6180300e608c018e7704600c11a00012611602300608c0182300304600600003cc011604c198004c0180f30b608c00c01181d88b004600c118003308b02603301622c1180b00460843008ce7f006073023073003108602301cc204011845803001cc08c07304606602300330460cc0011845800cc0460660118330000230073004630c2181cc0000230f60967338000008c0cb023006580008c0cb008ce67400c08c0183b00641180301604600cb5f07608c01823000187309600c11801839823006046066006007309600c0cc0189300608c1980312600c058031bee0000118e5f13672780008c0cb0008c0cb006f3801b5e00119cbe06c0582301608c42983b36fc0582301604614c1d823) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := rdLv WT 10 64 0x201829208abab9200ca1491040191b8a487200ca90bb43900650a486ab18dc8032852444080306a1491040181c89187a10060722439006072240977200c08c1c890e4018483b2c400c93090c40181c891e7200c0e4410d0e40181c8a4812314200c0e452441006072292033c408030391491040181c8a488f318c48030391491040185241d9720064985243900324c0e4524410060722923d040181c882ec91040ca03039921c803039149023e080303912039b831200c0e448706240181c8a488200c0e448336e40181c88f4a1c80303914911d608061a48e39006549023f9040181cc91c7200ca0bb247208030391238e401942407dc45080328480fb103c803284872018614901f6081940654901f6080328480fa1ce018900650901f6080328480fa456080306650901f608030391203eb900607229203ec100650901f790401952407de440f200ca14910403c33285244031200ca12053c1006072240a7757a401942922080323b1490e40194244557200ca159010608032840ac20b900f34ca121e80509019c20b9005554240417
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 1286 501 0 0x330460861419808c00cc7f782311273adc0cc3cc223e06632c445c19a08c00c1180304600c08c0181d806608c00c06600c08c0182303308b00198fe704610760cc118066046003304606c1183304680b02311608c0582301608c01a08c0185b484f81982308600c11843401833000c00cc018198003046006116006600c49809801824c0060cc0000306600c82f84d88b00604c40184985de0007600303b0018f300308b00603b033004c00603300624c200c0660439c00608c01845800198026033000008c033000000b9c00000000004002300ec010df00000016f8230330003009b019803136000c0126026003066100060cc00601d800c11801845803003b0098030460ed066a13606c85a24c0182300610c01833427d0030662cc00c2182321682367626c2590b403304600603340dc0183301180198fdf0460760cc0182306608c7983300607680cc007608c00c283b00608c205e05bb80ec7eb823076066d0c1980304624c0188f709b06600c49883b419a24d05704624c82f8000ed003f3c06608c006019803033000608c06600d013001893003019800001833100684d88b00604c480338bc8ef0b5c4981989b09642d003066400c01d80980ec00601d800c79800c1180301d8198026100302b1261006033001823003300980305b04b03303600b6f01d81982303b04607607e380cc4580cc0d83b481b06608c0ec002cf01de0cc00c4980760cc01800cc04c6d93fdc2d80b00608c16c0585b02301600606c0182306600006000398fd73fbc0580ecfbf0469f9e02d41185b01601cc01a02d02602cfd701d81181d82351f8e85b00cc8581ce24c00c4983311604c19803043006042c198131b606616c059f8e06604c0d80b0200e609600d01604601604610c2d80b389c1180307309600c0ec03321670f806624c00c00ec0182300cc8583304600603309600cdf703b00cc49801801d803046066116003302602c0980b046000ac00230000ac04602c7cf8730460ac08c218231967878db00608c158faf004632c3e5c08c01873046465804678380d808c05801801603600460360003e3c02b00301180ac01cc42181cc1d8230660023006011819808c0cc004622c000cc008c01823) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := rdLv WT 10 64 0x2018614905d62003285247a0806185247a200328417648820186105d922080dcca1490e4004950a48720024994292208030ab1490e40ca061a487200ca41356200ca9209abc00650a4811f04030c292047c1006509023ccdc1006508f4a047c100914ca149104018480f21cdc80618480e6e0c480328487200d66c480e6e40188f890c40188f8901cdc8032840b50e401940b501cdc803284829e1ce006509023c39b9006120cc8737200c47c52439006502d921c8032852414f8062032848c383100c13284870620328480cef006203284870624018480f2e0c480618487200ca1590e0c480328564403101942479c1880ca105d43831200ca127b7200ca107b60624019420f6e0c480328480f7040194292134c0310194292033c401880ca149100c4806185244100650ad24403101942923d00c4065082ec9100c40650901cdc189006120ccb831200ca1493dc100650a41edc18900650a41ee08032852407b806203284a450e43285240777201eea852439006b7e2921c8032a484c2e40194240737
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 1616 551 0 0x581180b2e3c1983b04602c1180b4d5d00302300649b839803208c01a04600c92f09b3d1c1d82300608c99fa64e0ed0465cc08c59823489d263ea5ce0ed2f7241e81197304600d21f0460cc44da00398530230a609b093210e036c01cc4da407c0481c8e381cd023413611610d07f046407c803992e713682308614c08c199730232e608c2185b44da405c007300604600c13611600d077046405c01cc00ec12c0ec0cc0d92df003b0660b87005304b07600011b606c073016fe06c1d806c0cc258330e6001d906d81981b20761cc12c00ec198db0837819880381b00257e0669578118b3401a0ec811a53e0ed28f200d287208c498230068879208c49843510f04600681184300cc00606600604606600c05811803046100060cc00c03b00610c07600c0ec801811800608c00c118cb01d80301604600304600603300000c00e612c1180304600c118c300601cc4018033006066000c4580cc0180b02304b00306600300ec003006600c11801260198000000063e22c00c033006066000c1180cc01a4ce02603b00600cc00c11801811803304600c08c01823003046006062e0e608c0582301600606600c0cc001823066497c01a37e02d400c1181d806604601988af8730083b04b01980b02301980b02301624c1980ec033126006007600c11819845800cc7ff81301d803300301980301981b00608c3fdc1987346fc05a0ce03301604600c0d8006019801819823006019800c0661012c0076019812c06608c00181cc298430030cb00607300303300184300610c00c658018198230010c245e100691387309600c218900619600c05924e18780182300301980018026c2582300608c0182318600c0580304d8000608c00c0760018230018231960810c00608c487c01a41e26c2984300608c0182300608c65803016391c21803247c307066226d03981b0001cc1980302300609b08b00682300301cc1180b04630c7c701600304600c1cc12c0191ff0e617f8198000c118018730960060e608c00c06600180e600c0cc08c13680e6228e0cc073210c047dc0730012c00003003984b18600c0398096065810c01843000301600c05819600601cc12cdf700608600c000007df030c0580096000018731006807300671fa17f8730019c7e08c01873477c0181180182300608c13600d1af08eb81983980308612c01a8d3a0ed04607626d04300642d197083b84da0be06c0bdc1cc25803241c019a09b415c0cc00c0cc00c0cc11803033001820330460ac0d80cc1180b04602c4d84b004d84b04612c1180b04630c2580b09609b0025908612c1180307309600cdf7550e60960e600607300608600c6180b482780340fc096aa17b8731c0e02c39803453c3984b00616d0168238730161cc0581b01cc29147044fc1d8081cc07610e603b02306608c0cc24c01980e608c003304600ec033023066421803b02306608c0cc22c01980e608c07601982300301980302300608c0cc22c01980e608c07608c0006608c0d82306608c00c033006066000c11801845806600c05811833) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := rdLv WT 10 64 0x30c2405f6201861202fba51030c2431032b0c2461e840cac3090e40184840ec400953090c40304a9848781032818243900c120cab10328182402172065030c241d58200ca113bc3c08032844edc8032844ec10b900c3089db1002b542921c8015a650a488200c4845243900650d1121c80328688a488200c0d45243900650a48167040194292027c100650a40adc8032852402b8a00ca149019e08032854cd0e40194e44487200ca72229222003285240918a400650a488200ca16a488200ca12049bc08032848127040194292049c100650851a1e0401942146888100650a421608032852052f0200ca14814c100650a48053102014292010c0eb200ca14910401942920d3c100c30a481231420186149104030c292089c100c30a481b70404806185244100c24e6149104030c29202bc10a0818614911020182921c8060a48042e4030c2920c7c100c30a41151040184804ac4030c240257200c292012b900c30a4804b0400c96185244100c309b9a1c806185241d58
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 1889 620 0 0xc158032bfe03b40180001e60760a60ec1580182b0065d7821a00c07985b02980880301360b60a60060ec08b17808600c026c218030b600626c2180309b00a6000608c00c118cb00304605600c05811803000000411800001e6000002301e608c0ec08c2cde0ed64704b03b033000f603b0a6001d805304600b33963f0589c053036029813605303d85309b0000234018000f300001180f30000008c90a61360a602c1d82980b2587c2995f701da02c0000007980b0b60a602c1d829805d3880b01e602d44d82980b0760a602c1180181182982c2eaf780b0b601608c0582300608c658000ac0002c0ac05812c1184209600c1180809601582309608c4884b013604b136212c3d84b13608c15cf07b09b000008c03b000008c0798008c6580002319600011a10c0cc1180a606608c19823106682b001982306608c571c198cb0a603304b51606602b01985306600c08c0582300608c05a05608c0da0ac25803b006612c0cc0d801d80b0b61001980b01b00029812c05804b0162b9e14c25800e616c2581b01606c6184b00581182580ae383b01981185304b06601606c001980b01b01605309b0530160ec14c058440cb01600003cc19602c2d82980b0760a6001630c02c6180b04606580b13687303600398530230a609b08b08686b806c01cca8b89b543c2981182981185304610c4daa2e1cc0d800e600c08c01826c22c01a19e01b00398330acb89b541c003983300604600c13611600d0461cc0d800e608c0582318680b0433c26d0c701b0b681d801982300301980302300616c0cc22c0066403c0983304692780b12603305b046a7f80302300304600c11ab3eac78db53dc3980d87304600607300604600c1b643dc01a17e118745fc0bdc0d80b03601624c0d80b03602c0d801cc11900303304600180cc00182300308b001982301608c0000c1180306600030460003982300608c05813600c11a97e14c08c5983b419a96e0e600c08c01aa4f8331b61cc19a08d2472e604622c2581b02306616c337549d54d7d34704b39bce57257c33f04600608c1981182b00604600c1180186d81181b01604602d497557d53706600c08c01a85b84b046291e0ec06608c1986580300cc0183301183300608c0cc22c006608c05823016a43a21e08c00c08c01aaaea97a8fe882300302300654c51dcf1a1cc12c39811a58e48fc01a3ce07319600cf1808d0ff00604684580342bc096866e08c05823016a37a208c00c08c0185b519c11a46e02c08c4582301608c0582301608c05a04610c118430e614c11853515c1180182300604600d44f01604622c1180b04602c1180352fd43f0230a6a541da96e136a1b811803216a76e04600c1dacac1d9046a5780b0230060cc1d82300608c0189b076a0460ed3af02300642d529c1d8f3016046006046517c0581180b0663cd0660ad3a7023006076066a1e6a7a3a9aba67e26c12c4da0460cc11a8330234afc917803475c136a0fa73e9c7808d09f4ddc12d2d7d5399ce4f253c32f04632c118cb40198230430a07a72e0cc046006608c6582310331e6447c03319601982310660ac08c0560cc0582305608cf5701604602c1da0cc1d82301608c4a3a4a521134f265e01d8f4f02b490160ec85cf805a24fd02b0c9c90160ec9d3938701608c058f3046802b0240583b2280056001605602c1180182307604600b196016046015811800b20095b91cf044dc205cb80764058330f3076d0c11908f076847912f0160cc7982306602d08f03b04600c05a0cc02b01608c00c0ec84b80580304601608c6580ac02c0ac002c08c0185b40ec80b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := rdLv WT 10 64 0x200c0d448e3900650902cf9040194244717200cad238e401942d2390401942053c7200ca12014f208ffc065090e4030c24113e4100c24e612391020182471c8060900878e4030c2418fe4100c30822a3904030c241d5e4100c30905d79040315998487201861221dbc0065082ea3904030c20ba8e410ca1203bf1c80092a1238e4004932848e410061562471c8061900bf8e0328480ce295e003284814ae4030c240a571d240194243900650945b1006120cbb0e9200c2419771d2401acc890e3a48030901e5c74900c3090e3a4065091e71d2032841750e3a4803284850b040184832fc7200ca12142f208061c312188061c31238f8ac8032848701811a8480bee0328480fe17dc06509017d65b80ca1202fad5701942405f25ae94406046a121c901cca1230e40ca606a2461c06509017f0e480e032848720650181a890e48120328487800ca1202fbd20194ca121c8194065690e40ca032840a5c8050906570e4009065503b00ca1201085f7200c241dbc39006046241db7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 2198 725 0 0x76001982300304606600c08c01800cc04c2580b04602c08c0583300060019800608c00606c01823000c1188b001823003300604602c05f7c2984b20535e3ca804b0230960460cc0460cd7d70398330361cc932e1d381b0e7cb982306604617cf0a60961cc439f004b00604600c118018233c612c0581197c701604601604602c118330cb00601981b04606c08c0182300304600c2f7e0ec006608c0582300ec2984b05300604614c1d8235f9c1d8db04602c1180182300608c012c36c892f4e12c4d82472f930e1cba12c1981182eae09600c118096bd781184b29612c65811829800cc02980cc2983304610c198230198118530198118534060661c781583305600604605608cf5f07614c0d83b25fc0582301608c0581180b03683b00604614c1d8232efc0d83b01608c05811814c0ec118018076005a0cc01608c0582300608c658002b000b02b0160053002b00b02b016014c01632c02c08c02b0016bd38330960ec38706608cb982310a60ec29abaf976f0dfc0ecb981180307608c0ec01cc1982300ec00cc07304da101f240ddc00734411821823203e039975f13682981b436f06604606cb98119731368405c0d9c007300604600c11801823202e03982581981b176e0012df03b003007300a60030e600c6580b00060660430bab80061cc258030860064bb86be32c0258122700632c05800c0ec408600c13614c2180308625bc3570298003196006046121f00632c05803011801806c00c1181b000622c0030460018006608c01823016066025819604301b000301600c05819600603981b600c10c01800000fbe06180b0960060cc00601d8032e6e0498066000001a788b000c06600608c0182300301980260030066000c00330262e5e06608c00300d801823036000c458200c001982300608c05819806c00c1181b0006001982300608c05819a0018230003007600c118200608c6580182300060cc00c000ec0182300608c0584301d803046200060019823000603600c19803008c49819807600cc398330db03601cc00c0cd01600608c001d804b00ec1980301980984b003302306602c0000008c6580008c03300119458000000d1c1184b01981b0a600330a606608c218330460330230a632c019811853003001b00000c073006061803003980301b0060cc0b53800c2d88005600c81b0158400c398169f000606c0ac1980d80302d8400ac0184300030430b4b80180e609600181cc0183301b0001adae1cc01810e600c16c0d80180ec2d1e005600183301b00185b0800c03980d80181d85a1c00ac0030660360030b61001807301b000c11800c01181b010460ac0460362cfe004624c0015808c019811803b0033096000cc49823001d8006612c03b019820c19801806600c06c0180cc00185b0b73800c03980d803003600c11804b006606c08c0182300622c1980304600c118330460760006608c0582301606608d0060cc01893012c0cc458203b06622c1980304600c9180cc076001988b0575c20c2580cc05600c1180004b05612c1180304616c2580304b00608c0182316370a612c001cc1184b04602c118c30960730360060cc0860162f00182b16d70061cc018430b600c0d8b5b80303985b0012c00304600c05804b0460000b13853012c3982580e602580e68002582309608c02581184b0462c1e14c12d03307309681cd209600c11802582309608c0182319612c0188b09600c1180304612c118b038530960e604b0e608c2582301608c6184b0160e608c00198046036008c22c00660000118076001180f300b3b80231e6000000004602bfe0ec01980181b0006614c06c010c00c00198003033000601cc04c0188b00305b000301b0061cc200c0660015802602b59dc022c00c2d8) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := rdLv WT 10 64 0x406ec3090c406e650ac872037328410d0e406e6508d4b03732848c3401b80ca121c80dcc08d4243901b8186121c8032846a5880092a12131b9001247fa84872002489113d8800c612448620024a85a439001254219ec400ff328487200248901e58806049121880328433d88030ab1204bb90060462ac487200c2446962003198486200c2ac410d0e4303512017e1c86502d402fc3900606a2402f7200ca05a805ef421942402f09f14219420560bde8432868890f43284805f87200ca1201784f8200ca102b05ef481942402f7a400650900be08032840a417bc08032840a417c100650c3121e04019430c488a10ca1201782188100a1201782181d6401942402f8200ca176805ee40194241a705f046184805f87a118612017bd0806184805f0404806184805f0428206184805f1020182402f720182402f042e4030c2402f3ab04030c235a873a2032848c3c0e880ca121ce8900c3090e4031e4890c40194211387a100650844bc0803284225c80328422410b904f80ca108972018610896
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 2600 771 0 0x351e000080208c009b0536bdc01adf00358e000041704636c44da07303600398530230a609b0932036c0081e8730760e600a6204614c0230800530118498230a6046053073008c36c075881180006d9011825823036c2981185303624c3980d84b03602301b04606c298206c3981b103d000d47806d80760036c003ac080e1cc0460ec02306636c400cc7580d85bbc12c008c19804604b008c6a9c25806a1c08c01a44e1cc4c9c29804619612c008c3ff066101181b0118414c04603634fe004624c29808c2990e605300461fb80ec0823076000100118cb0a604608530460360ac01921f1360a698f8230a6008c658530008c3ef04b03608c0cb01180d80b011803602c0cb011825823036c0581180b0000007df030c058699c01f380699c04604582341cd77700d338023173208d2b8023045808da4f21cd307001ef800046004d8000011809b00000000000104600bcb89b4c5c00691c00001a27001eb8220462f1e0e6008c15ddd4c1c1cc04604580230730079e8000001008c0bc38734bfc00000001e7808c32c01833004606604606600118458330687c11800cc04603300008c009b00000230136000000000000400118176f13697b8002317300001a17001e38000001008c0bb38734bbc000000011818604600301df802300182300308b00304683980301180030118400c08c00633ee01180308b0060230064398030076e00023006004d8000046026c000000000008d00600baf89b4b9c0067bc0000001d780461001808c04800c11801845801808c1cc04600c0ec0004d81d803304180cc49807600cc073019804d83b03301d80cc0830198930460ccc3f80300cc01811819801861bc4183308b0260660e607601980181980303330ce1cc335ec9fb3ae0cc398db0e68db334e0ab64dc10e606c1cc6d801cc6d8ccf992f013687301b641cc0ec0cc36c0cc6d803980ec00cd927006617c1187300608c0180e6ccbb2ae36c156c8f81b021cc0d83982300304636c3980302300b00300d8c30161cc3ac0d8730160cca530e618ff4a626c0998f132ce0073033653d29b1ee12d565c11803615c118398c77a4b14612c03982300304678c3980302300608c00c09630c05873011873016b1ce16d95f0230e608c018230cb0460ca3a31be89b04600608c198118330009b08b0068258007304602c118c3421cd8d705600c118030230061cd04632d94f633d06614c01a811843613c118073066c63823003308e08c62fc1d83301b04603302300cd8b701608c05811826c0cc03d83b0189f0026c0007608c03b5298c7f89b4a6136041ec4312e009b07682b63dd8cf4a614c2daa83803307e08c4d90b6a0460ac1180309b00660dc1182b0660ad4c703b00660bc11815819889b4056026c258141ec289b01184d8230c3b84d82329626d88f0230c1387b13602309b06682b01a9e033046086033621c08c066c0f8cb066023019a02b2081982306608c9d81982300608c058230b68158234a26c0583b1400ac058230030460ec08c01600c1180582319600ac02c0ac00580303600180198230060198100181580182d8018198230010c0c3b80182b00604600c2180180e600608c00c076000608c658018230204300182b0030460ac10c0182300608c058430061360000011890c0004601d8004632c000004603cc118730076001cc00ec0585b0840cc16c06602c16c0cc0730661cc87180b30ae026d83f001cc2d80b0b630c71807300b1c60cc7183320730c278cb04d80b182719626c001cc065807302320303e0ec0660461cc8076000cc0582d80b0e60ec7183b00b01980b06602c1c6001d80b0b602c08c4d83b426c80b0764058440cb01600003cc19602c2d80b0b602c1d80b0b6001630c02c6180b04606580b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := rdLv WT 10 64 0x892c0c3090e40188f891e7200ca05a8f3900c123c4adc8032b48f39006508d5f9c8035c55090e40194244d772194241d3c390e49942461c40900606a243881200ca05a87a10e4994243881200cab21c40900650815b900a12076e1e84028481dae4024350903b5c984c0a12076b900240ed322c401921a848710240195a43881200ca10297201df994243931080ca121c8030904cf0f4200c241337200c2413312ee4018118904cdc80618483a6e401c9618487200c2419162008798486201843cc243900c12076b4040900c121c40900c12010b90065087be1e84019421eef0200ca10f77200ca10f7042e413e032843ddc8061843dd80606a20ba860181a882ea30e03294c89187005532841750e06184175187801820ba86200c240dd6218480ee1e588c30901dd88650821a03bb90ca153b40777219424077616e432840b501ddc8650901dc39b90ca1203b897721811a8480eee4018480ee1e5c80618480eef006e65090c406e637ea121c80dcc240796
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 2868 866 0 0x8c7982980ec0183b0060ec00c11853046214c0588298230a608c0182319602980d80007b0a613606600060136012c0018024c04c01819800182306600c1cc2580cc0006039801823003009b009600c00118f170258031c5f136713c11800c65800c1cc01180304023001811803046809600c0011801823010030073009600c0000046000c0004600c22c001982b006023007606602c06608c00c118058030230006602c08c006066011803003300608c19800600660018230660018158037e600601988b0400c4582006011800c1988b00604c6e5c018930330030331000303301b8f073012c00305600c08c00c1cc00c0d8000c81cc12c0181cd004b705c0031960dfb800630c003007340181b00318600c0583982300066001808c00c22c03302b00602300030118018011801cc25808c4018073000461003004600c22c002b006023015808c0e038003004608b00601180056011815800c0011879804601d8004603cc02008c7980000000230006023000604600300de3804600c22c000ac01808c05604b00608c00301180180ddb80460030230018234012c11803004632c00c45803006ebc02300300118c300602c1cc02306606c00c08c1980230b60cc0373e0118019808c05819804600606c19804616c1d80303302300601d8004603b006000cc003046000c0398098031160060b6000c08c0060cc000c00e612c2d803026200c039800183300158003023002b006022c00c16c00180cc01873080181180015802602b6f9c022c00c2d800304b03303602f5c07608c00c1180180b02301632c01833023001d80b02301600608c00c1180182301608c0582581982306608c018231960cc018330001d82301608c5e780ec00008d0060000f300001180f30000004600608c00180b00602c9bbf1ba704600c11a00c01e600c08c00c11800079803004602c11805e3805a00c07980b000602c0180b000602c0180b0030118030b6002319600c04602c00c0580230060002301600011879804601d800004603cc0200008c6580000464ec003536002582300602304040189b023003040118dc380304600c1360cc118066023106604600cc0118dbf83304620cc008c0060460660230060cc0030033003046000c2d8420cc0182d82b0030160b600302300183300000c03984b0b600c2d8018c300607302580183304600c004601b8700301cc0182300608c2d8030b600630c0180b006008c1981b7f0460330023006046006605608c058230a6008c00c04600c1980180b006001d81180b011801823000602c0180b08819600c000079832c018230030160ec14c00580318601630c01823032c0581d82300cc0ec023000760000024c11bf30000044f12600460d57833012600600ec08c006624c1989302301d80eb20198eb40cc0230330460331d60cc006d9c11801982316ef066008c1982303302303304603b02306a3c1d80230060460076001183302b0460ec10000465e9c4da67e0006c3da870daf80046a6c000004470000802008cbcf82b4cdc10000021f80000000000008c04d8004600cc000000000001b470000021b80008c6cfc01d8020460cc00460660230930460076023000ec198011819808c24c118007600230660208c00cc0366e08c19811833011849800cc04600ec3980ec1cc1982300ec00cc10bc01cc003b0198451c3981d81183304606612600cc39811800ec0460cc023033011849823003b0008230660460cc6cbc008c49800330118066000008c019808c0660008c0cc1581b006000000008d066046003b004603b0000118cb01d81580300401b1f000361e00118730966bfc39800006b3c000213823076101181b01186a7c14c046036360e004624c29808c2990e6053004620f86d80001180136001180db0046026c0000023) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := rdLv WT 10 64 0x40184115044dc8024e61045439006104542057200269841150f02018208a872018208a8042eb04806184875824030c208a88201861206fb900c30822a06fc106b8186121c835c0c30822a2080c02c3090e4c1e06184872018623a8620186111d43900c356943100c30949a1c8033af12188033af12934392008186121c8078e65090e4031e5890c4030c2692c03e665091e70181a891e60181a8918f380ca05a8c79c0651b7463ce0328481678f4100606a2479c8032840afce584065091e7018aaa848f3802a9942479e0032902dfcf00195a479e003285a47a2003284217cf001942053e7200ca1029f3c00a12010f9c065091e206e4019424201701942425ff3900650871a3d0401942442d7030c2463ce0182c3091e7030c24113f3901030c2479c80604d3091e880182479a0403048f3900c12010f9c8061841151e82018f8cc243900c3090b45c807dac3090e401956479c803284a2fcf0496032848720142446b6200c244916
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 2647 910 0 0x11aeb09b004609b00602c0180b053026c001184d805a0ec00460aca04602c1d8011802c798046015808c01600602c14c058031e60016004600b0230330118076006076046076002303b0460140ed011805bb7eecf833000581181efe0560160a63aee0ec0163cc002c1180589cf05600b090461e60112723c04626c00231e608c0582371fc0180b01180b761c12d37709b04004d7001180b419808c198008c1982980cc0133c008c05810463cc058011805814c00c1d80463cc000c14c0118cb0060118030004600604626c08c01802319600c0131c11805823016008c02c4d82300608c0582307680b03b41980b41980b06600ec058be701d82300304600b02301632c0ec08c0ec0182302b04602c08c1eee0160cc1d938e08c02c1180014c1d82301608c798530160ec05a0ec058258230a608c0182319608530160360ac1182b04614d44703b3d9c2982301608c0165ef85326dc4bf04601608c02cf6f0760160ec0d85326fc0000023066046065833023001d8008c0760000046065853023014c06c158530568230a60008c658000008c0cb005500230658000001181960118cb018af5edd5df4dbc0023032c0230760a60ec0023032c0023019601180b02b0000008c0cb0008c03b0023065800000460658008c0cc11800ec008d0160ec0008c65801d82301d8023003002300608c003006600c0460061e6093046019800045813066000980f30b6011806608c00c04600c08c01823000cc24c098330000004632c19803033036000ec01180ec0230cb0060ac08c000e9b800ac01808c05600000208c00f3008c03b00023196000002301e6000001181960011807600460cb0000008c0cb02300608c0e7b800302300608c01d800604603b00664e7b803001d83300600cc12c198030430060cc00c19935e048f10604b0000612613612600300660018749c033003747c24c0330060cc16e70006033001880cc0001800330060083984b0030660000306600c09300304d804b0006009301302580018039812c06c000302300602c06c018019839de046003b04603b00230001880003300061cc00c00230031cdf07600cc012c0118733c00180e608c04b00604604b0e60230398e0060e600c08c01808d012c0e5f8730030460ac01811803046243847f0e608c0960230396e0030b600304600c1cc1185b004b003002304b01181caf001873001804623f8cb004b003008c0580180729c02300604600c1cc02580300000023b811803008c29809600461cc10c727c0180330230660400605600182d800c0e4b802311bc06603600c00011803003b0460400302301b011801802300608c018046000ec00c1980d8030046006116006004600306600601d80308603b0461006727c000760030460031e600060662023007608c07602982307608c14c08c01813608c0182300613683b00070cc00c0ac000c08c05800c0ec00c14c4d808c00305600626c08c018023119c798000181180b0030a608c01b9ae04600c1180580313600c1180b393e212c00184b006a26c01944d84b26ae26c723d081184b194e011933e045f0f64ec00632c5d5ce3384b390e1c7f00602319626c08c65804b04600608c01c5f00626c08c0181011801826c0118cb00258030004600c198011819822ba011803011853011805306600104600c04600c4da04600c1180304602c08c058046001805800c3cc00301600c058018808c01808c658030230003016008c018008c058003016202300601180b023006023016014c006008c65801802300182300304600608c0582301609606608c6583b00608c1d8230060660001ec07609600060e600c1cc12c01873400603600307302580018039812c06c000187300602c06c000a612c32c01c670a604b007304b01cc0002300000000e600000023012c02180d8030000000073000c03600608c0182300303600c0d8026) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := rdLv WT 10 64 0x8061846cd0e4604d309187a118134c243d080604d309104004d309036dc80900134c24390a08026984872018612219b96720186121cb3900c09a612208009a61202bb900c30905ade04030480eae400556090d02002ab048780182409168100c1230f4801824352040304878018240db6801849c4868100c1202bbc080604d121e040304816ee40305a43408060b4878100c1085620182052b020182052c403048052c40304804387a100c12010b918240210aec40304804215dc8c09a240216201813448042e403048206c3ac806090c403042ed0c403042ed0085c80639512010b900c120d3b5080618480d304018480d236dc80900612034b90061203485772141018480d2f02018240697201824069042e06194d890c3640c3090c36480618487201862a624391fe8186121c80618478d88009a6120c7b9017fd86121c98440c3090e4030c24445720304b0c243900facc2405772018615136201861045462284030c208a88
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 3617 960 0 0x1181d84023053076021e7008c1582980ec0008c6590016fc002300183b0018003b04600c1180ec0060008c00030008c14c118006418e008c00ddd709b0460030118b6e00c0a602301705f82300606c0182301602300b0416e0118002b04602c04602c11802c11802c0023014c09000460298230242982309b04614c00b5e046006016208c1d8008c00003b04603b01180301180301180b003046400c0118cb005600c046006008c0180004632c01882bc046003056200c08c01802319600c008c5a700180b04602c1180302301705381180304602c14c04602c12df4f0660005601605602c14c04600b103005704f83302b01d8180e059f05602c1180182303b05608c0581180b19605604605600581180b00859c12c023401e12c3f3e008c5972b609608c658258011bab04612c011a13612c046865d0bfa10f855c25a19704632c1989d95b0960008c2582306608c6d84b04640c19823737c258336d9c1181148f0331dcf004612c1183304630c258231860cc09ff0460cc118b1e087812c11810af809602313b04b0000460cc801c25823136096a43bfce0fcb800587040001189b04b52fc0000015fc02341620080008c10060cc08c0103f80304626c258fe380577004632c00d058018232006046003426c01808cfa38031960064ed0593b0060464fa38a12d06b88001c1ce418f05fabab8b04b8fffb1fec7b9627096a5bbdae3b8e823196006a32d7f7c3f1e04612c65b813ee22dc2b7820e008c9d800825808c0181180000626c00d40ee08c00c1189b09602310061fbf002b3800105b802305612c15a95ef67800000157c020d7000e3f8000001000465f9c15a94e040000000557008c0412c1186d80046206f0967b1c3f6e008c54f412c008d00602c004612d09b096000460cc482008c258008c8182301609011825a067735c08ddbf226d3771faf000a8e04606640118733c26c08c12c1f87011826cb982313602313b09b04682589b0104626c05010469c5f376e17df5f5d60f293ef5f89b1db776bc118cb2e64ecb995548f4136691c118f3400d5f195e01193de053f0f6823186823149d18688900231360731ce5f81182581184d82319600cb98046825a90e09b00feb83efe014dc028fa0082000002396e02307b04b51fc0233b60000405012729dbaf31debe7ac0ea3bbd6e3b4e008c61823186082318608c52718610208000020472bc023639c12d46f0000000a3e0001180b02f8e1ed467000046186046186000461860461860011818600118186008c0cc08c00663e4e04600c08c0cc023066208c19808c00cc0118cb04600c08c0660118330008c198b19e14c046210c08c5175a610cfa3804600c08c0d8530000000287800000046fa7805602c080011be9e0cc0ac2982b517c198028381180b01180b05300046206614c0233e60a6001f4f00118ecf805602c00004ff0000000004641980008c00066002301981180590301180b19602c04603301000393e01180660000027b804656c08c79802804000231960400000e4b80046c63825a8ae00000009de08c0a6004614c118330230a60cc08d8bf088f819811bb2e725c29a0cc1193b0198cb06616c198118f30a600118530460cc09df0460cc27381fe08c6183304630c298046066011806601180660023033008c0330460330041183301180330046f2c11833023033004620cc1181981182b011a8b0198000002362dc14d44f00011818600460618004606180046061808c02cf738233dae0ad02301608d00301608c0184d8033c7e1ecf01180b008c02c0230058118795c02c0118058118058011800b0200469cc411826c04609b00046136efb82313608c1e4f09b011813608c1da02dec706600b02302b00589d705600b7a7c11807600586d805823002d0460160b602b0212e016046016046019811801d802303b02303b3bce08c03b023007608c02c0cc8208411826c02304d88008c26d04626c008c3cbe13608de4704b13608c4d8f1b8231360023066004603301181983cfe08c00cc118331e2f0460cc004601616c058066008c41984010000002300007980000008c07980b0a60060ec00180b00602c900341180304680303cc158030230000f300608c00c0582301608c02ffc02d00603cc05814c00c1d8230030002319600c04402300600023003008c0180023006136a0ec0580ed00cc1180182310970160ec08c1d80b0060460cc118cb0002fdc1d82301608c07608c00c1180582301608c01609608c1982300608c6583300606606c001d82301608c5f780ec1183b4008c0582301611032c0580000f306580b04602c2d80b07602c2d80058c300b18602c11806580b0002300015823015808cf1382b01180b000001180ac0118cb0000ac01180ac0004600ac08c05600231960ac04600002b004602b0002306606c01d82301d8002301632c01833023001d80001181d81181d80008c1980231960cc08c00076008c07601181d808c0015808c056023202b02300ac00000460658004601d8011832c0000023032c0583b02307614c1180304602c08c82b016401823016eeb8233b8e0ad04680180b763c2981b00608c05823) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := rdLv WT 10 64 0x20c90065090e032848042b4dc803284d2c10b900646a24310065094ba1c8032854858827c0650a7dbac5200ca121d62900650871a208030871a252b900647e243100647e21c687200ca10e344998201421c68042e401253090c400d33090c403056890c4030c21f287030c24091c3900234c243100c11a6121c8011a61230e4015d3090c4015d3091872018246081b900c30816a1c806184816788a01861230e4031f29848720182404f6a100c12027bd0806184819b04030c2b21e84030c2b22284030c21e6e4030c2056d420186102b7a100c30900ae280182c3090e42c206090c4030c2426172309f9848620184fcc243906ab0c243106a8186121c8061848a50e4030c24265720306b0c243900c3213ab100c305143100c30828a1c806184a258806184888ee44a606184872018612171b900c30aa1a1c8c309015f0f4230c240577200c241130aee40127309015dc8030908142bb900c3090b25d5b900c3090e4030c235e87
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 3143 1086 0 0x300cc11803008c2d80188b00600f8f8002300300118c300602c06607c5c11803300604600660560118008602306607c3c1180cc008c05811801981582301608c298001000073fc02300ec00000006a70461b6046006036001182b01b0660023022c069f004630d000000001181b600000008c0c300460160230160cc023000ec08c0581180181b00306601185b00604600c0008c0180118c3006034b82307608c0181180304681980d80230000760204622c1d811801823004011600c1d80301180182300304601d80000000d1e22c00ec04600600ec01811803023007611604c1d80b11608c05806c08c06c118458230760460330000010c780200008c15853056a8f80200000068700000011a00c009b053545c0100000033f80000008c658002301360a6a878020000006770460ec430e1008c29826c0230560a60ec00118cb00626c004613602301606606c07608c07600c011803b00460ce2af0460ec11801823000602c285dc7ddc118030468030468efc018f341180182300304601d80b00301600cfa7023401802301608c0058c271143e08c0582319bc05800301600c058004600602300602319600c08c00b00300b00301608c0180008c0580307600060cc00648c01801d80308603b003011803239f080ec0ac0180b02300600000081cf7008c03b004000000cce023006004600600ec1180304603b00304686dc00c08c200ec018011800c0066fa38018232006023006600c0467c9c01a17f06600c91803083308230018cb01dc2de01980301e1f103b04600604600ec1180b02301632c018330230183e065f07608b82301608c0580182301604602c00c046001833003003b00604301d80461f470003016002300602c00c853c04600c004632c00601600602c11803001180b0000023649c14d4ff00000195c004632c0020002300602300302300038ddc8bfd93f0a602322cf0060463278cb1f47000608c006023415c28e0530b7163a43e13600c82303b584fe1075f6f426c00c4d82989b7c1de0f3e7d04600609b011b5ee0ed016808d01600c4118cb200660ba50b8c8e41180b04632d0160ed613702984d9023007173c57e08c62f00602300300004634c01884bc0460030b600c87b0a608c018cb0061023003046000c058030161093c1fe1f67032c01861811801823647c14d4f701600602c7cb800000819602c005301000c658423e04300322c9b85308600c04610c01a31782301708b823021803023085304600c08c1d819915381181b01d82302982301d80100462b60000e7780118803b0000000627011819804601d82301d80460760ac01800231960760001103800011478e73803bfe08c03b04000000c3e0023440e0ec0004602c1d8000468330008c6580000760008c0760000004713b8030026c14d004000000c2e00000004632c298118214c0180d82b0a644d829a9de08c29800183c20011826c0230760a60ec00118cb00626c0046136000460a6023014c7bdc08c298181c008c05853008c058cb053008c81585300000008c1980231960cc08c001d802301d80000080000011800000f3000010e780040023414d7bbc01113800000421c708011b22e0a6a6fbdde08c4d800a21f008c1d82983b09b000231964002ff8bee004632d0000008c0cb0008d90f053533c008c1960000011819602c003076004600600ec1180304603b004686dc00c00118cb01d8158030000083dc004632c01811800c15803205608c0180179c20ef011803001180304602b008c1580305600c00118cb0030008c0cc02303b011807601181d82b0160008c6581d8008c0ec04602c000608c1d81180302ef81181d80304607600300460018230001808c00320e707b9c08c00605d70011800c298030461360014c08c298023173c02d076008c0ac02981190fb853877c1185301180b0760011800b1b601582301602300b00301608c436e00b02301580b023003b04603b02300b01b02b008c1980460770df8230a600301641ae023002c08c01808c058018230018cb003023002b00632c05803011800c008c10db800182982319600c002300182b10067b7c08c0180023171d0560ec833df5701585300158230030460ac08c1da12e00ac0580304605608c658181e02b04602c1180b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := rdLv WT 10 64 0x408032840b51148194240757a402a994243d00154ca121e900284809ef4800ca12066c400650ac87a400650ac88a400650879bc00650815b520032840ade9001942402b8a102a994243c0803285644408032840adc803284816e1d62900194240b7881006508f5a2204019423bae401942d23114200ca16910403142d21c80328480b2e401942d202cc100650b482d30422203285a44100650b428d1040185a43097200c21c486200c21c5a43900650b4465c803285a43058200ca1681eb900650b4807b0401942d203ac100154ca169114800ca169110200ca1202cc40803285a07b040194210a1d5c800aa650842bd2003284215c803285a10af0200ca110b7200ca1029c3d08032840a5c8062840a588032844dd88032840a43ab900154ca10297a400650814b9006508148b77200ca16814b900650ac80430401942056085e9002848042e40285a40217a00ca12081b9006466243100650fd4310065087ea1c80328479d87580ca1230e40314217687
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 2341 1160 0 0x42de0ce5f70030560465cc018118030461ce4a71ddc021670018230030118ede0258030230060e6009600602310af80187309600c1180181d9c0230042ae0ec0660960660267f66bc259327803008c75f00060118030570a3a647489c1cc118034118199233ab09fc6ae87304b03982b2e61cc046d7f8cb29400e4e7923ca3f1d3d0cb4058335613704b0e608c0181180399be63f04639f8030d30012c006011884bc00687309600c118cb00610460258eb245f032c000c0580301610938cb401a61f250f665c12d58f19600c74382300b00301634c0000819602c0031960025a0018cb00860211f006459a709600c21811801a39f80b04602e11704600300460108780187309600608c7370e70838030560465cc018118030230061ce49f04632c012c1180181d600460020ff0030e64bce08c00c1180304634c018008cb09730781b981c04622d02b036887815c12e09608d921d0060e608c01cbfe08d067047a21e0460cc1180181180304616e47f10230664004632c0821c08c00e608c2d8230b604630c1180e602381fc12c0cc2581180304637b9730231168732e64018232e61ce0770258330032e600e5d703608c0d80321bbc201188b04622c0460258730461cc02308b01180181984d802308b0011826c11861cade02c840be0ec06b780cc1180180cc0181180304600604600cc118c30160cc0460cc05993815d817971cd1f833967e57f959c1187304612c0da08e04f4bbba5970372af97302311728b81d811873307023812c19a5b768dc0dcb1e08d0372abc07e53070672c382317302311612c0dcaef2a7808ccd812c26c00460cc06c1984d8008c26c0118c3951c0808c1160118018230040045803011801817f7136ac3800000000e5e22c26c4598b1a4708b003603d6c7136022c1180195426c08b00602300e4e094fe537116023346405e046300e0e60008d01b41cc0023022c0460125787304630cbda02704602c4582301608cbd87348ae201f2f6b8aedffaffeb5f8730230e60230cb2a83983cf046d1780b18602d222d011873540805c1180b11608c0583981188b200f04728381b04606c4581b1b9cb981188b4398330730365cc08cb9c00e04b0330960ac12c1981188b04636f9730e6fff8258230065ce4ff09600c08c01a08c6d7419abfef26bc8ee1cc08c1582300608c018231960e6ff78e878230e602c118730231161cc008c06c0933c011800c0d801180d84580d905b006c02581186982580007f9c118258230b6096aab80498e08c0186980096003008c3fbe00343984b00608d006092fc0236163fae04604b0730004680daaae0e60011811602324af0e60231865ec01120101fcf0230b608c2d882301cc1185b04616c08c6182301cc01183f8e0030461cc258231bdc00c08c65801801180184580182341cc01808c00c0460060460003f7e0061cc00d04600c3984b004630c0180dde000002308b02308b00230146096aa78023022c00000023030c000000fd3804605fbc39aa7e000000230c30008c12c7e7c08c2980dce011800c258004611609608d07309602300960461960960001f9704609608c39825aa5e00231b7c0186580096003008c0fc78031921ccc784b00608c0186580301b5c8fc38118398118258008c1cc08c32c1cc11a0961cc0008c6180b0e600119eb1f7f023012c3980023412d52f0730008c08b001197b004630cbd80b919df6f0a608c1d81184304632c0cc0a608c298917c08c0d81f67023655c2982308cb008c00c06c0580180b0a608c2982301603602c02ca784b10860118d8eb4c21808c01804614c04b008c06c11811606bf20465cc023039840463e8e00c0198018198cb006066000000000e83804601980000000d6e0000007cfc002300cc00000010f9b8011806600011806600008c1abc1980118c30660000007cbc002300cc00000011818604606c1f2700600330460030230001808c033004600cc1180303300602300cc004603300b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := rdLv WT 10 64 0x803285651e88200c2b2108b900650ac85ff040182d890c40182d8ac87200c16d42b2208032856407f8200ca15902be080328561e2e401942b2136c100650ac0edc8032856403b801942b230e401942b2310401942b2027c10062b2a159114200c16c487a10060b62b2228401942b0f18a100650909b628401942b03b8200ca15879bd08032844e5f17900650815b9006102b0f2c4030ca102b7200ca102b1dee40185ea840adc8032840cd88032840ac19b90065591102b7200ca102bc390065081584f7200ca102b19ae401942b02b7a100650819bd08032840ae4ac508032840ac1dc100650900cdc8032856402b8019424147600c13285643d0b080ca121c803284df50e03285640677a00ca159019e006508158676a00ca102b0cef405cf328487a00c555424390062aa244637200fd98486200fd98aa890e40194242f17200ca129543900673e243100650870a1e04019421c2882002ab1424390065090635c0154ca12048bc0065087ca1c8650901d70e40aa6509187
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 2160 1244 0 0x231f0a6405803284da10c118130160cc9a9c13606c0009b06602c08c0580d84da89f04602c118c3a19c058289b11690b809b013a17c4d873485c0d823024c00008b00608c01823003013636c4da0ee0000000101e22e7f79d1e7379a7d8cbc00c4d86d89b12600609b049b5de83b80304300609b003529fc80711744ba88f02742bd08f40f826c0189b0e6813a13e31704600c08c0182301644da08c0182300604600c1180b04600c118039fbc9a5d8c3c0e606c000730b604c08c09811a11604d00d804f9e0e630c7c70730168730161f1e7e79cfe72f9a3d8c1dc77709c39871885fe073081e38dae70bdca02c61955071959d9e75f40730168730160e613681b0460760cc36c06606d8339fdc00c9fbe7e700ec006609603302300608c7d7136a1cc1180304699fe2ff0a608c018118030463e78330e600304600c11ccee9a1e2f713682182300608c0181180580980b00609300309300000c4d803242e13622c01813278f0060498ffe836c26c4981b9f5e7871273efa06c07301b1265278718730161cc08c059071839871a1cc06c6d839ccde36e2e703981b0001cc2d8030230060db08b0068230039f3c0731863e3807304638c3981c60e608c698231a61ce66701c716f83985b11c6001cc2d8c31c6073003600608c0182300000601180182300604600c0d80180b0060ab03600608c0cb01180d80304600608c0db00604600c0027bf030c05800301600c058cb18600602c01800b000602c0180b265f0118000602c0180b0018c3001600602c118058018009edc058003156006000ab01b0001802c06c000606d80060ab00060160030e6803030c0180b15600c1cd3bf81b4e4e1cc65ccaf31787391bc06c6582ac00d8cb516ba06c19b70e606c8c3a2fe3edc398cb0ab0e606c399003632c801b0065806c6181b0e6006c6181b18600d87301b0c301608c00c00d80302300b00300b00d819606c00c11803600c1181b00600360163ef80d81cc058030360000c7587309606d3bf8fae00608c0018c30800d07300602c06c00c11932780180d9167801b3ae14c1180301b9ddc7cf000c65800c0d803046000304600c1180303600c05a64715716380181b4ede1cc0d83982300304636c06c3980302300b00301600630c058730eb0361cc05938fcc7e36e2bf0030e60361cc1180181cc06d8030230060db200d13b3cebe0363e383981b01606c618f8e02c80361cc80d8cb9c5e6370456e81b0e6259cf0361cc06c75803608c006c7181b0b646b8e30e606c1cc06c018196036039801b18606c6180360e603630c3980b04600600d82300604600c018603608c003602c4981b01606c0580d82301606c058006da2af046000ec06606c0007581ebc3982301b03b02307636c42590330963ac06c25801d80033406c0e682307604606608c1d8066454e0460760cc086076046066453e0460760cc00460cc06c0660011845803003b01180b1371b38730a6001cc00c4da0060730cb405833244e1cc0018398118030e738f8231e9c1d82300608c00c05803016065801873053567c7d7832c02c00c05800206580b00608c018231963ac000c1180304600c118030118000187300643985308600c08d1e9c00610c00c08c01800007600303b0008c00060033001819811803002300060046000cc1580301180cc10030000049845808c0182300608c0745c12608c033004000003cf88b0060cc00018498003008c0018001980308b02600ec033003079707304600604600cc1180302300608c00c1180180b02301626d0e606c0007306600c08c01826c22c01a08c00c1cc1180b04602c0d801823000c06d8006006c01808c00c11801823036c000000078f1160db406c118018230560360cc0181180304600601b291c78704602c1180b869e627945d10f04606608c00d277c92e08c00c1982313b0060cc0046006608c066023000cc008c066433e0ec01982300302301b003023006006602c08c0580432e08c03304632c19802300cc2430e01184b0730118030398008c07300463bf800c08c018198001804610bf80300198018046006046033) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := rdLv WT 10 64 0x19424147c390064662461c803287ea30e40195575187200ca11e7c3900650a9ba1c8030351204bb90060460d4487200c241d76200c0d448212e40181a8821a1c80303512250b900606a2a56870181a8902470e4018483af87200cabc1a890e40181a890975c8030816a03cb900c32840b510401940b50425c803281684343900650816a052c100650816a057c100650816a0d1c1006462205a87200c0d440b50e40181a89095dc8032816a12bb90172d42461c8035a11230e40194250f87200ca1347c3900606a6dc487200c8c4480e6e40181a8901cdc80328dba039b900623e2461c803284829f88200ca120ceb900650906771040181a8902cdc80303512059e208032840b502ce080328481661ce08030351212cb90067362461e803e665090f40181a89187a00ca12059e22840181a890f4200ca102d44100650912a1c803284819a13e2840194234ae401942b2096c1006046a15910401942b2083c100615901e5c8061942b220803285608688200ca15901ce0803285642718200ca159064e0803ee650ac88
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 1842 1313 0 0x1d8198025803b02306636c546e00331d60360cc023000c00cc00c0046006116006600c008c23970060033003046400c008c00c22c00cc01801180060066006002300308b00cc0ac0180118471e00c006600604632c00c008c00c22c00cc018023006001183301b006008c00c22c01801d808c01833000c001d800c08c00648c00608c0180ec0cc01300180cc018931513801811808edc00c08c0184580006600980cc000e9780460198000010de0000011800606600c01989308030066100308b001823204c01845813000c1988ebc00c0ec0060cc00601d8400c22c01801d804c01825807600198930460cc803003340183308b046019888b06611604c09603308b003304600600cc01811800cc22c09833023033004b033008c033126425833046000cc003046a8bc00c04600cc01802300192300060cc00183300608c2000c91801823003000760cc004c076474e00c00668018230018230066009801803300304600604600cc118030230060433833057c1180b04602c1d8003340182301604602c01811801823217c003033040181980180664398003066238700303b0060460cc00c19800030460cc801842ba80721cc0ab82300608c01873053c0581ce99f04620ec198030066001823003023006608c0181180300211c19828e08c0582301601dba4e00c006600606608c0183300624c1183312600cc118030230060041f83304fc0983302608f8018066c3f803033200611629bf00629df10600c22c09800606600c0cc8030536e0cd4eb87300181180060066006002300308b00cc0ac01808c00c198006006600c0cc00182300308b00180730130030660018019803033000616c2106600c001cc01d80073003b01616c539e00330160b603b046b7380306600c49823006600c08c01806600c01980181980188b040837083100600cc0181980181190198030160460660030033006066000c2d80cc01d35e02600300cc0181980184198030e60060cc0030033006066000c11801845801980312602600c05a92f87300601600c11832c1cc03b0e61861cc058230030460cc06c1980302300608c00c016039804dc198118c3a69e99f0e606608c0182300624e997046747c49841801819801824c12f02600608c1984b02300604600c198019033047c00e997016006046093883304602c11924f01624c00c2d833001806600606600608c001823006600c49801833000c00cc00c118003046006116006600c058098030230030460060000ec11800c1180ec0183300300cc00c0cc4580303300180cd4cb803016801811800c19800001833280f00624c4d84b11600c0993cf803024c827500e1cc118018230060739e5c81f237f0002306603600c00102e02346ee00d4c78230018230060660398330e6438c05a6df01371b7800e616c0585b18638c039c6be08c0181180304602d22713682300608c01cdae9a1e34f136a1cc1180304600c08c02c04c05cd9e04600c1180304602c39a90f82300608c0183326c704d81b00026c1980302300184da8a704602c118c3a21c05a43e0526bf1361cd04602c08c0582300608c00c08c058738d1c1180304602c0187368f71b626d04600c1180980b0330960cc01873a1fc26da01c11cd6e14e91f00b01301644da08d0e7193902308608e8773c3c26d0039abc4dc65e08c01a90704610c39a08e86f) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := rdLv WT 10 10 0x400ad1222eb10034c56890c400ad50913a1c8015a240796200ca1227439006046484487200c244616200c484410d0e401811a843e510032843e5187
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 1364) (nx := stop_x_6) (rdH 136 8 11 460 1359 0 0x46004d8000046026c0000000000901c11801360a6adf80553e00000087f046029881185301180029808c22c118530118398000046004d8000046026c0000001180a647ee04614c046000a600118458030a602307301180b000c04610030230019203804600c22c01808c0190e600c043b80008c0180136000011809b0000001188ffc00602300a603600304600611600602307309b9cc7de08c49a1cc118018430e600c1181d80360eb06606c0003b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1 ++ stop_d_7_2 ++ stop_d_7_3 ++ stop_d_7_4 ++ stop_d_7_5 ++ stop_d_7_6 ++ stop_d_7_7 ++ stop_d_7_8 ++ stop_d_7_9 ++ stop_d_7_10 ++ stop_d_7_11 ++ stop_d_7_12 ++ stop_d_7_13 ++ stop_d_7_14 ++ stop_d_7_15 ++ stop_d_7_16 ++ stop_d_7_17 ++ stop_d_7_18 ++ stop_d_7_19 ++ stop_d_7_20)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11) stop_l_7_12) stop_l_7_13) stop_l_7_14) stop_l_7_15) stop_l_7_16) stop_l_7_17) stop_l_7_18) stop_l_7_19) stop_l_7_20)
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1290 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := rdLv WT 10 64 0x4080328409dc80328409c10b904f80ca102772018610276200ca1027f3900650813f1c803285204ee40194204e105c803284813388a100650902662040194240998200ca1204c8218209f0194240998201861204cb9cf200ca121c80328dd890e47f60328487201e09942439006509c245c803284ec3d0803284e7200609942739006509c19de0401942739006509c085c827c06509ce4030c2731006509de7200ca105d739006509dc7200ca149ce40194270417200ca138b8b9006509cb3dcc59006509ce40194274f77200ca138d0b9006509c4bdc861c06509ce40194270a77200ca13850b900f64ca139c80328487622840194243a2040194243a0803284870218209f0194243a080618487390065090ee4100650a487410065090e083040194270cb7200ca106f739006509c14dc80328412dce401942703f7200ca12167b98b200ca121c8032848342e401942412f7218701942439006509029dc8032848142e403d9328487
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1290) (nx := stop_x_7) (rdH 136 8 11 6745 0 0 0x10208000230acc00000427804616c0840f808c203c3f387300208c01d600000023356000462b3000008470008c03302315980000008cd5800118d300020230b6000000230d300046159800000004616c023200ec00000000023356140411a110acc698102e3cc1188070fbe8f302350f3e2b31a600007d8119ab0fb201cc4046aac11aab00026c8118001f5c000000000ffe07cf039804634c3981188b039823000730230360cc0d83990760cc06c19800401e605b0f4e00ec00009581b01e64ac2d82306681b4198230360b606c6983304606c118331a606c00798f4e0cc11825606c0e60cd073201d8330008401e9c3cc2d803b00cc1cd066a08c1982d8331a60ec118330460ec69833012079a0cc0008583b01e610b06608c21608c1980008c2b300020011807608c2d80000008c0798008400008c6980008c01d80330460663ac118330e1e00c00cc018118030460060237d607306604602c08c0585b0840cc16c06602c08c0585b06df10330b6019808c1982306608c058230161d3c04d8e5e003982301608c61a050e616c0180b1b600c0e602c118018231bdc06c3980302300606c00c036e6c1cc408c19900118cb0072702300398230b60118c3046007341187300230b608c0582303838398231bbc12c39800119ab07302306601c7c1180cc08c0cc04600cc9d8230660002335608c19804602c08c00cc0ac02301616c0581188330008c02c04602c198046003b002303b011903b00230b60076000466ac1183b0460ed002301608c058440cb01600003cc19602c01180b046001630c02c6180b1e6032c05823037f81b9c0d7e196405808c32c0593b00d6e06580b0119ab0cb01603984b1b7c018db040e604600c658030460398808c01823006000004d90030000000000000003983341cc80760cc0023cc19839a0cd411833032c1d82306608c1d8cb066000000003cc1980e60cc30c2d8c303b18616c1d816c198230661860b630c1980f30b621b606c118330360cc0d83305b05304b07608c198cb03608c0d8cb03301b066000010001e60cc2d83303616c00ec06606c07304606c6181b04606c6180d8c301b18603630c0d83b001e616c000118658118658004606580000020011807616c0230cb01616c00000000023032c1a5c01cc16bc04638c11adb0009b0a1e0460000000001cc11b6b07335632c140e608c79811360000043278c8e0730b4e01d833000283beb06611fc115c1cc0cc39801d80660053e0e60cc11f8730767d61cc198758736d63278c8e0e60cc65854f20ec658331e616c17068330b6541985b0663cc2da0efc198c340731860cc64f7063238142fb8735196149c718cb3862f38733862cf8b2e1cc55f0e3386dac7185b36b1c616c0004ff6d626c1cc3ef1c6280398e303d7070e1cce18136a0e630c71839a8c3401cc71813382370e684ce6c3989b0eb010398237061cc19808c07608c1987304632c8000009b09ee0460000000000000081cc6580e604632c118cb008c4582311608c1ab02300000000000420e608cd58026c00003981965153c29382354a80730055706ac65b7304616cdcc1185b004622c1188b04602579ab6e60460e61b38231423b8227820383cf0730461cc118cb04622c39823507318608c2d82350cb04632c1cc658398cb0e632c1cc118730cb04622c398023066823086ac6583b147c118cb06602300cc118094e6ade9823046f06608c03306fe1ab07603302319617b82306632c27703b02307608c22c0230e648230e608c1ab147c1185b0dec1185b20cc2d8230b60cc33f04619616c1185b4618230e648230e60460ec718230028f8835632c1d836304616cd8c1185b03b04622c11835608c119c1d8230b60ec34f04616c8003b04622c1d8118cb0bbc1185b07630c1185b04630c0ec38c0ec08c1d82308b008d555554220d58cb0117c22383ff078e479a0ddc3560cdc17382af04de48cb045e1ab1960fb2010e64aa30002136000000000000fbc077e03670398cb026c0e616c000807310119b30466cc0009b2046001fb800050503982335632c140e608c79811360000000001cc198e3073201d83300080801c781b7801e606603985b06638c16c1982270b60ec0b612b0730668e341983982d8331960d3c1da0cc6583b001e61c78331860cc0b60cc618e30e60cd073201d83300080071e1e616c01d80660e683350e60cc16c198cb067e41d8cb0660240f341980e6052e0b60cc10f85b07605b08582d83318614b82d8c306608c1da0e6041ab05601183b04622c11826ac010f303b19605b04632c02b0460e616c1183b19616c1d85b05608c2d82305605b0118399208c39823415a08d056823003cc1185b0461960ac6182b02d82b18608c0e6004632c118cb0005b20460000000097c0800731082d82319610016c00001cc006580b0018602c0cb00b00000000000730c30730c30730c307300c307301616c058eb00204039a016c6580e648cb0000082d8000000000000039823032c04602c1180b026c12602c4980b032c02c00000073030c1cc0c3000a0a0730166ac08cb03980b1e6044d8020e00007300ec1980042d8330000000a3c000001cc16c19819610000005b238c398032c058030c05819601603985b1c616d0cb0b602c01018600058958c307308c30e602c2d8032c0001ce06f818602c0001cc30c039a016c6585b438c6580000416c00000000012b80003990660cb00ec05830c03301606580580e600760cc0582006180b416c001621630c1cc230c3980b0b600cb0c30163cc0800c702fc0c30165002301608c05808c0588b01622c058232c6180583985b04642da02c08c05816c05800cb0186005808c1cc21086180b0b60000ee037818602c000e60b61960b619601cc04602c1180b0c300005b0065800000016c05800019600073073c11923063c0007f87306602dc3983b1230e60cc758000e612c0e60cc0181180304600608c039839e04602c08c0585b01648c88b405a40398c3200e630c05833186401cc6180b0060e7820e608c058230161cc1a711602c4580b2360c3800e608c618e303982318680398e301ae02bc399c311b0e626c75801cc2d8c300602c2d8030b630d001cc0d81cc03700604600c0d80181b01cc448008c65800bf811801cc1185b02318608c0585b02318602319602319602319608c658002303981185b04616c008c6182301608c6580301604607304b196073000460398118cb002ee023196008c658230660002306600460cc14c1980011819804602c008c82d82318604616c08c2d8118c302318602c02305b0008c02c04619600230b6201185b02318608c0585b02318602319608c1d80008c1d801185b04616c008c618230160ec06c1d8001181d94008c0582301611032c0582d80b07b0b608c0b385b057c0581180b026e0cb0163ec32c3ec32c3ec32c3ec32c3ec32c3ec00538cb1860d58cb03ec08c1e6023002f8015c007e196405808c0cb01600f82318604602c9d8cb18602c1181960b68398051c12f05b00e60cc7185b066027c2d83b0256001cc0b606c0b60cc00b85b07605b03600730460b602c08c05805b051c6180b06602d82306630c058e318602c19805b06630c0581b0b6814700e608c16c0581180b042da02c80e603dc2d833012e16c1d810b005b06608c61a05b04630c19807302d8db02d833001e16c1d802d82306608c36c05b1860cc05819808c658823205b00118cb0460ec000460ac008c1d8cb0b60ec0b60002302b048011802c6181180b604630c08c6180b046016c023039823032c04602c1180b030c12602c4980b032c02c00000000000e61860e61860e61860e601860e602c2d8758001cc1180b0b61d60039823032c04602c1180b026c12602c4980b032c02c007301604602c02d88400cb0026c20000073030c1cc0c30001cc058f301cc0591c61cc019602c018602c0cb00b01cc2d8e30b686585b0160002780618000b1d630c1cc230c3980b0b600cb000a18605b00c301616c058f3030c0587320cc19601d80b061806602c0cb00b01cc00ec1980b01980b0e611861cc0585b006580051860cc0b60c30163ac00c301636c16c00058eb00c30163cc0c30165002301608c05808c0588b01622c058232c6180583985b04642da02c08c05816c05800cb00c3002c0460e6108430c0585b001430c0b6018602c2d80b1e6061811801823032c04600c11803030c00602c0180b032c00c00000000000730c30730c30730060230c300608c0188b07300608c00398031b602d909608c00c08c16c0182300632c01802300608c01800004000000005b00608c018f300000000007300ec1980042d83300000020000000e608c1981960ec1183304600002d8330460cc798005b0660014c06c05812c01b01606580580e606d86585b01605b01b01606c058db030c004ac0c301608c30c84b04602c2d832c0582301608c30c0582301622c0588b01608c0590b030c058000e6096186014c1182d81b04606c658053000008000000000b606c1181b1e60b600db00000e6419832c03b0160c300cc058196016039801d833016042c018600042c0c301608c230c1180b0b60cb01608c058230c30163cc086180b04602c95818602c0000010008c85b40000000460618010118db0000231a60000046196046196000000000460000005b0000008c79800230002d80b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := rdLv WT 10 64 0x100650901bf9040194292037c100650909e5c87f4065090e401c7328487200ca1204db9006509014f110200ca12029c1006509008429c100c309014dc80328480a7e810240194240538200ca120178538200ca149014e0803284808214e08017e6509014e0803284884ae58c803284872c640194240538200e0994243900650836a1c8032841b5014e08032ab089014e0803284809788a1006509012e20401942404b8200ca120258218209f01942404b82018612025b9006509012fd020480328480970401942404b05f0401942404be4103280ca12025c100650a480970401942404b0830400bf3284809704019420de12dc80328484b2e4a480328487252401942404b8202f2994243900650902e5c80328480962e608032ac689012e080328412c29b900650900ff114200ca1201fc100c1201fb100650900ffd0204803284807f0401942402f07f0401942403fe4103280ca1201fc100650a4807f040194241ff731240194243900434ca121c8032848872e47ee0328487200ca12174b900650835a1c80328409f0f4200ca10277
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1290) (nx := stop_x_7) (rdH 136 8 11 5659 277 0 0x104da0dc700e659382983980d83301b03b1aee04d80007301604602c118498230e66e38c3203980b02306636c3981b439833041368dc701207301604602c136093411900e658f8f180e608c0582318680b05b0661b607635bc09b1aae0e61e6073351c1982803981d6008c07608c1980091902300e60661cc00ec06608c00000045c01d604606583b008c658330231160cc4583304641985b06616c6a38330000000eb1008c6581b04606c6580000036c808c12c1185b0236c3980db0a604614c0d8930e6008c6d8230159e36c618036c001d6010f0e600008c32c08c32c0023032c000001008c087342d804619602c3980000008c76c000023032c01cc404632c118cb00026c811800800002c5c08000838000731b61039804632c3981188b0398118075800e600a612c758730960cc08c198eb03fc11801808c01811803046006313c0cc2581980d81180b02301630c2096416c2580b01b01608c0012c01180b04b00d1f0230b6212c118530463ac1181b01606c61801182582319682580118c304602c118cb00602c008c9d8030960008cc4707309608c2581181b01a2e04667785304614c0460cc118cb008c05801180b0a608c2980000118c3f0330a606634c029801180b04602c2206580b0c302305304667382999be02c08c058cc706580b01f6032c000fb032c058230cb192e14c011a02c04619602c9d80c670186e19602c7980cb01605304b0298230b604b046096073063f825808c0181180304600608cc2f0e612c01cc009602c08c04b01600730c170960e609630c0109608c0582319612c05a0258c309602c14c08c12c1d612c0d80b03630c2580b0660460cc16d04b016c12c6184b01608c00c04600c08c018184e16c2582d82b04b0330e646d816d03600b60cc16c118258231b616c0581180b601b1860b61d6007305b05636cc5f056002d81990b0b61b685b01b0b608c12c1182d80b0230160db222d00d83305b06642c0f71d60cc0d80b03630c1980b0e636cc770e60b60ec6d98ae0ec0858198db02d819808c65881180b0b6008c1d823196011a03600460160002327619600118c1f02b19607602318608c05a08c658004606c8001180581180b0b60230663ac1181b01606c6180b60208c6580118c304602c0230016c0cc0d801823032c046036000602c0180b032c04600608c0db00604601600602c00007581861d630c0182306580301180046185b00616c159e06180eb0060118db04600c6d80302300632c0182300632c01802300608c0188b00608c0188b00608c00246400c1ccc1700616c01a9075839825a00c08c018230030460000000eb0077873012c08c06c1180b04602c09602c14c2d884b1d606c0581b00584b0460963ac61804606182301604600c08c018230030465ef83986184b000046196046196008c0cb000000080046829a16c0230cb011832c0000000023032c0591b60e632d0e686d8cb00090b0b6483985b06d85b21642d8cb016c5507305b06d842c32c823432c11810b0186005378008585b1860b607381be30c2d8eb2160b61860b6819609603608c12c1181b602c08c058036c18642c18602c7590b018602c398c343985b032c030c2d80b0b618602c16c537819608c12c1181b602c08c05816c09606c016c198eb0b6061816c30c01cc2d81960ac0b60ac8585b18616c0c30b602c0cc11803b00cc3ac06608c0cc758230362bfc0181b0118030230006612c1980d81180b02301630c2003318602c198001d606630c033006c1181b04603602c75978e006cbaf06606c8730363ac01b18606c1d6006c0d704601b00304603600c1181b006006c39803701b00b03608c0d833200231960174e0460cc4b8f0461cc118eb04606c0581b1860230cb01184b0118cb41181b004606c6182301602315ee00c6580008cab707319609604606c05cf823006604606604606600464ec1181b0118001982306601180581b000cc118c30230eb0230c30160118eb0360011805811806c05806c003b03604600360460760118d301b002300d803b01b0460ed002301608c058440cb01618602c5c383b04601d80b0230162cfc19602c7d801960000fb032c0582305778cb004680b011819602c92f04630c08c0593b055786580b1e6032c058330734266803982309603982300301180302300608c00c1180e609603301b06602c08c02c458730118c30730eb00732a3c0d80e630c0581cc106608c058231960cc05a0198c306602c0ec03307583303602c0d8c301cc06608c41981b016c0181b1860cc058230030118030230006612c1983981d81981d81b00e60660073003b0154e0cc0d802d83303980cc05811806601b18602c1987581b06618606608c0d82b1d606c16c03b0330593803606606c1981b06601b06606c001980d8230360cc03602c08c05803303602c6d806c6180d821cc06c75823033081b04603632c0d80b066401b18600d81d819806c0e63ac01b186003606606c1981b0664ac00d833036000cc0d80ec033046406602c08c058c30819806c85963e0330b606606c618330163ac1981b0161cc56b801d80a9f06606c3cc06602d8330163ac1981b1860cc058db066046066204602c19804607604607600008c01d82307601183301b0023002c06c30c05804681b0008c0330002300b0230160cc08c0cc08c7582303602c0d8c304602c0cc041181b004606c618230160230006608c1983ac11819602301608c05818609301624c0581960160439a02c08c02c498730163ac06180b1b6001000eb0c3023065800a9700159e18602c08c00c008c01823000301600c05819602300304601980302300b00301600000eb030c3ac618030460cb0060230c30063cc086180304641985b00616c018600107581180319600c1180319600c758808c06c0188b00608c0188b00608c00236400c1cca8f0062807301b40181180303600606c028000003ac019e1cc02c006c032c03602c32c1980da3ac0d818601b061800d8c304601b030c11806c0182303600c00d87303630c06c0001186581186580118196000000004601d85b008c32c00000000023032c0581b06606c1cc83b0660360cc0024ac0d80e68401d80214ee0004ac0d8c306606c0c702fc6185b0460cd03683304606c7581b1b606c2d81b04606c6583304606c1183319606c1181b11606c4581b00c30363ac1192b03608c0d8c340d81d806c61801b0c30660360cc0d83300d83303601860cc06c6183314ee03608c0d833003602c08c01b002c7580d86180d85b00ec1cc0d823006c0582303602c006c073006c7581b030c0361860cc06c1981b06601b06606c1580364ac03606183300d805304b0160cc06c05812c01b01606580b0330960cc75801d83301603301b01606c058db001030c058eb00db001030c058eb0c3016046052b810c11839800b7008c198258046006247c0cc118030218118cb0430008c22c10c82d84300118d302600c69821823021808c10c000293c08c2d84320e6008c61843002302bc69843008c698030008c96f01b04601b00303648b83982809143e50389ff27dc9df275d02340010fb04630c11814e30c4cf897f023257c698231a64978231f60231e608c90f1a608c69803e08c4ec1184300804610c0230060e601192ae09600230398230030398430e610c0000118d30260e608608c104340118cb08602c4584300402304300118c308601180305b1a610c0980b600c002306609608c00b605608c00c1cc52189ef005b0560b608c10c1190b0b602c08c00b630c16c08c00e60cc36c198002d81585b05604c1185b04634c2d8130460ac118a8b25682d936e0ec06c1d92b027c398258730660360cc09581b241c005c0ec1182182305b01604602c118098232164db80b0230160460cc6981303634c0983302303608d08616c2182301cc2d92b04616c1180b04632c2d80b11616c0982302608c2d82314060273c2d8230b608c0582318616c0582b01b05600e634c2d813016c0d81304616c1183301b066000b6056252c8589b742d8230430460b632c0594b011a02c08c8584581341192b41d82d83b21604b82301608c05899725dc398330db066042c47f819801e34c19813208c69a04c11833046076000000804601cc12d000000046061820231b600020230b60233b60023034c0000000000080230d300616c04601cc12d000000000008f023066811846980008c0981181304604c6581304604c65813008c0982302608c4581304604c458046990302620cc11806616c8330b61a602604604c1180982300000006981306604c087186000000004606d800000023030c00118d300020230b6004621a604c11812c0d8002302632c0982302632c0981181304606c04c0d81303622c0982302622c098230036069808c12c1185b02036c0981181303602606c0000001a604c6181301fc6180000020011806600000008c0c30004634c000808c2d805002302608c09804604c1181304608d32260260e616c1190b6813008c09811809808c210d302636c34c0985b02602302632c0982302608b026023000001a604c6185b02603b80de30c2d8eb0034c6181304678eb004603b0460cc0048c4378118827075839819873003b019823001d60008df58233c75808c6983b008c698331e608c918231160cd11683304641985b06616c3e783300233c020eb0118d303608c0d8d35963ac225c046036b2c4581b04606c4581b0460011b10ce08c0d8398ffe06c500730360fde1cc08d6581b1261cc0da800001d606c0230036e6c75873) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := rdLv WT 10 64 0x8194065090086080309076d881940c3090e401942276c401942413b7200ca14902460803285246228401942922080182650a488200ca149019e204019429220803285240218209f019429220806185243900650a48f410065082ec91040ca032a487200ca149023e080328480e6e40194292039c031200ca121c18900650a488200ca14948a20803285241158200c199424390060cca1491040181c890c40181c8a487200ca9238e40194292390401942407d7200ca14901f60803285240a78200ca12020e22840194240418201424067082e402848042105c80609010588032848083e8200ca12020f20803285240418200ca12095b9cd200ca121c800c265090e4006132848083040194242df7215f019424390af80ca12020c10065090455c80328486a6e400bf32848c4508017e65091040194242d97200ca12221b90039cca121e0400bf5090e40194243ec401942421f7800ca12065b900c309032dc8032848e0cb8200ca149032e200328480dee4030c2406f7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1290) (nx := stop_x_7) (rdH 136 8 11 5846 450 0 0x11a10c0cc1180a606609608c1982306608c9d81d81b05606c1588b00cc118330462b5e0ec001982306608c563c198cb0a60330a60960cd4581981581b0006614c06c1991b60b31161cc458db1168001e603985b1b62d5c08b0000aeb8000a0f30568231e6242983b1e6a2c1d89b0530568f30460479a0ac1d82982b203214c15a3cc1182b1960ac1182b2763cc659080c1580009db8003cc1585b0531363ec7982302b0e3cc6585b0760a60ec85b056277c4060ac07985b236c1cc65a1cd0db1960010003cc2d8cb016c0730b630c2d8c30b630c2d8c3001e601cc06580d80b02d803602c0cb00b0000003982d86182d86182d86182d861800b60003982d81b04602c1186182d86182d80b04602c11861802d80b0460001cc198543c4da92e1cc0d800e614c08c29826c1268c3806c01cc1986d8732960ec50e60ec79844d80a00e600ec00cc758230664c1c0183307303300604600c918471c0066431c118331b600760cc7984262e0661e60330460cc1185b06600c75890383300682d80cc0e60cc3990db076a97aa0e036d48f06636c93b87301b01cc1180180e600c08c01836c8df80345fc03642c6d85b11b68fde1eb90bf006e0730661cc00ec03301d80483c0cc7980cc08c1992ff09601982312070331e606608c0760460cc1181984980330008730761cc2960730a60097b928f03980302300609b08b0068bb823053001cc0ec1986d83329604d807341982800e607636c198db066a0730a5794b6560cd958331457296cac7d394fdd3e70e60960735408c19811a3aea0cc08d39f25de00d28703993b00652c0468e780302376611600d16f02590b44cb85b54e4737bc7e70f3c118cb04632c80a2783b001982304301993b0760cc04606608c0cc22c006608c658230661cc80760479c0cc3cc06632c0cc118330463cc0cc1183304682d8330e60ec6d8003b06d8000ec11821823486001d81183b08b08600ec6d85b01d82319608c92a941d84414b07609f793df1e643bc1da76e3cc41da3edc2960ec11a72e9b783b4b7d27f0460ec3cc1daa8230768cf823453d41d8cb07677382347fc1d8230764ec6594b076a2d0ef07638fc6f38cdf2160ec90b44eb852c1d8fbe42c0ec3c7057c1183b19685782321632c1d833104da01cc2580963926f03980302300609b232e00d13f0258fae0001cc6d81cc198fa70e60ec26c398330730460cc1186d80e690383300e60cc4136810d707312270661cc8db0e60cca583b143983b1e611360095f92670399730232e609b049a26e08c86b8481c398334b5c93b80007300036c14c12c1d800000046d81b0e60960cd1b683305b00ec198db112f06606c07301b60139e06c1d810a7036066226d0873899787306600e6811a09b049a24e08c873800e60330db03b204d80734d9d9d80730960060cc00601d800600cc900300e60661cc03b06600c03301cc1982583300608600c198018331f3c077e1cd497c0183983319600c1180304600c658031e608d00622c01a22d00608ca0cc61a0398c301d80cc87306692f8030660e600ec8447c0066427c398336760cc39803b0663cc2103304606682d833497d20700608c2585b00636c018f31109608c018cb00608c018cb2204300610c0188b00608c0188b00608c0025920060e636c018a440e612c3984b67600c10c0184b0030963ad07318600c1180351868e370ddf07304b2d3c0182180309600612c7c701db8730330e60cc6d848eb83b56760cd9d8336768331b65439825807340183348bc3983303980304300684b676445c01a21e04b2168e1f2a7179bae3df875e425c39a09e076066021cc03b02306608c0cc24c019873206652c20ec0cc7984220cc003985b083b006608c10c06652c1d8330230330460661160033211e08c1987323c9c0760cc7984206632c0cd05b06600004632c0463cc0023052c00008c798467c00004601d85b008c52c04614b0000000001d38230e640401d8f30760cd14f076ccc0001d82304301d8cb01d8118332960ec1981183b08b08601d89af0b6271c076421c1183b282cc45893222d024c458c8c908b23cc4990cf1e6c8c7988b23cc459918126335c5a3800f6e22c7988b0e7c15749201d9201981da506648f321be0cd1e600ec033126a0cd4498330f320ec458331160ed0660f3219e86f8331c4e373c66790b06626fc8583b242c198f5e42c198397053c41fd07710b411c19805304b07600011b6412c1987980760cc6d883301b096371c04db81b0760419c0d83300db0330360cc01b0798db06600d81d8330964798198db003b01981b0e60960cc2d803b06636c207a706606c0e3c19828e41bc0d8198db0661cc2d801d80330b60cc6d94398032c058030c058196016039906f0b642c32c2d80b0021606180085818602c1184618230163cc30c05823032c0582301608c30c0582301622c0588b01608c42c6185b01608c061885a419d143982d94058242d016a06604fc8583305b1860cc058e1f4398331b616c26bd076042c0cc6d816c03b0198399003b01630c200cc859b7e00cc6183310b0660e641985b00760cc7984153e06608c2160cc1181d808c0cc3ffc08c000ec0233ddc1e0e0ec002300600460ec08c9d81d8004611608c00ec01187af881d82301d80460ec00464ec21900f004682c03fdc08c1584320e600c39802310860461c3a10c0231b600c00f6f3d9c1186d81b008c0d80181b0060080011800000000730400004616c000000461cc0008c79800000460198000006fe00232760001185b000004636c001193b000231e605010468fc71e608c7df8fb74798a0331c59f80f3e08c79837704dc7d78f870f473c5c7779dce08c7d81187982309d9dae001f0460ec1cc011a9b0408c01cc1180303983dfc04679b8258008c01802301d8430e60ec3982180000118cb0460e60860460e6041d8f300036f025e0ec2583b0e67978330561b606c1583303cc1d81b01d80d802e08c2183b0460564ec1583301183305608c2183b04603b0231960460cc6582b0364ec158330230361cc083b1e6001d8230430460564ec0ec08c0ec1581183b08b086007608c658230fa70761ccf27077b83b0560cc0f30760cc0ec6583305608c1d8232760ec1582301d85b07600780008c29b00020118073096439800000003670404636c00008cb9880231d6000467af8031b600231e6000002308cc8008c7980004008c658030b60804601d87300000000006be0468335011a0ad4000460ac08c158118cb05604632c15804622c198231160cc1188b05604622c158118290d082b046441985b0564ec1585b05632c002b00cbf0460cc08c61a04630c15800f2e08c158357049c00023015802327600200056008c05600460560231b6000ac0001180db0000011807600000001a7801181b600008ca58008c086d81b04621b606c00231e636c11806d8cb0db04600236c4581b04606c4581b1e636c1181b11603622c06c20301184b05608c2d82b19606c2d81b2760db1076002b002303630c0d82303630c00d804603c781b0560d1c11f00001193b05602301588b05601180800158011815804690c056008c002b0000000200118066000000019f80023486008c79810046a2c000000004002300ec00000001181860004618604618600000230b6046186008c0cc3adc08c018eb04600cc0008c0330030230060cc7581cbe04606608c206601d3e08c018008c22c0066023033008c1980231b600c08c421801181b1d4e01cde00004600e600604600c39808c4218231d6072b80e64000000008c0000000000e6004636c1d3e000011800e60008c0d833036002303608c0d833011801b0a2c04612c198230b60cc0d85b003b0198023006c023001e616c1186d81b419804606c65833008c6581b001e60cc0b61b606c6181b01181b18606c11833404683350046296399c0460760460cc08c6583b0231960cc000f302351160cc08c14b0000001e60ec0660195e08c198118c3408c61833008c007985b00100118eb00008000000230000730002300000007314008c6582319601188b04622c118356001e616c08c65816c008c61823186011800f30b6000000118002d80000230c30230c30008c00005b000230c30230c30008c00005b00008c0cb0000727800461cc258e470e6000000004606587582300196000008c0cb0000010046065804601ec14ce3f002306580000008c0cb004619604619600099f00464ec0230cb0230cb008c29825814c1cc12c01cc012c0181180304600608c3984b016046000a602581b00e612c1181b04630c198030460cc118c30360e6842d0e612c0481cc0181180302321612600d025803982301608c0582d8331b61cc1989970e60ec42c3983301cc1183304630d0398231860cc0e6001181960000e170008c7078def0e60008c7580023032c00023032c01b2e0006b380000008023032c05801c0e26cde7002306580023032c0008c3b6011819606d38363c000464ec06bf80d5f0118f30023) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := rdLv WT 10 64 0x40194247895c101734ca121c8032848a2ee40194241d37200e4994243881200ca12311410240194244100a12076b100650903b5e02048032848810240194240218102413e0328488200c2413361024030c24390065087bb100650903ddc065082ea30f0019420ba8720186105d4390ca1203bb100650901ddc80dcca121880dc065090e400495090c40049328487200c2ac48621942402fc3900650900bf11421942402f7a100650900be20401942402f8200ca120178218209f01942402f82018612017b9d1200ca121c8079265090e401942112c40194240897200ca123988200609942472080328480cfc8810065091c8200ca12010f208061848e390065091cf410065082ea39040194805fc72615019424720803284814ae3a4803284871d240194247208038665090e401c332848e410065090a0dc8032848507c801942405f6200ca1202fba51019424310329942461c819406509188a1032994243c08194065091040284832ac40194241957
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1290) (nx := stop_x_7) (rdH 136 8 11 6021 707 0 0x307300460400c0073009600c398018000231efe012c0006873208c0183982300319600c00004636c2000000000118000000000000001cc11819602301608c05813609301624c05819601600000073030c1cc0c30000083980b1b606580b01183980b0460e602c458000730166efc36c0a60960ec000362e36c0d80e616c1981b0b6007603303603980a170360ec007985b0461b606d71f06608c0d82d81b1960cc1181b0460cc6581b001e60cc0b61b606c6181b04606c1181b186376e6e7c25833046481c9b384b0460cc16c14c12c03b06608c198cb07608c1d8cb06600001b0f000001e600ec03301cc198258330460cc6184b04612c61833141e16c1d800f30b6fcc00d040cc018331b87000d2d8d9b800648c00302300180cc75835ae0e6066b8f80185b0030b6240e001823000616c2106600c01cc08c0185b0031b600616c4d9c000c08c6d820960030660dbf800682c01b2f000c6d800616c0182b1006003984b0b600c1188030eb06b3c01cca08c00003cc0b601a0e08cb7f001e616c1208c80f305b0000023233023233006000f30d77823000001e60000008c00798010118db006c1c08c0f30118cb00605b0001185b003008c00c9d8006a6c0012c11803001193b0060046000c45803008c1ae70030b600c1588030e604600604600c1185b040460d63803983304601980232760cc0460cc08c0188b06600d6f823006608c0660231abf06608c419804616c018004600c08c00cc0ac02303b008c2d803023107604600600ec00c01193b07601180306600c4583b0008c01800ec11803b0118d5b83b008c076505988b0e6445a0001e60398cff16ee04580006c1c00079a9b2079907608c00c11a3cc11811e6800182b0060ad1e608c018cb00608c0193b1e632c1108cc01800f300608c0001e600c7d8f304606abc798cb0b6008c298230760118a0711980301e616ca0e6491960010003cc2d8cb016c0730b630c2d8c30b630c2d8c3001e6039801180b04602c00b602c0cb00b0000003982d86182d86182d86182d861800b600039816c1182d86182d86182d80b0118618000016c0581d82306607c66a1c08c39819873003b0198231d60cc6d823677c6d8000eb0237e60000eb022b873002303b008c19b53046224d01985b06616c0cc8758118330401182e60001a7f008c2d80232ede4f9c398000342eceb808c9d800011a9b000000113c010000100460b9800231e62ece26d3df0008c2e60d33b43e0cffb38e08194f00464ec0cbb802353600000022380000902300e6208c49873046000021f81d6441184982341cd000eb0011907604683301260cc08c498330902300e65d7c19873244e00ec06608c000000437007580231960ec0231960cc08c458331160cc11934706616c1985b240e0cc00cef80eb10118db046809304624c481180731b643988231261cc1180200010bc0eb1b6004758db000eb1008c6581b04606c6585304604000001b6404609608c2d812d71b61cc09eb8db0a604614c0d8930e606c0758db046046d80000021381d602402311608c458902302eae4f3c3988231161cc11800201d6041f0e600004636c2000462e60462e60000463cc329e010802302e9e1cd3c70b60118b98230e60118b98023001d6010460000082e075809008c458231162408c0ba393bf0e6208c4587304600003ac081e1cc00312e26c19800000000000000c8387301d83313620664000398331d61cc758320e1cc01d806603b019800e60331d608c19984f00601980302300608c00c305e1cc1987580e600760ac2d84206600e60b60cc1189038330063ac0cc320e0e686da530c77800188f09b0000010000080000007306608730661cc86d82b0e6c73b17e1b694c004db10e03981b003985b11b60073559c6d87304600608c6d87300604600c0d8018609c1cc3ac0e605636c198db066240e618b748609b05630de90c4d803984b00140a1cc08c1581181cc158230c238398232961cc0181cc1181cc118018607c1cc08c0e6480c3383b0067780cc1182180cc9d83b066023000cd8171960cc0460661cc8076040cc16c06682d8330b606608c1982327606608c158230e60ec6d81d8db02b0199218330560db0000ec6d85b07636c07608c10c1194b000ec11821806d80f1960ec04607626d076a13641583b20ac2212182b00b9f80003cc1583d85b136339c2d83b216c1589ff12182b01e616c11879983f13608c1594b1e60ed05608c158230f30564ec658f305608c15b06e08c03cc15b00e32c7985b0460ac7d8231e616c65816c018230969038031b6081cc2582300632c0182301cc408600c218030000026c801800000000000000e600004632c08c90c0023090c0000010008c03b0b6008c658230b6000000008c00798a0e6491960010003cc2d8cb016c0730b630c2d8c30b630c2d8c3001e601cc019602c00b602c0cb00b0000003982d86182d86182d86182d861800b600039816c1182d86180b0461860b602c1180b046186000005b01612c01d8006608c6d80303600c6d8230361cc0cc01811803001981184b03600760cc6d84006680d8330e6012c06c00ec03301d8001981b09606c06608c6d84b0330230b2f801d800cc08c002980e60a600e60760cc06c1982581b0e614c0039973705300608c05300604600c118018230e614c3981185302306636c0181b40183304600029812c1d804b0362f5e14c258f30960cc4976f0961cc12c1cc9584b03624707901e203a12c1981181b02306636c2e5e09600c1180964ec0184b01184b00608c00c1194b09632c08c09602f4e0ec001985304b01981b0006614c06c198230860cc1180cc08c0d8231b60ec00330230a680c0414d0760a60ec2214583b06d83b0a65d9d73f07990ef10768fbf14583b2560a670383b053076495a27dc5160ec8072560761ff82ce08cb938535bbc1d8230a61e641d8230a608c1da14c9d8cb5160ec1183b5afc11ad6e0ec6583b29687783b1960ec118530460ec6580a6096053007304b03985b9c02580302300608c00c11873096007304b0361cc014c04b03607301b09608c0d823481c198398258db03600c198826d0039a1ae0a620cc3986d81b0e60cd4583b143983b1b61136007ee002dbe1cc1981ccb981197304612608c39a1ae0460cc6d8730369a3873066007300a60960ec000236c0d80e6027bc0d83b006c398258331b60001e606c0cc0d8330360b606606c198001b4ebc798db06606c000ec03301d8001981b09606c06636c25819811971f000ec006604601b612d10030000db200601cc06d80304300606c00c0d80e600d80308606c0180363ff80fbc39a36c0183981b19600c118030460012d70db4618db03608c018eb046006d8331d600c2d8030460cc6d84b00636c0183304600c6580304600c65800601d803511600c1180311600c79a08c003006648018230669038030b64d1c19910730330e601d8330060198398c300608c018c340730660960cc018218030660060cc7f701f387301b0003b41981b60cc0d81d8001981b1033046033036c2581b0e601d83300600330960cc258000118db0118cb0008c6d80000004002300cc2d80465160231458000000003df046029806609600d80cc0d883b0001981b06606c298198230860cc118198cb01981b60ec00330230a606c1981b0660cb0160cc06c05830c01b01606580580e600760cc05812b006180012b030c058230c301681b04602c1181b06d819602c1180b04618602c1180b11602c4580b04625606c2d80b046030c0581d819806cdff00cc0d8330360cc00d833036000cc0d81981b06601b01606c1980b00661b601b18603608c0d96170db402bfe001e6016c6d8b6713ce16d001e60e636cb33921361cc2d80073096b338031b604b2383982180308600c00026cafb8018000000000007302d80304612c6d83984b1d60e600c1180304600c6580304600c4583980304600003980303ac6d80118db04680057bc0003cc0b608c00eb008c007980e612c198eb00000015e71360cc00000000003986d839a01d8331362066001cc198234018330063ac1181b612c162706608c018234b600ecb0783300608c01923006603b00e600cc7582b3e0e60cc12c06606c800ec1585b081981b00e60360cc6d807301b1d636c003980530e62c7e0a60000015df0036c000730a60036c0000003981585b09606c1182582310825803046008029812c1582309608c0182327612c01804b03622c2580304600c1184b0462b7e14c2585b0960ac425807302581cc2d84b036212c0e608c159701cc8db046000079816c008c6d8232d7c007985b008d0186d823203cc16c000004636c08c80c118003cc2b6e08c00001e60000008c00798002319608c1b600aeb81181e602319608c0b600023) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := rdLv WT 10 64 0x5204019424440803284816f0401942d21e0401942d222040194210ae401942052d0200ca10297200ca12014b90065090087114200ca12010c40805090085c8032848206e3ac80328487200ca10bb4390065085da010c1006539512010c1006509069dc80328484bef08c80328487209f019424620827c0a12010b904f80ca12258c100650871a1c827c0650871a208032848a2ae4030c240917201861230f420186121c80182c3090e4030c241137201861206db90120186121c8061273090e4030c242057201861202bb90a08186121c80604d3090f02018243100c12010b100c30901a5c806184831ee403eb61848720186104543900c3090755c80618482eae4030c243177200ca129343920080ca121c8079665090e401942692c032848c79c8032848c7a2840194247a00304ca123ce0328480cfe7800ca123cf0200ca123d04019424021f4104f80ca123d04030c2479c807da65090e40194247852c112580ca121c8032848f0738
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1290) (nx := stop_x_7) (rdH 136 8 11 6665 893 0 0x4632c0180464ec006008c6d8209602300600232760060eb00230000fb780187300643991af8230030461cc25803008c4018758452e00597102306640046bec07d1c023039ce0e604612c1cc008c2d844ce08c0399730461cc0462760e608d04b0e6008c0e608c00c20e60460a0e6088fc0b9804622c1188b0460f9f973408cdef9b570bf3afbeb1b94ff0730118731730231161cc0231965cc9d9730235236d537d0398118eb332e08c659731e641189116001a5e2efc0023223c0b1e1cc75a04630d02315bd186888234398008cb980f9b81187301cdf39ae0460961cc008c0e608c658032e6011a096a6b81cc0023022c455e112f8058700ace82041000046181800001f2f008c2d811ccf01183984b299e1cc00119db0000020280118cb04632c02311608c4582307c9ceda1cbf6d3c11b1bebebac5ea638cb02319608c22c008c618231860082318608c56f1861020800023076c00000f8f8204731c023635c12d4bf3b60008c7580000005670000003e2e011817cf0e6a5b80000230c30230c300000230c30230c3000230c30230c3000001185b0230c3004606602306607c3c11800331d6220f011803023000cc008c1981193b0460cc002308b00198008c658230063ac0cc1180cc0230660231b606c0448e04606c00f83811833162fc298230a602310860462afad3086446e04600c75811801806c00c0d85304614c00118db002000008e5b8046c5b825a95e00000002ab8231d600001193b00011873002000003dbe072bc02300cc000000054f008cad80231e6040a0118f30b6080231d60004632c018db0400000000007b5c008dca700616c0046c57825a94e0000000002a3823029804603b0460cc04601982307b3d45a011853066046c538479c0cc046076033023394e14d0660464ec198db06616c198cb06616c19804632c1d811822c19800118530460cc0087f0460cc29f833e04630c198118c30a60460cc0f638046066046033008c03300464ec118003300118198004603301185b066002306607afc208c19808c019802327608c19845819801181981180cc011883304606601182b0011a8b019800000000f5b80046c4f829a93e000023030c00023030c0008c30c08c30c000004616c08c30c008c018db0004612d8000393e0118076000000029780118cb0118eb000463cc08008c2d8723c000460db00008c06d80000008c2d81004606d800463ac02000000527002301b0460060230060cc04600c0007602301d80d95b03b0004611608c00ec008c0036c00000432e08c033000000147c0118eb0230db000002302b008c1980008c076036008c07601194b003b0010460ec008c1d8db04610cb82960ec02307608c45823052c118e4b83b0460ec1b603b01181d8231160ec046e4783b50230b60ec1b60ec7983b0b60ec0231960ec7990462445800118db0460ec008770460ec28b832e04630d0231860ec0461007601180760046036004616c00ec004611608c1d801180ec0000000008c03b0004600c300001181860004618604618600000230b6046186085bc0000fc380230b4c11801360a6a4b80118b4c000000a1e011a0b102008c9d81020231e6000823849c01811800380fc298037fdc1d87dfc7c3c25b006246046e43801b50e08d89715e701d801bc1e3ffc4b600c0118530460ec02314ae25b10de08c1d823141c18f417093803011aa00c411a7f1c018cb006f6f90230064ec65a5b20ec798031e60ed36f00632d008c65803849d2d8030046803419e046805c018232000701b8533fdeff3a82300632c018230064ed058cb03eeefb787c1c20b0061b600c79ab938031e600d411801823623d8872bbe14d48f7abc00de071fee20b0063ed02319600c11803519680230a62ebc023149e20b10ce1cbc27f830e040234b600000008c15b01193b0801c7f008c03b10463cc0011856c000000009ee00080bc0004617181c770118bdf89b521c1dff0118b8c00000027782828008dd1840463cc0000007f7c0fb380230a0c002305614c15a8fef538008c5060000004e7020170fe380118f300464ec0118f30e1b80020400003fae08e0580011844608231e6048e378046c3f829a8eef4f8008c44600c7d80400000009be000809c021001f5f00460b5801193b0118fb000465edc15a8de0efb808d0063cc01185ac000000009ae00201f00004611d8004601d83bde02311d800000133c00119430046e2c20231e6000232429909008dfaf0161f571eff7bdc098c0586d81185305608c15853056a33bd2e02cf0f8230163fbc4c602c01180b046002c523898c42f82301608c4c701608c90a6008ca1bf5e02c9d8cb4c602c1180b1f608dfd80b1964158f30163cc15aeee02c6580b01180b19602c00011a630001fcf0008de180460f9800463cc082361dc14d45f7a3c00461f30000000025f811a0ed448046fd780b4023405a80234c680b0fa78f77bdce028602c40c058f320608c058cb01608c0593b28632c719c1582300ec05bc8e046ef380b1e64158f3056a0780b1fce143016008c05823016008c058cb01608c058cb01628fc286215c1180b04625b80b13b2f6f8a950231e60463ec444a7d78a717dc576b9da7f30debd7ab7ea2bbd0e3bbe899f150e4f0e170d1f174e04278727095e0bf940529c4f6b7cc33af4ead7a89ef3f8eeb80d17173e0423871f094e0bb9204613b1f60231e6527739049781183b44808d0168230161109ac0582d81184d82b02300ec1180f300b3f7c1180f3016008c05823001628dc4d602c83f1e608c07980b411828210f301658c7980b27632c7980b04602c7d8231e602c6580b011a32c7980b04602c7d8231e602c6580b00010008c2930008cbcf82b511c118f300118a4c00000093e004202303cc04658c000001080200004610d8038360460001e6004600f3000463ec0200008c0798a4241180b04680b0882c602c3cc08ce2382b0232f2e50fc7980b0118f30463f5c7e782c602c08dc37016a08cabbb9540f016007981180b27632cb180b0008c05823001628bc2c620dc82f02301604624b80b04602c6580b04602c6580b0000011819600c2faf1ead3a80e00460cb000000118196004202303ec280468f3000000023032c00232f0e0ad3ff002306580000289c0023032c0008c32c08c32c058001f601186581186580000008c2fb00463cc0118076008c03cc000004603cc1d770eaf80008c9d81d4f04603cc751c0118fb0046075802301d82306600103cc1d608c2d81985b003b01982300eb004632c1d804632c19809000f306601d608c198046003cc000eb0db0360230360cc0d80008c6581b04606c658330460360cc000020003cc1985b06606c2d801d80cc008c0d8c303608c0d8c30036011800f30b600004636c2001185f600000082301e6011807616c0118cb04616c000000011800f303ac008c65823196001000f30b604632c0b6004630c118c3008c007985b01d803043b390e0061cc0cc3980760cc01803304b06600c10c01833003066413811fc0e60cce579003061da20cc2d8030b68330068398030e60cc6d8031b61cc25800030eb01cc0185b00636c018f3599c39809600c398030660000306600c7580039801823000626c20036fbc398030001cc198018730960000607302300616c00c6d8030731207003876002580000181cc709c01800e600c11880301cc00c6d80185b120700603984b0030e606c0000c0e603600e1d87301d823066100009b38fe0460000000000398331b6000007302309608c0182300304600c1185360060000000080e608d4d804d800173700398018cb00000e600ce57884b0e6396e14d80310cc00608c018230717d4dc3300341cc018a1cc2593f70e600c1187304600c118019081184b171e0011903e04770e62761cc00c2d8031962e5e705c258031961cc00c39803196001804632c398118cb002582300301cc008c0038ae0060731bdf0061cc08c0182300e6046200c0073003008c00c658012c018730030000230060cc204612c0389e0230330230a611bc8118030e604600c004614c118530046014c1980232760860004118030e608608118030e608c0ec11801804604b0002303b0461cc401188ce0761cc10c04118030760360ec000046801a08d1001853006828429b0061360460f300608c26c2993ef1360068fc714d803004614c5c38046287c53600c817022f87b0f3385e5c9cdff8534dbc803011900632c019f5e6f9c08c0193b196a6c01808c6589b008c6580300012070e60a609601d8330460cc6583b04600000226c19800000000000000e609600060000e606c0000c0e60365b9c0960000d0e600d0e600c1cc1189038018230363cc001cc00db0443982307303608c0d93b0e632c029821cc4580e606c7980089b036000000000000003981980018001cc198018730960000c03992c702580031361001a1cc0187302300636c) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := rdLv WT 10 44 0x20056a848620056994243900624224310065087ca1c0650902470e40194246081c1007ccca121c803e66509188200c0d4486200c0d448c3900650816a1c8032840b5188200ca123095e080328db89188200ca12301ce08032848166e40194240b3c41006509184b31401942461e84019424620803284809ef4200ca12027c50803284819b0401942b21e8401942b22284019421e6e401942056d4200ca102b7200ca12015bd080328480571400c13284872161019424390065090985e80328480cee4018aaa848723f90194243900650a9ca1c80328480eaf0200ca1203ac100154ca121e040055328488800ca12048bc08032848c45200328487
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1290) (nx := stop_x_7) (rdH 136 8 11 4256 1140 0 0x758db00231b608d69804622c1188b1204601cc6d957f0e6208c4587304600003ac0d5e1cc00008c6d808c6580008c6d8119698000118f310c380442fe008c039829aaee16c08230e60119698023000000001a9c1d636c008c6d9008c458231162861c08c0398db2ade1cc41188b0e608c00007581a7ca01c039920b808c6d82340026d0bb811801cc6d800000398db0398f3039804632c3981188b039811800001d60000398006da16f046000ec06606c0007581a5c39800040db001181d80460cc6d93cb80198eb01b06725f8db4258118427e00c006711b801811a5b0030046006116006600c046883c01a40706600324610841988230061d608c00c6580309a3c000231960231d6001184b60000463cc429e000e9f804601d85b0202312d8000000001a3c04600c008c01823006023000c9190a3801800ec0181180304600c01180ee68f00302319600604600696c00c11801845803007600c04600c49bdb99dc16622c499116812622c7b650a78459d37743dbaf6a9c49b25ebffacaeaaba116a20498d3f17ae045811ce1e1c34383fe24d0973438031260cc00601d800600cca147006066e97801b53e24d93f166f00ec1980300cc0930660960cc018218030237c498198cfe0fbccef34380309306680311600c4590063cc48d39ba72f4dfe0ce6ef00735fcd6e049cd3e00c3983399bc1cd1ff80760cc13601981da84dd0666fbcdd38c938730330e64c5c841d806608c198db571f0660e61d6d238331b60cc1cc1982306632c1982307608c198cb07608c1988b06622c19823240e99f83301a6e1cc198a670e60ec87306646b877f067719bc1ef0398c306608c198c3439803b749c01864dc03300304636c018330063ac118331d60330e606608c0181180300199c1983ce08c075e66f003b21139384cfc1980313578398330060cc0030033006066000c2d8420cc01807305b309e00cddb83300696c2003246100608730061d608c481c01839803b046b3380306600c7582306608c0661cc06600c08c01823003046e8f807300cc0031d6080cbe073003b05616c2134701985b26e706600c3982d8330060cc00300330060660019084cfc20cc01cd4e0e64c1c00c39833000648c2019803408c0185b003075801180b04602c04980b12602c0cb00b02fee1cd54f01604601624c3980b00758065818601d60618007586180b04606580b01180046185b01616c06183ae67f04648e12f745c758398018198018eb077c1180182306612c08c0181180304600640cc1d70031d733f81180b023016123224d016839a3ac1180304630c05803011803066001806600606600608c0018c30801980318602c0187582315fe006046000c918400cc018eb00608c00c00000849c0967cc83836c03b06600c006d801b00610c0d8030233c0d8330c9e0e78075833446e400c6d8803300680d803007580306600000060cc01a5970660063ac3984b1d600c11928380300eb191c08c0018db0800d0730063ac06c0180008c6d8000422e0011b1fe0a6aa3811882c00000031f8002319600c1b600020230b6000230060230030461b600c08c11ef80180d81087801ccbe4b1ec8f85304600c04649fe00c08c63719622370018eb00181b00608c000608c0180230660398330e6436c158738f5c10838db006003981b00e616c93dc6d81cd2d71b61cc118018231b607303607300604600c0d801841cc3ac0e6967e5971b725ba49f31e7c72e1ce2570db413606d9507fa26ce139b9701cc1b624ee409c8136240ea6ce967801cc7599f71b63cd27719690468cb47991365116a036c0398db179e297c90e626c8c703178731d68398c341cc60f461a9036c3991925e3c701b707b873036c018730030e61b606c07304600603980db00604600c1225571b61cc93bc6dc98e45f8c4e3ad206c60741bf1b63ac01b600c118db02300634c0182300634c018eb23bf003000000db41de00616c08db00e6036c0181180302b3c6d8000081d606d2838db491e3ad1dbc71e32e24f0db1963ac81b630c65a839d186741db8f1d6c7b86daa7e407cebf19651863ac61958e1d61b60658148c1e30c8036c018eb1036c018cb490e475e0060000020df10236c758018eb645c06d80304300606c00c0d83ac06c00c75803600c2181b00609036303a1d606c11819602301b016023006c05819601601cc06d53701604601624c3980b001d606c1b6006580061875861875861807581b01181b06d819602c04618602c1180b11602c4580b04640d85b01616c06180d8eb006c1181b04603602c75c74e006e0d70e606c8730363ac06c61803003ac01b00610c0d80300ede06c1c704601b00304600d80304606c01801b0e606c1bf0236c7586d8eb06608c06c1d82301b0663ac92bc08c000419e0236c0003b001b600001d605f70e60010231960118ad80008c15b00000418e073fc0230b6011900761cc0000000002f7823025804603b0460cc0026d05f81180090780000000000e60cc6d8481c1cc19804632c1d81188b07306608c000e612c04600c658018cb00608c01823000304600c1184160061cd73700650730a61cc29aa5e403c41600c1180182302800002f39247703ac11a0b000024770075804600c08c0180eb00636d006008c65803011803196000604600c08c25b0458031e6823006a22c0182300673dc1d60e60661cc0cc803896c0185b20cc2d833549c0182300304600000002ef81d61b600c04606c00c0008c018cb00608c018cb00604600c1181b000622c0182300622c0182300304606c01823036105808c00c1185b0236c3980db00604600c0d80181b0000001d605d70e608c00c008c01823000304600c118536006000e600c1180000730a636c1cc29aa4e00c2d80301180319600c118031160e600c1180000000073006903c36c0d80231b608c06d853011801b0b4c04609608c0db0a604614c0d8458023006c008a70eae173c1b702319606c9d84b008c0d8cb1b614c1181b1d608c6d82319606c79810236c2d81b0b61b606c6181b01181b18606c008c11fb8258002304b01f9f0468e1c8bbc258230a68b1c227f00462e395b04b04632c12c008c9d803096001184582582341cc25808d20fa407473f1f384b241f04632c1989d95b096000460760460cc08c6583b0231960cc0460198231160cc08c4583302307e5cada02373bc258336a3c11806616c8330b6537c01d80cc008c2582306604630c258118c30660044f82306608c5bf06bc096011847de09636c12c04627609600011825802327612c003f1e0460cc8b9c258230e629ae14d15f844ee0016dc100461698001f870008c3984b2a1e1cc00000000b5e011a0b023276000200046104b10060cc08c018004601f7f00306646ce00c1187309600c118eb08a7c0118b4e4ec00c02300319600682c00c08c9d801801180184580182341cc01808d11b8031960064ed0593b006046511b8a12d00632c41632c018eb2247082c0000c118030460fbba0b77600cae5e2c6fe45bec77b1ce58fc25aa0e82c018e6f04600c11801904632c00d465b15b889bc08c258bc700225c3a7823167c1a7) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1 ++ stop_d_8_2 ++ stop_d_8_3 ++ stop_d_8_4 ++ stop_d_8_5)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 364 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := rdLv WT 10 28 0x10065090245c8032848c3d080328487200609942439006509019de04019424390065090085c827c065090e4030c24310065090c5dc8032848f3881200ca121c8032841750e401942402f7200ca1238e40ca0328487200ca1490e401942404172005f9942439006509032dc80328480dee40194240537200ca12025b900650900fdc80328409d88032848132e4019427310065090e7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 364) (nx := stop_x_8) (rdH 136 8 9 2989 0 0 0x59f8075942e0231b608d6980201a4dc08c0398db2eb8730235a608c49873046000002de0eb046e4c758db13b050758231f63cc180608758231e6000ab3eb1c1d6a0f4dfa59d2d80092f7b648d0df0cefaeefe3adcbdc9db3d8bd89d73c9ee8de96c7b648c079e3471478eb4b609190786fc758b3857b93acfac707593b4b734ea93b4b63ec79825ed8f3246a479aadea81d659ed67bdbac702a9bc75a93b4b78db27682e95c75a0ba079ff1d736e1b682dc98db1e672636c79800493b931b63cd67f1b63cc6daa17df3c75b8fb8b987c6dae393bd19d058e4c6d8fb43acdfc6d8aa03ac6d8cfc50e3ad0588d8eb1b640e1b70af853810758237b61d6008cad8232b63ac1193b21d6012608c498231d608c7998d8758c6d23e0468570758d8e1cd6fc7590e63cc3ac1cc08cad8231261cc1180000000ab823ac1189d875804ec02311608c4582304ec08d09e0eb1afc39adb939c13b04622c3982300000053c108758232763ac118f3102c21d608c798007582313b2cd3a5bc11aa540758135e04edd18231e674608c79802311608c4582308d7276e8c08c79a96e08c799508f07ef6eeee08dc3dadd85d6bc22389d82308b0463ed1d62470463aca885e207878e337001ff0d7851c27ca08c2095f09d804622c1188b046119e4ede188377af046e0ed5ebfeb4e4df04ec118458077e32f001f70d382313f0971d648231d608c13b95f0463cc3c30463cc11a8f30463cd47f208c758231d621f0463ac90463ac1191b608c04af8809d838b0463cce2c118f308b04622c11827620bde9c118f3525c118f32b7f86dacf827608c22c0118eb1178231d6408c6d8c9c007bc33e08c4dc23d5555542204ec7d912f04ef2eededeed4ebdeb2eaa4d704ec84e4071db8c7c8fb44fe09d8f3865c7d89784383ac008d7d8235f6001e6408c75800079816c11801d6011800f30421d608c9d84000f3103ac118fb03ac5521cca4a9b00030ac4d8eb0798731d634f963c99e1cd4d813603af18b89dc39a9b1330e626c77c0938730f3267f50e6ade93b25ba873276a6c7988561cc7989b0eb21cc1d603f0e63ce159023cca1cd207985b2763cc9d8f30e649466807985b1f6000200798731d6001e602d8fb1e63ac08f340398e9c61e26f0b68cc007985b203ac40465cc11973000d2c81180eb1e634b961c3981197304624c398230a0a0eb0462760a0eb0463ec7982d2c1d608e1580000023e00758aa0e64948600101a3c003cc05b01cc73e30713385b486003cc2d8eb0f321cc7585b6461e64ec200028f30b63ac2d8fb1d60f30b646da951686da8b000c1312828fa8b931c79a8b079883e3ff25636c5fe25f256a2c075c9587988b83f8eb51b6a3ac6d8798db276a2d25c6da93b1b63cc4131b63cc6db2351f51751d636c7592b0271b6283cc2da3ac798732a36c398f382636c39a03439a40f30b64ec7993b1e686da030403cc2d8fb0010002bf807980b60398fb1e63ac08f3416c6d8bdc4ae16d01800f30b6aa924a580059189147d45d097e3cca581e655475a0f327652d1fd527652c7d8f304b230f3826a4171fb8e5c5de24f21652c073c8587988783b8eb216a3ac8580ba504681027601188b04622c11824ee0d82311e608c8f349d83cc27608c22c038f173800e38231e608c41c1bc759208c75952a08c0f3106c118f304613b4118eb0463ac01e282310f30463ac211e61013b1e64ec0000f304609d80001e62761e605b00e1c1196f8fb1e63ac08f34011800f30b603ac404632c118cb0003ec8118121cc08c658231261cc1180000006700dfc16782470eb0464ec1183ec3ac118f30eb0463cc01f800eb10118cb04632c000fb20460487302319608c49873046000b5c3ac04676c000be0843ac1193b087582301f610eb0463cc075823236c3ac8cb436c6580047d8c328eb436d28cb00014b8007d8eb1863ac15c61875a30d40eb1b64ec45e46593b18603ec618f3186a3cc618f3409c618fb29718650eb248cb0008fb18651d6aa51960082970001f63ac618eb04f1861d68c3501d64ec43e46593b18603ec618f3186a3cc618f3405c618fb46194008c6582319601188b04622c11824ec7d85046aa32c08c658000fb07589d807d82318608c11c618eb24118eb0468d3411a34d046007d8231e608d1a63cc118f31a601e08c4ec11943ac92acc0023ec4798eb248f356600000fb1d6d6c3eca0e6491960010003cc2d8cb016c0730b630c2d8c30b630c2d8c301e63ac0f30b63ac21087985b2761000f30b61d616dad8fb1e616d55249ab000b5b12491e66ac0f3555529ab1ad81f65073248cb0008fb0b60399242d8cb01084210fb0b66ac001f63ac2d83cc1d6439a16c7587342da30d0b68c327616d18685b27630c07d85b1e616c3ac2d87985b) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9 : 28 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := rdLv WT 10 1 0x80328486
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 28) (nx := stop_x_9) (rdH 136 8 5 64 0 0 0x1552493b000b132aaa949d8c4c49247d93b048fb5) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 8607579848673578176
def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [10, 17]⟩], 18⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 48) (p2 := 50) (p3 := 51) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127160__k13

theorem PEqualNP.Outside.V_meta_127160__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8607579848673578176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8607579848673578176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127160__k13.upper, PEqualNP.Outside.V_meta_127160__k13.lower⟩
