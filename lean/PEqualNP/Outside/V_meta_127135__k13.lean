import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127135__k13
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

def WT : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xecececececececec,0x4c4c4c4c4c4c4c4c,0xc8c8c8c8c8c8c8c8,0x3232323232323232,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xeaeaeaeaeaeaeaea,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0x5454545454545454,0xc0c0c0c0c0c0c0c,0x3030303030303030,0x2222222222222222,0x4444444444444444,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xff00ff00ff00ff00,0x50f050f050f050f0,0xeecceecceecceecc,0xaa00aa00aa00aa00,0xaa88aa88aa88aa88,0xfaf0faf0faf0faf0,0xaaa0aaa0aaa0aaa,0xa0aaa0aaa0aaa0aa,0xcfcccfcccfcccfcc,0xaa00aa00aa00aa,0xf000f000f000f000,0xf000f000f000f00,0xfaaafaaafaaafaaa,0xeccceccceccceccc,0x3222322232223222,0x5000500050005000,0xa000a000a000a000,0xf888f888f888f888,0xff220000ff220000,0xfff2f0f0fff2f0f0,0xd0f0f000d0f0f0,0xffff0000ffff0000,0xaaf0fa00aaf0fa,0x7777000077770000,0xff88ff88ff88ff88,0xf080f080f080f080,0xff000f00ff000f00,0xf0800000f0800000,0xf7f7f080f7f7f080,0xff000000ff000000,0x777000007770000,0x7777700077777000,0xf0f08080f0f08080,0xffaa0000ffaa0000,0x7f2a0f0a7f2a0f0a,0x8080f0f08080f0f0,0xfaaff000faaff00],[0xfaa0f000faa0f00,0xf0f0f000f0f0f0,0xf0f00000f0f0000,0xffaaff00ffaaff00,0xfaaaf888faaaf888,0xfaa00000faa0000,0xfff00000fff0000,0xfaa0faa0faa0faa,0xf2a0f2a0f2a0f2a,0x722072207220722,0xff220222ff220222,0xf00ff000f00ff00,0xff22ff22ff22ff22,0xdddd0000dddd0000,0xffffccccffffcccc,0xc0c0f0f0c0c0f0f0,0x3333000033330000,0xf8888888f8888888,0xf8f8f8f8f8f8f8f8,0xff550000ff550000,0xf8f80000f8f80000,0xffff8888ffff8888,0xf8f88888f8f88888,0x7070000070700000,0x7070707070707070,0xf0f00000f0f00000,0xf0f00000f0f0,0xf0000000f0000000,0xf0800000f080,0xf08ff880f08ff88,0x8888f8f88888f8f8,0xf8880000f8880000,0xfffff080fffff080,0x8888f8888888f888,0xf7f00000f7f0000,0x7700770077007700,0xffaaffaaffaaffaa,0xaaaa0000aaaa0000,0xaa000000aa0000,0xfff0ff00fff0ff00,0xfff8ff88fff8ff88,0x700770007007700,0x808888808088888,0x8f88ff888f88ff88,0xf000ff00f000ff00,0xfaaaf000faaaf000,0xf888ff88f888ff88,0x8888ff888888ff88,0xf8f8fff8f8f8fff8,0x7070007070700070,0x7222722272227222,0xdddd8888dddd8888,0xfaaa0000faaa0000,0xfddd0000fddd0000,0x222022202220222,0xfdddf888fdddf888,0xfffff888fffff888,0x222222202222222,0xff0f0000ff0f0000,0xaaaaaaa0aaaaaaa,0xf8088888f8088888,0xa0aa00aaa0aa00aa,0xff55ff00ff55ff00,0x2aa22aa02aa22aa],[0xff070000ff070000,0xaaaaaa00aaaaaa,0xff0ff000ff0ff00,0x222002202220022,0xff000000ff0000,0x7722222277222222,0xff888888ff888888,0xf0f000f0f0f000f0,0xf2f22222f2f22222,0xff0aff0aff0aff0a,0xa8a88888a8a88888,0xd0cfdcc0d0cfdcc,0xf500f500f500f500,0xf0fa00aaf0fa00aa,0xffc0c0c0ffc0c0c0,0xfcccfcccfcccfccc,0xc0f0f000c0f0f0,0xf3300000f330000,0xc888c888c888c888,0xf333f000f333f000,0xf8f80888f8f80888,0xf2f20222f2f20222,0xfdddf0d0fdddf0d0,0xa888a888a888a888,0xaaaa8888aaaa8888,0xfff0f0f0fff0f0f0,0x8aa88aa08aa88aa,0xc0ccccc0c0ccccc,0xf0000000f000000,0x7ff000007ff0000,0xf8f8f800f8f8f8,0xff880000ff880000,0x5555000055550000,0x88f8f8f888f8f8f8,0xf8f800f8f8f800f8,0x8fff00008fff0000,0xff000000ff00,0x70707000707070,0xff880f08ff880f08,0x70f0f00070f0f0,0x80f0f0f080f0f0f0,0xff558800ff558800,0xfff08880fff0888,0xf070f000f070f0,0x70f000f070f000f0,0xf0fa0000f0fa0000,0xf8d8f8d8f8d8f8d8,0xfaf00000faf0000,0x7777002277770022,0xf0f000a0f0f000a0,0xa0f0f000a0f0f0,0xfff5f0f0fff5f0f0,0xf0ff0000f0ff0000,0xff55f050ff55f050,0x7777707077777070,0xff00f000ff00f000,0x7272707072727070,0xafaa0f00afaa0f00,0xfffff000fffff000,0xf8880000f888,0x888088808880888,0xf5550000f5550000,0x8fff88888fff8888,0xaaa00000aaa0000],[0x555000005550000,0xf0fff000f0fff000,0xf000f000f000f0,0xfff000f0fff000f0,0xa0aa0000a0aa0000,0xf0000000f00000,0xf8008800f8008800,0xf8008800f80088,0x88f8888888f88888,0xf000f0f0f000f0f0,0xaa0aaa00aa0aaa,0xff888f88ff888f88,0xffaaaaaaffaaaaaa,0xf0808080f0808080,0xf0f0f000f0f0f000,0xf8f8f888f8f8f888,0xf8f888f8f8f888f8,0xf222f222f222f222,0xf2222222f2222222,0x22f2222222f22222,0xf0000000f000,0xff0a0000ff0a0000,0xf0aff0a0f0aff0a,0xff0a0f0aff0a0f0a,0xaff0a000aff0a,0xff0a000aff0a000a,0xfcfcccccfcfccccc,0xff0a0000ff0a,0xfdccfdccfdccfdcc,0xf5f50000f5f50000,0xf5000000f5000000,0xfdfdccccfdfdcccc,0xa00ff000a00ff00,0xfa0a0a0afa0a0a0a,0xff0a0a0aff0a0a0a,0xf5000000f500,0xa0aff0a0a0aff0a,0x55ff000055ff0000,0xfaf0aa00faf0aa00,0xfafaf0f0fafaf0f0,0xa0aaaaa0a0aaaaa,0xfafaaaaafafaaaaa,0xfaf0f000faf0f0,0xff50f0f0ff50f0f0,0xf0aff000f0aff00,0x5500ff005500ff00,0x3f3f00003f3f0000,0xff0cff0cff0cff0c,0x8aa08aa08aa08aa,0xf3f30000f3f30000,0xfc0c0c0cfc0c0c0c,0xff0c0c0cff0c0c0c,0xf0fcf0fcf0fcf0fc,0xff330000ff330000,0xfcccf000fcccf000,0xcccc0000cccc0000,0xfccc0000fccc0000,0xf0a0f0a0f0a0f0a0,0xf0c0f0c0f0c0f0c0,0xfcccccccfccccccc,0xaaafaaa0aaafaaa,0xccccfcccccccfccc,0xfaaa0aaafaaa0aaa,0xff00ff00ff00ff0],[0xfffff0f0fffff0f0,0xaaaffaa0aaaffaa,0xfaaaaaaafaaaaaaa,0xcccfccc0cccfccc,0x5500550055005500,0xf3330000f3330000,0xa222a222a222a222,0xccc0ccc0ccc0ccc,0xcccffcc0cccffcc,0xffff0000ffff000,0xff0fff00ff0fff0,0xf500ff00f500ff00,0xc888ccccc888cccc,0xf5f5f0f0f5f5f0f0,0xfafa0000fafa0000,0xcc88cc88cc88cc88,0xf0a0f0a0f0a0f0a,0x88cc88cc88cc88cc,0x8888cccc8888cccc,0xff000000ff00000,0xfff0fff0fff0fff0,0xfff00000fff00000,0xf00f0000f00f0000,0xffff0ff0ffff0ff0,0xff000000ff0,0xff000f00ff000f0,0xaa0aaa0aaa0aaa0a,0xffff0f00ffff0f00,0xf0ffff00f0ffff00,0x4c4ccccc4c4ccccc,0xa2a22222a2a22222,0xff0affaaff0affaa,0xfa00aa00fa00aa00,0xaf00ff00af00ff00,0xff0cffccff0cffcc,0xf3003300f3003300,0xfc0cccccfc0ccccc,0x888888808888888,0xa2222222a2222222,0xf0ff0f00f0ff0f0,0xaa0aaaaaaa0aaaaa,0x22a2222222a22222,0xcc0ccccccc0ccccc,0x3f3300003f330000,0xaa00aaaaaa00aaaa,0xf00f0000f00f000,0xf00f0000f00f0,0xaaa00aa0aaa00aa,0xfaaaffaafaaaffaa,0xfcccffccfcccffcc,0x55f0f0f055f0f0f0,0xf0fcfcfcf0fcfcfc,0xff0f0f00ff0f0f0,0xffff0000ffff00,0xcc888888cc888888,0xf0a0a0a0f0a0a0a,0x88cccccc88cccccc,0xf0fff0f0f0fff0f0,0x88c8c8c888c8c8c8,0x5500f5005500f500,0x55f5f0f055f5f0f0,0xf0f00000f0f000,0xf0fffff0f0fffff0,0xf0f00000f0f00],[0xf00000f0f00000f0,0xc8c888c8c8c888c8,0xf5005500f5005500,0xf800f800f800f800,0x7000700070007000,0xf080f080f080f08,0x7700000077000000,0x8800ff008800ff00,0xff008800ff008800,0xf0faf0faf0faf0fa,0xf050f050f050f050,0xffff00aaffff00aa,0x5050f0f05050f0f0,0xaaaaa0a0aaaaa0a0,0xff00f000ff00f0,0xaaaa0a0aaaaa0a0a,0xaaaaaa00aaaaaa00,0xaaaa00aaaaaa00aa,0xaaa0aaa0aaa0aaa0,0x5fff00005fff0000,0xffa00000ffa00000,0xff5f0000ff5f0000,0xa000ff00a000ff00,0x5f5f00005f5f0000,0xffa0a0a0ffa0a0a0,0xf5ff0000f5ff0000,0xffff0a0affff0a0a,0xfff50000fff50000,0x8cc08cc08cc08cc,0xff0aff00ff0aff00,0x808cccc0808cccc,0xfafa0a0afafa0a0a,0xfaf00000faf00000,0xaf0f0000af0f0000,0x50f0f0f050f0f0f0,0xaa000000aa000000,0xa000f0f0a000f0f0,0xa00aa000a00aa00,0xfcdcfcdcfcdcfcdc,0xc8c0c8c0c8c0c8c,0xf0500000f0500000,0xf050f0f0f050f0f0,0xa00aa000a00aa,0xfaf00aa0faf00aa,0xfa00f000fa00f000,0x5000f0005000f000,0xaf000f00af000f00,0xf0a0f000f0a0f000,0xf000fa00f000fa00,0xc0c8c8c0c0c8c8c,0xf0f05050f0f05050,0xf0005000f0005000,0xf00af000f00af00,0xff00ffaaff00ffaa,0xf000f0a0f000f0a0,0xff005500ff005500,0xf000faaaf000faaa,0xaaaa0000aaaa,0xf00afaa0f00afaa,0xffc0ffc0ffc0ffc0,0xffc00000ffc00000,0x3f0000003f000000,0x3f003f003f003f00,0xc000ff00c000ff00],[0xff0c0000ff0c0000,0xf300f300f300f300,0xf3000000f3000000,0xc00ff000c00ff00,0x22aa22aa22aa22aa,0xfcf00000fcf00000,0xc000f0f0c000f0f0,0xcc00cc00cc00cc00,0xfcf0cc00fcf0cc00,0xaa22aa22aa22aa22,0xf0fc0000f0fc0000,0xf0300000f0300000,0xf030f030f030f030,0xffff00ccffff00cc,0xf0ccf0ccf0ccf0cc,0xcc00cc00cc00cc,0xf0fc00ccf0fc00cc,0xf000fc00f000fc00,0xf0003000f0003000,0xff00ffccff00ffcc,0xf000f0c0f000f0c0,0xff003300ff003300,0xf000fcccf000fccc,0x4ccc4ccc4ccc4ccc,0x3000300030003000,0xffff0aaaffff0aaa,0x2aaa2aaa2aaa2aaa,0xccccccc0ccccccc,0xaaaa0aaaaaaa0aaa,0xcccc0ccccccc0ccc,0xccc00000ccc0000,0xccccc0c0ccccc0c0,0xfff00f00fff00f0,0xff00fff0ff00fff0,0xff0ff000ff0ff000,0xcccccc00cccccc,0xfff0f000fff0f00,0xcccc00cccccc00cc,0xf0f0fff0f0f0fff0,0xf00fff00f00fff0,0xfff00f00fff00f00,0xf0fff000f0fff0,0xa00aaaa0a00aaaa,0xffa0ff00ffa0ff00,0x5f00ff005f00ff00,0xa0a00000a0a00000,0x202222202022222,0x2a2aaaaa2a2aaaaa,0xffc0ff00ffc0ff00,0x3f00ff003f00ff00,0xc0c00000c0c00000,0x5050000050500000,0xaaa0aa00aaa0aa00,0xc0cc00ccc0cc00cc,0x8888808088888080,0xaa00a000aa00a000,0xff0fff00ff0fff00,0xccc00cc0ccc00cc,0xfaf0f0f0faf0f0f0,0xf0505050f0505050,0xfcf0f0f0fcf0f0f0,0x30f0f0f030f0f0f0,0xcc000000cc000000,0xf0303030f0303030],[0xffffff00ffffff00,0x5500000055000000,0xaafafafaaafafafa,0xaa0a0a0aaa0a0a0a,0xcc0c0c0ccc0c0c0c,0xc0c0ccc0c0c0ccc,0x5050f0505050f050,0x8888008888880088,0xfafaf0fafafaf0fa,0xfafaaafafafaaafa,0xa0aaa0a0a0aaa0a,0xffa0ffa0ffa0ffa0,0xa000a000a000a0,0x5f005f005f005f00,0xa000a000a000a00,0xa000a000a000a,0xa0a00000a0a0000,0xf0f0fafaf0f0fafa,0xa2a2a2a2a2a2a2a2,0xfcf0fcf0fcf0fcf0,0x30f030f030f030f0,0x33ff000033ff0000,0xaaaa2222aaaa2222,0xf0f0fcfcf0f0fcfc,0xf0f03030f0f03030,0xcccc0000cccc,0xc000c000c000c000,0xfff00000fff0,0xf0000000f0000,0xffff00f0ffff00f0,0xa0a0aaaaa0a0aaaa,0xf0f0f000f0f0f00,0xffffffff00000000]]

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
def s0_d_2 : List (List Nat) := rdLv WT 9 1 0x2002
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
def s1_d_2 : List (List Nat) := rdLv WT 9 1 0x802003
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
def s2_d_2 : List (List Nat) := rdLv WT 9 1 0x802003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 2893606913523066920
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (170,3,[1,2],false) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(170,3,[1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 63 2 6 65 4095 s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_d_3 : List (List Nat) := rdLv WT 9 1 0x802003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxHeartbeats 0 in
theorem s3_n_3 : 1 = s3_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 7668058320836127338
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (204,3,[0,2],false) := mkSlice (w := 2) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(204,3,[0,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 15 4 4 4369 65535 s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_d_3 : List (List Nat) := rdLv WT 9 1 0x802003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 5 0 0 0x0) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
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
def s5_d_3 : List (List Nat) := rdLv WT 9 1 0x802003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 1880844493789993498
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (51,3,[0,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(51,3,[0,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 3 5 1057 32767 s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_d_3 : List (List Nat) := rdLv WT 9 1 0x802003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3182967604875373612
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (170,3,[1,2],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(170,3,[1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 31 3 5 1057 32767 s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_d_3 : List (List Nat) := rdLv WT 9 1 0x802003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxHeartbeats 0 in
theorem s7_n_3 : 1 = s7_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 1736164148113840152
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 63 2 6 65 4095 s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_d_2 : List (List Nat) := rdLv WT 9 15 0xa04cc040109180802113010042060207804c020e069808000c30102c0060200028c040900180410003038040060600800c0a0100180808033
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxHeartbeats 0 in
theorem s8_n_2 : 15 = s8_d_2.length := by decide +kernel
def s8_d_3 : List (List Nat) := rdLv WT 9 12 0x10040014401004001340d00802004010043200401004000e401004000d40c0080200401004001740100400164010040015401010020040100400034
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 15) (nx := s8_x_2) (rdH 0 1 4 18 0 0 0x775567aaaaa1d) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxHeartbeats 0 in
theorem s8_n_3 : 12 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := rdLv WT 9 1 0x802003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 12) (nx := s8_x_3) (rdH 0 1 4 12 0 0 0x555555) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxHeartbeats 0 in
theorem s8_n_4 : 1 = s8_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 3233633873789201632
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17476,3,[2,3],false) := mkSlice (w := 2) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (43520,3,[1,2],false) := mkSlice (w := 9) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(17476,3,[2,3],false),(43520,3,[1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 1023 6 10 1127000493261825 1152921504606846975 s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_d_5 : List (List Nat) := rdLv WT 9 1 0xd80802004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 30 0 0 0xb00185800) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxHeartbeats 0 in
theorem s9_n_5 : 1 = s9_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 1925318218725464760
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (255,3,[0,2,1],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (8738,3,[2,3],false) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (13056,3,[0,2],false) := mkSlice (w := 8) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(61680,3,[3,1,0],true),(255,3,[0,2,1],false),(8738,3,[2,3],false),(13056,3,[0,2],false)]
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
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 511 7 9 18049651735527937 (ofL [1152921504606846975,7]) s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_d_3 : List (List Nat) := rdLv WT 9 2 0x10743e1e401074001c4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 4 2 1 1 0 0 0x13) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxHeartbeats 0 in
theorem s10_n_3 : 2 = s10_d_3.length := by decide +kernel
def s10_d_4 : List (List Nat) := rdLv WT 9 10 0x360211801036020080044a1b010040021501004001e0e28800401000794041d00079036020080038a1b010740081b010240081b0102400175
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (rdH 4 2 1 30 0 0 0x7b2e6b9bae6ab26b9ed64d6da7b) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxHeartbeats 0 in
theorem s10_n_4 : 10 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := rdLv WT 9 9 0x6c040100099436021280400a1b01004001450d8680401002808020012200802000f206c04010007943602008001aa1b0100400175
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 10) (nx := s10_x_4) (rdH 4 2 4 222 0 0 0xd833658c07632986d830036b3358da6304c6d6986260d8398c00002603613d800134ac333735b6b09b604d0d60cd66c130d6d8c098c2634d6dac04cc) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxHeartbeats 0 in
theorem s10_n_5 : 9 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := rdLv WT 9 1 0xd80802004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 9) (nx := s10_x_5) (rdH 4 2 4 26 0 0 0x226c94dd94913) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxHeartbeats 0 in
theorem s10_n_6 : 1 = s10_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 1776697163244902568
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (12336,3,[0,3],false) := mkSlice (w := 4) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s11_B s8_B s8_L (by decide +kernel)
def s11_Z : List SliceD := [(43690,3,[1,2,3],false),(12336,3,[0,3],false),(65280,5,[0,1,2],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,0,2)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(2,2,0)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,7,11,12],[0,1,2,4,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 7 7 2047 5 11 17600780175361 36028797018963967 s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_d_2 : List (List Nat) := rdLv WT 9 2 0x4a0910989c4a093
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 7 3 1 1 0 0 0xb) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
set_option maxHeartbeats 0 in
theorem s11_n_2 : 2 = s11_d_2.length := by decide +kernel
def s11_d_3 : List (List Nat) := rdLv WT 9 8 0x8022a10a0084a0014a0084a28002094021710a09c4a010ba094120030d894120041282400174
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (rdH 7 3 1 7 0 0 0xf3a8b) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxHeartbeats 0 in
theorem s11_n_3 : 8 = s11_d_3.length := by decide +kernel
def s11_d_4 : List (List Nat) := rdLv WT 9 7 0x212804002a501094020010a89c042500801404250080056a25008002e81b010240081b0102400175
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 8) (nx := s11_x_3) (rdH 7 3 3 36 0 0 0x7edce969969a5bf995164c5c38284b) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxHeartbeats 0 in
theorem s11_n_4 : 7 = s11_d_4.length := by decide +kernel
def s11_d_5 : List (List Nat) := rdLv WT 9 5 0x1094020040d808020007286c04010005d43602008002aa1b0101002005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 7) (nx := s11_x_4) (rdH 7 3 3 118 0 0 0x26000172a805818bcc98658602c5b0b0c0b6c9b60c1205d60b065d64eb05830586987180b0cb0196) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxHeartbeats 0 in
theorem s11_n_5 : 5 = s11_d_5.length := by decide +kernel
def s11_d_6 : List (List Nat) := rdLv WT 9 1 0xd80802004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 5) (nx := s11_x_5) (rdH 7 3 3 26 0 0 0x21302c26894b) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxHeartbeats 0 in
theorem s11_n_6 : 1 = s11_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 550266537167220864
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (285217024,3,[2,4],false) := mkSlice (w := 8) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (11141290,3,[2,4,1],false) := mkSlice (w := 1) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (2863267840,3,[3,1,2],true) := mkSlice (w := 17) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (858980352,3,[0,3,2],false) := mkSlice (w := 16) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (252641280,3,[3,0,1],false) := mkSlice (w := 16) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (1145324612,4,[3,2,4],false) := mkSlice (w := 2) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (572662306,4,[4,2,3],false) := mkSlice (w := 1) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SliceProp true s12_R s12_T (2694881440,4,[1,3,4],false) := mkSlice (w := 5) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_9 : SliceProp true s12_R s12_T (2852170240,4,[2,1,4],false) := mkSlice (w := 9) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_10 : SliceProp true s12_R s12_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_11 : SliceProp true s12_R s12_T (3422604288,4,[2,0,4],false) := mkSlice (w := 10) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_12 : SliceProp true s12_R s12_T (3435921408,5,[0,2,3],false) := mkSlice (w := 18) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_13 : SliceProp true s12_R s12_T (858993459,6,[0,3,4,2],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_14 : SliceProp true s12_R s12_T (2863311530,7,[2,1,4,3],false) := mkSlice (w := 1) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_15 : SliceProp true s12_R s12_T (3435973836,7,[2,0,3,4],false) := mkSlice (w := 2) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(285217024,3,[2,4],false),(11141290,3,[2,4,1],false),(2863267840,3,[3,1,2],true),(3233857728,3,[0,3,4],false),(858980352,3,[0,3,2],false),(252641280,3,[3,0,1],false),(1145324612,4,[3,2,4],false),(572662306,4,[4,2,3],false),(2694881440,4,[1,3,4],false),(2852170240,4,[2,1,4],false),(808464432,4,[0,3,4],false),(3422604288,4,[2,0,4],false),(3435921408,5,[0,2,3],false),(858993459,6,[0,3,4,2],false),(2863311530,7,[2,1,4,3],false),(3435973836,7,[2,0,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_15
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(6,[(0,0,1)]),(6,[(0,0,2)]),(7,[]),(7,[(0,1,2)]),(8,[]),(8,[(1,0,1)]),(8,[(1,0,2)]),(8,[(2,0,1)]),(8,[(2,0,2)]),(9,[]),(9,[(1,0,1)]),(9,[(2,2,1)]),(10,[]),(10,[(0,0,2)]),(10,[(1,0,1)]),(10,[(2,0,1)]),(11,[]),(11,[(1,0,1)]),(12,[]),(12,[(0,0,1)]),(12,[(0,0,2)]),(12,[(0,1,2)]),(12,[(1,0,1)]),(12,[(1,0,2)]),(12,[(1,1,2)]),(12,[(2,0,1)]),(12,[(2,0,2)]),(12,[(2,1,0)]),(12,[(2,1,2)]),(12,[(2,2,0)]),(12,[(2,2,1)]),(13,[]),(14,[]),(14,[(0,0,2)]),(14,[(0,0,2),(1,1,2)]),(14,[(0,0,2),(1,1,4)]),(14,[(0,0,2),(2,1,4)]),(14,[(0,0,2),(2,2,1)]),(14,[(0,0,3)]),(14,[(0,0,3),(1,1,2)]),(14,[(0,0,3),(1,1,4)]),(14,[(0,0,3),(1,2,4)]),(14,[(0,0,3),(2,1,4)]),(14,[(0,0,3),(2,2,4)]),(14,[(0,2,3)]),(14,[(0,2,3),(2,2,1)]),(14,[(1,1,2)]),(14,[(1,1,2),(0,2,3)]),(14,[(2,0,1)]),(14,[(2,0,1),(2,2,1)]),(14,[(2,0,2)]),(14,[(2,0,2),(2,2,1)]),(14,[(2,0,3)]),(14,[(2,2,1)]),(14,[(2,2,1),(0,0,2)]),(14,[(2,2,1),(0,0,3)]),(14,[(2,2,1),(0,2,3)]),(14,[(2,3,1)]),(14,[(2,3,2)]),(15,[]),(15,[(0,0,2)]),(15,[(0,0,2),(0,2,3)]),(15,[(0,0,2),(1,1,4)]),(15,[(0,0,2),(2,1,4)]),(15,[(0,2,3)]),(15,[(0,2,3),(0,0,2)]),(15,[(0,2,3),(0,0,4)]),(15,[(0,2,3),(1,0,4)]),(15,[(0,2,3),(1,1,4)]),(15,[(0,2,3),(2,0,4)]),(15,[(0,2,3),(2,4,0)]),(15,[(1,0,1)]),(15,[(1,0,1),(0,2,3)]),(15,[(2,0,1)]),(15,[(2,0,1),(0,2,3)]),(15,[(2,2,0)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[7,12,13,14,15,17,21,23,24,25,26],[0,1,2,3,4,5,6,8,9,10,11,16,18,19,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 83 83 2097151 11 21 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_d_2 : List (List Nat) := rdLv WT 9 2 0x5a2c1798b85a2c3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 83 7 1 1 0 0 0x0) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
set_option maxHeartbeats 0 in
theorem s12_n_2 : 2 = s12_d_2.length := by decide +kernel
def s12_d_3 : List (List Nat) := rdLv WT 9 22 0xc0942c0120f0583412a0c0682524a0c058252420c0583423a0f058022320c0580222a0e0882c01210c064220a0c058022020c004031fa0f04a031f20c04a031ea0f0762501a0e068001d20e068001ca0e06e3400206c6e360020d468001920cc043218a0b458023180b458024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (rdH 83 7 1 7 0 0 0x14) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxHeartbeats 0 in
theorem s12_n_3 : 22 = s12_d_3.length := by decide +kernel
def s12_d_4_0 : List (List Nat) := rdLv WT 9 48 0x550100c962451815804631228e06800019894601b1a000c2a601c0d0000351806c68001d28c036511a00146038160d000a300d97c68005180d4680001a8c0363400179460330117848a30198080631518008065d1228c066560109146602000c882a331a808003251c0d000324180e0680019286c680019171436341b00064a300d8d0003951806c6e340028e00434000c943634000c8b4a1b2c8d00032519808b6001928cc043212169466022c8c848a3329808648301994c043250d800645820a94c3602191614781b0100caea550d948004151806cac02122954a61b29009460332900082a301995004245180cca6520128c03651010554702c01000a0a300d8b09e005270e058020028c0702c010554601b160089aa30260b004802008c896245
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_0 : LevelN true s12_T 4 s12_d_4_0 := levelStep_fast (nl := 22) (nx := s12_x_3) (rdH 83 7 5 54 0 0 0x6e3f4dc1f171f00c9300c6e5e24c019261f1394a00c232000314c28) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_1 : List (List Nat) := rdLv WT 9 48 0x603c0d8b004a300d8b004495180e058023b28c036751600946064160d04aa30320b0044651806ce82c0128c0362c011cd4601b16008e4a1b01194de7150d9c0046537a8f0360201905436650190882a300d9b8046551806ca20232a8e0da0201a0e0580232a0c0702c011954601b220b004a300d9b4580251810c040320a90c70020190946043011b006a302186cac0251810c04032328c086022d80d460021280c80a30218b00425518008d6031228c0044b3509146056011a448a30341580424518158044b1228c0ce5601091460530d95804a300100c966651806cac023328e05802000c943602018c862a02018c8962451806c58001f28f03602018f9460641280c7ca300d808063d50d95804651928f036021d80d460641d89406a551c0b004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_1 : LevelN true s12_T 4 s12_d_4_1 := levelStep_fast (nl := 22) (nx := s12_x_3) (rdH 83 7 5 56 8 0 0x181612a806a0580302c036f00b00602c0180b00ddd02dbc8065f6702d4172ba9ea3a) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_2 : List (List Nat) := rdLv WT 9 48 0x132381280530a300d9d0049751806d2c0210a8c03695010854601b4a00842a3813a4c040150d9d0049223286c020048a41460384789c26a8e1c0940050521804004220a8c0048a258914601b4680914a3001004003f518230040045a8c112022ca295120100118b4a30010002a8251806d10023da8c03688010854781b0121c06a3c0d808de8304306c04855181b804004228c0366e1a0014601b3700906a3c0d808bc0351800800034128c03656012055001b2b00800a300d958047f5181f836560128c0781b2b0094601b2b008faa300d9f0040051806cac0020a8c03656011ed4781b2b00806a7a0d958040051e06c04032328c0360201915436740100c8ca300d944047951806cac0210a8e05802000e54f0381600800a300d9dc580251e06c58024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_2 : LevelN true s12_T 4 s12_d_4_2 := levelStep_fast (nl := 22) (nx := s12_x_3) (rdH 83 7 5 22 22 0 0x6f5f02c0181601816558166e00302c0302c0302c) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_3 : List (List Nat) := rdLv WT 9 2 0x36014c27082a300112d369a5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_3 : LevelN true s12_T 4 s12_d_4_3 := levelStep_fast (nl := 22) (nx := s12_x_3) (rdH 83 7 5 0 22 0 0x0) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4 : List (List Nat) := (s12_d_4_0 ++ s12_d_4_1 ++ s12_d_4_2 ++ s12_d_4_3)
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := (LevelN_append (LevelN_append (LevelN_append s12_l_4_0 s12_l_4_1) s12_l_4_2) s12_l_4_3)
def s12_x_4 := toC16 s12_d_4
set_option maxHeartbeats 0 in
theorem s12_n_4 : 146 = s12_d_4.length := by decide +kernel
def s12_d_5_0 : List (List Nat) := rdLv WT 9 48 0xc036020000d3cc300d948000320b0c10c1b2900800c300d958a8020030c036020000d3ac300d950046501b0c036540100c48c302986ca40201b15436382900800c300d958040052a8c0365201091860331c14804006180cc3654010018601b1600800a3019948042451806c0401002858601b01004006b6181903656010058608601094020061806ca202008018603816008020061806cbe02008018601b1600800506270c0362c010018601b1600802a061806c58020aa8c0368f1600800c300d89c580200b0c004010192c48c300d958040112306c0401000c882c1b01004003225b0e004250080064c1b0116c02001930c036020080072c1b0116402321230c004010018c82c300100400632330c066020080082c300d80802002eb0c07034008014609f0109402006180cc040100119860330116c020061806c0401002798601b29004004161806c0401002758601b2a00802246
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_0 : LevelN true s12_T 5 s12_d_5_0 := levelStep_fast (nl := 146) (nx := s12_x_4) (rdH 83 7 8 157 0 0 0x37857016018eb02c13c3385f08e8031d619c6b100d02d0278060580302c006018d01000306c0300b40dc1380303e02d00c0b49b00640b26c0b00198644200302c001830c0b0038038080030565d856018056003056000c0b) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_1 : List (List Nat) := rdLv WT 9 48 0x301986c04002f30c036020000cbac301986cac020030c070340000d4601b1a000066261806c6800019718c0300d8d0000361806c68360000d8601b160d000a301c008680001b0c036340000cb4c300d964680001b0c036020000cc4c300d8086c0001b0c0362c010d000c304f8084a0001b0c066020000c8cc3019808b60001b0c0662c0109400c301980806242d30c066022c80c48c301994c04035198e004001928c066380100064c330d80800322d30cc36022c80064c300d8d0003251806c0434000c9860330109400326180cc04321228c03602001bcb0c300d808000338b0c036000196082c300d808000352b0c0a61b0100cb0c1b01000645852306c7002000c8b0c1b01194645851806c0465191618601b010c8b02461806c04032ba818601b01194065761806c04032b891860640d808065761806cac020015d8601b01001460361806d44020000d8601b29008006f6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_1 : LevelN true s12_T 5 s12_d_5_1 := levelStep_fast (nl := 146) (nx := s12_x_4) (rdH 83 7 8 271 14 0 0x9792702c8b801816018161ac8785bcaf906001906019063dc7781470069061ae1ce4dc0190640326d20c80320c6f9235d00645800c4580188b063806058bf400c83216e00c0b006058060580302c0302c00c5784d806058539284f9004b88f00300b00611c1183dc31d15e00624c0308c018498030ef24c018162fc53a16e2bc4f80629493000324c01a8931500c9b08d0064d846280030c6a000c0b10e0fe01936803046000c118130b68eb02c030ce8d602c00c0b) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_2 : List (List Nat) := rdLv WT 9 48 0xd8090e00018c9836020000c644164306c7002000c98363501000063260d80800031912d8365601164003261c0084a00018c9836022d800063261806c5802000c98601b01000063960d808b265018c983602018c8485a60d808b203190918a61b0100c64a302986c04031930c036020000d58c304306c04001930c036250000c7cc300d808063e1230c0c81b0100c7cc1b0119406322bb0c036560100064c300d808000355b15436020000c82c303206c043b01b0c03656010ec00c550d808000325b15436560116400c551c0084a0001b0c0363b1280006c300d808000355315436022d80006c551806c58020030c036021d80c48c550d808b2031230c1521b0100d4aa530d80806a3001000066320b0c0365601000c6c300100006632330c0040331890b4c300116406631230c0a6020198d4601b0100006a861806c040001a9d8603301000064161829836020000d860331a80800036
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_2 : LevelN true s12_T 5 s12_d_5_2 := levelStep_fast (nl := 146) (nx := s12_x_4) (rdH 83 7 8 156 46 0 0x41c4381fe71c031363ae0af200c0b37e4d81600c0b00667ccb08c29d44f80342c12e07f000c42ccb11e06bd00302d500c2333e80606f4c78d65fc0326c187201816001902c9b02c0302c19d0000190b00be5dc033ac6b0060580681600180b0083857006059370ff) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_3 : List (List Nat) := rdLv WT 9 48 0x601b2b008caa300d958045932b0c036560119406c300dad0046501b0c036025c80d470021299406a301c0084a6501b0c036023280c8cc300d808b66501b0c0366d0100d4601b368084a0361806c580232a8c0362c01094cac30218e0040351810c360201909860430d808b20361810c042501a8c0360232ae14601b0121c062461806c046f1228c036020190448c300d808bc031230c03602018c5460b70100c48a300d8096c245182d4360201a8c0040325891460022c80c962461819c0459018918601b01164d42461806cac021228c036560116448c300d95804031230c036b40100c48c300d80806461230c0362c01091460530d808064261814c36022c80d860530d80806b26182cca61b0100d8601b0100c48b261806c04b1018918601b012c048a300d80806423330c036022c80cccc300d80806af1230c036ae010914601b5680806246
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_3 : LevelN true s12_T 5 s12_d_5_3 := levelStep_fast (nl := 146) (nx := s12_x_4) (rdH 83 7 8 274 59 0 0xd677d239d600ccf9d60580185b026000c01600316c0b00c50e05800627f02c00c0b0b609a7747e0591b806098068826018130018161338a00605800d02c89c800685a5704d46e00316d04d00c5b237200c2d9480401826018160180b00c0b00c0b00181649c0302ce7a160591f001996058b321602c05990b026658360180b00c0599c72fe479c05a173fe018163ee80619d4f79df0d6a018160197721e7580580602c0180b00c0b00302c00602c40300b00342d00681600601601816) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_4 : List (List Nat) := rdLv WT 9 48 0x1b0100006462d306c04590000c8cc300d80806a02330c0c81b0100c8cc300d80806466030c03602019197ec300d80800be01b0c036270100c8cc300d80800032330c036020000c82c300d944040051806ca2020000d8601b0100c425a61806c0459018858601b5e80806a300d808064610b2e8601b0100c42c300d80800465e30c0580200211460381600800a300d8b004001cb0c0362c0100176c781806c58020030c0362c2f80800c300d8b004002d30c0362c0116400c300d8b004a0518190362c0128c0362c011d94602c01094008461806c5834128018601b16008004665d0c0362c010018601b1600842a300d89c58025180e058020000d8601b2f808000361806c580201a818601b138b0040360d808ca6f40d8e00465019059321b1c008ca0361806c0465019058363801194064261806c046c3280d8363801164ca0361806c04650192d8601b01164ca6a6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_4 : LevelN true s12_T 5 s12_d_5_4 := levelStep_fast (nl := 146) (nx := s12_x_4) (rdH 83 7 8 294 82 0 0xc902d9b80647e02c0340b00c0b00ca3c40580302c1f80602c400060160180b00c0580602c0188b0064580302c00663ec5c0580651c4fe9dc2ef02c46b8064d8160181600c0b00c9360181627e0180b0060584622c0b00c8b00c08058a00c0b08060580181611003c0181600322c0b200c8b02d00c0b00601600c0580605800605800301600c4580b400602c0322c3ae61c07c0301600c0b32d10000019211800c05a01816018058b6a7d2f806a5716c0b00605927806098068b60585b00c0b3ce00c1308ceb) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_5 : List (List Nat) := rdLv WT 9 48 0x1806c0003211058601b0100c8481618008d80001a118601b3700800a306586c040001b0c0c81b0117806c305b80806ca51806c045901a05860020000c968461806c04003580d8601b01164fa03618008000325b158601b2cb24000361806c045900321860670116c000361806cb200019058601b01164067b61806ca2022c8018601b01000966a61806c045b001a98601b2b008008461806c7056010018601b2b008006961806cac020031d860680d958040061806cacc6010018601b2b00940a300d958040032b0c036560100048c303206cac0251806cac02000798601b2b008008a61806cac020012d8601b2b00800c561819c3656010018601b2b008b60061806cac0201a81860640d958040361806d68026200d860c31c00800036180d4040001b09860020000c96c261806cac02003098f41b01000065a63d06c04590000d860c101094000361821804250000d8601b2b0084a006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_5 : LevelN true s12_T 5 s12_d_5_5 := levelStep_fast (nl := 146) (nx := s12_x_4) (rdH 83 7 8 138 105 0 0xa7de3902c9b4a5c405801816a46018b321602c1b01639f3ce87c018166eee9c0189b4036ce02c01b5f13685c0312c0312db78efb67235a0f3ac6b44d9d681d1aceb101ac031ac031033806b0ce018ffa35b4f4fb806a35a02c0185b1ada79d601902c0316c0302c00cc9c6b) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_6 : List (List Nat) := rdLv WT 9 48 0x304489402002d30c112591280400c304480802002330c1120200801a8cba1822404010030c112022d80400c30010002a4b62b0c036022c801a6c3033808b6000ab0c036022c854f6c300db4804590030c036880100096c300da20040062b0c0ce1b4400800c300da20045b0030c004000a92d84c300da2004006131e836022c8002ac30608084a000ab0c036880109400c1b0116400152330c03627010548cc300d8082a212d30c036022c85442c300d8082a4610b2e8601b0105442c300db4404590030c1a2021280108c300db4404002330c036d10109578c300db44042151819036024380d8601b680080003618190360237a8c03602001bce2c300d9c0040037b0c036cf010014601b678099c0061806c040350105860640d808064161806c04005080d860cc0d808064161806c040320a05860990d808068161806c04cd0000d860860d80806a06183310c1b0100d8601b6480006426
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_6 : LevelN true s12_T 5 s12_d_5_6 := levelStep_fast (nl := 146) (nx := s12_x_4) (rdH 83 7 8 122 121 0 0xffc0b00c0b0065da00c1b00c5b06c01836018b6fdc0312d00c0b1f7806258e300d12c0067ce2580b00681665800e2b00c05806058000c081601882600c0b000c0b00d2356eabc7580622c0006a9c0b00d53816018160180b01) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_7 : List (List Nat) := rdLv WT 9 48 0x300db69cc020030c004010039496c306f00802007230c1c40200801c6c307100802005230c036022ca281ac3071094020051806c4e01230358601b4789c1aa30710084a0100306c020023034b4c300db8404010030c004012583448c1b6e80802002330c036df01001c0c300db7dbc020030c036dd012294608c2c804005a61836918022c801860dc46008005a61837118022c8018608c01004425a6182300459008858608c0121c0200618230040100105860d50100400db64480802006d969912d501004005a618225ae0200801912022c80400db644b54045900801860890100400d6618224b20100169860896d008b200618354040100291860d90100400a4618224048700801860380100400d86182240401001059aa1b01004005a61835c360200801860891a808020066a86c0459008018601b0100400d661822404010012d8608912804004665d0c1122500801860d50109402006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_7 : LevelN true s12_T 5 s12_d_5_7 := levelStep_fast (nl := 146) (nx := s12_x_4) (rdH 83 7 8 88 128 0 0xdc073ac01600c00580181600c0ec0302c03036ffc0301632c001806c040302c0186601b02c1760581b100180b1760580602c1b) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_8 : List (List Nat) := rdLv WT 9 48 0x601b7a00400416183cc70250080187025008008c1361806de425008018603813894021361806d1e2709a8c04a010012c26c38788084a0100306de202008008cc300d80802f02d30c036022c805e0c3077808020025b0c11c381280400c1b0100400ee25b0f036020080082c1b00800ca4220b0c0368f13808cac3836808020051806d1e6d010018600200801da41618008020076919860430100400416218e004010010986043011b0020061806c0401003b18604301004004661810c045b00801860021280400406183ac3602008018601b0100400ea618008004b4d891860da01000962461806c0459450918601b6d3a40424618008024b740918601b46808009b61806db48d010018600200994962461806d1a02009958601b73964022461806c04000aac98601b0100006b26180080200259998601b010002aaf61806c040001abd8600200078969b61836804000f12d8601b73008009b6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_8 : LevelN true s12_T 5 s12_d_5_8 := levelStep_fast (nl := 146) (nx := s12_x_4) (rdH 83 7 8 80 130 0 0x2b87e40185614c0306c0301600c3340b54e01a9f85e0580300580602c0a1c030160181685e97ca5700c0b24f23f82e01a3745e05a1784e819c0383e19d0b902cf3a0182b) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_9 : List (List Nat) := rdLv WT 9 48 0x601b138092ea300da3c4e024bb0c0360200c054601b01108427661806c04213b169a00300d808427661806c0459109d98601b01085785a61806c045910af18601b5e80978a3060808022151c0084a01280858600200bfc42a305b8080221518008024b10a8c036b40100442c3046008024610b2e8608c0100442c300d8088c213b32e8601b01084ecc300d8088c215e32e8601b0108578c38138084a0128306c4e74010048cc300d89c04292330c03627012488cc300dbf8040151806c4e027eaae87027010054601b01005f8a300dbec4e0251806d1e270128c11e2701211460384789c04a300da3df0270130c0368f139d004c300d89c047651806d1e27160098601b4789df4a300da3c4ef95180e11e27010058601b7c09c040161806d1e27012498601b4789c04f761806dec27010059ea1b12804009067a86c04010012d9ea1b0100400466
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_9 : LevelN true s12_T 5 s12_d_5_9 := levelStep_fast (nl := 146) (nx := s12_x_4) (rdH 83 7 8 192 136 0 0x8016000c02c0180b20181620180b100018160000300000b00c058060585661a15c4f205806000980166182600160ac02c03022c030ac030ac0b061856002e1f8560582b02d678560181600302c00322c0300ac45801805602c030ac0302b30c2b87e05800c0b20182b) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_10 : List (List Nat) := rdLv WT 9 48 0x1800a2c01003fd8600200801ff136180e00401003fd8601b00801fe5a61806cb201003fd8601b01458020068a86c040100119a281b008008c5a61806c04010044d8601b01002244661806c0400889198781b01004004661806c0200234418601b0143c004661806c0401001158370e01004004661806c040b00119860990d804004661806e1a01001198601b01430004661842c0401001198601b008008cff60d9d00401001198601b01248004665d0c03601003fd8601b01004010a618008024b3da8c036fb810094601b7dc08040160d808020084a86c020023105436b401004004661806c04008428c0360200418b4c300d808b2008330e20a02128020ec1b82808004683b0c03602004188ccba1806c04008330e20a021280400c1b8280802002330c11e02003fd4608f0100208466181911e02001198601b0100206a300da3e040251806c04004b9198601b479d004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_10 : LevelN true s12_T 5 s12_d_5_10 := levelStep_fast (nl := 146) (nx := s12_x_4) (rdH 83 7 8 54 143 0 0x32ecd1c01601b3f33701601802ce30ac005800c4b08c1580b08c15800c01629856058071dc0b) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_11 : List (List Nat) := rdLv WT 9 48 0x303380802004130c036020080104c300d808b2009330c036022c9ecf2c300d808b27b92b0c0040025a6d08c301c008004b4db0c037240100136c3091808004b4db0c036022ca6d34c3091008004b4db0c036020047896c300d808b6008f30c036022c80534c3091008020025b06db4020010896c300db6a040251806c04004512d8601b0116c008a61836805210028c036da0148400c300db6a40020030c036e9012294601b01000969b61847c04010012d8601b0116514e861806c04598f3a18601b010023a4b61806c0200851058371c5a008020061806d6801001058601b5a008027b61800802008512d8601b5a00400ff68d8c03601003fd870b40100400c263d06d6802008018600200802344b61c094020028105860991c004011964c8e04a010014189c991c09402006180e00401004658609912804008461806e2c01003fd8601b00801ff1868b8c03601003fd8601b00801ff136
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_11 : LevelN true s12_T 5 s12_d_5_11 := levelStep_fast (nl := 146) (nx := s12_x_4) (rdH 83 7 8 58 143 0 0x1896058037de058036be15a43900c330ac0312c0312c0b0061986b84e018d6018d6018358563ac03035a26358960585b00697601816) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_12 : List (List Nat) := rdLv WT 9 48 0x300da1c02008830c0360243c3c00c300d8090e0b0030c284024380400c300d8090f4100306c0540008026ac1b0100401359fb06e7c02008026ac1b0100401359eb0c036020044882c300d80802009e30c036020044482c300d804011020b0c036028780082c300d808160020b0c00401004ec82c300d808013a20b06c0401004d482c300dce4020020b06c02002827082c4e0d804009c20b0c03601004d082c300d808013820b0c03601004dc82c300d80a6c0020b2643602008026ac304c86d92010030c03601004d1460990d804013461806c0401004d1860990d808027b61806e6601001058601b01004013260d8040042421058601b98cc004a300dcc6600200b0c03602214bd06c1b01004012797306c04010049e5ac3001004012c25b06c0401004ac96c1b01004012725b0c004010020896c300d80a540025b0c036022c80252c3001004012825b19c3602008024ec300100400825
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_12 : LevelN true s12_T 5 s12_d_5_12 := levelStep_fast (nl := 146) (nx := s12_x_4) (rdH 83 7 8 30 145 0 0x32ec0320058158160318560582b4ac0312c0312dfbba7) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_13 : List (List Nat) := rdLv WT 9 2 0x1806c0487004458781b0121c02006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_13 : LevelN true s12_T 5 s12_d_5_13 := levelStep_fast (nl := 146) (nx := s12_x_4) (rdH 83 7 8 3 146 0 0xb3df) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5 : List (List Nat) := (s12_d_5_0 ++ s12_d_5_1 ++ s12_d_5_2 ++ s12_d_5_3 ++ s12_d_5_4 ++ s12_d_5_5 ++ s12_d_5_6 ++ s12_d_5_7 ++ s12_d_5_8 ++ s12_d_5_9 ++ s12_d_5_10 ++ s12_d_5_11 ++ s12_d_5_12 ++ s12_d_5_13)
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_5_0 s12_l_5_1) s12_l_5_2) s12_l_5_3) s12_l_5_4) s12_l_5_5) s12_l_5_6) s12_l_5_7) s12_l_5_8) s12_l_5_9) s12_l_5_10) s12_l_5_11) s12_l_5_12) s12_l_5_13)
def s12_x_5 := toC16 s12_d_5
set_option maxHeartbeats 0 in
theorem s12_n_5 : 626 = s12_d_5.length := by decide +kernel
def s12_d_6_0 : List (List Nat) := rdLv WT 9 48 0x1806ca4020000d48e300d8e0a4020000dc601b2a008000361806e86020000d8601b29008ca0361806ca402018918aa300d94804006180cc3652010018601b01004000320b8c10c1b0100400c304306c700200801c601b01004000325b8c036560100400c300d958045900801c603801094020001b8c0360200800064671806c045b0080006e300d8b004010030c0362c01094020071806c04590080c48e302986c040101b06c70020080064c1b0116402001930c0360212804003271806c0401190918601b01004014761806c0401000ca8ce300d80802001f30c036020080064577180e004010018d8601b01164020031b8c0042500800c6c300d8080200a330c13e1b0100400c30198e004010030c0661b01164020071806c0200a2a8c03634008014601b010d002006180cc0425008018601b1c00802002c38c0360200994b0c300d80802002bb0c036020080288c300d8e0a40200801c601b2a008020061806e8602008018601b2900802246
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_0 : LevelN true s12_T 6 s12_d_6_0 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 1324 0 0 0x33ad0b6058062d900c0b22d8168b600c5b09f849c0342d81600c0b001570a78b605806058064d8eb023e026e9360182d93601816813005800c058018b6000c4b02c0000c22e058000c5b026800c16c00063ac00c5b00c5b000e730062da162da0025e043c018b6018b6100000622759361d64d875806b4e6758061d646b0019d600d09b440326c00c9b00300c60400068d823c05f02785601700c198030ad0000c1b0ac1b0ac030779e60181600018f30000302c01cb602c01827c0874ac0306600c4b00c0b40306c018b60580302c0304c030ac0eb26ceb26ceb13601866758026c75825d02c0302c0326ceb1ac9b06c2b00c2b16ceb26ceb26c234460062d9c607f0ac0b4018160df38c0ae02f00c1984b00c06f0ac0302c030cc018967181dc2b009c0b200d0378134002400602c00c3305781360184d8800312c14e0400302c006058018164035ec0b00d8ad00c3300c33019c03465800306600c3300605803066000c3300c330000c1180fe81dc00c1960033f6006118000619600d03b82326ccb09b19601819deb00665936118013665a11a00c337cc0312c0302c2b16c84605801a168060cc01833000c2d8018660000c0b0000300b0ac0d81600c198060580184b005800c3300c4b00c11936159a61180604c0302c0182b08c0303600c0582309b00c3306c03205800c0b0018002c0300b0018160018160186601816018162d996816000c002c006016018058000302c000300b0ac0d81600181600c00b0000c1b0ac1b0ac03700000304c00608c01f80615a0271760018160032ec8300018b615a00c2b00c04e2d8065d80000c000016c000080602b02ec0000c5d80320c0000c418000c015801805600602b000c2b000c330ac03056000312c2b000d16c0306c01a89b0bb00609b00317601906000620c00c2b26e8b00602c2b26c0b0030ac00c0ac00c098003056006899360ac0b006058230061583306c2b00602c01816000c2b02601600183300c0b00184b01600c0b20d8168373d8060d80316c0d81600c0b03601826018563ac9b3ac4d806199d60d806001c016c0302d02600b00006198160000c002da0018660183300306600) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_1 : List (List Nat) := rdLv WT 9 48 0x14b1806c04031230c03602019994601b01528062461806e920201891836020000c64a460d8e00400018c98601b1c008000319386c0400018c8b4c1b0116400031930c036022c800063271806c04250000c64e1b01194063251806c0465018c98601b0100c642461806c040001d1d8601b010000632a338c036020000c7cc300d80800031915dc601ba4008000362a86c70020000d8601b010ec000362a86c04590000d8aa300d8084a0001b95436023280d4aa300d80806246180e004000198d8601b0100006632d38c036022c80006637180084a000198d860020198c48a300d8080003a330c13e1b0100006c30198e0040001b0c0661b01000065a7180cc36022c80006e300d800074551806c680001a8c036021a00006c30198084a0001b0c0660201891460330d808003261806c04000196148e300d8e0040001961c601b01194065861806c04032c0918601b01000645861806c04000195d8601b0100007446
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_1 : LevelN true s12_T 6 s12_d_6_1 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 1557 50 0 0x62d8a058000366c02c00001a42d0000006cd800000690b02c00001a0580602c0316c00c01600c05a1605a00000302c03002c001e700181180181300c84600c118030011889e911c0067ec093c1077c00c2300019a3032c2300dfb0062599624700c7fe05800c0580642774c23f26c2332c2316c08464d84600c00911c11907deb00611b84d900ccb26c230b6118060b601ac619611bd642f1961eb84604d8cb4234037cc0312c43e2018163f716c84602c0000075c00000308ca308c7be00606580065188460060cb04c039e018658000c2316c230db84b00c23003026280342c085c0e380018fbc2d86bc85a8000632c000c05800001805a16c0b00309602c00c658060580302c0302c00c4b4030464da282334c2300c098060580302c9b08c0184612c0b010461bf44c9b45b02c0060160181645b0160000c4b02c0000c1300181300c73e8e1ccb00019b300ccb0027e00c1313639716c018b60580302c19637740b00c0b00ccb0009ba4d8066581368e1c19636f52c0199604d900ccb26c0302d16d40981609a058035cc0304c4003032c006258000332c00000018b6250b00d0b000612f50b0006a160003202c00300b000c0b00301601805800c0b0018cfccb04c0b00602c018160181633720181601816658b68160180b001805800605800c02c0300b00185b00192cd00000800000602c0000c02d0b60580184b01600c0b0001916c52e1439060006106000018260030460b9c2b744ee418000c41849e24700300b009380316c55e6582626711fa00c1340190601a2d8a9d052e0189dccb16c4be237200316c000000300005b0006095408300000c41822f0004001a49b40068134020c0001841822700309b0045d000d16c0316c01a89b08300316c001883087c01826c10003259a0085c00043c4000000304c0a144924c010006658061180184600c4d89301e700c4b289b02d26c018961df00c0b24d81600c4b01d70e780062d8030518130db800030b61c70059a165986bc00185b4000351362970c0061185b08ce191326c13136000c5b04c26d551309b02c0181608c030160184dc9b4030160001a04c02c00309602c11700c0b) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_2 : List (List Nat) := rdLv WT 9 48 0x300d808b2000195dc601b01164006a61806cac020028c036560116400c300d958040001b0c0365601164000371806d68020000d8601b0108806a301c00800036130c036020000d845a71806c04590000d84e303d06c040001b0c22a1b0100006c300109400034230c070021280006c300d8084a0001969c601b011644a0001b8c036020000c8cc300d8084a0001919d74300d8084a0001b8c036022d80006c300d808062151806c0425018858601b0109400bc61806c58020028c0362c0109400c300d8b0040001b0c0362c01094000370d808ca0352286c70023280d4601b1c008ca0361806c0465019098601b01164ca0361806c0465018998601b01094ca0361810c360201a8c036023280e98c300db9c046501b0c036020189148c300d8e004031230c036020190848c300d80806242d3400601b0100c48c300d808b2031230c036020189848c300d8084a031230c0a61b0100d460530d80806246
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_2 : LevelN true s12_T 6 s12_d_6_2 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 1648 151 0 0x33e4d84601aa64d84609b401a08c60728bab6258062580609b09baa64dab64da3ad26c75859d549b3ac9b54c7af1e1c9b3ac3b746b3ac5ff450f5235806758d601a06b0e9c9b1d615426c758bee50754c658d6a98d6a98b600c5b02c0181609b4bde4ff40b00c0b00c7ae3ac34f0bbc19f026ceb022b8e9c33e26c00b00605800bce4f705b02c0302c80604d8062d9360030016c0000000000c2d906000c41800181340302c00c2d9e9c13401906018167372018b601a79f32c0b1960001a8b673704c0b20c000000006002d800000302610600320c0dde69700302c030b68062d8001802c5b02c098058b602c0305d72e78058b60113c73e05a00c3738166671c677f04c5b38f826119afc0b00c0b0060580602c033bb996018160181638b8b649b35b80b54b8e4ef468e27f1c601600c0b00c5b04c0189640b110dd00c02d93383a6f734380605826058030e7e01601b066ff04c2333fa10b7e0160181601896088e38709dc0b00c0b00d02d00c71800c8b680000800000003016006900b0000667702c030160062d800c4b02c00180b00341180580602c00d8b0001896058000c22e05840302c034aa0580302c93681600c0b00326c57e28f40b00c0b2d3806273900b40199bc0b0060580302c01a09bc0b0064d806a402c006167c05af602e2b01101600d21b8134002000625993c087e1bf800c0589b00c26c05b80302c006bd8060580681626f006058038ac000000003032c0b1060403032c0032eb8a0580000d3b66c000000001996098006189c65985c032e7916cb7e0582cb80034ed9b0000184cb04c05b253963c131460cb16d0062d81300c09828c0332d16c658260b68032df8130b649f2c38098060980642f32c36e4a80632c00c16c0b0000d0262d8062d808062d80500c5b003409a16c018160afe028002800064ec02001a04d004000000301300181300180260018098003009800c0980304c01804c0064130000c0160018160001805a16c0b040302c0366c0160060160181645b02c000c05800382c0b00342c0b350c5b02c0180b3137c94e16c598160181601a162d84270cfc4ce42c098cb0b60580302d4342c0342d00342c81610b00c5b00c45b02c2d885916616c03059a2d81601816018b60190b02632c5b2160b6816801a0590b20f8dbc66e25f0d792a01935c93e16c0b00c0b00c6581600602c00690b00b000c058001ad60580301600690b00b000068160180b00c5b0018b6058000c0b0060580602c0301690b4a02c0181641720786be85806658160199685865e095c0f7828e0001916c0b0000c058030016018160) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_3 : List (List Nat) := rdLv WT 9 48 0x601b5a00800156180e004000ab098601b0116400156138c0f41b010002ac308a86c04000ab0c03602a905546002128002a846180e00425000558601b011644a000ab8c03602000548cc300d8084a000a919c601b0116c001561806c041510a8c036021285442c300db44040051806da202128018601b01324000361806c04870000d8601b0154406a300d808006f51806c04003780d8601b01338000361806c055001a8c036020000c82c300d8e0040001905c60990d8e0040001b8c0360201a054601b1c008068161821836020000d860860d8e0040001b8c036020000c848471806c70020000c84e300d808d80001b0c036350100006c300d80a9e0351806c04002f00d860020000e9ca305b808000351806d6e020000d8601b0153406a300d80800b651806c04590000d08e300d8e004590000dc601b01000064b61806c04590000c96e300d808b20001b15c60670d808b20001b8c036022c96c00037
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_3 : LevelN true s12_T 6 s12_d_6_3 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 1460 270 0 0xb006058016c0b00c0b00c4b00c4b00c4d8030360000c099f601816401a9f732c0b1960001a368368d8260580000003002d800000302d80000000000c0980064184d380302c0303680030058360581300b16c05806000580e300b38c0b00d3be658060580605a71c5b00d32d35e02c9cfce300b006058060d82600c0580309601805a6fd38d33e01816099c60168d80b00c0b00c4b00580605806258162580b38c00645b4000000000000c05801a402c0001a63c0b000625816000c0b00c0b02581600c0b1cce31cd02c0181600002581600c0b0060580340b0a6058031cc29a38c02c00610102c0312c05920e89f00673f0260580418000c20c0000632c0980b16c018b60580302c19656f40b00c0b00c8fe65881c8060032c006258000000006000032c0b0060580c8e65803159c805806058061182600c0b006484606581601808c00001881c2d84600612c030230260107830e0180658130062d81316c020c000280006065800c4b0000000000d1fe88701698bcabe91dc78e35718b87fc2ee46c030260181600c02c0301607dd00c02cc7e92f40302c5b00c73700b31ba49c5b001a3dc85a31c0000006cd8000000602c00c02c03140b0003016000c4b02c0000c1f716d1e3d000189690f01ff80605805bc00605800c0b00d23780b00ccb47780685b253816019cfc8c4e8b6058060580320585b39f80302c05b0c3e02c5b00b00c0b00c4b0160189b02c0302c0340b26c0593604c030260f7e058e6e0181632c02c0302c0312c0580646732c30702c8060032c00625800000000030232aba0181300c0b0060593600c230061184b02c2300c0985fe4d8466584604c05b0000000000066581302c016c0b032c42d80b0009b02c16c2306581302c0302601800b6018cb151c0b0b600b00c0b00c4b01601804d80b26c00605b001896000000006000cb000b6065853f02d80026c016c098064d8b68bf00685f44f8b60585b00c49f4438b6058060580302cc2e8b601a15d1edc30794bc01645f1d792b16c0180599600c0b00c0584b01600c914e05949d0de7ff00d16d0067f73cfa05936816447947c033f78169ddd00d16d0ce7e726d) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_4 : List (List Nat) := rdLv WT 9 48 0x306e2300400518230040110a8c118020080148c301c23004010030c036de0100400c300da30040100169c601b46008b2010038c1ba8c0100400d5a1823004010030c2b61b0100400c304480802006db0c112d50100400c304480802002d30c112022c80400c306a86c04010030c112020080148c30448e004010030c1121b01004005a71822436022c80400e30448940200518224042500801860896e80802006ad0c11202008018601bac808020061856036380100400e300d8d404010005dc601b01004001725b8c07025008002ec300da3c4a000bb0c0363801004015771806c040100559861550d80802006185503602008018601b01004015361806c040110a8c036dd010042ec300d80992000ab0c036020005482c300d8e004000a905c60990d8e004000ab8c03602360002ac300d808001525b0c036022c8002a4b71806c0459000558ae303386c045900055c601b01164b6000ab8c03688010014601b44008b2006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_4 : LevelN true s12_T 6 s12_d_6_4 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 1261 321 0 0xc8368000000000322da0000000000300b0000300b000d0360580183300c0b00185b01600c02c0300b000c83605806058000062d8002c0180580602c2b06c0b000619816000300b001846658b61581600c0580301600c0580302c9b32c030cc5b0ac0006016c003033000030b60000605b03600000000c0d81609836158000166eb2f58b80001acdd5be06d4ce0060bb001820c59b81593ac3c00d50e567836a57000006a0aff29fc2d81b401a99c5b57f80606c03052bfc16d4ee06d006a5721360186683601805b0aef0aef000d58eaaf06c2b04c0b2a1c000200006a06d4ce0060bb001820c0304c100602c836a5700000609a2d826a7f4018168035338568b6a774018168a5700cbb001a40b0b6000062ec0000620c00034916c0306c019540d80006176000060b60000303600c0b60018198006016c0000c0b606c000000060360983615800000605806016018b6056058030b600c00b0060160060002c0301600180580602c03000b00183b0062ec0b001816000c0580000c1581b02c00c1980605800c2580b0000c056098160000000c2d816098360560000030560000c0560000301580000000000c03600c0d80186600302b00c7180338c09816000000323602ce6e8d80604c0302c0180580602c0184b00c02c0302c1b00c0b46c016019c60581b38c0180580606c016018160189602c031c60580605806258162580626d2b281c016958b600c02ccb00600b00612ca4f02d2b5139006a1f4fb9c60599681651f806a1702d4efa3601a2d9c6a0f20cb0025832c9ff1ed3ce000012c07b1960f6aa06595b12d5b12d5b) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_5 : List (List Nat) := rdLv WT 9 48 0x300d808b20100395c601b01004016461806c04010058c84e300d808b2010058dc601b01004016261806c0401b08018601bb0008020061806c04010f10848e300d808021e12169e00300d808021e1238c036022c8043c2471806c0487008001ae300d80802007230c03602008001a41718388360200801860e20d8e004010038c0363501004000d71806c04010012c1ae300db68045900035c601baf808b2010038c07025008001ac300d894020023035d74300d894020006b8c0368f128001ac301c0084a0100035c601b12804000d2d38c0365912804000d71806c0401001181ae300d808b60100035c601b478084a0006b8c0360200834485a71806c04590083448e300d80a940106b0c036386e808020071806c0401003818601b6e80802007038c036dd6f008020071806dba021280400e300db740400af30c036df6e80800c300db7404011230c21602008014615d0100400a3046008020071b0c118de0100400c304600802002d30c118022c80400c3046008015c5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_5 : LevelN true s12_T 6 s12_d_6_5 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 838 365 0 0x8030cc2b16c0306c0302b1060181301600c0ac0303600c0582b06c0306c2b01600c330ac5b0ac2d8158000c0560000180560580302c0306c1300606c03106058060580606c0b0060581b00c1300c2b06c0306c030020c0306c1300c8300c0b0cc0320c058060981600c3300c8305601ad1d5be0590300018560080061583602c00184b00d0300d67eacf0ac0302c17be20018361580b179e5db80000302c01a02c018b655b81601aafc05ae7c018b654f81655381b00d5b7abdceb0261367580600580301600316c0102c0302c00301680605aa5c0300b04d51e018058060040b0062ec03076018160060b601816906baf16c1353f81600c0b40c018762da9dd00d72e15b26a6f20c1580306c0316ca5740b00c63006318165d9162d856a18b68030cdcb0ac00601580184185601816000cbb00c5b00c0b0000300b0ac0d816000c2580b00605971e00c5b02c170e01866018b60180b50320c0b20c0b00cbb00c3316c018b6000c04d8000c9b00606600606c4400c06ccb06ccb03354c40cc0332ca986600302d800c19800615800605b000000000000605b0000000000300b0000300b5a381b02c00c1980605800c2d80160060160181659f836058000c3302c00018b605800c2ddc9b5b3ad5c16c0d81600c0b16d6ee0181b00c0b7716c06c0b0060592d7c26c030cd06c035a7802d800c136000000000) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_6 : List (List Nat) := rdLv WT 9 48 0x182dc040100091860b50d8080200618008020025891860022c804004b1238c0ce022c804002471806c04590026c48e300db68045900091c601b0116402e81238c036022c804016a71806d1a02008018601b46808b2010038c036b401004002471806c04010011848e300d808026521091c601b0116402651238c036e70100448c302986c040100109c60530d808b2010038c036020080164c302986c0401002c9c60b32986c04010038c036020080048b271806c04b10080048e300d808020021199c601b0116402003338c03602b480400c300d808020057b0c03602b400400c300d80a9400b3b0c037660152800c300d80a940132b0c03602a500442c300d808020057891c601b56808020061806d5a020080048e300d8090e0100079c601b01004001e20b8c16e02008003cc3001004001e25b0c00459008003c4b71819c0459008003ce300d808b2000f26dc601b6d008b2000f38c036022c804016571806dcc022c80400e300dad0040100079c601b01004001e2338c0360200801ca427
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_6 : LevelN true s12_T 6 s12_d_6_6 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 674 383 0 0x10b0058b60165472cc0582605a160160d816158160d8161180b00c0980602d8058060d80b00c1b10b12c00058b60165372cc62bae7c14bc13e002d85e0ac191ec8763781652700c15816019760190651f05640189619945c2b319c034bb00d0cd0ac3362f8568030cc0b28b8158061980b0062d802c0302c030ac1b01601989e002c03502c0313dc02c0302c03277816018058060590b16c0b00c0ad0b401866c4700c830ac0342b10600c5b40cc0060b60060560d937c0b006058562d81600c058030cc0302c9ae0ac05a80604c0302c0180580606c0180b00c05933c1b0ac030058064c725f80b00c0b00c058060580312dc02c0302c0342c94e158360582b200c3300c8324f8562d81616c0ac0185604c0b000000180b056a01600c0b00c1b04c0181b00602c030ac02c00c0ac0580605806198160d80b00c002c0185608c0b000c05800c0580180580183302c00180ac00b00601580b0061580b033005800604c00030ac0302c00c02b00302b02c0000c198160180b0018024b816018058060580600580302c0d80609806158360183601805b02c01890e0160181601816158062d8030b600166d8130058960161581b02c2303605fb816158002c2580b60bb03c2b02c030ac0b00cbb0ac80615980e0192ec030ac335ff8560186641940b20c0304c01906098066d8560d85600c1b) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_7 : List (List Nat) := rdLv WT 9 48 0x30bb8084a010030c03602bb00400c30ba8084a010030c0360200802e8c300d80ae401005d1c601b015cc020061806c0572005c58601b015c0020060d8e004010019482e990d8e0040100195c601b01004006520b86c700200800ca4271806c046c00800cae1b1c008b20100195c601b01004006525b8c036022c800ca9b71806c045900995d0e300dad0040100195c601b01005720061c0084a01001958603801094020032b8c0360200800ca4671806c045b00800cae300da3c042500195c601b36808020061806cda021280400e301c008020076b0c0360200801da4271806c045900801dae3001094020076b0c086380100400c302186c040100109c60430d808b2010038c03602b780400c30218084a010030c0363801004014c71806c0200a61098601b2c804014c61806c0401b70018601b01006dc00a638c0360200802dac300d8e1ce0200801c601bb6008020061806dce59008018601b0121c02001238c0360200800822471806c0401005ad8601b0100400316
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_7 : LevelN true s12_T 6 s12_d_6_7 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 916 402 0 0x602c00c098160000c3302c03000b00305600c2b026058000182b000625856000c0b00c1b00c098061580030cc2b00c2b000185600302c0062d81300b00000c0b00d2b00c2b026016000c3302c000625816003005600602b00060cc2b00300ac098058000c3302c0001896001663f40301600c0160198dc5b68398bd9cecd700c1300604c034c4eccf16c0b00300b006198b60182661f331c0b00c1300c5b02c0188601985c5b18ae60f61781600c1300c0980665806258564d856018960186660740c030cc1580609981c2b00c132f38160182600616c02600005df000600b001800580180585d70018b60580633dc0b000c098062d8065cf0b604cb8ecdf65b8060980604c01866018265bf32bc0b00c1301601af60068165d81667780620980601300001813000c4b00980b6e00c05801ac181600c132d780640b0060002c0300b00181600326c1b0ac0b00c0b00605806058061980605806059366585681600301600601600300b00c02c030002c001a16ccf04c15acaf002cb80316d04cb1e1580306d00c5b4018566578065d80609961c1581300602b000018661580018961580030b60183652001976000c4182bf80302c03016404c05600c00ac0004c030ac0302c018164181300b000000c0b00c001300b000c1980605800c25802c0302c8260597600c130060590604c01600000312c0b000604c0d8268184d9d6c47001302c0315bc02c0302c55f00c0160181605602c2b00b015802c0306c0b0061983602c0180160180b0a9e8581601826058060058030ac0306c0b00c02d0b) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_8 : List (List Nat) := rdLv WT 9 48 0x601bc4008b2010038c0360200e1c004671806c0401c30018601bc2808020061806c04590080308e300d808020009905c60f30d80802006183cc36380100400e300d80802002584dc603812804001361806c4a010011826e300d894b6010004dc601b1389402136180e004250080026e300d9644a010004dc601b01004004609b8c036022d804001370d8e1e202008018601b01004018361806de3820100400e300dbc4042500801c6038c0808020061806f0402008018601bc0808b2010038c0360200bc1461800d80802006183bc700200801860ef0d808b2010038c11c1b0100400c304706c700200801c601b01004320025b8c070250086400c300d89c4a010cb06c700200801dcc1b0116402007730c0360200dfc00c300d808b201005f9c600212804017e61806c0401005f58617c0d80802006185ec36022c80400e30bd8084a010030c036022c804001070d8e0040100106f2e990d8e00401005e5c601b01004017a61c0084a01005e58601b015e002006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_8 : LevelN true s12_T 6 s12_d_6_8 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 867 418 0 0x18564d976019761581180604c03000bb08c0b00c0b00c0d81600c0b03601826018560bb1361760d806016c030cc0302c9b02c0302c0316c1b00ce30001836158360580000302c6bbb53c0183669381601996006d6f38c2d80388c2b006718067181abe001a5d80068e300c1b00c6a79c601976018b6806816c0182b0062d801b158018b60198600606c6a38565da118032eccb38c031a7e159760ac01836018968d81180006d4703600632c00c32c000605800180585606c0b0060cc03000b000ccb00c8b68465d82302c00ccb00c4b00c02c0300b0030360181600302c0000600b0ac1b02c001816000c4b00160181600c158065db4bc5b001916d000000000000060d8560d81600000609800c1180181606c00018cb00605a00cbb0001806c00c0d806006c000368fca615b45d2b00606c00c0571185601802056000c158018158a600c2b00c1585300c0ac00614c018830ac018015800c2300001a02b00d936006c030ac0181600182b0360580183300c0b000312c0b00306c0302c0302c001800b00300b00c02c001816001806c0b0000030161583605600000c2b4ac01856018360ac0302c00c2b0060d80603600606c00c158018364d85601826018b602c0302c0300b0060b60180b60980b000001802c006000160180b00061582602c0000c15800312c2b0) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_9 : List (List Nat) := rdLv WT 9 48 0x1806c04590080042e300daf404010030c03602008008c2175d0c036020080042e30138084a014230c070270109402c300d89c04012330c0362701005a8cba1806c4e0200b0c036270116c02c300d89c0401cc30c036270141d4601b138084b0761806c4e02128060ee300da3c4e0251806d1e27010958601b4789c040161806c04250065d8601b01094022161806c0596008018619501094020061806c0594008018619301094020061806c0592008018601b01644020061806c4e0212805eee300d808020020e3dc601b01004004bc7b8c037900100400c300de40045900801c6038010940200c7b8c03602008008d8f71806c045b008031ee300d80b1c2500801dea1b01004009067a86c058b008019ea1b01094020067a86c0459008018601b0100400906183d43602c580400e307a86c042500801f1a1b01094020061806c7002c600400e300d80b16010030c036387a008020071806f1402008018601b011640200c4b8c0360200e1c00417
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_9 : LevelN true s12_T 6 s12_d_6_9 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 1157 431 0 0x1600c3316c0b00c0b00d38e71716c0b00c0b00ccb26c030016158360580060cc0b003016001800b070f006c9a6fce0e0180b00c05b26719bdc0b00c0b00c058060580660d36e6ff02c0302c03016c1996118061581300608300c37fc2b30c01605641856000b0ac02ce1f04c02c5b00b085602dabe158df736fc059178e15a80580302c2b0160182b04c01986158060026102c158162580605930c01300c0b00c5b04c0b104c0b002600ac0998604c030260582b08160ac0162581601a059860ac00b00c1581300b0019c0e61816018160181604b00580ac0b006058000002582b0058030ac03015805800c02c01a8ac00d158031869160ad02cc305681622c05856400b4c302ccde80ac0b0ac6302daae3185631a15aefc6301682b0005857158560580ac02c4b8ac0b0cc0584c302681600c0b00605829c00c5b20cc30ac03186159b4e018602d0adaae318063185600c0580305608c02c0001896058000c3302c00301600c05601600030cc0b0006258160061581302c00c015800c2b001866158000180b0030260580000c0b000312c0b00305600c2b0260580180ac00615800c330ac0000302c1b00c0980602b0030ac0061580018961580185604c02c000619816000312c0b001805604c02c0001866058000c4b02c000d02c8032ee631afe158066580605806d8f4ace301362d81600c0b13601826018562561360186695826c0b00c0b00d2b04d80615936958465d8065dc46158bb00db0e158360ac01976018972585695816001816018360190626c11936d9798c08ccb0061193602300612c0326c2304db63c01c9608c26c032ee4b2ec25806258072593688d1360073582392c4d800061760001841800c1b08c009b401c9608c4d86597612c0312c0332c9b05608c9b0ad1b08c03008c0302c0182b08c0303600c058231360d8065d8071182b16d0472583608c0b00cbb00c4b00ac0180560180ac00615800c5d8560182b0000c4b0ac0060ac9b01615936059760180ac0b0060582306c030ac030cc2b06c0580605806719360180b32c1b02d01b02c01816009b00c334ac1b00c02d8061993615806258062d80615836) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_10 : List (List Nat) := rdLv WT 9 48 0x601b010008d0761806c040083b51974300d808010761806c045b0041d8601b828084a0083b8c03602128020cc301c0084a010041dc601b01004004683b8c036022d804010771806e0a021280400e30478084a004230c0708f0109400c308a23c04250030c0368f010008cc300da3c045b0030c11e02128004cc300d8084a004bb0c0368f0100054c300da3c4e020030c03602128020ec300d8084a01cd30c036020088548c300d8e0040110b0c036020090842c300d80802212d3400601b0100442c300d808b20110b0c036bd0100442d991806c040110b0c03602109d94601b0108578a300109402214230c070021280442c308a0084a0110b0c036020091842c300d80802216a32e8601b0100442c300d808b60110b0c036020089842c3001094022610b0c03602838854601b010960e2161806d1e0210a8c0368f0109442c30460084a0110b0c0360212884ecc300d8084a215e30c0360200800425a7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_10 : LevelN true s12_T 6 s12_d_6_10 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 1379 458 0 0xb05601600c0b0561180301601bd7c2b7ab9bdcbb05608c058230160ac0b00c0584b02c78f804601816019361181604605802b02c0302c0301e9e1185602c1580b00c0b00c4b0160199638c05a159368465d82302c0312c0338c03016006900b00006258160000c4b02c00611c461580338de8e1580197615806f3f0ac1b056018160197600c4b32d0ac5b42306c11816006718062580605600061bfe1591602c0acbb016176158058367180ac058cb02c7182b000df70160ac41b0ac00602c0182b01638c158a71bc3c02c018161581b00c2b03600c058067182b00b4e3056002c3310160180d8160d802c05606c0b0cc0160180b00346580580602c00d7b00063bfc0b0000611702c006158160185600602b00b0019c0e11602c2b200b003022e0af02c0322c0180b2ec0b0ac0b0accff002dbbe618a0bbf18c0585600c0580305608c02c000189605800c3302c00602c0182b04601600030cc0b0000625816001802c0000602b02c00c1980605803080160060160180b0ac5b02c00000600ac0b0060582b00c330ac16ddce59816018160180ad6ae2dbb7dd8e0ac0b0060560183300602c0ac030ac031d2e1581600ac330ac330560185601ad61581601816018560185b76b96600add1e05856006015806158061985619806b4f16c0b00c0b3b3dd7e01800b0ac5b02c003066058018000b0eb7000180ac3302c000601600154000000000003259a080000000000c158018158060ac00c0b00c42b001802c0561d2e05842b0060000b05601815a01805600c2b0030160ac02c0181605600c330ac03016e7f64dcdee5f02c0302c03015802c2b0160ac0b006058198e1702c05601885605815816002b0cc15806058060580602dceec1b99dcae15902c1580b00c0b00c3302c330e2f002c00c05803415805800000c1580180ac0b0030001600301580000000000602c0180ac02c0061981600189605800c0b00c0b01981600c0b01581600c0b00006601600c0b006058060582b01600c2b00c05601600300e070160180b0034805800030cc0b00062d816003016006900b00c0ddf02c0034c7816003016006900b00c05801b1600312c0b000333b8160064e79c7c5b32c2300c05803016) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_11 : List (List Nat) := rdLv WT 9 48 0xe00425008008cc308a06c4a0100119c601b13808020023386c040100119a8c301a8084a010030c036871280400c300d808b6010030c0360212e7400c300d8084a01ce30c004250080108c305b8084a010032e870021280400cba18450362500801c601b0116c02004238c2281b0116c020071806c0401001198601b01004004b618008b6010012d8601b01004004161806cb601001058601b0116c019b61806c045b0080336e300dbec045b0030c03602009ed4601b0116c027b61806e04022d805836022d804004665d06c045b008018600212804004b61806c4a01001058601b01094019b61806c0425009ed8601b5a00802006182d0042500801860021280400264238c03602008008c2671806d68021280400e301c00802006130c0f41b0100400c301c09402006130c04a010009984c300d80801075230c03638010020ec300d80801072d30c036022c8020ec300d80801065180084a0083a11860380109401076
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_11 : LevelN true s12_T 6 s12_d_6_11 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 1090 493 0 0xb1ade158002c0302b2ec2b00b485671abc74eb9d1c0301600c0580602ce30ac00b00f970ac0b00c0160181604c02c0302c15816718560002c2b01600c2b02c098016018560060002c2b0160ac0580605806198160d80b00c0b00c4b002c0301600c1581300b0001866058000312c0b000c0580305604c02c0006198160000c4b02c00604c00c0ac0302b0060580605600300582b02602c1581609b02c2332c0b06c074b81616c00b0ac02c2b00b0ac0b0e30ac01c3e00b52b00cbb00c8316d00c1b00c5b0160ace339f80580302c0306c1300606c0180b00d2b02c2b002c5b0060581580302c0303600b00c0ac3ebc00580602c1580b46ce6e0181300c0b0060160181b00602cf8f0ac000b00c0ac0582b016018160189602c030cc7180b1c600c4b06c2b00b00ce305600b0cc7d3805800c0560000000000c2b20582b0160181601866058660189600b0ac02c0302c15802c4b02c4b480b3e3c2b000b00c10ac0582b02ce30ac000580d4f0ac1d1e002c2b00b00c02c03005885600002c018560580305600180b0060ac118058000312c0b000186605800602c0180ac02c0006198160000c4b0001600c0b0360ac0304c030ac1b00c1b00c02d80b000562d81582d82b05b00cf870ac0302c03016056a5601816018164da56e8716c0181b00018133ec0302c000301582605800001801600c0002c0302c00c0058030ac00580180580300b0000c0560580184b016040300580180580602c2b26c0b00000182b1eee046058030561180602c04600560580302c11816018160ac030ac0332c2b1ede4d800c936800000000182300302b00c1580181601815800c0161581608c02c9b0160180160187b385600c7180b) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_12 : List (List Nat) := rdLv WT 9 48 0x601bd3094020061806c0425d28018601b01094035161806c04010069186038128040041618264702500801860991c0084a010038c070021280401a371c0084a0100211860380109402004238c1321b1280400c30d106c04010030c342021280400c30010940200a730c036020080340c300d8084b9f0030c03602128069ac30338084a010030c036021280136c300d80400ff51806c4a01003fd8611501094020061800802007fa8c0042500801fec308a86c042500801c61141c0084a010038c2281b12804005a71845036591280400e300d80802007fb0c036021280400ff70d8080200232918363801004004661806c7002008008ce1b0100400462d306c0459008008cc308a06c040100119c601b0100400a02338c036020080208467181903602008008ce300d860040100119c601b0100400162338c036023600400c300d808020023211c601b0100400464e38c036026480400c300d808020023679c601b0100400466038c03602008008cbf7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_12 : LevelN true s12_T 6 s12_d_6_12 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 1029 507 0 0x30260582b02c018002c0301600c1581300b00006658160000c4b02c00301600c1581300b0001866058000316c0b00000602b0000018560582158000585602c0190a702c2b0805a8030000b0ad06c2390c0388c2b00600b00180016018160018570a7065a568161587fb8162d8058030005802b016c2b02c15836018260180d8060d806005b00c0580604c030ac00c0ac00c0ac01802b000317615800185b0ac00605801836018360060ac00b602b02c0185603601836098030cc1b0ac1b00615806258161581600c02b06c01805606c0006658560000c4b0ac00602b06c01805606c000619856000185b0ac00600ac0300ac0030ac00c02b006015806158000312c2b00019761580000000aa000037eb9f7e0160062ec0b000c41816000c058000c005600c1b02b00602c2b05b015836018360180000b601a21583600606c0305b00c05600c4d85601bcdc2b06c74f85600b60ac05800c0580301601c13cfb81f8167d81601976018b615c1bc1b823c19c0b00c0b82f8032ec030ac0348b68060d8006158000003481f82b00601b0000018160183600cbb00c5b00c0b003016176158058000acf8f02c2b002c01856058018562ec01815bfdc0b00c0b00c0b0ae08e71975e159c677f015816015816013be7770158160d806142b106c033b7856fef4e300c0580302d38c0580302ca159c69d9c2b101601938d00c0580673f02c018661580601580300b00c0d80b00c0b00c3302c1b0058060580625801615806016f8740305600c2b026058000000c15bcfc1b3af8fcf0ad4e300ceae0acb2dc0b) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_13 : List (List Nat) := rdLv WT 9 48 0xc186380100400c306180802006130c186380100400c271830c36380100400e1b0080084c22d30c06a020080184c300d8d4040100309c60b70100400c261806d6e020080184e3001004004b6130c036020080096c271806d68010009984f1b1806c020013309c601b00801fe266182d00401003098600200801fec26180e004010009984e300d804002661169c601b2c80400266138c036b40100400c27181e836380100400e7a0d80802002d31e836022c80400c303d06c040100099c601b01004011a2d38c036022c804011a718454360200801860c30d808020061845036024380400e308a86c700200801c601b0100401a961806c70020080352e308a06c040100105c61a80d808020061845036350100400e308a86c045900801c601b0100401a761806c0459008034ee308a06c04010012dc61140db6804590038c22a020080184c309c8084a0100211c60c1010940200618304040100211860c10109402004238c036c10100400c300db04042500801c60380109402006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_13 : LevelN true s12_T 6 s12_d_6_13 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 635 538 0 0x980300562ec0067d9f1c0181b0001856019f60ac0060580302c01816002d8005600c0b68d9efc099f6158058067d80ac0b03605816c05606c0584606c2316c0585602c03140e7b700b610d721581601bedc2b87ba1de0160018900b0000c0016c015803056000c02b0000c06e1ce1583706f833806058032ec0b82fa05601c37d2b82b806958060580303609a367a705600c158bb00c05606c0181580300acbb0acbb13ee79f00c0b50570560b601883200c3316c2b00c130000c0d8160983605600000031f60063ec02c1b0ac00c2b0000018161581601816000000300ac0001816018161581600c0980302c0302c0d806098060560d8060d806016c15816018262d836058065d802d80301600c0b0ac018260181b00602c0313695826018560585601a5601801b00018056003002b000c0ac058067578560185601a7bcf2e04c000695806056001976019060589580b0262d80181580185600000030160019760190601802c1b02c098058b602c2ec2b0060000b) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_14 : List (List Nat) := rdLv WT 9 48 0x6db4022c80084c300db68040025b0c036da01164004b71819c36da0116400e300db68045b0030c036022c80114c300db680400d9b0c036da7480800c300d80803b20012dc601b011640200d8b8c3601b01164020071806c04590026d8601b011640200d7b8c036020080096e871806c045b00801d0e300d808b2004dba1c601b6d008b2007438c0374201164020071847c36022c80400e300d808b200746b9c601b0116400e83538c03602008035a4b71806c04590080358e30d586c045900801c601b01164011d61806c04c9008004ce300d8080200d2099c601b43804002661806c0487008004ce300d80803511330c0360267004002671806d8202008004ce300d804002620b0c03602008004c4171806db4022c8004ce30d406c045900801c36b40100400a460d8e16802008018601b1c2d004010038c036b401004004b71806d68020080108e300dad0045b00801c601b5a008b2010038c036b40100401aa71806d68020080188e300d80802004e211c603801004009c6138c132380100400c27
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_14 : LevelN true s12_T 6 s12_d_6_14 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 507 544 0 0x461c2b06c0ac3581b0cc2b06c230e9582b643b03d1774ac158360ad2b0364d85606c2b0cc3586682b8a39769582b00c05695856019c605671c5bc2b0cc2b0cd0ac6b0ac6b1960d68034196c7f2f5d531ac0389ba29ea98d6018d6658d626c0309baa680700c6586b142b0bb05601a2606b0ac1b056758d62ed26c0306c6b06c26e758d60d8560d8563ad8ee3589d63580ada2f1472ec0302c034ac0302c0301600c0ac032ec015a00c056018960186615936ad93601866158064d85601816018b64db1bc0316c0b89fa5686f02c0316c01866018b6419c68670ac030ce25e259964d80713705665936358160181600c0b26ccb00c330acaaf16c2b16c030168066593601976a98063592b601896a9a6585605c49d2b20c0302c030cc0302c0301600c0ac032ec0320c015a00c056018960ac030ac030cc2b0cc0356c9b00c0b0060580030058130167d80b00cfb00602c001a5604c02c0000c0b00c1b0060ac01910f00b001840b3edc033ec1309b3ec176020581b000b006958160062dc39c0160d8bb00592b02c0302c0302e21e2d8169580580695806016f8700d26d2b45b04c136958b601816018b67cf0160ad0e78578361580b) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_15 : List (List Nat) := rdLv WT 9 48 0x301c008020025b0c0360243804004b71806c0401da80096e3001164020025a11c603801164020025bc0036022c804004b71806c04010010896e1b0116402002112dc601b0116402003eb8c004010012d8ac300d808020025b15c601b2cb24020061806c0459950018601b0116402009438c0ce380100400c303386c045900801c60670116402004238c0ce3801164020078019c36022c80400e303386c040100109cce1b0116402002138c0ce1b01004004b71806c04590080368e3033808b6010030c0ce1b0116c020071806c04590080096e300d964020020b0c036022c80336c300d808b2013db0c036022c804007b71806c70020026d8601b010023ca300d808b2004da11c601b1c008b2004db8c036020012d36c300d808b20025a6dc60670d808b2004db8c036022d80136c300dbc404590026dc601b91808b2004db8c2441b01164009b71806c0459004798601b01164011e4db8c0360200800969b71806c045b0080136e300dc8c045900801c61220d808b2010038c036022c804011e7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_15 : LevelN true s12_T 6 s12_d_6_15 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 576 561 0 0x9580b0ac0592b00058060160180b015805806a56058060dc75d2b00c02b02e39e9585601a9582b06c030568c38160186601915e0580605949e8a70242e903a15c89d2b8fb81580300ac0304c030ac018560185600671a27c015a00c0560185601866159760ac0312c0349b40186605601816019964d81600600ac0060582b00cbb4ac032ec02b02c158065da0d9f61580302c2b00cfb00c0ac030cc0320c0b00c830a0158061580615947e88f4032ec0320c2b02e28e958060ac0b01591b44380ac0b04c03001581600c0b046058060582b00c2b00c330ac49b0056faf02c2b00300ac030ac030cc2b0cc0302c0302c03502c018660580605806a3743f81601816019964d80611800c0564d8564d856000000c9b34c9b56c0000000475c032ec2b26c2b1360ac9b8e78064d8030acbb52560ad91ec1726c0193605600c2300c258071bf8d7c69d0de65806658060ad2b00d2b8a382b2ec228e02b00c2b00c4b0ac4b00cbb0ad8cfa19c2313632d00ccb00615aad9c64d856658030ad00cbb26c6984da00d1a625a25e01896ad8960189632c031962580626c0312c2b00c4b00c3326c0319601a31e0580665806158066580312cbb02c0302c0182b00ce342d8566580302d00c2b00cbb0cc030cc018964d816018960ac5b) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_16 : List (List Nat) := rdLv WT 9 48 0x300d80803be00105c601b1c0080200deb8c03638de008020071806c05bb008018601b01004004140b8c1321b01004008171806c04010058c82e304c86c04010058dc601b1c0080200b138c03638dd008020071806d9201001098601b6480400424238c0373900800848471806c0401004b084e1b1c008020021211c601b00800844161806c70010010882e304c86c700100109c601b01004004240b8c0046c0080108c300d808d80100211c6038011b0020061806c046c006e58601b98808d80061806c040197a8c03602360065ec300dcc0046c00b0c036020090a5ec30dc0e004010030c036350100400417182dc040100329860b70100401b761806c054ddb28c0365964804008471806e7259008018601b9c96402004238c036022c804012c70d8e004590080108e300d8e0b20100105c60990d964020061826436382c80400e300d808b20100205c3602008024ea1b01164020093b06c045900800848470d8e004590080084e3001004004b4230c036020080096847
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_16 : LevelN true s12_T 6 s12_d_6_16 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 718 584 0 0x360160180b0ac1b02c030161583600b00c1b0ac09816000183302c0301600c05801805824bc030058060580602c0349381601816018166738b6402c03016158360580602c2b06c016018b604ce348382b00c0ac006658060d80332c0185600cdb00c1b0ad27702c0183605c9dc1a0e8da3fc1580b005680583615823dc0b00c0b00c0b00c005671a3bc05815a5601600cbb00c834ac2b00583602c0300b00c0580638c2b0001601580301602b005806058062580b00c9b0ac3302c9b0161581606ce301581609b05606c00586649bc02c00602b00000000001805600c0580ac0580605806198161980589600b0ac00b0560582b0260160181602b005896058969002b02c018160ac030cc2b05b4b302c0302c0302c0067d8060581b000180b0560580642c0162d805a33cb30160981685805836058560583605846000b36c0980585606c0b08c0d805800c0b600312c0000000000c5b04c2d85606c018b67d89b25601816c01856491c018661585b0160065d85600b16c0304c02da5602c9b3ec0b615802c0186601918e0580605806009b00002d826c85680cb04d816e46e90781589b0ac658560d856005b00159960185606c1581b32c2b00d2b45f81582602c585e0ac0b00c2b) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_17 : List (List Nat) := rdLv WT 9 45 0x601b9c80992010038c0360243804010471819036024380400e300d860048700801c601b0121c0200e538c037c90121c020071806c0401a8f198601be4008035161806c0551e3a8c03602008038cc300d8099c00e2b06c0401004d54363801004013561806c70026480400e300d8e2720200801c601b0100400a020b8c0360200802084171819036020080082e300d860040100105c601b01004001620b8c0360200f10004171806c04010070c82e300d80803c200105f801b1c008020020b8c0360200801084170d8e004010021082e300d804009c20b0c0360200801384171806c04010070482e306606c040100105c60990d8e00401003f01321b1c00802007182656e380100400e304c86c040100211d321b1c00802004238c1321b010040041718264365b00801860990d808b6010038c0363801004004171806c70020066d8601b1c008027b61806c04010010746e300d808b6010068dc601b1c00b7e010038c036389980802007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_17 : LevelN true s12_T 6 s12_d_6_17 := levelStep_fast (nl := 626) (nx := s12_x_5) (rdH 83 7 10 554 592 0 0x306c0181600c0b00c0b4cb285605aa9c018560199680605a61d0332d02b00d56f8160199682b02c018004c0b0000c198060013001819816000c00b000c019600312c0000000006058030009816000183300c0b000602b04600c05600000c330ac00000000aa000312f795b81600003016000c15cabc0b00c058cb0160180b32c1302c0397783694f51b02c0185680b51b00c0b006343d0ac0b46d4a3aafc0185600c0b46d5d381639b8060cc158060daacf0ac0302d1b40305681727705680304c031960180b0ac030a110f12a720583729702d46c0393fb43d0ac0b46d49b80602c00c0b00c0b0ac02d05601600d0a732c0304c0341b00c0583615816158060d816159fee50000b0569360dca3c5b00b00c0b06c0580180580602c2b26c0b00003002c00c02c0301615a058000019773185728706c032ec0197601897258361593606c9b02e4b00602cbb06c0b41b) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6 : List (List Nat) := (s12_d_6_0 ++ s12_d_6_1 ++ s12_d_6_2 ++ s12_d_6_3 ++ s12_d_6_4 ++ s12_d_6_5 ++ s12_d_6_6 ++ s12_d_6_7 ++ s12_d_6_8 ++ s12_d_6_9 ++ s12_d_6_10 ++ s12_d_6_11 ++ s12_d_6_12 ++ s12_d_6_13 ++ s12_d_6_14 ++ s12_d_6_15 ++ s12_d_6_16 ++ s12_d_6_17)
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_6_0 s12_l_6_1) s12_l_6_2) s12_l_6_3) s12_l_6_4) s12_l_6_5) s12_l_6_6) s12_l_6_7) s12_l_6_8) s12_l_6_9) s12_l_6_10) s12_l_6_11) s12_l_6_12) s12_l_6_13) s12_l_6_14) s12_l_6_15) s12_l_6_16) s12_l_6_17)
def s12_x_6 := toC16 s12_d_6
set_option maxHeartbeats 0 in
theorem s12_n_6 : 861 = s12_d_6.length := by decide +kernel
def s12_d_7_0 : List (List Nat) := rdLv WT 9 48 0x601b12804001761806c0425008002ee300d80802650bb0c0360200802aec300d8080200d6b0c03602008039ac300d8080200e630c3961b0100400c300d808020015b0c036020085c1ac300d80800154230c03638010002ac300d80800152130c036022c8002ac300d80800151330c036020005584c308a06c04000ab0c03602128002ac300d80800034230c036020000d48dc01806c040001b0c036380100006c300d80800032130c036020000cb4d001806c040001b0c036022c80006c300d80800031330c036020000d84c308a06c040001b0c036021280006c300d808ca0351806c04031228c036020000c64c551806c040001b0c036020000cc6c301986c040001b0c036020000cb0c300d948040001b0c0363801004000371806c04590080006e300d8084a010000dc601b01004ca0361806c0401018918601b01004003261806c04010018d860330d808020061806c0401001618601b2900802006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_0 : LevelN true s12_T 7 s12_d_7_0 := levelStep_fast (nl := 861) (nx := s12_x_6) (rdH 83 7 10 3969 0 0 0x8060560585b000401ad600000cb58000000069dad60000300562d8061580300ac030ac0001866158060ac000c2b00185b0ac006056018b60062d803016018960580185b0ac00000602b00000062d8000c16c0000ccb0000d3b0000199600185601a00b600c2b0cc158006000000b600642b003002d8562585600c0cc016c4b0ac00180ac00000000018b60000dcb0069980066580000c005b0000000000616c0185b00602d801896000000180ac0000019060000188300400ccb0006b580000199610003005b000d3b0b600062d800000602d800c000016c0000602b000000000400ccb0006418034cc00332c0800180ac000000060010002d800332c00ccb000c0cb02e78000000030cb020062d8000000c19600300658165f70065c702c5b02d45b4b4e02c01816000c4b02c018960580602c0302c030000032c0366c032c000002d806583602d86588b6018360180016c0306c001962d832c17bc5bf05b5201a5a7432c028605b12c50c4b143000014196a18cb00c0b00c0b02d80602d80b00c0b00c00b0060580300a4c16c1b00c4d90b60599616c0b5ac5b02c00312c0b12c0b001896058960d808062da362da018b6000000000801996000d6b000000199610003005b00062d80069d8040000000040302c0340b16ce322d8160062d806a65816659c681616c0b00302c0302c0316c018b601600c0b00625816a00d3b5ac4b02c0180021b16c0312c0b32e1b00ca86c01ad70d8066580032878cb25b8105c418000000000d9b020062d80069d805ee0000665806006581600c0b00e7ccb034f41601601816018b7c32c13006dc17f00c65800d9b132c5b02c5b19605a019960189605a7625996058034cc03050196006032c018b6040cb001a7601041800000000000c32c00305071964af02c87e00c81e058b605a8b68f7c0b00e5c71e068e66c0189605a8034ed9b12c0b00c05806058062d716784ce65846e07fc03083c0b140d782ee01844cb000070e0cfc0b60009b016c9b16d43105b00c002d896009b05b032c5b032c43716c80e06583370e5816c58e19609845e0fb89b0b6118099601826018cb04d4319680665826258269d896658260182601840cb22d80604819616c065805b4ec022d806032c197816c113605b04d33001361182d846119685b0cb042f0ffc16d48068f7d0cb01bf83270a1816c4b14312c50c57e2b7095ccb089c1ef026c31ea668aa26c32c0302c0302c0b601800377063e16c02c0181601826c00302d80616c9b216c0b32c2d816b5810b60189605a76258009b0100c8b68062d808300019db00000020066580035ac00000066584000c016c00182d8000000000008060580681648b6058018b601a99605996a0585b02c00c06de062e2d62d80580302c0189605a8034ed6b12c0b055e127843e073c031360185b00618702d3345500686c01a2a32d401a27617b912018a9c53e12399600d382be0199600e1309554452e11f842e071c0cf82ae528064ec90066580709801a11806a4da11949b006814278c018960189601996018cb0037e065c266018cb003211801841ea1189b16c230c7a00d3b12de312c019611800c08132c5b0204cb26c01a9d9962582600c4b04e1332c030132c26ac018260182601996998cb00099829e4d80632c080649b4100e0301000000000332c2000c5b018700e13000d3b00006658408060936a018b60481106000665801a76020010000028e0201a009b044dd80304d80640004d8036ec136658426c03093600189613601826c80685b32c20b601840001100002d80608104d805b00c2d93600c2300182300c21e49b07fc76658038eccb00061981600619600632c0332c0332c0001896cd801801ae65806196025c01bc0180fe0582800fc01f000c9b08c13680307f806593665813632c26c32c26c32c1cea189601896018b600679964d8cb0ac04780ce4d85616c02f0ac149b00c2b00c2d9964d80693600682344d80386c0386c00626c00c5b0030cc0b0018670d800d6b0035ac000625ad60070d800c18e0ac08700470030ac00c5b0030138160a0000181960030cc01833000060cc0183300612c000031960001832c000370003019600032cd0b2cd00186600c198000306600c19805f8000001c080000332c0000665800c1026593600d032c133032c26601804f180312c0312c0319626600642300301fd4231362d84602f44cc0cb08c00609611808064da464da0800000000000665840018b6004e01a660000ccb0000199610201826cf326d40316c09022ec00180998000062ec01906000000000c2b00d026c018574180004d80304001bb026c2b32c213600342b0998026c0062584d8019d601a2d83665842d83601840004da7304da730062d80998b601802d80602000000b6) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_1 : List (List Nat) := rdLv WT 9 48 0x601b0109402001238c036020099448c302986c04010030c0a61b0100400247a58c036020080048e300d80802003330c03602a500400c300d80a940100091c601ba4808020061806e92020080048e300d80802000f291c601b1c00802000f38c03602008003c4271806c040100078b4f001806c040100079c601b0116402000f38c03602008003c2671806c0425008003ce300d808020072b0c0360200802c6c300d80802000e30c036200100400c300d808021e1230c03602008001aa471806c7002008001ae300d808020006969c601b01164020006b8c03601000981ac300d894020006b0c0360212804000d71806c0401068918601b6e808020061806dba02008001af5a1806c040100035c601b0100401d061823004010028c0368c0100400c3046008020006b0c03602008039ec304480802005182243602008018608901004000d61806c0401007398601b0100400175238c0363801004001771806c04010005cb4e300d808b2010005dc601b008002e266
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_1 : LevelN true s12_T 7 s12_d_7_1 := levelStep_fast (nl := 861) (nx := s12_x_6) (rdH 83 7 10 3439 213 0 0x180b0034858058000c3302c03016000602c00620c0b018b80602c0302c0316c02c0180b00316c0b00000d216800000c8300020000332c04c7800001996000181600c0b0066581600ccb02d2168b605a8b6a69c0580302c198060cc030cc0b0060cc001866018660181600c0b0062581600c4b0000187837d9b0000c8b605800602c00c418160000605830700180b00332c00b00c0b00000316c05a19816000320c0b001805800060582ff006cd805800600b00c0b00000d2168000000005ee006cd8100316c00000c0b00c0b0158160032159960599615a058b60580196b02c0660ac0030ac0186600c3302d334019968330060801ffc5ac0b006258cde8b5896016b003485816000060cc0b00c05800180b00188302c05de0180b00c0b00c5b00180b00316c0b0001816018162d81665842d8160035ac05b02c00605803036018360018660d8030cc0b00c0d80606c0300000002d80605a1605a00000c0b000188302c00602c0b9c0301601816006b580580000600b0030010600c8304c00615806418000c02d0b60580183300c0b00188301600304180b00c0160060160181645b02c00000c008300620c0062581600620c0b0031060190600066d8231c0b69070568ef0b61581b0ac9b0364d8b68c750c5b02c0182d8060cc0180b0030ac4183620c2b0060d9b62d8db22fc3966d81336c0985616c2b08c6584685a2fc2d81600c0b50cdb00c198030160066d88304c419b600c131b6018b60188b60585b0db16c3316c3300c3300c5b00c8316c0b00c0b00c22dc0b6418b641816c1320c0316c0336c099b604c2b0361584606c2322dc5b1b60b6816801a058db0cc80643300c8af50c5b02c0302c50d1fe0ad1ce16c2b0b61590615906403241806158064d8cb26d4345781600602c018010601906018418b60185b06c00068db00b0000c4180b001820c05800c05801a36c02c000619816000060083056018b61061580320c5b0062581600620c0b00018020d1b6820c3300c33000c3300c3300c00000830060021062d8418030330020c001a36d000000000019060400c5b0000060830158106158660ac0030ac030cc0300000110615996041800c4b0ac00303300008316c1b32c20083016c08316c0181b00c1b000c3306c018660d80601b00c0418000002d815400000641800031060000000665800640c0006158006818131dbc1c1c0180b0000681a06d0300306640c00616c0340c0066580605a01a0600340c00640c42f80683f20da07c000018b6cd80666c0033fb8cb1d9c1bfc018ebe0582800c0b00030b60d90320dd01e00b6818131e5ceae1c7cdee16c0984632c2305606d006818b68180606c0305b00d4316d0306d0302da0bc0da00d03e40c26c030cd06c034038016c2860ac78f3a78717377816dcb41362d82b00000060002d8160180016c00000000d3b16c000d240b0b600080000034ed6b00001b9c0064180000d245b00c1b003481a06c0001866800c5b006158000c16c0067d705601ad60dbe0060830000322da00001efc0000320c00020000cde001a0642800cebe85b40c2da862d80642d996818b62860cc030660018334cd00665a0cc018660186601804a18030b600c4b006670286000606c01816c003033000c02d8000d03074706d700332d030b603338000c0b606c000006158006a1a0601a0601cfc1b3c00c130000302d80000003016c0000d431020180b6000201a48b60196b0cc030cc48030cc030cc0302000b5842006658403048b6001ad6018960032d60000069980199600000316b0066f0000000605b00000000602d8002100376c0305b000000c0b6000000000801996006ed8060b6000201a45b5db16c019b9cdbe1980619800619806198060000ed801996108403045b53b00c5b0006b580316c090000000000000000302d80000000c05b00042006b58060b6000001816c00000000100332c00d6b00c16c00000c1580182b00181580185604c00602c000180560060cc030ac00616c030ac0062d806058b60ac00615800c1586a700c2b16c2b16c2b0006cd8000366c00cd2e32c00316c0b0018b6800c0b000316c0562d815802d82b04c5b02b16c2b16c2b026118cb08c5b02b4018158060cc00c2b05b0ac0182b02d82b00c05605b02b40180ac030ac030cc2b0cc0ac0b615806158016c0ac5b02b16c2b16c0ac4b0560185616c158061585b0ac5b0ac5b0ac000062d8000000003005b02c030000b6) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_2 : List (List Nat) := rdLv WT 9 48 0x601b0100401d461806fa602008018601b01004018461806c70020080026e300d808b2010004dc601b008004c1361806c4a010004d8601b01094020009b8c036f10100400c300de0404010030c1de1b0100400c300d8080200e930c0363801004320071806c04590086400e300d80432001330c036250086400c300d8084a010c801c601b0100400ee61806c0401005f98617b0d808020061806c0401000418363801004017961806c04010009af2e300d8084a01005e5c601bbb80802006185d43602008018601b015c8020061806fa202008018360200800caa460d8e00401001958601b1c008020032b8c0360200800ca4271806c045900800cae300d808020032899c601b01094020032b8c0360200801dac302186c04010030c036020080298c300d808020032d31c601b73808020061806dce0200800cae300d808020012291c601b1c00802001238c0360200800842471806c040100090b4f001806c040100091c601b0116402001238c03602008004c247
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_2 : LevelN true s12_T 7 s12_d_7_2 := levelStep_fast (nl := 861) (nx := s12_x_6) (rdH 83 7 10 3780 324 0 0x5d80ac0bb00026c12c158006136018bb026c5d89b1761360030cc004d800c12c02ec5b06ccb0802ec05b02ec5b006005d8030cc1b006198360181b00c0d80600000016c00326d0b26d00001802580000612c0031330258030960000c258030960019960000308c00608c69b806d1720db3fc01c76658003019600006cf732c030cb19ae195e00cccf02c140065d80018361182db43c0da00d9fe08c1593665804d86583601805b32c15998e6538b60cb16c2b016c001a93000180000b60d8062d800316c000000000ccb16c0201a38d0b600686c0000665c36000080000032ec000068b671916c0306c00d04681b0060ac0185600019970d8000182d800d9be0ac00305d80018265803211800d99e8b60658b600d00032c13319604cc019613304b00c4b08c00309600c4b08c0189601896018cb1330200665840302d9c645b000c33000d6b0000604cc0000010034ec00000332c2040302da362da658062d80035ac018b60000000000000000302d8000c19800c03300960000184b000c4cc09600c258000309600c2580066580000c23001823190e018560d8560d8571d99600018c7732c030cb000cc4f02c140065d8000018361184d85606d00602b026c1b00c2b196158366378560d8cb0c5f30fc2b0032c2b06c030ac0316c1580625806659366178b615800e9300000000000601360d8060026c0080602b13601c3600003436000000665c360000100000c00ac9b00c1b00601580602b000c2b000ccb0ac0301598ae186e018158061981600332c2b000001896158000c10cb10ac1b0061583600c1b000603612c1180061581b00c65899801908c006c4f06ccb06c5b06c5b06c3306c018660d8660d800c12c2300060da560da080000000001996100062d8018660000006658400060d9f60da018b6001996019960117600000018bb00000000018368183680030cc0000c198000c04b0001899812c0184b0000612c0184b000ccb00003196001b03c502c0000000000190600000030ac018b600069581316c158000302c00316c0d80018b605800d16c00c2158061580300ac030ac0006198560182b000034ec2b0018165ff85f7806015806bd702c0188560000c00000cb040316c0bd70000000000000060032c030cb000c01962d81020000000641800000000c00cb0562d8030ac032c2b5001a1580cc15800615806198061985699a0006580061580616c018961580312c0286000cb0b60d800d0ac6585b0560d8030ac0181b00c1b000c3306c018660d806000000005b000003082c001cf80000001800cb00069d80665801832c0035b38a058000000666c0319b00072e0000069db360000019960980062e9c65ae5c035af916d69e0001832c000d3b66c03336071e00c0b2cbc2c3c00c4b02c0069db360ae72adc030099609816c2b142e02d8e1ca305b593a71d60e8ef56f8560985b06c130ac032c5b4018b604c030660061593b04c2b0030ac4b04c1b4ec130ac0183665a2d8cb04c16d006b4f02619806865866018b6158a0f50c158264034ed4304c0306fe65a8616d63e9bf57fa39d5ae158265538b60985602d8069da8609806158061964d82b00305b0018b600c2d803770060580062d81b00034098b6018b6000193b0b600616c0302d00c5b028062d801a04d0b600030cd003056006b58030ac00069dad6036f00605962e15de0061585b00d57e058280008068134100000000000ccb00312c0018b6157e01a660019960019960000332c0064ec02001a04d16c0810000000000001b3800c508562d8030ac33026001856018660180000e58069d826658262d82625826a003413000c06600312c1312c13001802600c098035f00c09800181300030026000069d8130018b604c0304c0344b04ccb0b609a7616c1300c20405b00606c098006658b61983600c3304d3316c0300140e02d8960980312c1332c0000b600601300181303304c001809801a7609800c04c01ab80604c00372c04c0000300580181600018160d3c0301600c05803005806058000c02d0b60580183300c0b00188301601b3600b00300b00c0b22d81600180b00301060580018160d1c0301600c05800705805806058001a160a1708c702d8cfcb316d4316c0b0060b6018330064185b02c030b69ff0569c70b61581b0ac9b0364d918e2d8360580615806856058060d806858b610b08bf407b960cdd0b72d0b026858130ac2d856118cb08cdb45f85b02c01816a1a160183300342c4181685801a166581609a05a1600c13216018b60188b60585b10b16c3316c3300c3300c5b00c8316c0b00c0b00c5b00c85845b816c65e59916c0b02d826058062d8068581342c0985606c2b08c0d84645b8b642c16d02d00340b21619900c86601941e115e80750c0b201906a1816064e0e750d3ee0ad37e16c2b0b64d385605900d40b00c2b00c9b1964da868af02c00c0580302c000c05818f803485805800310602c018058060580601600c0580006b5816) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_3 : List (List Nat) := rdLv WT 9 48 0x1001806c042500801c601b011644a010038c2281b1280400c308a0084a010030c2281b01094020071806c0401001198601b0109402002338c036021280400d475d0c036021280400e300d808b6010030c036021296c020071806c0401000998600212804002661806c0425008004ce300d80802006130c036250080184c300d8084a0100309c601b010020ea300d8084a0083b0c0360212804010771806d1e02128018601b0109403da0038c03602008854601b01094022161806c0401000858601b01094020010b8c036270109402c300d8084a01000adc601b010940200ecb8c037950100400c30c986c04010030c03602ec00400c300df5c04010030c0360200803acc300d8084a017b801c601b1c0080200c7b8c036022c804018f71806c0425008031eef50d80802005183d4360200801b1a1b0100400a300d80b18010030c036f40100400c300d8080200c4b0c03638010070e0071806c045900e1c00e300d8084a01c3801c601b0100401d56
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_3 : LevelN true s12_T 7 s12_d_7_3 := levelStep_fast (nl := 861) (nx := s12_x_6) (rdH 83 7 10 3571 429 0 0x10ac03235e15816000ac5b200ac1b02b86c1013615846658560d846b58202d8fb70ac016c0254e05711f02c2b201849bc158cb02b16c0ac030ac0332c2b02ccb239e343c42b00e1b0acbb213e15936658566585616d05e15816018163ebc2b77fa86158b61596fc7fe000071f7467c0b480616c000003176000000c418000c1005b06c056916c0180004d80701f06c030000f770016c018564030ac8032416c0306c00e4ce3ee31e80681b000000c2ec00000305b001c8bd148a1ce42b0381cd77341ce322d5d50fa90f209d0ad2db8e31fb841e39f12f215900c2b16d42b16c2b16c2b00c2b00c2b0cce30cc2b20185644b0ac03442b02c1479c44bc8738697907f411e02e159c61599342b8f6f3bbdd9e42b2d78fbc02e36e01856018b60580ac0332c158065d85600c0580615802c856059960980582b02ce30ad07702c2332c0b32c07b38ec7002c2b20590ac80b40302d0d976202cb58160856018856058856058028c3815996449c2b02d2b02b038c83785611996159961181601816019834278f5f3b9dd7e15826159c63e741581602b02c9897856a05a85606ff9c60599fe718561981699a01a65a199c60180b0acb4f0207c0b0ac4b02d40302d3b44b02c030165a738c0b1ef83fc2b0059085602c05640b215816658d270ad06740fe01e059c62058070d8165d80f571d6e081601ad60058060580605816c03016c0b06c0306c00306c03036018000010b60599616c0b5ac5b02c0030cc0b0cc1b0018960589605803002b02d0bf00013700706c0b000f47001005b06ccb5ac002d80b4158170bf00c2d8060da4ac0b003004d81601d260583600f4f02c2d801682b02c03026c01604030158062d800000000100332c001ad60000020181581685f800018bb00000620c00000ccb5ac00003002b4030ac0180562d8061580018bb0ac0000c4185600302b00c5b000806924d8037f3896018960018960189601800213320181601a0580ac9b02c00c9b00d242b40b136058018160181601b1600d8b00b0060580312c0b79fbcdc01ba9dd3e258160190560018560189b0066590da078e00d26c00d04689b0070d82b000c2b00c26c01821b00001896e97000682b000c2b003017600069760ad02c1c61760580ae00e0584bb086c856658166585681749a05a667f3c362ec2b02c2b2d1d7b016bd80b061b211d02e059a7c2b40b797bc9c333a3dd0e816198160180b0060ac118058001a1b02c0302b315c019761580619816400018960581006b582555e9e00dcde198061980061980619923bb8035ac4c3806b588900c0b00d02c056f4702c201a4856940b0038cc158006158038cc0186605a80350ce3300c05806059006b580580302c01a765ac0b22001916d000001ad600cb5800196b00196b0065ac059f00f5c200665801ad60000d6b00312c00332c0034cc000c05801a402c0006198160180b00c0b00d6b0035ac01600c0580305ac0b0165c0f3c030160181601ad60062d802c0180b00312c0b0070d81e3800d20c15a0585ac5b0162d80b0158b60584185b05ac9215a0585b02ccdeb5b9bc0b10615c560adc6e0588302c0b5856d1f0b6c7f0ad02d44b558ac4b02c0301600c05601600030cc0b0000cb5816006056018b600c830ac0312c0b200d0d840301580300ac0301580030ac00332c2b00006258560030ace5f0e4f00c02b00dc8e0580310ac00018000019608062d81c8e000000000000003000001962d81022ec00000031760000000018065813600c2b00cb09b001a15832c0004d813301360960ac00309b00c4b026c018cb09b0006585b06c00685632c2d82b06c0185600c0d8060d80061983600c3306c030360181b00c0000002d801960030cc0000c19800c25800c04b0001899812c0184b0000612c0184b0030cb000031c64d8019c608ce31360060ac00c2b0001996718032ec0030ac2d8066581600332ce300000625a000184600304601b83c936dff17600605d81600065d8000e3b32c030032cdaf367c000c9b08c1368036ff8196009b0cb2ec258062580665936dd732c9b01964d85616cda70ac1404db63c2d93601a4d801a08d136176000c26c00617600018418377db7e019b6e15800c2b00316c00e934000c65a3b249b12ec032ec00609b096018960018960189601a3b133000c6584600e3b0032c9b026589b4231b4e93625d84600cbb08c01866118030cc23000c13609600c4b08c0184b00625846000c4b00c4b00c65899801964d8034cb001330032c00312c0312c0319626600c2b00d026c03026c2b32c21360035ac2b00386c0004d813301360960ac00304d80312c09b00686c26c01a5601a2d83665842d8360035ac05b06c0302d803036018360018660d8030cc1b00c0d80606c0300000002d80064d9b64da0030cc000030660003012c000626604b00612c000184b00612c00332c0000c0580180580605926c0b0000c02ec018bb001866058018bb02c00c5d8065d80000193611826c0b0060582313665826c00659361585b0acbb0ac26c032ed01360580605806659366af8b64d80602c00d0460160000602ec15806176158032ec5b006198160062ec0b00000625816000302ec0cb00000bb09608c00312c0312c0317626600c0042ec5b0bb006198461984600304b0bb) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_4 : List (List Nat) := rdLv WT 9 48 0x300d808020013211c601b010040026523f00601b01004002671806c7002008004ce300d808020013169c601b0116402001338c036b40100400c300dad0040100099e36300d80802001338c036020080138c300d80802001130c004010021184c300d808020061291c60380100400c261806c70020080184e300d808020021309c601b0100400c22d3c00601b0100400c271806c04590080184e300d80400266130c004010009984c300d808020013309c607a0d80802006181e836020080184fdd1806c040100309c601b0100400c56184503602008018601b01094020061806c0401004698601b0100401dc618450360200803b6e308a86c04010030c229150d808020071845036020080148e308a06c700200801c61140d80802002d38c2281b011640200718450360100099861140100400c261806c0401005498600212804008461806c04250080108e300d8084a0100291f80300d8084a010038c070021280400c300d8e0042500801c601b0109402002138c0360212804005a7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_4 : LevelN true s12_T 7 s12_d_7_4 := levelStep_fast (nl := 861) (nx := s12_x_6) (rdH 83 7 10 3253 611 0 0x95810ef000753f1975178dba1de0000c0b00340d8026ce806958058061580b17600c001755f4ac0b19609802c00c65802c018502c2d83602c9b00c0b5260d880b0b602c0316c0599645fc058b600b00625601836200615800000e72e52b0269582b0000325600c28fe102d16c0b06c0b176058060d801801557aa78161964e1c8e780b16c0599602c5b0160062ec016018b60d92ba3b813605b4ac098b61582d84632c05b0360580302c5b4ac030360184f7c5b4ac1b4aca3785b0ac0d81600c0b25604d80749a0d806005ba9782b16c2b13f7413602dd4fd256a0b717f480695c73d0b695952f523e8ce87bc37c2d9969585b32d04ac9b4ac9b0cd2b13619a56026c5b4acb77289c9170b601a16c03405b2ffa562d913c9b002c01816529c0009b000b605a5621ef0df16ccb4ac04d80b602c0302c0300b0293e004d8016e1fe958b69580b6058560b6118cb016d25605800026c1b02c0000087f923702d836018361981619836018160181625816258160181600302d80000c05b0000602d802238060b600c2d8000300b600000c05600000435c0018b6000001996236e00000ccb00060ac030ac000185604c00c0b0010d700c02b0031760185600310601940f05600602b16d0ac5b42b17601976158065d8065d806158065d806418060ac0188300c41806158064185f7087e0185665806658ace1e18e1580001856003056a3fa18e018562d8562d8560000000e8be32c509d00c0b0000ca6f85605b02b02d81580306c030b6056019761580320c2b00c0560d81593606c2b05b4c3c10a3b81585b46c86f45705632c0ac5b02b08c6584743f026142b0030158062ec018830060accb22de0ac03015806158062400ac2d815976159760ac030ac0320c2b20c15806016e64e00ac1b02b08c0d8462d8130146f02856006015806158065d8565d80616c2b00c8317bc85f44f05632c0ac5b11cf05601856019960ac030ac0326c658574370b615800000003481685f80000004b9d00602b06c0306c0300001000016c0302b00c5b85f8560030967916c030ac0348b6885f8061580000034158b60ac0001d11c9580181600184a7c5b000615945f0066585600ccb488562da2de158b68e78568030ac5d8065d856018bb00619856000c2b00cbb00c8300c1580310600c4b0ac00185601906179c2138003056006435c2b00c0158061580000018158019961580305600000c86b85600300158061585d856000320c2b00001c33c0ac000c1580000602b00000000219e090f8034cc00332c00000ccb142f0003005b00062d8000000000008db8060580738702c0562d8160062d8071870accb02ccb0ae39e0585b02c1760ac0030ac030b600c3302d337f380332e1b1760180b00c0b00c5b0062d80580302c018960599bdcde00d3b5ac4b00b5800645b40000018001060030041803106000376c041801896000000c005b0000000142f00305b000000031f600302d80185600008067d800c0b6000019f6505c019967d80332e82e16cfb27ce16ccb3ec2d9973e716e77e4b5e57e2ec03176018bb0062ec00313616c0316c018b600c2d8030b6000c16c2ef841f0019f60019963ec9df8003002d8018b600000006098067d8031f600c0580185600002019f6019f681b3ec00c17600304180332c8067d90d7040347d80b00395b906e31e0000000c5b0267d82b0b60d8fb05b4abc2b32c2332c230045b3ed0067d8b67d80606c03016c4158367d812a708b6a00e31e3ec026c032ed06c03000b6000000018000002d8166585b006000200b60000000000199600c2d80000302d800003016c000c00b60bae01802d8030b60000c02d80000300accb0accb0560bb0560185600cbb00c15c23c03817976019060ac030ac019060182b7c3806edf20c2e7841700e70f33f99b8562d8062da5400316c0316c018564cfe66e877800722f19719743bc0000c2ec0000c20c0060580605616ca000185600b006947856058cb04c0161761580342dc0b00ccb02ccb007eb81601c1600580640b475c21591cf0162d92370166580b40302d0d976202cb580171b700605601805600c802b00c2b000031761580000620c2b001c6de67f3370158b605a15a2da8ff8566581665c69c2b02c5b02ccb02c65c6bc0b435e18e15c46718571184e302cd3768b9c6c870ad087827c09ce3016c0f0ac0b5b3ad7c5b0162d842fa0fc0b3538567bf9dae0165c738c0b207843d40305600c0170c700c2b4add11702c2b40b16d28793f81619600b16c0599602ccb239e02c1767079c602c032ec00d0af02c0332c0b2ec0007e781601b36005800ac5b00ac1b02b0136658560d8560b63f1c2b005b056058b601836018b60584158062d85600c05806012af49dc158cb02b16c0ace3214e15846658566584616d06e3efc2b783b9615826159c64070571df02c2b2018473c15806487c1599605826018bb00602c2b) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_5 : List (List Nat) := rdLv WT 9 48 0x300d8e0040100105c60990d808020061826436380100400e300d8e0045b00801c601b1c0080200d1b8c03638010077c0071806c0401002058601b1c008020040b8c0363801004016371806c04010010908e300d8e0040100109c601b011b0020061806c046c0080084e30dc06c04010030c3701b01004004271806c0401007798360200800845a61806c6a0200801861a10d808020061806c0459008018601b01004014f6180080200a728c03602008029cc305b808020051806d6e02008018601b0167c00a300d808034d51806c0401005358601b0116402004238c0363801164020078006c0459008018601b01004004260d808b201001098601b0116402002138c036020080096c300d808b2010012dc601b01164020062b8c0ce1b0100400c303386c045900801c601b01164b6010038c036020026d4601b01164009b61806c04590080136e300db6804590030c036022c807640071806c0401003a18601b0116402007438c036022c80401ad7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_5 : LevelN true s12_T 7 s12_d_7_5 := levelStep_fast (nl := 861) (nx := s12_x_6) (rdH 83 7 10 3206 695 0 0x687c5415e3ff09e0585735f02c2b4e73e2ce0585698d99f46f2fec275dfb95f729e64f29fd17c6580605c35c030ac0332c0b0ac5bcfbe73c058062ec0180b0060d996285e2de77c7da2d80616c1b00c1b32c5b32c1847004cbc00004d80000005b04d80632e82f9d71f6c35ea0e0181601996816b16fce7e6dc7de3df07e2a0f35702e69e2d8160db9c702f37e94cbb00cbb00c1b26c1b26d83ebb702c0302c03655c5bca3991ca6e0582b465c0b02b22ce058569943c9fd7ff0162d881692d99738c40b00ccb02cbb0040b00d9b002c0308c00608c039a3926d8eccb000ccb02c00199600038eccb0062ec0018bb24000c0580180580605926c0b00031960585d806658030cc0b24000000f1de42f06e00000366c0000333600a5e018cd80189600100316c0000300b00300b00c502c003016000d9b02c001816149c0301600c05800189601601816001802c00c02c03140b00000ccd81600620cb2f00625816480018c87832f03e0ac50f32f03f8e7c6f85600615d45c658062ec0188300ccbc87885685b06d0ac9b0364da271c5b06ea2e0185601c61c2b9178060d80790f040cbc0b82b06d42b16d06c2b00cb5d3916d1de283997817c6b81615b13e018568e78161580306e19f45f0ac5b02c1b196018bb00602c03505681602b16c0b0ac2da30e159960580615c73c0b0b6058061582d856b58167182b26c0b26ce302c2b0b61586605a6689b32d0cce300c058565cf8b602c5b01616c0b0ac4b02d40302d3b44b02c0301663f38c0b27f9360002b00136658560d85616c85600b61582d82b16c0b02b00c0ac5b0ac05b0066588678100180ac5b000d6b00c5b000000000000000c01581b0ac0009b002d923702b016c0ac032ec2b0064185600180ac0000602d800c00002d8018960000c02d800060537c013600000016c01b0ac1b0ac1b0cb0ac5b32c4d81b0ac305e2d80000065a9af4cf9f7c77c0b16c0b8b7a01cfbe39e0580000032c01625816018162581601887f02cd6e04f7000001962d8243e098f80000000000003032c5b06582d8562d85616c2b8bfdcdc030ac03bc3c73c2b001964d85616c2b0cc2b4cec4e032c030ac02860b615896286258050c00cb001800032c0060e58004ef006032c0000dcb00312c00c00032cbb00cbb13616c0316c0316c0305b00c09be0cb00e62e16c0003000658b6098b8000000000030196000d6b00c16c000000c0196a638b71af0000659205b026b80000032ca63d2fc2dc6bc0b16c0b00e97e16d6b02c0000001962d94fe058b64ab8162581601816258160181605b0267801962d803983865800c4d85b0960189600189601896018cb1330032c5b0072ff0cc030cc0030cc030cc0316c0316c00305b00c658800605b0000180b600c2d8000300b6006196026380189600c2d8000300b6006196001a6600c0615f03e1960accbc0fe03f00f7e7003bbfc65c6597601dbfc32cbb00c8300c8300c4b732f0ae5e9c2b48b6a39e15c65c2da1ff52fa9f806158061964da16d37f85704c0b86582b16ee5e856a2d85665e05effe05df7d78f00eeee058b6058b600c2ba17d05e7cf1cf02c2b005c3edee032d72e45b47381601816019964af00022dabebaede158cb000026c65836158000000b6032c00004d800000b632c5b48dc2b00c1b00c05b06c0306c3306c3306c0306c030ac4b06c4b0ac0303615836be3aebe158cb0004dd9fc1b0ac0002d826c2b06c2b06c0cb16c2b00d8560d8560da26585616cbe7aece159960ac04d85632c2b06c2b000b6158b6158b6658158b61580b6a4ad02ef9e4aee6ea5bd2be79f11f02c0e274ac0b34fd2b64781695971e537894f10ee3578166374ac0b253849e1ff54732c0b00d2b16d1cf8bb81665a2d81601cf3ccb02c0343302c334ac0302c0302c4b02c4b02c0302d6f8e4ad16f6f7af0aeeaf17702c2b16efb73da9ecef66f4aec7ea674a3ac2e05d75cc5e49fa9782b16c0ac2d85601de1eeae4d8cb26d0b69270142b006015806158065d8565d82b00c83189c92f44f2f0e48e782b49b0ac32c15a16c2b006658a1781001dd9c7da2d800665825ee000000000000018b64f9d415dd7c7da2d8562d815ac5feeaf737401ae8f73f0ac7d9964d9964d976b6f806b3397601947e2daa5f49f9060190601987c91e00ae2ee058a24de24158062daeb4fd97c2b38c42b26ccb0accb0ad60f02c42b5430ac5b0acc2e48700ccb00d26ccb589c9b0072ef12c0312c00312c0312c03000426601a0ad26c2b0cb09b0ac9b0ac4d856a0185601a85632c2b56c2b2e1ca5756d26e1589b0ac4b0ac03b03896ad80641592136032d4ad91dc4d84609b401a01964d99609b0ac0cb26c030ac25806258064d8cb26ccb0564936032c9b05685b26c002cfe065aade9e3856065a15a97615976a15a66b138032ca4f54d25e0996437aa642b0cebfeaa6198015a00c0560185632c2b26d8de242b32c1586615926c15806258066593645b0ac0062da062da8600000350c000c1430018050c00c4b0000332c00c4b000ccb000d3300062d90305b401a40c3320190cc032dfd48ea182b50c2b0b6018561430ac2daa3f524e1585b0ac16c9b132c8ee4da002b40180ac030ac030cc2b0cc1580615814316c495ae0ac4b0569361586582b50c2b) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_6 : List (List Nat) := rdLv WT 9 21 0x1806c04c9008018601b0132402004238c037390100400c300dce4040100211c601b01004012c60d8080200422918601b1c008020061806c0487008018601bd3008020061806c05a50028c0360200d454601b01004015161806c04010077d8601b01338020061806c040100541b801b1c008020061806c0401002118363801004008461806c70020080108e300d8e0040100271c601b0100400416
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_6 : LevelN true s12_T 7 s12_d_7_6 := levelStep_fast (nl := 861) (nx := s12_x_6) (rdH 83 7 10 1532 838 0 0x19a7fc978bd38575b7001a30e15996158b68e78562dd6dc006b58560bb05600185600cbb0061985600c5d80320c1580061580320c01896158031060cbe15fc030ac649f0ee0030ae45e32e32e08db80615800069fc0d738018b7ae70000695807a7716c1b32c43fc2d836658062d801ad6061bc5b06c0300b600c0d8060d80061983600c3306c030360181b00c0000000b601a5600751719753f046dd3b7c8fe19c276e0001a77121fd7390000001e45c6de17c00000641800c00004180189600c00418018b600000000000000003032c0b00c2ec00c20cd4780665803065800c019605c35c01ce1c0b16c0b8b7e6dc5bcfbc73c0b176018bb000c3302c018bb0065d8065d8060580302c0018960580312c0033600196569eb3ea0fc75c2b00cb0ae2ff7f700c2b00e83f1cf0ac00000032d54fa967229d0ac4b0ac0344b4030ac0aee000cb0b60d806158060dc8dc2b1960137f0004d8660d8060d8660d806000000016c00cb26c01cddc0cb001826c25806258006258062580632c4cc00cbacb8039b780006581201820065800c0000cb0000682c01a0b0030cb015bc0180cb0008018b6006196001a6600c006585b0560d800c2b06c0306c00306c03036018000016c06585b06d6b0ac00c2d8360018660d8660d800c4b06c4b0ac01800cb05758f0018560196158b758f001ad61582ec158006158032ec0186615a66832c5d80320c1580061580320c018961580310600c6585570006065800000300083000a9e0062580310600c00418018b60000032432c000668bf3de05800000000000632c003032c236e000000000c658243e0062d80000018cb000e67e687f3ae058000000003032c00000180321e32f0ae99bd45f44f9df8cb800000332c4800060592b545c543da1702f41e2d8160d8169ac0b26c1b00555ea9ec6b91cf33ee058062ec01601e89ccdbe41c5cbd57fabba7ff1170ac0e2f361cd5746c8baf552ea57c89742b4cae46ca8e13f867856658562d8560185665e25c030ac039ff9968e7c59c2b00d0cc2b0cd1b00c2b00d12c2b12d00c2b) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7 : List (List Nat) := (s12_d_7_0 ++ s12_d_7_1 ++ s12_d_7_2 ++ s12_d_7_3 ++ s12_d_7_4 ++ s12_d_7_5 ++ s12_d_7_6)
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_7_0 s12_l_7_1) s12_l_7_2) s12_l_7_3) s12_l_7_4) s12_l_7_5) s12_l_7_6)
def s12_x_7 := toC16 s12_d_7
set_option maxHeartbeats 0 in
theorem s12_n_7 : 309 = s12_d_7.length := by decide +kernel
def s12_d_8 : List (List Nat) := rdLv WT 9 27 0x1806c0401002118601b0100400a46e00c03602008018601b1c008020061806c0401001098601b01004005a6800c03602008018601b01164020061806c0401000998601b0100400c26184503602008018601b01094020061806c0401007658601b01005ee0061806c04010063d8601b010070e0061806c04010004d8601b01004320061806c0401005e58601b01004006561806c0401000918601b01004001e61806c0401000358601b01004001761806c04000aa8c036020000d4601b0100400036
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8 : LevelN true s12_T 8 s12_d_8 := levelStep_fast (nl := 309) (nx := s12_x_7) (rdH 83 7 9 2087 0 0 0x4bf891f9178b719703eefee4e31fb1b976019760181760197601906019060181060190609781de01cbbc8fc8b8cb2b4b95adc034cc030cb00d33201a7601a762d700c801dddc7d9dd8bc000039f32c66e2af123c1634e01ce08842065c260506593b00927024bc81032ddbc01b1380658bb00cbb00c0bb00cbb00d3b0659106019060181060190601806fa47e45c2544578cb81776771770f66f61f6177375556dd8ec65c76139c93e32d33465a66919ccb41f66cf5ccb1cb9c78cbd9b2a74ed9b54ec4ce88fc33ecd89381ae09e8a1fc659ffdfdce0e2db0781964d99604d8b6658e1c64e29f016c47ccb16c33c9b8677ff7f756972b9b8b632c5b4cc9b0cb26d3322da762da761ef16c081d7dbfd99d81c00019631f14b88ddcb19700c704210010cb4ec0481204038101e659bdc5b5ff84c020032c09b4eccb4ec09032c62e28f02d805f917ff7f709d5dbbd97d7dd556b7556dd004df24b917c82e32d533613465a66a86658dfc61e287117a8631e9da86a9d857d50c45c6585b823aa92dcedbedaecae2dacfacbd264dd264dd264dd2622b881e4d8f3c6ee30713f889c1870b621f498b615e4da9962d996a6a759f5976af65716d3326ccb16ccb26d3322da762da761af16d25555593cb0eafe5d8065d80605d8065d8064180641806ed80376c20c0320c107029c03532c0332d4b27806ac3abfa66019960199601a664034ec034ec29e40326594964f58f00c96575a722da5ef5e75df2ec032ec0332c034cc0332c034cc00626c2d8062d8062d8069d873c034ec80060b607f813e01aaaaaacfacbac3abfaaa4cb55554a3e4ef26b923c89e88f0da039ff9970daa66c269970da668f1c6de17f84ee21f2175ac5fc5dd3b5ad54a7613f56b0f786d6b09703f006593600d32c0026632c9b0960189600189601896018cb13304210808cb00d3b000cb26c01a06584cc0cb09981964cc659331964cc659330cb0960189600189601896018cb04cc1964cc0199601a4d99649b006c2613342601334264d84b00c4b000c4b00c4b00d0982933132c4cc0332c42024cc034ec9980332c0349b32c93600d01334266580613601a5d86593300ccb10826612c0312c00312c0312c03426099900d3b26600ccb00d16ccb28b600d499a13099842609984b00c4b000c4b00c4b00d0982998658424cc0332c093300d3b26600ccb00d26ccb293600d61300099a1314cc32c2126601996133096018960018960189601a1304cc8069d93300c1032d00686601866001866018660193b06580013b04210800cb00d3b32c01a2a32d401a1980619800619806198064eccb017b800b78011e06e09da2d7226728f79457c034cc030cb00d3300c658955401a19806198006198061980608049e10780021c0bd3b00d4cb00ccb500c9d9473ca29e01a66019960199601a6601a7649e25550068660186600186601866018049e0009d80690665806659068064ec90635e01a4189f806998066580665806998069da201a4a2d80350cc030cc0030cc030cc030200137027601a99601996a549520193b16d3300ccb00ccb00d3300d3b137100d2516c01a86601866001866018660182004dc013b00d16ccb00ccb16d24900c9d8b6998066580665806998069da01a28cb554002760042665a7709955555411009da4925334269d8066580693665926c01b099334264cd099334264cd099334264cc030449d80312c0312c034cd0999613b299865842108266213) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_x_8 := toC16 s12_d_8
set_option maxHeartbeats 0 in
theorem s12_n_8 : 27 = s12_d_8.length := by decide +kernel
def s12_d_9 : List (List Nat) := rdLv WT 9 1 0x300d80802005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_9 : LevelN true s12_T 9 s12_d_9 := levelStep_fast (nl := 27) (nx := s12_x_8) (rdH 83 7 5 42 0 0 0xaaaaaa492613492494ed84d3b5) s12_cfg s12_l_8 s12_n_8 rfl (by decide +kernel)
def s12_x_9 := toC16 s12_d_9
set_option maxHeartbeats 0 in
theorem s12_n_9 : 1 = s12_d_9.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 10 := lowSearch s12_B s12_l_9 (by decide +kernel)

def stop_T : Nat := 5782631578549225672
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,6,14),(4,1,17),(5,17,49)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4294967295,10,[2,3,4,0,1],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
def stop_Z : List SliceD := [(4294967295,10,[2,3,4,0,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(0,0,3)]),(0,[(0,0,4)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(0,[(0,1,4)]),(0,[(0,2,3)]),(0,[(0,2,4)]),(0,[(0,3,4)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(1,0,3)]),(0,[(1,0,4)]),(0,[(1,1,2)]),(0,[(1,1,3)]),(0,[(1,1,4)]),(0,[(1,2,3)]),(0,[(1,2,4)]),(0,[(1,3,4)]),(0,[(2,0,1)]),(0,[(2,0,2)]),(0,[(2,0,3)]),(0,[(2,0,4)]),(0,[(2,1,0)]),(0,[(2,1,2)]),(0,[(2,1,3)]),(0,[(2,1,4)]),(0,[(2,2,0)]),(0,[(2,2,1)]),(0,[(2,2,3)]),(0,[(2,2,4)]),(0,[(2,3,0)]),(0,[(2,3,1)]),(0,[(2,3,2)]),(0,[(2,3,4)]),(0,[(2,4,0)]),(0,[(2,4,1)]),(0,[(2,4,2)]),(0,[(2,4,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,6,7,11,17,21,22,25,28,29,30,35,38,39,43,54,60,62],[0,1,2,4,5,8,9,10,12,13,14,15,16,18,19,20,23,24,26,27,31,32,33,34,36,37,40,41,42,44,45,46,47,48,49,50,51,52,53,55,56,57,58,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 41 41 70368744177663 18 46 (ofL [70368744177665,4294967296,262144,1125899906842640,68719476736,4194304,18014398509482240,1099511627776,67108864,288230376151715840,17592186044416,1073741824,65536,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_d_10 : List (List Nat) := rdLv WT 9 1 0x3c0300d80802006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (rdH 41 6 1 68 0 0 0xde6d33d8ac00dd6b33184d965596c0b000e073b4d92dc733458ed872b3988c0037dc6d26436dc4d06335dc2cd61ba1c8d4653) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 5782631578549225672
def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 10]⟩, ⟨.not, [10]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 6) (p1 := 14) (p2 := 30) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127135__k13

theorem PEqualNP.Outside.V_meta_127135__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5782631578549225672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5782631578549225672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127135__k13.upper, PEqualNP.Outside.V_meta_127135__k13.lower⟩
