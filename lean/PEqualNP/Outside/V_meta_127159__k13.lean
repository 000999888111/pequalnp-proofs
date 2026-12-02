import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127159__k13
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

def WT : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcc00cc00cc00cc00,0xeeaaeeaaeeaaeeaa,0xf000f000f000f000,0xf000f000f000f00,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xa2a2a2a2a2a2a2a2,0x8a8a8a8a8a8a8a8a,0xc0c0c0c0c0c0c0c,0x3030303030303030,0xaaa0aaa0aaa0aaa,0xaaa0aaa0aaa0aaa0,0xf000f000f000f0,0xfff0fff0fff0fff0,0xaa00aa00aa00aa,0xffff0000ffff0000,0xffccffccffccffcc,0xff000000ff00,0xfafaaaaafafaaaaa,0xf0f00000f0f00000,0xfaaafaaafaaafaaa,0xfaaaaaaafaaaaaaa,0xff000000ff000000,0xfafafaaafafafaaa,0xf0f0f000f0f0f000,0xa0a0aaa0a0a0aaa,0xf0000000f0000000,0xfff00000fff0000,0xffffff00ffffff00,0xff0f0000ff0f0000,0xf00ff000f00ff00,0xff000f00ff000f00,0xf0f00000f0f0,0xf0f0f000f0f0f0,0xf0f000f0f0f000f0,0xf000f0f0f000f0f0,0xff000000ff0000,0xcfcf0000cfcf0000,0xf3330000f3330000,0x5f5f00005f5f0000,0xc0c00000c0c00000,0xcccc0000cccc0000,0xececa0a0ececa0a0,0xefefaaaaefefaaaa,0xccc0ccc0ccc0ccc,0xcfcfcf00cfcfcf00,0xe0a0eeaae0a0eeaa,0x33ff000033ff0000,0xcc00ff00cc00ff00,0x3300ff003300ff00,0x3333000033330000,0xeeeeaaaaeeeeaaaa,0x2a2aaaaa2a2aaaaa,0xcf00ff00cf00ff00,0x2222aaaa2222aaaa,0xdd005500dd005500,0xfcccf000fcccf000,0xaaaaffaaaaaaffaa,0x222222aa222222aa,0xcccccc00cccccc00],[0xdd00dd00dd00dd00,0x88ff000088ff0000,0x7700770077007700,0x7777000077770000,0xffaaffaaffaaffaa,0x22ff000022ff0000,0x2222222222222222,0xcccc8888cccc8888,0xa0ff0000a0ff0000,0x5f005f005f005f00,0xa0a0a0a0a0a0a0a0,0xc4c0c4c0c4c0c4c,0xf0a0f0a0f0a0f0a0,0x5500550055005500,0x3030707030307070,0x3fff00003fff0000,0xc000c000c000c000,0xcf00cf00cf00cf00,0x30ff000030ff0000,0x30ff303030ff3030,0xf0f00000f0f0000,0x22aa22aa22aa22aa,0xcf0f0000cf0f0000,0x30f030f030f030f0,0x33ff330033ff3300,0x3300330033003300,0x3030f0f03030f0f0,0x3030000030300000,0x7700ff007700ff00,0xff22ffaaff22ffaa,0xdddd0000dddd0000,0x3f00ff003f00ff00,0x3000f0003000f000,0xcf000f00cf000f00,0x22aaaaaa22aaaaaa,0x30f0f0f030f0f0f0,0xc0f000f0c0f000f0,0xeeaaffaaeeaaffaa,0xcc000000cc000000,0xf5005500f5005500,0xfcfcccccfcfccccc,0xccccccc0ccccccc,0xa0aa00aaa0aa00aa,0xc0cc00ccc0cc00cc,0x303030f0303030f0,0x8888888888888888,0xe0e0e0e0e0e0e0e0,0xff22ff22ff22ff22,0xffffaaaaffffaaaa,0xaa00aa00aa00aa00,0xcc88cc88cc88cc88,0x88cc88cc88cc88cc,0xa0f0a0f0a0f0a0f0,0x3333222233332222,0xf0f0a0a0f0f0a0a0,0xcccceeeecccceeee,0xcccc4444cccc4444,0xf0f05050f0f05050,0xff00ffaaff00ffaa,0xff005500ff005500,0x8888cccc8888cccc,0xa0a0f0f0a0a0f0f0,0x5555000055550000,0xf030f030f030f030],[0xccff0000ccff0000,0x8888000088880000,0xf0f0c0c0f0f0c0c0,0xf0f03030f0f03030,0xff33ff00ff33ff00,0xcc0ccc0ccc0ccc0c,0xc0ccccc0c0ccccc,0xa0a00000a0a00000,0xa0aaaaa0a0aaaaa,0xccccfcfcccccfcfc,0xcccc0c0ccccc0c0c,0x3333330033333300,0xaaaa00aaaaaa00aa,0xccccffccccccffcc,0xcccc00cccccc00cc,0xcc00cccccc00cccc,0xeeeeeeeeeeeeeeee,0x4444444444444444,0x5050505050505050,0xaaaa0000aaaa0000,0xaaaa0000aaaa,0xcc00cc00cc00cc,0xffffccccffffcccc,0xcccc0000cccc,0xe0a0e0a0e0a0e0a0,0xe0e0a0a0e0e0a0a0,0x4c0c4c0c4c0c4c0c,0xddcc5500ddcc5500,0x4c4c0c0c4c4c0c0c,0xdd55cc00dd55cc00,0xefaaefaaefaaefaa,0x3000ff003000ff00,0x2222eeaa2222eeaa,0x22ee22aa22ee22aa,0xeeaaaaaaeeaaaaaa,0xaaeeaaaaaaeeaaaa,0xf030f0f0f030f0f0,0x30f0000030f00000,0xc000f0f0c000f0f0,0xeeeeeeaaeeeeeeaa,0xecececececececec,0xffffcc00ffffcc00,0xaaaaeeaaaaaaeeaa,0xf0f030f0f0f030f0,0xc0c4c4c0c0c4c4c,0xffccff00ffccff00,0x2200ff002200ff00,0xc080c080c080c080,0x3070307030703070,0x3322ffaa3322ffaa,0x80c080c080c080c0,0x7030703070307030,0xc0c08080c0c08080,0x33ff22aa33ff22aa,0x8080c0c08080c0c0,0x7070303070703030,0xc0c0c000c0c0c000,0xc0c000c0c0c000c0,0xc000c0c0c000c0c0,0xffffcf00ffffcf00,0xffcfff00ffcfff00,0x3030ff303030ff30,0xcc000000cc0000,0xccffcc00ccffcc00],[0xe0a0e0a0e0a0e0a,0xb0f0b0f0b0f0b0f0,0x4400440044004400,0xeaaaeaaaeaaaeaaa,0xcc000000cc00,0xf0f0c000f0f0c000,0xfcf0cc00fcf0cc00,0xcc00fcf0cc00fcf0,0x3333ff003333ff00,0xccccff00ccccff00,0xe0e0a0a0e0e0a0a,0xb0b0f0f0b0b0f0f0,0x4444000044440000,0xeaeaaaaaeaeaaaaa,0xf0c0f000f0c0f000,0xccfc00f0ccfc00f0,0xc000ccccc000cccc,0x3030f0303030f030,0x30f0303030f03030,0xee00ee00ee00ee00,0xee00ee00ee00ee,0xeeee0000eeee0000,0xeeee0000eeee,0xffff2222ffff2222,0xffff00aaffff00aa,0xff550000ff550000,0xff30ff30ff30ff30,0xffff3030ffff3030,0xffcc0000ffcc0000,0xffcc0000ffcc,0xf0fcf0fcf0fcf0fc,0xffff3300ffff3300,0xff00cc00ff00cc00,0xff00cc00ff00cc,0xf0f0fcfcf0f0fcfc,0xcccccccccccc,0x88888888babababa,0xff45ff00ff45ff00,0x3232323232323232,0x7700ff887700ff88,0xff88ff8800000000,0xff88ff88ff88ff88,0xffff323200000000,0x3232ffff32323232,0xffffffff00000000,0x88ff000000770000,0x77007700ff88ff88,0xcd88cd88cd88cd88,0xcdcd0000cdcd0000,0xffcdff00ffcdff00,0xffff777700000000,0xbaba323232323232,0xcdcd8888cdcd8888,0x3232323200000000,0xdddd550055555500,0xffccffcccccccccc,0x2222aaaaaaaaaaaa,0x5555550055555500,0x3333333300000000,0xffffbabaffffbaba,0x4545000045450000,0xbabababababababa,0xcccc444444444444,0x3232fafa32323232],[0xffccffcc00000000,0xf8f8f8f8f8f8f8f8,0xffff7700ffff7700,0xfa00fafafafafa,0x8888888800000000,0xffbaffba32323232,0xfabafaba32323232,0x440044cccccccc,0x720072fafafafa,0x7777ffff00000000,0xffff3232ffff3232,0xff88ff88,0x7777000000000000,0x8888ffff00000000,0xfafa0000fafa0000,0xfafafafa00000000,0xfafafafa,0xff880000ff880000,0xff880000ff88,0xffff000000000000,0xffff00000000,0x77770000ffff0000,0x88880000ffff0000,0x7777777700000000,0x88ff0000ffff0000,0xfafafafafafafafa,0x88fa88fafafafafa,0x32003232323232,0x55550000ffff0000,0x3200ff883200ff88,0x3232bafa3232bafa,0x88ff88ff00000000,0xcfcf4700cfcf4700,0xbabababa00000000,0xbabababa,0xffff888888888888,0x3232baba3232baba,0xff88ff00ff88ff00,0xffff8888ffff8888,0xcdcdcd00cdcdcd00,0x88ff888888ff8888,0xff00ff88ff00ff88,0x44444444cccccccc,0x77007700ff00ff00,0xff88ff8888888888,0xba00bababababa,0x7777770077777700,0x323232fa323232fa,0xff32ffff32323232,0x8888ffff88888888,0xff77ff7732323232,0xaaaa000000000000,0x5454fcfcfcfcfcfc,0xff00ff0000000000,0x3300770033007700,0xffff777732323232,0x3232fafafafafafa,0xcccc000000000000,0x3333ffff00000000,0xffff333300000000,0xffff333332323232,0xdddd000055550000,0x8888aaaa0000aaaa,0x7777000055550000],[0xff88ff88ffaaffaa,0x88888888aaaaaaaa,0xaaaaaaaaaaaa,0xfafa323232323232,0xfcfc545454545454,0xffffff3232323232,0xffffff0000000000,0xf2f2f2f2f2f2f2f2,0xbbbbbbbb00000000,0x32ba32ba32ba32ba,0x77ff000077ff0000,0x3330333030303030,0xff88ff880000ff88,0x7272727272727272,0xfefefefefefefefe,0xc8c8c8c8c8c8c8c8,0xaaaaaaaa22222222,0xffff000077770000,0x88aa88aaaaaaaaaa,0x7700770000000000,0x7770777070707070,0xaaaaaaaa00000000,0xff77ff7700000000,0x88008800880088,0xb8b8b8b8b8b8b8b8,0xffaaffaa00000000,0xfafafa00fafafa00,0xffff770000000000,0xfafa7200fafa7200,0xcccc4400cccc4400,0xf0f07000f0f0700,0x77007700ffff7700,0x5555555500000000,0xfafa0000fafafafa,0x7272fafa7272fafa,0xdddddd88dddddd88,0xffff888800000000,0x888800008888,0xb8b8ffff30303030,0xff88ff88ff00ff00,0xb8b8b8b830303030,0x77447744cccccccc,0x500050fafafafa,0xff55ff5500000000,0x7777222277772222,0xffffaaaa00000000,0xffff555500000000,0xdddd8888dddd8888,0xaaaaffff00000000,0x7744770077447700,0x88bb000088bb0000,0x3232fafa3232fafa,0xcccc0000ffff0000,0xff00ffff00000000,0xfa0000fafafafa,0x30ba30bababababa,0xff0000ffff0000,0xd8d80000fafafafa,0x2222baba2222baba,0x8989898900000000,0xcc88cc88ffaaffaa,0x88aa88aa88aa88aa,0x3377337700000000,0x32323232fafafafa],[0xcccccccc00000000,0xf8f8f8f8fafafafa,0xcd88cd8800000000,0xcdcdcdcd00000000,0xcc88cc8800000000,0x32723272fafafafa,0xc8d8c8d8fafafafa,0xccdd0000ffff0000,0x33bb33bb00000000,0xcd45cd4500000000,0xbbbb333300000000,0x4444ccccffccffcc,0x4444cccccccccccc,0xccccccccffccffcc,0x5050fafafafafafa,0xbabafafababafafa,0x3333777700000000,0xcccc8888ffffaaaa,0xff00aa00ff00aa,0xaaaa222222222222,0xcdcd888800000000,0x3333bbbb00000000,0xcdcd454500000000,0x3333bbbb0000aaaa,0x7777333300000000,0x8888cdcd00000000,0x54540000fcfcfcfc,0xfc00fcfcfcfcfc,0x7777333355550000,0x8888cccc0000cccc,0x77773232ffff3232,0x55555500ffffff00,0x54545454fcfcfcfc,0xfc0000fcfcfcfc,0xdd55dd5500000000,0xcc00ffff00000000,0x8800baba8800baba,0xbaba0000baba,0x320032fafafafa,0x7755000077550000,0xffff88aaffff88aa,0x3200baba3200baba,0x2200aaaa2200aaaa,0xdcfc5454dcfc5454,0x3230baba3230baba,0xdddd555500000000,0xbbaaffaabbaaffaa,0xdcdc505050505050,0x3030fcfcfcfcfcfc,0x3232babababababa,0xfcfc303030303030,0x88880000babababa,0x3200fa3232fafa,0xff00ff00000000,0xcdcd010100000000,0xffffff33ff00ff00,0xff003300000000,0x22222222aaaaaaaa,0xdddddd0055555500,0x33330000ffff0000,0x7744770055555500,0xffff8888ffffaaaa,0x3232baba0000baba,0xcccccc00ffffff00],[0x333333ff00000000,0x5050dcdcdcdcdcdc,0xcdcdcd0000000000,0xcccccc0000000000,0xcccccccccc,0x323232fafafafafa,0xaaaaaa8888888888,0xfafafa3232323232,0x888888aaaaaaaaaa,0x505050dcdcdcdcdc,0x545454fcfcfcfcfc,0xfcfcfc5454545454,0x303030fcfcfcfcfc,0xaaffaaaaaaffaaaa,0x32fa323232fa3232,0x33ff333300000000,0xcd00cdcd00000000,0xba00baba0000baba,0x3030babababababa,0xfafa323200000000,0xcccc0000cccccccc,0xdcdc5050dcdcdcdc,0xdcdcdcdcdcdcdcdc,0x7788778877887788,0x220022aaaaaaaa,0xfff8fff8f0f0f0f0,0xffffffffffff0000,0xffff0000,0x7070707070707070,0xa0a0a0a0a0a0a0a,0xffffffff88888888,0xffff000088880000,0xff88ff8877007700,0x88888888,0x6666666666666666,0xbbbbbbbb88888888,0xff88ff8855005500,0xffff000055550000,0xcc44cc44cc44cc44,0xaaaa2200aaaa2200,0x77000000770000,0xaaaaffffaaaaaaaa,0x5454545454545454,0x7777888877778888,0x7777ffff00008888,0xd8d85050d8d85050,0x7777aaaa7777aaaa,0xb8b83030b8b83030,0x7777ffff4444cccc,0x88880000ff88ff00,0x77770000ffff8888,0xff007700ff007700,0xff00ff0077007700,0xffffffffcccccccc,0x77770000ffffaaaa,0xff00ff0055005500,0x77770000ffffcccc,0x77770000ff77ff00,0xd8d8d8d850505050,0x77772222ffffaaaa,0x74747474fcfcfcfc,0x77777700ffffff00,0x7777ffff0000aaaa,0x7777ffff0000cccc],[0x88888800ffffff00,0x9999999900000000,0x9999000099990000,0xdd88dd88dd88dd88,0xffff5500ffff5500,0xaaff0000aaff0000,0xdddd8888ffff8888,0x707070007070700,0x8888ff888888ff88,0x8888008888880088,0xff88ffff88888888,0x888888888888,0xfff8fff8f8f8f8f8,0xaa00aaaaaaaaaa,0x7744774444444444,0xcc00cccccccccc,0xf8f8fffff8f8f8f8,0x2222777722222222,0x2222ffff00000000,0xdddd4444dddd4444,0x2222ffaa2222ffaa,0xddff00aaddff00aa,0xffddff00ffddff00,0xffddff0000000000,0xdddd8888ffffaaaa,0xffff222222222222,0x77772222ffff2222,0xd0d0d000d0d0d00,0xdddddd00dddddd00,0x22ff222222ff2222,0xff22ffff22222222,0x2222ffff22222222,0xf2f2fffff2f2f2f2,0xbbbb0000bbbb0000,0x7777777744444444,0xbbff000000ff0000,0xbbbb000000000000,0xbb00ff000000ff00,0x44440000ffff0000,0x7777ffff44444444,0xffff444444444444,0xff44ff4444444444,0xfff4fff4f4f4f4f4,0xfcf8fcf8fcf8fcf8,0xbafabafabafabafa,0xfcfcfcfcf0f0f0f0,0x540054fcfcfcfc,0xffbaffba30303030,0xccdcccdcfcfcfcfc,0x3322332200000000,0xfffafffa50505050,0x3332333230303030,0xdc54dc54dc54dc54,0xfcf4fcf4fcf4fcf4,0x33bb33bb00aa00aa,0xcfcf4500cfcf4500,0xfffcfffcf0f0f0f0,0xfcfcf0f0fcfcf0f0,0x4444cccc4444cccc,0xff44ffcc4444cccc,0xfff0fff0f0f0f0f0,0x4444ccccff44ffcc,0xff00ff00,0xfafa505050505050],[0x5555aaaaffffaaaa,0xbaba303030303030,0x88880000cccccccc,0x5555ffff00000000,0x5555aaaa5555aaaa,0xffaaff00ffaaff00,0xccff00aaccff00aa,0xfcfcf8f8fcfcf8f8,0x3300770000005500,0xdcdc5454dcdc5454,0xfcfcf4f4fcfcf4f4,0xf8f8fcfcf8f8fcfc,0xfafababafafababa,0xff88ffcc8888cccc,0x8888ccccff88ffcc,0x44440000cccccccc,0xdcdcccccfcfcfcfc,0xbabaffff30303030,0xf2faf2faf2faf2fa,0x705030007050300,0x7755330077553300,0x88aa000088aa0000,0x8888aaaaaaaa,0xff55ff00ff55ff00,0x7070707050505050,0x7700770055005500,0xff55ff0055550000,0xf0faf0fafafafafa,0xaa88ffcc8888cccc,0x66666666cccccccc,0x3232323230303030,0xfafafafaf0f0f0f0,0xdcdcdcdcfcfcfcfc,0xff44ff44cccccccc,0xf4f4f4f4fcfcfcfc,0xff44ff4400000000,0xbbbbbb0033333300,0xffaaffaaff00ff00,0x5555aaaaffff0000,0xaaffaaaa00ff0000,0x88888888cccccccc,0xf8f8f8f8fcfcfcfc,0xdddd5555cccc0000,0x7777ffff2222aaaa,0xf2f2fafaf2f2fafa,0xaa88aa88aa88aa88,0xeeffaaaaeeffaaaa,0x5454505054545050,0xdddd5500dddd5500,0x22ffaaaa22ffaaaa,0xff22ffaa2222aaaa,0x2222aaaaff22ffaa,0xffffffffaaaaaaaa,0xffffffffcccc0000,0xffccff0055445500,0x88880000aaaaaaaa,0xffccff00cccc0000,0xaaaa8888aaaa8888,0xff00770055005500,0x3300ff00ff00ff00,0x7777555500000000,0xf8f8fafaf8f8fafa,0x8888aaaa8888aaaa,0x2222aaaa0000aaaa],[0xbbbbbbbbaaaaaaaa,0xbbbbaaaaaaaa,0xeeeeaaaaffffaaaa,0xffccff00ffffff00,0x7777770055555500,0x7777773355555500,0x33ff333300ff0000,0x88cc8888aaffaaaa,0x3333bbbbaaaaaaaa,0xdcdcdc50dcdcdc50,0xfcfcfcf0fcfcfcf0,0xffffffcccccccccc,0x3333330000000000,0x444444cccccccccc,0xaaaaaa0000000000,0xcccccc4444444444,0xaaaaaaaaaa,0x222222aaaaaaaaaa,0xaaaaaa2222222222,0x8888cc888888cc88,0xdc50dcdcdc50dcdc,0xfcf0fcfcfcf0fcfc,0xff50ffff50505050,0xff30ffff30303030,0xcc0000cccccccc,0xfff0fffff0f0f0f0,0xccfcccccfcfcfcfc,0xffaaaaaaffaaaa,0xf0f0fafafafafafa,0xf0f0fcfcfcfcfcfc,0xf0f0303030303030,0xfc54fc5454545454,0xf0f0505050505050,0xff00ffcccccccccc,0xaaaa888888888888,0x8800880088008800,0xaaaaaaaa,0xcccccccc,0xaaaa2222aaaa2222,0xf8f8f8f8f0f0f0f0,0x70707070f0f0f0f0,0xcceecceecceeccee,0xeeeeeeeecccccccc,0x7744774477447744,0x7777444477774444,0xaaaaeeeeaaaaeeee,0x8888880088888800,0xaaaaaa00aaaaaa00,0x8800888888008888,0x88008888888888,0xffaaffaaaaaaaaaa,0x8888000088888888,0xaaaa0000aaaaaaaa,0xccccffffcccccccc,0x2222eeee2222eeee,0xeeeeeeee00000000,0xeeeeeeeeeeee,0xd0d0d0d0d0d0d0d0,0xdddd0000ffff0000,0x2222222200000000,0xdddddddd00000000,0xbbbbffff00000000,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0],[0xbb00bb0000000000,0x44004400ff00ff00,0x8800cccc8800cccc,0x55ff000055ff0000,0x55aa55aa55aa55aa,0xccdd0000ccdd0000,0x3322332233223322,0xfffafffaf0f0f0f0,0x500050f0f0f0f0,0xffeeffeecccccccc,0x30b030b030b030b0,0xcc44cc4400000000,0xffddffddcccccccc,0x880088cccccccc,0xddccddccddccddcc,0x3333aaaa3333aaaa,0xcccc888800000000,0xffffffffcccc8888,0x4444cccccccc,0x3030b0b03030b0b0,0xcccc444400000000,0xffffffffcccc4444,0x8888cccccccc,0xddddccccddddcccc,0xffffffff55550000,0x7700330077003300,0x8888cccc00000000,0xffffffff8888cccc,0x8888cccccccccccc,0xfafafffff0f0f0f0,0x50500000f0f0f0f0,0x50505050f0f0f0f0,0xffff2222ffff0000,0xb0b0b0b030303030,0xff44ff44ffccffcc,0xffff4444ffffcccc,0xbbbb000033330000,0xffffaaaaffff0000,0xaaaa00000000,0xddddddddcccccccc,0xaa88aa8800000000,0x55445544ffccffcc,0xff33ff3300000000,0xeeeeaaaacccc0000,0x2222aaaa00000000,0xaaaa888800000000,0x55554444ffffcccc,0xaaaaeeee0000cccc,0xaaaa222200000000,0xbbbbaaaa33330000,0x8888aaaa00000000,0xaa00aaaa00000000,0x7070707030303030,0x7777000033330000,0xaaaa0000ffff0000,0x7777555533330000,0xd050d050d050d050,0xdd550000dd550000,0x8800aaaa8800aaaa,0x33cc33cc33cc33cc,0xaabbaabb00000000,0x5544554455445544,0x300030f0f0f0f0,0xaaeeaaee00000000],[0x880088aaaaaaaa,0xbbaabbaabbaabbaa,0xbbaabbaa00000000,0xf8faf8faf8faf8fa,0x7050705070507050,0xeeeeaaaa00000000,0xd0d05050d0d05050,0xffffffff2222aaaa,0xbbbbaaaabbbbaaaa,0xbbbbffffaaaaaaaa,0x5555444455554444,0x3333cccc3333cccc,0xaaaabbbb00000000,0xffffcccc00000000,0xaaaaeeee00000000,0xbbbbaaaa00000000,0x7070505070705050,0x8888aaaaaaaaaaaa,0xccccffff00000000,0x30303030f0f0f0f0,0xffccff00ff00ff00,0xcc00cccc00000000,0xffff3333ffff0000,0xaa00aaaaaa00aaaa,0xffffaaaaaaaaaaaa,0xffffcccccccccccc,0x888888cc888888cc,0xaaaaaaff00000000,0x888888aa888888aa,0x8888aa888888aa88,0x88cc888888cc8888,0xaaffaaaa00000000,0x88aa888888aa8888,0x22aa222222aa2222,0xaa0000aaaaaaaa,0xffccffffcccccccc,0xf00000f0f0f0f0,0xcc88cc8888888888,0xcc44cc4444444444,0xf050f05050505050,0xff55000055550000,0xaa88aa8888888888,0xaa00aaaa0000aaaa,0xcc00cccc0000cccc,0xcccc888888888888,0x8888cccc88888888,0x8888aaaa88888888,0x2222aaaa22222222,0xfcfcf0f0fcfcfcfc,0x3030f0f030303030,0x1111000011110000,0x1111111100000000,0x2222000022220000,0x4444444400000000,0xffffffff44444444,0xeecceecceecceecc,0x44cc44cc44cc44cc,0xeeeecccceeeecccc,0x5555000000000000,0xaa00aa00000000,0xaaeeaaeeaaeeaaee,0xaa22aa22aa22aa22,0x3333000000000000,0xeeeeeeeeaaaaaaaa],[0xcc00cc00000000,0xcccc00000000,0xccffccccccffcccc]]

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
def s1_d_2 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 7957419012188434030
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (240,3,[0,1],false) := mkSlice (w := 4) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(240,3,[0,1],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 7 5 3 4681 32767 s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_d_3 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxHeartbeats 0 in
theorem s2_n_3 : 1 = s2_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3182967604875373612
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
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
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 31 3 5 1057 32767 s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_d_3 : List (List Nat) := rdLv WT 10 1 0x2004003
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
def s4_d_3 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxHeartbeats 0 in
theorem s4_n_3 : 1 = s4_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 4369 65535 s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_d_2 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxHeartbeats 0 in
theorem s5_n_2 : 1 = s5_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 9404222468949967490
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (170,3,[1,2],true) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(170,3,[1,2],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 2 6 65 4095 s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_d_3 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 2893606913523066920
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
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
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 63 2 6 65 4095 s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_d_3 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxHeartbeats 0 in
theorem s7_n_3 : 1 = s7_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 9870352142957185274
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 255 8 8 72340172838076673 (ofL [1152921504606846975,15]) s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxHeartbeats 0 in
theorem s8_n_3 : 1 = s8_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 16918030148870662856
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 255 8 8 72340172838076673 (ofL [1152921504606846975,15]) s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 16918593107414149834
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 127 9 7 72624976668147841 (ofL [1152921504606846975,7]) s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxHeartbeats 0 in
theorem s10_n_3 : 1 = s10_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 12320910682756000508
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(13107,3,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 10 6 18300341342965825 1152921504606846975 s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 1 0 0 0x0) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxHeartbeats 0 in
theorem s11_n_3 : 1 = s11_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12154274953883855020
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 18049651735527937 (ofL [1152921504606846975,7]) s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxHeartbeats 0 in
theorem s12_n_3 : 1 = s12_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 9852337469565601978
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 511 7 9 18049651735527937 (ofL [1152921504606846975,7]) s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxHeartbeats 0 in
theorem s13_n_3 : 1 = s13_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 3237011625050123500
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (43520,3,[1,2],false) := mkSlice (w := 9) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(43520,3,[1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 72340172838076673 (ofL [1152921504606846975,15]) s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 8 0 0 0x0) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4 : 1 = s14_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 4539134736135503614
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (21760,3,[1,2],false) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(21760,3,[1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 15 12 4 18764998447377 281474976710655 s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 8 0 0 0x0) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxHeartbeats 0 in
theorem s15_n_4 : 1 = s15_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 2929636260306233512
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (43520,3,[1,2],false) := mkSlice (w := 9) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(43520,3,[1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 2047 5 11 17600780175361 36028797018963967 s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 10 0 0 0x0) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4 : 1 = s16_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 7993448358971600622
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (61440,3,[0,1],false) := mkSlice (w := 12) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(61440,3,[0,1],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 31 11 5 1162219258676257 36028797018963967 s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 13 0 0 0x0) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxHeartbeats 0 in
theorem s17_n_4 : 1 = s17_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 3385069721987198714
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (17476,3,[2,3],false) := mkSlice (w := 2) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(65280,3,[0,1,2],false),(17476,3,[2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 2 2 63 10 6 18300341342965825 1152921504606846975 s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_d_3 : List (List Nat) := rdLv WT 10 2 0x80601000400c02014044
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 0 0 0 0x0) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
set_option maxHeartbeats 0 in
theorem s18_n_3 : 2 = s18_d_3.length := by decide +kernel
def s18_d_4 : List (List Nat) := rdLv WT 10 3 0xc020040001d4030080600400500c02010004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (rdH 2 1 1 9 0 0 0xf342d) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxHeartbeats 0 in
theorem s18_n_4 : 3 = s18_d_4.length := by decide +kernel
def s18_d_5 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 3) (nx := s18_x_4) (rdH 2 1 2 26 0 0 0x23410000b) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
set_option maxHeartbeats 0 in
theorem s18_n_5 : 1 = s18_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 3380566053639302890
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (17476,3,[2,3],false) := mkSlice (w := 2) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(61680,3,[0,1,3],false),(65280,3,[0,1,2],false),(17476,3,[2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 3 3 127 9 7 72624976668147841 (ofL [1152921504606846975,7]) s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_d_4 : List (List Nat) := rdLv WT 10 1 0x300806004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 3 2 1 1 0 0 0x0) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxHeartbeats 0 in
theorem s19_n_4 : 1 = s19_d_4.length := by decide +kernel
def s19_d_5 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 1) (nx := s19_x_4) (rdH 3 2 1 28 0 0 0x358d0000013) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
set_option maxHeartbeats 0 in
theorem s19_n_5 : 1 = s19_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 9476281162516300674
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (170,3,[1,2],true) := mkSlice (w := 1) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (43520,3,[1,2],true) := mkSlice (w := 9) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(170,3,[1,2],true),(43520,3,[1,2],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,7,8,9,15],[0,2,3,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 2 2 2047 5 11 17600780175361 36028797018963967 s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_d_3 : List (List Nat) := rdLv WT 10 3 0xc020040b400c020040a400c09020004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 0 0 0 0x0) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
set_option maxHeartbeats 0 in
theorem s20_n_3 : 3 = s20_d_3.length := by decide +kernel
def s20_d_4 : List (List Nat) := rdLv WT 10 4 0xc0200400035403008010000c500c090080100140300801020005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 3) (nx := s20_x_3) (rdH 2 1 2 14 0 0 0x768ed1d9d3b) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
set_option maxHeartbeats 0 in
theorem s20_n_4 : 4 = s20_d_4.length := by decide +kernel
def s20_d_5 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 4) (nx := s20_x_4) (rdH 2 1 2 30 0 0 0xcb0cb154000) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
set_option maxHeartbeats 0 in
theorem s20_n_5 : 1 = s20_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 770127287490185904
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (8738,3,[2,3],false) := mkSlice (w := 1) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (34952,3,[2,3],false) := mkSlice (w := 3) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(8738,3,[2,3],false),(34952,3,[2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[4,5,7,9,11],[0,1,2,3,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 2047 5 11 17600780175361 36028797018963967 s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_d_3 : List (List Nat) := rdLv WT 10 3 0x40001c10400c020040f400c020040e4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 0 0 0 0x0) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
set_option maxHeartbeats 0 in
theorem s21_n_3 : 3 = s21_d_3.length := by decide +kernel
def s21_d_4 : List (List Nat) := rdLv WT 10 4 0xc020040001d40300801000105044030080100140300806004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 3) (nx := s21_x_3) (rdH 2 1 2 14 0 0 0x5ccd9d89da) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
set_option maxHeartbeats 0 in
theorem s21_n_4 : 4 = s21_d_4.length := by decide +kernel
def s21_d_5 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 4) (nx := s21_x_4) (rdH 2 1 2 30 0 0 0x5518580000) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
set_option maxHeartbeats 0 in
theorem s21_n_5 : 1 = s21_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 16918030157460597450
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (255,3,[1,0,2],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s22_B s9_B s9_L (by decide +kernel)
def s22_Z : List SliceD := [(255,3,[1,0,2],false),(4294901760,4,[0,1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,2,4,5,8,10,12,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 2 2 32767 17 15 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_d_4 : List (List Nat) := rdLv WT 10 2 0x4c140080100141300801000125
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 0 0 0 0x0) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxHeartbeats 0 in
theorem s22_n_4 : 2 = s22_d_4.length := by decide +kernel
def s22_d_5 : List (List Nat) := rdLv WT 10 1 0x1300c02004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 2) (nx := s22_x_4) (rdH 2 1 1 12 0 0 0xececdb2) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
set_option maxHeartbeats 0 in
theorem s22_n_5 : 1 = s22_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 791221392304176042
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,10,14),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (858980352,3,[0,2,3],false) := mkSlice (w := 16) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (269488144,3,[3,4],false) := mkSlice (w := 4) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (3233857728,4,[0,3,4],false) := mkSlice (w := 6) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (1431655765,6,[2,1,3,4],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s23_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s23_B s19_B s19_L (by decide +kernel)
def s23_Z : List SliceD := [(858980352,3,[0,2,3],false),(269488144,3,[3,4],false),(3422604288,3,[0,2,4],false),(3233857728,4,[0,3,4],false),(1431655765,6,[2,1,3,4],false),(858993459,6,[0,2,3,4],false),(3435973836,6,[0,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(1,0,1)]),(3,[(1,0,2)]),(4,[]),(4,[(0,2,3)]),(4,[(1,2,3)]),(4,[(2,2,3)]),(4,[(2,3,2)]),(5,[]),(5,[(0,1,3)]),(5,[(0,1,3),(0,2,3)]),(5,[(0,1,3),(1,0,4)]),(5,[(0,2,3)]),(5,[(2,3,2)]),(6,[]),(6,[(0,2,3)]),(6,[(2,2,3)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,5,7,8,9,11,12,13,14,15,17,19,20,21,22,23,25,27],[0,2,4,6,10,16,18,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 20 20 8191 19 13 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_d_3 : List (List Nat) := rdLv WT 10 1 0x5806004154
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 20 5 1 0 0 0 0x0) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
set_option maxHeartbeats 0 in
theorem s23_n_3 : 1 = s23_d_3.length := by decide +kernel
def s23_d_4 : List (List Nat) := rdLv WT 10 9 0x1300c1c0041d504c0306c1c00541300c1b00801500c16008010554030681600801505c060040005541300c1601801504c030640200541300c1805c015
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 1) (nx := s23_x_3) (rdH 20 5 1 6 0 0 0x1dc6d2b23) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
set_option maxHeartbeats 0 in
theorem s23_n_4 : 9 = s23_d_4.length := by decide +kernel
def s23_d_5 : List (List Nat) := rdLv WT 10 21 0x1300c0209c0100181300c020980100181300c1c00400504c030081c00400604c030080100025600c1a0080100024604c0308c0200400600c0205c0100015600c1a0081700400604c030080100022604c030580200541300c160081700581300801000100558130840300801001813008060040005582004c020180100181300c170180100181300c020040007d81300c020780100181300c1800801504c0306002018016
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 9) (nx := s23_x_4) (rdH 20 5 4 94 0 0 0x16260616098184c0626a06260626162642c36263e06bc6c4c36d69c4ca2e162b059581656e6165613058f81b40c364382c4c2c4c90b1182c8c0b230b23) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
set_option maxHeartbeats 0 in
theorem s23_n_5 : 21 = s23_d_5.length := by decide +kernel
def s23_d_6 : List (List Nat) := rdLv WT 10 8 0x4c030080100028604c03008010001560801300c0200400604c030680200400604c030080100024604c030081700400604c030080100010604c0300806004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 21) (nx := s23_x_5) (rdH 20 5 5 323 0 0 0x609c184d062629899d8980d05898584c36130594c2c0c4c37a39b81a6c073612c06760682c0c2c6c030b018592c030980626160616244cbc6c0185806130189a180c2c0c260304c06fece42c5ded26f62616f61637262616f7260761676163b0341600c0d8005a13030b030b0186c06050b0304e0b4262e030581b3180160d800a02d130584c2c3626001680c4c0b1302c36130290b1305a03416130b06c00583600280b) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
set_option maxHeartbeats 0 in
theorem s23_n_6 : 8 = s23_d_6.length := by decide +kernel
def s23_d_7 : List (List Nat) := rdLv WT 10 1 0x1300c02004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 8) (nx := s23_x_6) (rdH 20 5 3 48 0 0 0x552485a5b08b016d160b0000660b) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
set_option maxHeartbeats 0 in
theorem s23_n_7 : 1 = s23_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 3237243338535796650
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,17,21),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (84215045,3,[1,3,4],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (983055,3,[1,0,4],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (4042260480,3,[0,1,3],false) := mkSlice (w := 20) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (1145324612,4,[3,4,2],false) := mkSlice (w := 2) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (1347440720,4,[1,3,4],false) := mkSlice (w := 4) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (2852170240,4,[4,1,2],true) := mkSlice (w := 9) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (2863267840,4,[1,2,3],false) := mkSlice (w := 17) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (3233857728,4,[0,3,4],false) := mkSlice (w := 6) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (4278190080,4,[0,1,2],false) := mkSlice (w := 24) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s24_B s18_B s18_L (by decide +kernel)
def s24_Z : List SliceD := [(84215045,3,[1,3,4],false),(983055,3,[1,0,4],false),(4042260480,3,[0,1,3],false),(858993459,4,[0,2,3,4],false),(1145324612,4,[3,4,2],false),(1347440720,4,[1,3,4],false),(2852170240,4,[4,1,2],true),(2863267840,4,[1,2,3],false),(3233857728,4,[0,3,4],false),(4278190080,4,[0,1,2],false),(4042322160,6,[0,1,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_10
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(0,0,2)]),(4,[(0,1,2)]),(4,[(2,1,2)]),(5,[]),(5,[(0,0,2)]),(6,[]),(6,[(0,0,1)]),(6,[(2,0,1)]),(7,[]),(7,[(0,0,2)]),(7,[(0,1,2)]),(8,[]),(8,[(1,0,1)]),(8,[(1,0,2)]),(9,[]),(9,[(2,0,1)]),(10,[]),(10,[(0,1,3)]),(10,[(0,1,3),(1,0,4)]),(10,[(0,2,3)]),(10,[(2,3,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,18,19,21,22,23,26,27,29],[0,2,4,6,16,17,20,24,25,28,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 26 26 4095 20 12 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_d_3 : List (List Nat) := rdLv WT 10 2 0x802a0000d400c2a0a4004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 26 5 1 0 0 0 0x0) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
set_option maxHeartbeats 0 in
theorem s24_n_3 : 2 = s24_d_3.length := by decide +kernel
def s24_d_4 : List (List Nat) := rdLv WT 10 19 0x13008400fc3e504c020043d0c14200a80200400505c34000330d941300c3c0083a504c170ec2d0e941305c390b400504c0305c2d0e1403008370d83550082d0d0000cd41300c3200404504c060c40100142004c0003430504c030a80003541300c2900030500c170bc2900541300c2e0b000500c060b4000ad4030b42c0002b5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 2) (nx := s24_x_3) (rdH 26 5 1 15 0 0 0xbf739b8373f5c2c0d7b6b) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
set_option maxHeartbeats 0 in
theorem s24_n_4 : 19 = s24_d_4.length := by decide +kernel
def s24_d_5_0 : List (List Nat) := rdLv WT 10 48 0x1300c02014040d981300c02014010cd81300c020040014d81300c020fc0003581300c020c40100182004c060040003581300c010000d07d81300c0003430504c0305c2d0000d604c030182d0000d604c03008370b40d600c170a40100141300c170a40100181300c060a40100181300c290042c00181300c020bc2900582004c021440100181300c020040014981300c021442d00181300c170b40800182004c020045000181300c020040013d81300c0211c00139813008010004d0c181300c4c0040012d81311002004000c181300c010004a07d81300c060b40012981300c2d0b00012981300c020b82d001813110060044a500c17004000ad41300c06004000ad8030082d0002b504c030082d00049604c030080100048604c030084711941305c4000400504c021000100045604c021002d00141300c020040011581300c021002d0018131100210001500c1a0080100043600c170040010d4030082d00043504c030082d00042604c0300801000416
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_0 : LevelN true s24_T 5 s24_d_5_0 := levelStep_fast (nl := 19) (nx := s24_x_4) (rdH 26 5 5 201 0 0 0x46a6163616d67e13031baa61637361684e01a360637661b9b0b00359818fa0ecc4c0dac2c0d370681a0c4c0d6b11b581846d70613031b0b0982b01bd859adec3dae0c1c5dac8c5ac8c7b0343033d9581bd81a98561606660580189858187bda9b58194b48dac231ac23099ac8c534303398187308dcc8c398d83985803398019ac369b) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_1 : List (List Nat) := rdLv WT 10 48 0x4c030082d00060604c030082d0005f604c030082d0e141300c2d0e854504c0305c2d0e941300c0205c2d0e981300c020182d0e981300c020b4350e981300c020b45a0e981300c021782d0e98130083b0b43a504c030083b0b43a604c5d0082d0e94130083b0b400504c030083b0b400604c03008060dc2d604c03008370b435604c03008370b45a604c030082d0005c604c0305c2d0005b604c0305c2d0b000604c030f00200400600c170b4000d94130082d0d000500c020b4000d835604c0305c010e941300c020b43a504c030042d0e854604c0305c010b43a604c03008010d43a600c020dc2d0d941300c020dc010d581300c020dc0116981300c020dc2d165813008010103d504c020040400058600c17004000cd4030082d00033504c0200434000336080130080100057604c030082d00057604c030085600400604c0305c0115541300c020b4555080130080101055604c030040415454604c03008010cc55604c0301401010546
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_1 : LevelN true s24_T 5 s24_d_5_1 := levelStep_fast (nl := 19) (nx := s24_x_4) (rdH 26 5 5 223 8 0 0x12d7c119ad463b096358096336fa335a58da9623a36b4b4474646e64605188ca32591ad919cc237323398dabc9c1d9b3706b593626198d68304c41a6c469e4d846e646e6ae86066b0186b0466b3b6b330d6ae37263608c5ae4dac26c0b530594c8c02e6c2e6c169b0db9cd86d3e6c8c4c2d734d8184c0d4d0c0d4606518233591b5858d88d0d) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_2 : List (List Nat) := rdLv WT 10 31 0x4c030083f0006c604c030083f0f941300c170046b00181300c170046a504c0305c0100069604c170e40100141300c680780100181300c1700438504c6705c01001413008060043d500c170040007d413008010003005582004c02004000c181300c17004000c181300c2a0080100181305c3400036504c020d0000cc36604c020d06600036604c02194340d941300c02194340d981300c170b0000d981305c010d000504c02194010d141300c3c0082d001813008060b4000d581300c020b46400181300c020b40018d81300c020b462504c0305c2d0005a604c030182d0005a604c03008610b4006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_2 : LevelN true s24_T 5 s24_d_5_2 := levelStep_fast (nl := 19) (nx := s24_x_4) (rdH 26 5 5 154 15 0 0x35918da2980980c836705a18199af80c01302c2616271e16261600c2c4c0b26f0ea60348c0c6c5e837f9b0cdce6e0d36b9a7a6ce646e69b039a2c46e646c623634199b5c185a6c02c0398164616a605bba0c4d4608cd7661b9b236b) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5 : List (List Nat) := (s24_d_5_0 ++ s24_d_5_1 ++ s24_d_5_2)
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := (LevelN_append (LevelN_append s24_l_5_0 s24_l_5_1) s24_l_5_2)
def s24_x_5 := toC16 s24_d_5
set_option maxHeartbeats 0 in
theorem s24_n_5 : 127 = s24_d_5.length := by decide +kernel
def s24_d_6_0 : List (List Nat) := rdLv WT 10 48 0x1300c02004080007e704c03008010007d604c03008010007c604c7b008010014131e80200400504c031e40100141300c021e000504c030087700141300c7600400504c030087600400604c03008001d541300c0211c00504c030080111c0061c01300c0200408001c130080600400135813008010100013581300c02004001d181300c02004001cd81300c4c00400504c030084c00400604c440080600400604c03008011c800604c440080101000604c4400c0200408001c1300c17004001c581300c020b4001c581300c170040012981300c060040012981300c020b40012987004c0300801129813110030080112981300c02004000ad81300c020040012581300c1a0080100046704c0305c0100046604c030082d0004661c01300c0200446604c4400c0200446604c030085e00400604c021000100141300c02100010018131bc0200400504c031b80100141300c1a008010006d704c0305c010006d604c030082d0006d604c030080100043604c0300801000426
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_0 : LevelN true s24_T 6 s24_d_6_0 := levelStep_fast (nl := 127) (nx := s24_x_5) (rdH 26 5 7 1623 0 0 0xe0c0d0606860b0335a18184c1603230980b00c6c460606b231b08c260629858184c0c0006b016060d608c2c0c2606000000d61303130306b023030981a98010c0230006b016060d608c2c0c2606000000d61303130306b0000008c001ac260626060d60460613030000006b0160606b14c2c0c2606000298182602c0c130160604c0c26030981800035898530006b00008c001ac4c298358d8a63684c6c0002f81ac8c2636298d9184c6c8c263629858184c05f1b14c1b0a68303831b83098188d4c7b00cf6068680061301603230581858398580d4c160616069b0b00230b4305819ad0c061ac2602c031b118181ac8c6c2c36463584c6c230184c0c0006b0160606b14c2c958180000d602c0dac2602c0c358190c0636460006134303218193606860626c0d0d0353030b0478006a66b231b29b584c6c530b030980d94c3614c0c04d9193623018a6460581194c0e0c0e0ca60188d4d0c0cd6031ac260b00633418066b11b5a6c4606b2584c8c6c8d6c6d36860b0335998184c16030876b030980580353030cd060305a9a0b0314e56035308f0b00fe0302980d060335a5a234b426466b0988c3bb5919ac4c4637a6c8cd636468d84c06a6268601329813118991826118994c2c430b21810b033584616d616a600b08c162d64345ac23130313118d60594c2c06b008d4c2606a6168616032460b030b0342600b03023030b298581b581a985cd85a6c86061ac0dac0cd601b584c0c570b0326c006d6019ac466b236b1186b098470dc8c9b20c26466b0d80d4c1ac54c6cd6a646d610c8c0d6033594c066b046d646a646178588c0b530866b018594c2c0c2606118006b11b58466b008681a730160608000005e04606a616a6168602c0d09802c0c80460581a1608c2c5303000009b000000460600d602c0c1ac002300a600460613cd85cd85a6c86066b0180fb5819ac4c06169b0036b00cd6460d80bb58d84c3607a6c96131b6b5313531b08c6c8b5818b58d86b018594c2c0c260603581a98981a985a18580c8d1b0b01a130058180a6) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_1 : List (List Nat) := rdLv WT 10 48 0x1300c020b40020581300c010b40015181300c170042d00181300c0205c010b400704c03008060042d001c030082d00036504c030082d00036604c030080100035604c03008010b4000d5c1300c020040016981300c020042d0005a704c03008010e941300c020042d0e981300c020dc01504c03008370042d604c0305c0100059604c030082d00059604c030088000400604c031fc0100141300c021fc0100181300c0200404001813008010100005582004c020040400181300c010100015181300c170040400181300c02010000d981300c020b40400181300c02004000cd81300c020040400033704c030080119800604c030080100057604c030080115541300c020040415581300c0201401504c030080500404604c03008010000d0a1c2004c03008010000d704c0305c010000d604c03018010000d604c030082d0000d604c030082900400604c030085100400604c0300801020000a1c2004c030080102000704c0305c0102000604c030082d02000604c03008010b000604c0300801140006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_1 : LevelN true s24_T 6 s24_d_6_1 := levelStep_fast (nl := 127) (nx := s24_x_5) (rdH 26 5 7 1498 26 0 0x1ac8c1b0176b1b5364b098db5a2f231b4d90604da0c4d8035a1c4e06b00020e4f6b83026d09a8326c2c0c2606023787c3581a0d3f099ce46131b030980c26036b834decc8c6c8c6c2d4c0d0c0c6d01a98838fd3636418d80083c0011b5808c4d9062d70626c4180463588d9b2326c830981193605a6c2c6c16461300581b58d8588c1606530341b0b85e0726c4d4e0c16070766063603230980b00dac6c06260038306c06ff8d9182628c1086060800000014461b08c6c8c6c8c6c8c6c46a8c6c0c860d8230001ac2980000d636298d918d918d800b58d9ac6df72d8da5ebb1b1ac6c8c6d298da931b118d9ae0c2d3617060b9b09802c0e6c2c0cd6069b1194c8d9b09918da0c26473604626c0b53130b030981846009b1b53035303000009b1b14c2c0c6e0c0c00014c0c00001364180c6c4c00060b53830b231b0b1361300581a9858230b0a6061360173605a980b1182c4605953026c8d4c8c0a6dc737c19f531370604da0d36e736d665d0cc3b5a1858041a6e0c164d85877e6c2cd62600581cd82e6cd78581b585b581809b041808dad7f118d88c0136461b0ebcd8d84c364636df84c6e6d4c4d4c1b739b0d38d91b58db58d80cd858cd8da6dce6c164649b0b0309818136065303058d82e6d8f5dc2c0026c01607360b9b0b230b03530b5305b060b038346c0342602c0c1b0313003530b530b08680b0304000000460650b231b0588d51802c361623530b23006b00b00001ac6c53058d91858a63616a6858a6168d816369ac00b1185a98581c181a9a830355c8d426067fa9c182c0e0d3f031b12747c0c26016019ac03130060b50320d3740c6c01a2e02c065301a180c60d11898d898d91b6613233bd36461b13023058a8340b29858831303411d9898046b301181953030b60c2c0684c01606400461606a616a6034181c181c18dc184c0d4cdf20ce70188303098058032300c4c0033061b04184c37069b1b231b04d0c1b1186dac8dac6e0c0e0c6c20c058062600c8c06a60305b0607060da130580c360032301a98) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_2 : List (List Nat) := rdLv WT 10 48 0x1300c0222400504c0305c0100022604c0305c1e00400604c0305c010005b604c0305c0100086604c031a01700400604c0305c010b000604c0305c0100088604c0305c0100087604c030080100022604c030080100086604c030080121400604c0201801000156080130080600400604c0305c0600400604c03008010001f604c03008060040007dc1300c020780100181300c02004000c181300c020180100030704c030003615141300c1700036504c030081700036604c030080600036604c020d0000d941300c020d0000d98132100200036504c0305c0100036604c020043400141300c02004340018132100200400504c0320c0100141300c0220c0100181300c020b400504c03008010b400604c032080100141300c2d00054504c0305c2d00141300c0205c2d00181300c020182d00181300c0200036504c030082d00035604c030082d19800604c030082d0005a604c030082d0b000604c030082d0e941300c020b4000e981300c020dc2d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_2 : LevelN true s24_T 6 s24_d_6_2 := levelStep_fast (nl := 127) (nx := s24_x_5) (rdH 26 5 7 1758 78 0 0xd602c0c1ac00000118182602c0c9b0584c2c1300b5061681858d616064d80c74f360b0313607e39830003830581c1cce070624e8f90b034d85803130030260706260633026169b04c033580985cd8985840980c260706d61303836af2f8064180b00c4c101b5806098182606260036b04c0d0b0326c0319a0c2182c0cd66606130580c21dac0580c668303013016064d82c2616098580dac02c0c6c461646061629804c0c6c4c0c6604c2ca616d602600ca60626e0c6ca6039b098d8a61606130300530304c02c261627cf85898589802c8601654c0b43004f2c2653055c4f9737c2984d0c063a79b030981606013638f830003019b03136a7e5bdcde595e03430bcb0026c6c46360653030b00e6c2c009b058189b03c3031b2300035306360b51c0c36066396e2b01a131b0b1185a9818d84c6c0194c00d0c8c001ac04183580004189826d061360006b49edfc4dc1eae13830d736270613026c2626c01ac264626020c264626c4c09b09a6dee6c56d646d6473600060d4da20c00248e0239b011826c4189b04180236b447364626c46000137060008e6c8d3600239b6b41893dae0c4dc184d01ae0f4f0b8326e0c2c0c26060d610685848e08c2dcf4d805cd80000246164d85c1805a6c2e6c2c230b9b09802c0d4c2c00230b03530b5303000009b2305300000230000026c2c0c2606000358182602c0c130160604c0c260309800180026c4626c6ecc26360008bc0d611826c6c8c2636230b29858184c0c260231b0003580b0306b000000460609b4184d800b9c1ac002cc358989b59812784dcce1397c0016f86bb3098136131361341e2e1397c8c2636016bb589b13026c269b41e6f3787d9dfe46dee6ecca76b236b23b3e87006b0830006b000046051f9363763cff3613230da13bfd36466b2309b0d875e6c6e6c6d098da6dce6c23646d636d6366cd41898d898dd7f3bd984c8d4da1b09919ac8ece5f830d84c6d0636a6c6ecc6cb327c23646d636d63628d4b6b2a5d1a5a11aa31b496369ac8d4d184b2306b1183591b591b591b5918358db584ca464d89613233586c00d7765b400041ed696c6d5d8da2f6b) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_3 : List (List Nat) := rdLv WT 10 17 0x4c030082700400604c030080123c00604c030980100141300c020980100181300c0223800504c030080123800604c030088d00141300c020048c504c03008010f541300c1c00400504c030081c00400604c030080022d41300c020fc00504c03008010fc00604c0305c0100141300c0222800504c0300801228006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_3 : LevelN true s24_T 6 s24_d_6_3 := levelStep_fast (nl := 127) (nx := s24_x_5) (rdH 26 5 7 693 125 0 0x4d81e5818d918001804d84c2c530b03098180a606000004d858184c0c0006b0304c058182602c0c098184c061300030000026c16130b0001ac6c026c16130b23098d8588c2c0c2606000035805835808c16130b0000006b016060d608c2c0c2606000000358594cebc2c0d614def0584c2c000001ac058181ac530b0309818000a6060980b0304c0581813030980c26060000d62614c001ac000230006b130a60d636298da131b000203584c6c531b59c263646131b14c2c0c2606029918d853039b098590c00136160613030001ac0c000009b0b0309818000d60601361606130323098d8594c2c0c2606006b) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6 : List (List Nat) := (s24_d_6_0 ++ s24_d_6_1 ++ s24_d_6_2 ++ s24_d_6_3)
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := (LevelN_append (LevelN_append (LevelN_append s24_l_6_0 s24_l_6_1) s24_l_6_2) s24_l_6_3)
def s24_x_6 := toC16 s24_d_6
set_option maxHeartbeats 0 in
theorem s24_n_6 : 161 = s24_d_6.length := by decide +kernel
def s24_d_7 : List (List Nat) := rdLv WT 10 36 0x4c030080100028604c03008010001560801300c0200400604c030680200400604c030040015141300c020040009181300c1700400504c030081700400604c030080100010604c030080600400604c03008000d941300c02004000d981300c020040025d89604c030080100181300c020b400504c03008010b400604c030080100059604c030080100095604c1400c0200400604c030080101000604c03008010000d604c030080102000604c03008010007e604c03008010009461c01300c0200400604c030080100093604c03008010004d604c030080100012604c4400c0200400604c030080100071604c030080100092604c03008010004a604c030080100091604c030080100046604c030089000400604c03008010006d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 161) (nx := s24_x_6) (rdH 26 5 8 2841 0 0 0x13614cf3b2cd7800014e6c08a686114c8c0298000041f0026d2b82c26160001ac4d8ad616861756860a6b230b48c11ac54c00026ead4d0c090358984172a6460480d6093d4cef84cd38000005300004d805a181fb8026c2c8c26d0b82d86160d69b6b14c26c8c1786a6160eea609c4dbdf836b35f5ef07370691c1ad0dad0dad0dad0e4b8000ab21835a1800026c2c0c2606000358189b0b5303533581b5629ac8c0d231ac0c8c0d4c0d4c09b2ad17aee9c6aebbd43a6d1faa835cd85f920ded607e6c2616ab43136b0ab0b26c2e078190c4d0b5303530b7ee066b0379f061369eb9c2e6e0c2ceb8ab1333e06460689918998f036b09818581b581b5aac0dac2bc0d4c0c8c0d4c0c8c0dac0dac0c009b0353430026c530b03218180002981cd94c0daca6062ac54c8c0c8c0029a16a985d5a181a1a06861629a1944da06430b2981bc7839b8368eb7c2ca61673cab0541987035303530321e0df530355829c0d4c0c8c0d4c0c8c0d4c0d4c0c4db06d65839b8341ac8dac8dac8dac8dbbad759ea66c4181189b0420dac16bacf0473611b80830000036f1411aa610611a180008c00136d646026c6c8c2636000358d84da989a9856b134313ab43050d6a626a600009bab00a0c0d6106cfc4606b000000001189b6cdacb662ad759ea6d566835cd85bb5d984f956b44db06d65839b8354463589fc8c9b2345e3671c8cb32332e3611a89b42e36a20cc78d806b236b236b236b236b067236b2302e36a636a23535918da985a985883402c1235300000011185b584be4188c2d0c0008c2c000026c6d4c8c298d918d918d8000298dcd8a6d602853ab43040530000026c0418026c23029820c0000014d0b54c2d830b83402d231b2346c8c2c5311858d9185a89b42c4642d0c2d0c61c2c2991a991907067a982c8d4c118da985a88d4a646485828302d03041185a180000088c0dac22303531060008c90b040080020dac2830b53081065fc45c0c2c31c0646032310606a6064606a6064606006b0a606b0a6468646b58000a60230015310c2a6118000d61303130306b023030981b58008600230309362a60a184607568608101180004dd5a9a181206b13054c8c0901ac299184d000004b817c001ac218183580230306b0460000d629804300118000d6165310b0358534168646160a600003594c2c4642c430a9846530b000004d8023035304653010c0046069b1ac2980860008c0004d88c06bab53430240a981ac8c0815323432341ac00008f02b80a61610d01606080230300000a6232988ca60218001181803580b030358a61604300a6000432990c00a604308c0530b530b048605a0608008c10202180918d623216298430004606006b0a60d600000004653118014c23431194c460536b5341086060800204000918d614462a60086008c0c00d614c06b00a611d5818301ac00046014c0004629b5a9a084303040000001231ac2462980430046) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
set_option maxHeartbeats 0 in
theorem s24_n_7 : 36 = s24_d_7.length := by decide +kernel
def s24_d_8 : List (List Nat) := rdLv WT 10 1 0x1300c02004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelN true s24_T 8 s24_d_8 := levelStep_fast (nl := 36) (nx := s24_x_7) (rdH 26 5 6 44 0 0 0x2aa4a4aaaaaa2aaaaaad55) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
def s24_x_8 := toC16 s24_d_8
set_option maxHeartbeats 0 in
theorem s24_n_8 : 1 = s24_d_8.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def s25_T : Nat := 3237222439224929448
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (4026593280,3,[0,1,4],false) := mkSlice (w := 12) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (4042260480,3,[0,1,3],false) := mkSlice (w := 20) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (16711935,4,[0,1,4,2],false) := mkSlice (w := 0) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (65535,4,[0,1,3,2],false) := mkSlice (w := 0) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (1145324612,4,[3,4,2],false) := mkSlice (w := 2) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (1347440720,4,[1,3,4],false) := mkSlice (w := 4) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (2852170240,4,[1,2,4],false) := mkSlice (w := 9) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (2863267840,4,[1,2,3],false) := mkSlice (w := 17) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (3233857728,4,[0,3,4],false) := mkSlice (w := 6) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (4278190080,4,[0,1,2],false) := mkSlice (w := 24) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s25_B s19_B s19_L (by decide +kernel)
def s25_Z : List SliceD := [(4026593280,3,[0,1,4],false),(4042260480,3,[0,1,3],false),(16711935,4,[0,1,4,2],false),(65535,4,[0,1,3,2],false),(1145324612,4,[3,4,2],false),(1347440720,4,[1,3,4],false),(2852170240,4,[1,2,4],false),(2863267840,4,[1,2,3],false),(3233857728,4,[0,3,4],false),(4278190080,4,[0,1,2],false),(4042322160,6,[0,1,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_10
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(0,0,2)]),(4,[(0,1,2)]),(4,[(2,0,2)]),(4,[(2,1,2)]),(5,[]),(5,[(0,0,1)]),(5,[(0,0,2)]),(6,[]),(6,[(0,0,2)]),(6,[(0,1,2)]),(6,[(2,0,2)]),(7,[]),(7,[(0,0,2)]),(7,[(0,1,2)]),(7,[(2,0,2)]),(8,[]),(8,[(1,0,1)]),(8,[(1,0,2)]),(9,[]),(9,[(2,0,1)]),(10,[]),(10,[(0,2,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,5,7,10,11,13,14,15,18,19,21,22,23,26,27,29],[0,1,2,4,6,8,9,12,16,17,20,24,25,28,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 27 27 65535 16 16 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_d_3 : List (List Nat) := rdLv WT 10 4 0x83f000694264470b40442602d1c804408000034694
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 27 5 1 0 0 0 0x0) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
set_option maxHeartbeats 0 in
theorem s25_n_3 : 4 = s25_d_3.length := by decide +kernel
def s25_d_4_0 : List (List Nat) := rdLv WT 10 48 0x4c052600412d413014a826004504c020140412d405260010b4045008010b40428140229c010b404504c0200404281413260011c8045008050b47201140205c05004335008050042d0cd41300805004a6504c020140118d41305c0500457504c052600115d4130080515801504c02014012954130149800450504c020140113d413260040004b5290010b4040014020042d010a35008a20042d0114020dc010103550083700404199403008010b4a150082d23c040014022382d010005008010fc6600142000801000635080170040015d402014010b466500c020042d28141a008310040050801e0040003541300c0003469500c2f264290054030082f0049f504c9e260510054130089e0045250089d00466001413008040009c50081711c0400140211c041980050089b004660014030082d0009a5008060b4720014020b472198005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4_0 : LevelN true s25_T 4 s25_d_4_0 := levelStep_fast (nl := 4) (nx := s25_x_3) (rdH 27 5 2 36 0 0 0xac8de6b3d8d236b15a98d6f6466bbb35cdb19eed33bb232bbb23) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_d_4_1 : List (List Nat) := rdLv WT 10 40 0x68020043f0f9402078010fc00508002004001a54020b4850003552b4020040018d4030080128c5a52b406004001694ad0086100400500c020b4850e94030dc990b4ac500c372a0990b5403008370b4ac500c99004470b54020183700435500c020dc011914030083700463500c060dc011694030dc990045a500c020dc610054030083700460500c37264010b1403008370045f500c990b4002b1420018010005a51fc012382d00147f0042d00035520c0123c04001437264010b40450083711c2d0114020042d010a1504c02004042854022280400033520c01010000cd4ab0042d010005008010b4042a94a90080100063504c02004aa15d4a905c010005752a402158010014130088a010555
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4_1 : LevelN true s25_T 4 s25_d_4_1 := levelStep_fast (nl := 4) (nx := s25_x_3) (rdH 27 5 2 29 2 0 0x61b181fdcd3ddb58cd78319addd9aeee2ee9188b) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_d_4 : List (List Nat) := (s25_d_4_0 ++ s25_d_4_1)
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := (LevelN_append s25_l_4_0 s25_l_4_1)
def s25_x_4 := toC16 s25_d_4
set_option maxHeartbeats 0 in
theorem s25_n_4 : 88 = s25_d_4.length := by decide +kernel
def s25_d_5_0 : List (List Nat) := rdLv WT 10 48 0xc021d8010b40061c003008010005a604c7600404001413008760040400187000817004040018130084701000504c0200404000b561c0020040419800604c031d80102000604c03008012d00061c003008010b000604c0200400134306008060042d0004d6008010b4660004d600c0226c010b400604c020040013457600c020042d00074604c020040400074604c030040800074604c03008010009a604c020180100073604c02010001cd41300c02004002cd81300c02004002c981300c4c004af001803130010b400500c02130010b400611002018010b400600c020042d000b16110020042d19800604c02018011c800600c020b47200141300c02004002c18131300101000504c021300101000604c440080100057604c031300102000604c03008012bc00604c440080114000604c030040012822604c03004001281f604c03078010004a61c00305c01129413110060044a500c0217801000ae61c0030085e005413008400040011581311002100015
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5_0 : LevelN true s25_T 5 s25_d_5_0 := levelStep_fast (nl := 88) (nx := s25_x_4) (rdH 27 5 7 183 0 0 0x588c66633363a30bcceed11dd84e0c62363233188c0c8d5db59185a5b1d19991b188eedac1f1238305c4680c2623034b6315a0cae0e8c0f2b8311859180ebb6b2303c0cac4cdda2308311c191c1918ac0195b18188c0d2d8e8cac8c2d2d8c0d2d8ce726c606059cc06616198930180ac0c2b418963623318962623) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_1 : List (List Nat) := rdLv WT 10 48 0x4c030080500457604c0309c010000d604c030080100053604c03098010000d604c0300801000bd604c03070010000d604c03008310040060801a008010000d600c17004000342860800305c010000d604c030040003422604c060040003415608013018010000d604c03004000341f604c03078010000d600c020a4010009f62f0030082900400600c020bc29005403008290040005582000c020a40100181300851004001498bb04c02144010018130089e14401504c0214401000286080130085100400604c03008012e800604c03008012e400604c03008012e00060801a0080102000608003008010b0006080130080114000600c02004001f886600c02004001f85a600817004040007e600801010660007e604c022740101000600c020042d0007d604c02004040007d604c03004080007d604c03008010009c600c0205c010007c600c020b4001f141300c02004002dd81300c02004002d981300c76004b4001803008170044700181300c02004001398031d8010b4005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5_1 : LevelN true s25_T 5 s25_d_5_1 := levelStep_fast (nl := 88) (nx := s25_x_4) (rdH 27 5 7 108 6 0 0x9b18188c2c8c063b846c637a0626bba31bc2e8eee8c6f03a35bb15c6ecd46ecc6c11c18db184713ab513ab13046318991b1dd8270623bb6b0fc48d8c3711a0b0d88c2d2d8c2f0b331b231980b3383) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_2 : List (List Nat) := rdLv WT 10 48 0x130089800404001813008050040015d813008050045000181300827004040018130080123c04001813008bf0040400181300826004040018130088e01000504c020048e01000604c020700101000604c020043f01000604c020040400058600817004040002860800205c0101000604c02004040001f604c02010000c14020042d010000d58020042d010002f98ad008010b4040018020042d01066001803008010fc2d001803008370042d0118020042d010000a18020042d01000055820008010b40400181a008010b4040018020b40400095504c7f0040400141300801010000cd81300c02004a60018200080119800504c030080100063604c020040015c156080130080100057604c0305c0100057604c020100015c95604c0200404154286080130080101055604c020040415410604c020105525541300c020043315581300c02004571558130080601401500c02014010b54130080500404500c020140101097600c02014010b404604c0300805004336
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5_2 : LevelN true s25_T 5 s25_d_5_2 := levelStep_fast (nl := 88) (nx := s25_x_4) (rdH 27 5 7 217 15 0 0x191958988e8c564606c6579198c27765384c46d77613bb29c8d76464f819198c8e0c4789c984c0c56130186394ebb6b68caf23427eecbf21c8dbb2327c2c8cd6aa0c6e0d236329c8cbb1198e0d7646d646d77651aed046a301aec018ac638b37625c4d76d77613447d18da16c626c6230c608e4c4c18c02ac419564635a9066311c589d58988cc6f646d6461363) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_3 : List (List Nat) := rdLv WT 10 48 0x130083700404504c020dc010b404600801010000cc246008170040400033600801010000cc976008010b40400033604c0200404298006008010b404000c4604cab00404001413008ab0040400181300801010aa504c02314010100062a40205c010100062a4020042d01000600801010660009762a40200466001413008010100018d813008a200404504c170040400057604c020040015cc462a4130080100057604c021580101000604c0200404000a562a4130080114000604c02004040004f604c0230c0101141300801000c215d81300801010c10018130080101055091813008170040415581300801010331558a904c02004041558130080101057155813008170140101181301401010c0504c0526001011413008052600101180201401010975008050042d011413008050042d01181300805004720118130080500433504c020140101033604c02014011994130080500457504c020140101057604c020140114141326001010005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5_3 : LevelN true s25_T 5 s25_d_5_3 := levelStep_fast (nl := 88) (nx := s25_x_4) (rdH 27 5 7 286 28 0 0x598632cc8c8b2fd18e2c8e2d4de8e2eed4bcaf230324f7716dbd194e46d7dda265dc5dd84cdd99f13630cb898bb8b238b09fbb34e26bb6bbb1328f916679198ccba2e26531ed191b1a0e7f899df466355918c75691c589d5a6e8b9fe26ab458ecc75716c655c5b1aacb39475458567b98ead21e7b9189a2d56233da2c8c8b356234fd516ab118d643c5a4bc8763135236323211684d3fc466313010f1644e2c4e6c4c9156a131198c4caac5689d589a989d58989598cad8cad8c2b63) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_4 : List (List Nat) := rdLv WT 10 48 0xc020dc010b000600c0209c010b400600c020b48f001403008010b48f001803008260042d001803008c90042d0018030081c0042d001803008010b400321803008010b4000898030082d000865008060042d00015608002018010b400600c830042d001403008010b4000d581300c0200464001803008010005a0a182000c020040016981300c06004001698030082d0005a25d803008010b43a05582000c020042d0e9803008010b43a0918030082d0e897504c03008010d43a604c03008011683a600c0205c37005403008370042d504c030083700435604c03008370045a6008370042d2554020048e0b400255813008370042d25587f0042d00095504c7f00450000956008010b4000d4956008010b46600095600c020048e0b400600c7f0042d00141300c7f004500018130088a01000504c02004c701000604cc60080101000620c010100025d4020048f0100025d81320c01010005008010fc2d010006008370042d0114020b404000975
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5_4 : LevelN true s25_T 5 s25_d_5_4 := levelStep_fast (nl := 88) (nx := s25_x_4) (rdH 27 5 7 257 58 0 0x518cc8c6d7657859aeec3776579182e0c370646e61b0b1986c162363a381c4d460b5d80b19906d681e8c4d318dc188c41823731b0830598da0c46d6376636238306d8c37066b5988d366b231ad76d6ff94f3646bb2b6b28d76856c6a36b3eebb6b236bbb29c8d0628d2ec2b6ba32b63146e3dd81861e2c0d16bb338b28d76f78cd771695e28dbf2ec338b2ec9f2355c85662345aab9ae2cbf5d91c591c5dd8a3235d95e23) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_5 : List (List Nat) := rdLv WT 10 48 0x80020780100141300c02004001a5813008010003005580320c010b00025d81300c830042c0018030082d21400500c0233c010b400600c3c008010b4006008010b4000d4106008060042d00035600c020042d19000600ca40042d001403008a40042d001803008010b4a3500c02338010b40062b402018010b40062b40200466001403008010b40018d803008a20042d500c060042d0005a600c0200400168be62b403008010005a600c02184010b400600c020042d0006062b403008010b000600c020042d0005f600c02334010b540300801000cc169803008010b4cb001803008010b43a041803008060042d0e9803008010b4350e98ad00c020042d0e9803008010b45a0e9803008060dc010b58030dc010b4ca500c37264010b540300837264010b580300837004470b58030083700435500c020dc010b435600c020dc01199403008370045a500c020dc010b45a600c020dc010b1403264010b400500c02264010b400600c020dc010005a6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5_5 : LevelN true s25_T 5 s25_d_5_5 := levelStep_fast (nl := 88) (nx := s25_x_4) (rdH 27 5 7 257 65 0 0x189aec8de07578987346c4c671760667065199c1d1aa7bb518589fdac2c6b657a30b49f766f8d976d7761b1af76a5c6e0c51e3627eed4f8daedaeec6cc8e3599e468351f1f8d9543b46470717c4e370bd1a0d664641d9a46d637672bc7f138daccd64341d9b5c1966d706b33ce97d4d619c3e83b351bc3e4636bbe47064641acc70db1388d063602fdac8db58dbd8d922cd43623418d9598cd1bb31b5b1bb31b1334199c199c1867061646663623) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_6 : List (List Nat) := rdLv WT 10 14 0x30080123c6600181300c0200400349813008012386600181300c020040034581300c02004001b181300c020043f0f981a008010fc00500c0205c0123c00600c0205c010fc00604c03008011ac00600c020040021828604c020180123800604c02018010fc00604c0300801340006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5_6 : LevelN true s25_T 5 s25_d_5_6 := levelStep_fast (nl := 88) (nx := s25_x_4) (rdH 27 5 7 69 87 0 0x5d8465d811abf836311b1ab71764f80cbb27c08c6060badc0c170627465d82c075b8580d8c6d46) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5 : List (List Nat) := (s25_d_5_0 ++ s25_d_5_1 ++ s25_d_5_2 ++ s25_d_5_3 ++ s25_d_5_4 ++ s25_d_5_5 ++ s25_d_5_6)
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s25_l_5_0 s25_l_5_1) s25_l_5_2) s25_l_5_3) s25_l_5_4) s25_l_5_5) s25_l_5_6)
def s25_x_5 := toC16 s25_d_5
set_option maxHeartbeats 0 in
theorem s25_n_5 : 302 = s25_d_5.length := by decide +kernel
def s25_d_6_0 : List (List Nat) := rdLv WT 10 48 0x1300c7600400504c03008760040061c0030081700400604c030080111c0061c003008010b40061c013008010100061c01300c0200408001c130080600400135803008010b400135813008010100013581300c02004080004d704c030080100074604c030080100073636403008010014d800c0200400504c031300100141300c0213001001813110020180100184400c020042d00181300c02004720018131100200404001813110030080102000700c020042d00092604c020040400092604c030680200400129c1300c170040012981300c060040012987004c0300801129813110030080112981300c02004000ad81300c020040012581300c1a008010004671c01300c0200446604c4400c0200446600c021780100141300c02178010018d700c0200400504c021000100141300c02100010018131bc0200400500c0200400359403008d500400504c0200400351413008d300400504c031b80100141300c1a008010006d704c030080100043604c0300801000426
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6_0 : LevelN true s25_T 6 s25_d_6_0 := levelStep_fast (nl := 302) (nx := s25_x_5) (rdH 27 5 9 1694 0 0 0x2ec05863018783016f633305a00031a580b0c6016031302c5fd8c59ccc1627e460b137063059180d2c0160197bb15f3304bc2c01792c2c25c198cc1858460abb18023130189a03137063008c63118bba383a31834011aed12f0830234184746c74626ed08c58c234c6277683188cc608d8cd1885a2363931331c988f95a5a264b03230323058980c4c8c0c8c0df1301b5a236b506468311c188c3fd470608c6c906238b226c613116bb130f7518986b9189802313063130ef063a8c8309c1ac6a5a18c6c163606344618e08363411a264618c6c1636011a034c608c176063600c00000000462ec05803000460009601180083006016f0600eec65603400004180185818d80320c2bc0c1bcac060be460305706301918581a580c5d80cbb0a70308f2b013c0c01392c0c25b188e8e0e8c4dda11810f0611a831bbb420c468304641b1a30646c606118d82c6c0234060ae0c60118c62317746c7462c6808d7623413c18c08cc64668c40d11b188d06470651823835b5dc1808c6e0d6c6d46233191b194608d8d4d76c60231363530c69606ec70646c63776277626bb23738325a06e0334b0178592e0d8c2c832582d2d8c2d8c2d2d460b936352580ad2c0138c6063192c0c60696a30182c31a58082cc6008c2c8c2c230b08c4180d0696020300460646061181847063696360230b08c4c06269603630118db182c0d8c4d2c4c0460646360b131186301189818e0c8d8c6eec4eec4d7611818c9602363230171b02591820c3192c011b1918038984b236304b4d636258d80000000170118da0c6c4b1b118980c4d2c0636000468d8231b0008304b000460000012d458989626000000001c046c626c62625898d82c4c4b018980011a2602313118bb0960c6060000008c000014600031805811858063020c6c000000466311800028c000830030230301060318980000008c0004186300001180630008cc63776277626bb23831b4b1b00462603134b018d802363134b130118d82c4c4b01898023) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_1 : List (List Nat) := rdLv WT 10 48 0x4c020140101000604c020040400028604c0200404000156080130080101000604c1a0080101000604c030081700404001c1300801010000418130080600404001803008010100025d803008010b40400181300c020042d01000704c0201000255413008010100025581300c02004000cd81300c020040400033704c030080119800604c030080100057604c03008010100015dc1300c0200455504c030080101055604c030080500541300c020140101181300c020040003428704c03008010000d055c2004c03008010000d704c030680200400035c1300c170040003581300c06004000358030082900400504c030082900400636c03008010014130085100400504c030085100400604cda0080100141300c020040800028704c030080102000055c2004c030080102000704c030680200408001c1300c020042c00181300c020045000180300817004001f9803008010b4001f981300801010001f981300c02004080007e704c03008010007d604c03008010007c604c7b008010014131e802004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6_1 : LevelN true s25_T 6 s25_d_6_1 := levelStep_fast (nl := 302) (nx := s25_x_5) (rdH 27 5 9 1504 52 0 0x116c6a3158c0468b5118c646c646c646c646260462604641fbb3cf0b130b1306be3184d51b1a23218d7678e360dfc4c3184d8c4d51944c4604c46099198c13a31bb417231bb3bf6346c4ce3c6c4cddc83c03573189d1ddd189dd9db918bb2309a0c2c099182618c4c8d8c138313835133189dd8d8dbc2c6c16269706a30580c1a78c65db184c28c3195d89b1898a32340e8c0c8c4c16260a32304c062b132363065e26c628c8d760146bb00470662e230bba3231761628c8cebeec5191aaaec146bb1b8346c02064e61e23555d8998c4c6d06360616c62646c6470605d899b380c4c0068e0018c0646001bb0a317628c02318c465db1b46c65198c2305d8ddd8dddb17761323131b018d91a031b63230b0323319184eec33f30713319184bb1bbb131b04d0189dd86eec4eed8c8c4c8d8c4d8c8d4946260a31070671b058d828c136323019198c8c42666e5fe519181b189b1898096260000000008d22654c4c4644c235862623496264626023631323004186344c00001830c6898ab06313630998c4c0c6a2618c8d41898aac4c4626632bf1bbb2470368c8c819539378589ddb4646168b1e8d2b729f406464ce1647e06d19478ddd89dd89aeca251e28c2c0ce8c1628d06174625954146060565180d466303a312c28d236518d8000000404651b28c6c46260313a3018d800008d8c6c4601061460000008c0051a44ca3130000000808d22651898d82c4ca30189800008d8c4c462ec51831818000000023bb1b546bb135461643f4621642e0641ed1ddd186d00518980c4e8c6c2c3625e3363231b23631b63231340518d82c4ca31303098278ad8c8c4c8d8c4d8c8dcc6d06e63ee66968d92c2c8c2c8c0636031b23032306fc6c16236b237061b0d6bb1b1df518d8db918d800231b8b4471698c8cc62363118eba8d8c1189918e0c6c73c34ea306cc706b1a96858c63616064606344634e063834468d80008c4c062680d31823005d85898000000008c5d80b0060008c0012c0023) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_2 : List (List Nat) := rdLv WT 10 48 0x3068020042d001803008010b400091803008170042d00181300c02018010b400700c020b40025d403008010b40025d81300c02004000d581300c020042d00035704c03008010005a604c03008010b400169c1300c020043a504c03008010b43a604c030083700541300c020dc010b58030088000400504c030088000400637c0300801001413008170040025580200400254975008010b400255413008010b4002558131fc0100095504c021fc0100095604cde004002554130080101000504c020180100095600c020042d00095604c031fc0100141300c021fc0100181300c020040400180300801000dd53700300801001413008010100009181300817004040018020040400097504c0200404000976008010b404001413008010b40400181300801010000cd81300801010003118a904c02004040018130080101066001813008010100015d81300801010500018130080100095504c0200404000c2604c020040415541300805004045
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6_2 : LevelN true s25_T 6 s25_d_6_2 := levelStep_fast (nl := 302) (nx := s25_x_5) (rdH 27 5 9 1858 145 0 0x20c6e8eee8c6eecedc8c5d9186cc60606c8c1b1063647060db18db1a8c0186d720cbb830d8518832bb1b831b1464685d185918d80c6c146460d82c663647061adc6e0d46d063776266f703130189a5b1817636dde0b1b00367800830591800607bb0a317628c02320c465dc1b470651a0c2305d899bb136bbb231b130b0302680c4e0c8c0c2c8cc6461bbb1b1da9c6d064606a518d9007fc5dc146462603130dc19182c8cc64621b6bf69f28c8c0c6d0636012c0000000011946cad88d8046b0c6d258d918d808d8c6c8c18c20d1b0c6000020d1b05ff6316618c6d061b418d820c6c4191b43afb86d318dab31b118da0ca309aec4ca31b00000000465d89946360980c4e8c0636000023005d85898000000023035d806bb0146e776336323632302ec0e8eec001182ec8c005d91802ec051aec00111b3f8518ebc8d99cdd82314646bb00a35d80236344617746460006ee8c06800630bb03a30e9c0c600bb018028c18c0646bb28c0328c6300014618c28c18cbb03a363518318180028ce7d7626518998c0000c7c462ec06028c63019182c0c9600c4c63146231d7dd91a2bb0236b195e8eec28c8eec6e0d1b08c00bba300376074ec7460340000c60bba3000c2c0c6c062300301464603130018c4d8c4ca31308d8c0c231b0589946031301808c4cc626230060000023bb0180591800176063600c00000118028d76a35ef2ec51f8b28eeda3bb0a313bb44c8cc647477628d7600bceb3eadf46a9e44d763ee2be33632363235174f70146bb0004d711a1466072358f37608c5188cc0f7646bbe2c7aec08e2c68eec28c8eec4d8d17c4c118006070a31d78fdd71d3e7000204cf118a3236ec00a3175d71d65cf9d76c642f130014234c755bb13bb135d943d2dd2be2c26a8d53d17c8c5d9198c8cdd8567135dc5dd84eeca2651888e87e0988c4cb1813a31bb48c42f239f161eec4d57d51d760a0f169f3899bb13bb1cf89aa3135d81ef147129c4e2c4c8c4c8d13632320a5189d19b3a97a7fa4fa4ba3babb4260a32331918a322628c4d5d89d189a03d189a8c5624791bc4c8c4c8d1363230005180000630191b180471644d8c2622d7626a8c4c35c8c4c31f23132a68008d22694c4c68e0000c7c4756222d8dab6352362ca2ac8c551689aaad1308c63) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_3 : List (List Nat) := rdLv WT 10 48 0x4c030082700400604c030080123c00604c030082600400604c030080123800604c030081c00400604c03008010fc0060801a0080100141300c020048a00180300817004000a182000c0205c0100181300c020040008981300c020040021981300c0200485001813008060040005582004c020180100181300c020040007d81300c020780100181300c02004000c1813008010d000504c03008010d000604c8400801001403008060040025d80320c0100097500c0220c0100097600ce20040025d403008010b400500c0205c0100097604c0320c0100141300c0220c0100181300c020042d00181300801000e1504ce000801001403008010b400041803008060042d001803008010b4000d5803008010b4002f98ad00c020042d001803008010b466001803008010b400169803008010b42c0018030080100097500c020042d000cc600c020042d0e9403008370042d500c020dc010b400600c020042d00028600c020042d00015608003008010b4006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6_3 : LevelN true s25_T 6 s25_d_6_3 := levelStep_fast (nl := 302) (nx := s25_x_5) (rdH 27 5 9 1841 232 0 0x176eee4672f703230191b83180c8c126e3b79d9c117c5d8589a31819189a2fa03237018c8c0000ebf7689e5ce16460b22f106c60b23048b832faed11c4d0fc830b2332f8bb0313501917883632363230b0180580302dd3c86e5ae0646032270093f83638392f6390f20c2cf7c6321780c830b231b3df18c0c8c4d0bd0191383191a18c8c0047f810bb38f132c70190f800018eee0e8d0616518c8f7600a3130189d180c6c106c646c64606162ec83e57e0723e361cc00325859034180c01647f8181640d05cadc1642e20c2c0c059cfeec4cabc2dcc1608e96058182601688c2c8cc640e6e16146103858cc2c8c02c4c06170600b1b0b233185ddb1d188d7bba363030a31b058d80a3018980319185818bb39795385c7789893002c960642cc60b00191fe160190b72729f019078630b003bb1b20794b81c980c0fc4c0d2c000688c0c8cc6032160182cbb1bbb1328fd32461bbb13bbd30376323632340c51880e0651824e062b1b0580c8c00d8c0062606466303000518daec4ca3130000011976265189811898d8581899460313000460bb031b006000000008c2d7605aec051c9dd8ae0c8e0c8c0bb0ba300317ddd182d00106176174638f820c01760b005184182c8d76518165190600028c41851841976174706a30830b00051b8baec6ca31b41800035788c5d82c0519060b23018592c058d9060bba300038f8187eee8c16800020eec2e8c1602ec162301603130580a3230b031b041b182c8c6d0636518d91c1858046260313a3018d82c011b18d88c058000008eec160064600005d8589800000230051aed4717e5d902ed651ddb477614637768d91a0c8e8eec51aec022de21e19e8e11c8daec47c29c570647064701efdeacde7ff76377636bb403be3bdfb586d51c23b2f918bb2341918fdeec42f8daedaeec377651b28c76f76706c463660c0dd18dda461ef8fbce2e43fdd8dc2bc1faec1ffdad99cf9c6cdd8ddd9c5c6d518daec08b84b8f6e36d6364636468dc19190528c6e8dbbe09dfddebde9de1d5da1b05191a0c8c5191b14636aec6e8c6dcde8c6d46331e7cefe364636468dc19180028c00004182c8e0c0236b237061b0d6bb1b5463636e4636357918d95b4004691b4b6366cf0000d5e23b310d706d9c1a91b4bb5983cf5c59918a9ad1b559a36119061ae0d462c1808cd6a2320c8e0c8e0c8e0c8c6c08c6c08eecf3c4c3838d8830dc18daa328d88c1b131183646831cbeecf1c0c6c0c6c373a0d8c36a8e0d97c464419186e8c6edc9c8c3dfbb3bf8344c6ce3c4c6dbfc85c06df83) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6 : List (List Nat) := (s25_d_6_0 ++ s25_d_6_1 ++ s25_d_6_2 ++ s25_d_6_3)
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := (LevelN_append (LevelN_append (LevelN_append s25_l_6_0 s25_l_6_1) s25_l_6_2) s25_l_6_3)
def s25_x_6 := toC16 s25_d_6
set_option maxHeartbeats 0 in
theorem s25_n_6 : 192 = s25_d_6.length := by decide +kernel
def s25_d_7 : List (List Nat) := rdLv WT 10 36 0x4c030080100028604c03008010001560801300c0200400604c030680200400604c030080100024604c030081700400604c030080100010604c030080600400604c030080100036600c020040025d41300c020040025d89604c0300801001803008010b400504c03008010b400604c030080100059604c020040025541300c020040025581305003008010018130080101000504c030080101000604c03008010000d604c030080102000604c03008010007e604c03008010009461c01300c0200400604c030080100093604c03008010004d604c030080100012604c4400c0200400604c030080100071604c030080100092604c03008010004a604c030080100091604c030080100046604c030089000400604c03008010006d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 192) (nx := s25_x_6) (rdH 27 5 8 2866 0 0 0xb7e017725c6c17bb1a4f019ef000031dd86320696069616323032300c60000597048f0bb5de2691c1679c0001060bb42d2c2d2c306461646106318002e79769604832db8598cb1e064604121e0c173b1a3f019df000000c608000bb134b057f047f0bb5be2646176a1c4d1bb4cebb1aed8c835dc18c61764626c7a617e10ec605eec106960008ee06ff7628c00020d2c2ed8c2d8d061796306461646010646168d90b1b4b0b8301964b216c636c6175fc6d0616374bc171bc6e8dfbddd1b775ae8bccb51918da16461673c6cdf85bc834b834b6582dd2d8c6c8c2d8c2c8c6e0d2e0d2c0176c696009ff760b3d8c51800031a5dd98c0e0cc60632c58c8c0c8c018c8c0689a062632d2c0c634b207062706068992c0cc6074755eee8e7bc671376e0358e2689ccb519189a06460671c4d8d2d8d2ca38987b8189b2c15e96c6264606c6064626c696c69636831b014706000000014de8b8a08d630a308d2c0023147774691befbb36f57e28e0c8e0c8e0c8e0c08cbb83534662fc5720c02ee8c085dc19188be8ae06cf7628c0020c16046176c616c6160c2d2c2f2d2c1106c616c625f840205d8000a311820c0000001180127ceebcd7d5b82aaa358bf15c9f877918cf51814a468da60d1ba31b60e8e0d1ba3bba348c6d28308defdd9abaaf146231b5176a1c6d4519cf1b20cdb8d918afc191a0c8e0c8e0c8e0c08d8c6d446a83231b63136313028c4c046c6000000282360c1dfb9728c234b0008c51ddd1a46dd9451b191b191b191b1811976c6a68caa753e318005dd1810376c64615394fb18a30006301811dd98c0e0c0563034b03cb4b040630206ec063e6300146006008c0c600000230024a5055546aa9d4f9af1572318ea302948d6344d6344e8eecd189ac746c68991b7652313498c146a2ed130a28ce38986323632326e26461bec6466323630236313511a98c8c4d54103460008d2c000005046c18282358c28c004615400000028e0c251b1840a334e29e25e1ae4628c046c61462306308346c3188346c163234b2360c0018c046002c625858c2318c0bb009600008e0c004b0008c25d8b180258002300002ef2d8d2c0920c42c31918103060b19182d000005381fc0831b009600008c00000418c6012c0046000830c689830618d13234b23418c000083016312c2c6118c605d84b00600008c18c04b0008d2ec60c18c04b000460002ec4610796c696048c62060c1918102c646034000013e077018c4c04b13000046000018c46631198c04b0011806300960c182c604b00c62580c604b3192c00c604b08c0638363410296000046081012c012320c2463184b00023010618c0001180318001198c46006308d2c466311818e0d8d009600001020005118c18288c58c012c008c041863103060816304796068c000002300c60002318e0d8d00960008c0012c0012320c24631804b0023) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_x_7 := toC16 s25_d_7
set_option maxHeartbeats 0 in
theorem s25_n_7 : 36 = s25_d_7.length := by decide +kernel
def s25_d_8 : List (List Nat) := rdLv WT 10 1 0x1300c02004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := levelStep_fast (nl := 36) (nx := s25_x_7) (rdH 27 5 6 44 0 0 0x2a924aaaaaaa2aaaab2d55) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_x_8 := toC16 s25_d_8
set_option maxHeartbeats 0 in
theorem s25_n_8 : 1 = s25_d_8.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 9 := lowSearch s25_B s25_l_8 (by decide +kernel)

def stop_T : Nat := 8594556426939911560
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,0,16),(5,9,41)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (723401728212336640,3,[3,1,4],false) := mkSlice (w := 33) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1229782938247303441,4,[3,5,4,2],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (5787213827046133840,4,[1,3,5,4],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (720586935663331840,4,[1,5,4],false) := mkSlice (w := 9) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (723390690314813440,4,[3,1,5],false) := mkSlice (w := 17) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (217020518514230019,4,[3,5,4,0],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (3377751260921868,4,[0,4,5],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (868082073854803968,4,[3,0,4],false) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (16557098929935,4,[3,1,0,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (264913582878960,4,[1,3,5,0],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (252645135,4,[1,3,4,0],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71776119077928960,4,[0,5,2,1],true) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (16711935,4,[1,4,0,2],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (65535,4,[1,3,0,2],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18446462598732840960,4,[0,1,2,3],true) := mkSlice (w := 48) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (11574427654092267680,5,[3,1,5,4],false) := mkSlice (w := 5) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (13889313184910721216,5,[3,0,4,5],false) := mkSlice (w := 6) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (67555025218437360,5,[1,0,4,5],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (17294086455919964160,5,[1,5,0,4],false) := mkSlice (w := 12) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (17361376567555522560,5,[3,1,5,0],false) := mkSlice (w := 20) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (281470681808895,6,[3,1,0,5,2],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1085102592318504960,6,[3,1,4,0],false) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (17361641477096079360,6,[3,1,0,4],false) := mkSlice (w := 36) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (18374686483949813760,6,[0,1,5,2],true) := mkSlice (w := 24) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (71777214277877760,6,[1,2,4,0],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (18446744069414584320,8,[3,2,1,4,0],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1085102592571150095,9,[3,1,5,4,0],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (17361641481138401520,9,[3,1,5,0,4],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
def stop_Z : List SliceD := [(723401728212336640,3,[3,1,4],false),(1229782938247303441,4,[3,5,4,2],false),(5787213827046133840,4,[1,3,5,4],false),(720586935663331840,4,[1,5,4],false),(723390690314813440,4,[3,1,5],false),(217020518514230019,4,[3,5,4,0],false),(3377751260921868,4,[0,4,5],false),(868082073854803968,4,[3,0,4],false),(16557098929935,4,[3,1,0,5],false),(264913582878960,4,[1,3,5,0],false),(252645135,4,[1,3,4,0],false),(71776119077928960,4,[0,5,2,1],true),(16711935,4,[1,4,0,2],false),(65535,4,[1,3,0,2],false),(18446462598732840960,4,[0,1,2,3],true),(11574427654092267680,5,[3,1,5,4],false),(13889313184910721216,5,[3,0,4,5],false),(67555025218437360,5,[1,0,4,5],false),(17294086455919964160,5,[1,5,0,4],false),(17361376567555522560,5,[3,1,5,0],false),(281470681808895,6,[3,1,0,5,2],false),(1085102592318504960,6,[3,1,4,0],false),(17361641477096079360,6,[3,1,0,4],false),(18374686483949813760,6,[0,1,5,2],true),(71777214277877760,6,[1,2,4,0],false),(18446744069414584320,8,[3,2,1,4,0],false),(1085102592571150095,9,[3,1,5,4,0],false),(17361641481138401520,9,[3,1,5,0,4],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,0,2)]),(3,[(0,1,2)]),(3,[(2,0,2)]),(4,[]),(4,[(0,0,2)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(2,2,0)]),(5,[]),(6,[]),(6,[(0,0,2)]),(6,[(0,1,2)]),(6,[(2,0,2)]),(6,[(2,1,2)]),(7,[]),(7,[(1,0,1)]),(7,[(1,0,2)]),(7,[(2,0,1)]),(7,[(2,0,2)]),(8,[]),(9,[]),(10,[]),(10,[(1,1,2)]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(15,[(0,0,2)]),(15,[(0,0,2),(0,2,3)]),(15,[(0,1,3)]),(15,[(0,2,3)]),(15,[(0,2,3),(0,0,2)]),(15,[(2,0,1)]),(16,[]),(16,[(0,1,3)]),(16,[(0,1,3),(1,0,1)]),(16,[(0,2,3)]),(16,[(0,2,3),(1,0,2)]),(16,[(1,0,1)]),(16,[(1,0,1),(0,1,3)]),(16,[(1,0,2)]),(16,[(1,0,2),(0,2,3)]),(16,[(2,0,2)]),(17,[]),(17,[(0,0,1)]),(17,[(0,0,1),(0,0,2)]),(17,[(0,1,3)]),(17,[(0,2,3)]),(17,[(2,0,2)]),(18,[]),(18,[(0,0,2)]),(18,[(0,0,3)]),(18,[(0,1,3)]),(18,[(2,3,2)]),(19,[]),(19,[(0,0,2)]),(19,[(0,1,3)]),(19,[(1,0,1)]),(19,[(2,0,1)]),(20,[]),(20,[(1,1,3)]),(20,[(2,0,3)]),(21,[]),(21,[(0,1,3)]),(21,[(0,1,3),(2,0,4)]),(21,[(0,2,3)]),(21,[(1,0,2)]),(21,[(2,2,0)]),(21,[(2,3,0)]),(21,[(2,3,2)]),(22,[]),(22,[(0,1,2)]),(22,[(0,1,2),(0,1,3)]),(22,[(0,1,2),(1,0,4)]),(22,[(0,1,2),(2,0,4)]),(22,[(0,1,3)]),(22,[(0,2,3)]),(22,[(1,0,2)]),(22,[(1,0,3)]),(22,[(1,2,3)]),(22,[(2,0,3)]),(22,[(2,1,2)]),(22,[(2,1,3)]),(22,[(2,2,0)]),(22,[(2,2,3)]),(22,[(2,3,0)]),(22,[(2,3,2)]),(23,[]),(23,[(0,0,1)]),(23,[(0,0,1),(1,0,3)]),(23,[(0,0,2)]),(23,[(0,0,2),(1,0,3)]),(23,[(0,1,2)]),(23,[(0,1,2),(1,1,2)]),(23,[(1,0,3)]),(23,[(1,0,3),(0,0,1)]),(23,[(1,0,3),(0,0,2)]),(23,[(1,1,2)]),(23,[(1,1,2),(0,1,2)]),(23,[(1,1,3)]),(23,[(1,2,3)]),(23,[(2,0,1)]),(23,[(2,0,2)]),(23,[(2,1,0)]),(23,[(2,1,2)]),(23,[(2,2,0)]),(23,[(2,2,1)]),(23,[(2,3,0)]),(23,[(2,3,1)]),(24,[]),(24,[(0,0,2)]),(24,[(0,0,3)]),(24,[(0,0,3),(1,1,3)]),(24,[(0,2,3)]),(24,[(1,0,1)]),(24,[(1,1,3)]),(24,[(1,1,3),(0,0,3)]),(24,[(1,2,3)]),(24,[(2,0,2)]),(24,[(2,0,3)]),(24,[(2,1,0)]),(24,[(2,1,0),(0,0,3)]),(24,[(2,1,3)]),(24,[(2,2,0)]),(24,[(2,2,3)]),(24,[(2,3,0)]),(24,[(2,3,2)]),(24,[(2,3,2),(2,2,3)]),(25,[]),(25,[(0,2,3)]),(25,[(0,2,3),(1,0,5)]),(25,[(0,2,3),(1,3,4)]),(25,[(0,2,4)]),(25,[(0,2,4),(0,2,3)]),(25,[(0,2,4),(1,0,5)]),(25,[(0,3,4)]),(25,[(1,3,4)]),(25,[(1,3,4),(0,2,3)]),(25,[(2,2,3)]),(25,[(2,2,3),(2,3,4)]),(25,[(2,2,4)]),(25,[(2,3,4)]),(25,[(2,3,4),(0,2,3)]),(25,[(2,3,4),(0,2,4)]),(25,[(2,3,4),(2,2,3)]),(25,[(2,4,3)]),(26,[]),(26,[(0,0,1)]),(26,[(0,0,2)]),(26,[(0,0,2),(0,2,3)]),(26,[(0,0,2),(0,2,4)]),(26,[(0,0,2),(1,0,3)]),(26,[(0,0,2),(1,0,4)]),(26,[(0,0,3)]),(26,[(0,0,4)]),(26,[(0,1,2)]),(26,[(0,1,2),(1,0,3)]),(26,[(0,1,2),(1,0,4)]),(26,[(0,1,2),(1,3,4)]),(26,[(0,1,3)]),(26,[(0,1,3),(1,0,3)]),(26,[(0,1,3),(1,0,5)]),(26,[(0,1,3),(1,3,4)]),(26,[(0,1,3),(2,0,5)]),(26,[(0,1,3),(2,2,5)]),(26,[(0,1,4)]),(26,[(0,1,4),(0,0,1)]),(26,[(0,1,4),(0,0,2)]),(26,[(0,1,4),(0,0,3)]),(26,[(0,1,4),(0,0,5)]),(26,[(0,1,4),(0,1,2)]),(26,[(0,1,4),(0,1,3)]),(26,[(0,1,4),(0,2,3)]),(26,[(0,1,4),(0,2,4)]),(26,[(0,1,4),(0,2,5)]),(26,[(0,1,4),(0,3,5)]),(26,[(0,1,4),(1,0,5)]),(26,[(0,1,4),(2,0,5)]),(26,[(0,1,4),(2,2,5)]),(26,[(0,1,4),(2,3,5)]),(26,[(0,2,3)]),(26,[(0,2,3),(0,1,4)]),(26,[(0,2,3),(1,0,3)]),(26,[(0,2,3),(1,3,4)]),(26,[(0,2,3),(2,1,5)]),(26,[(0,2,3),(2,4,5)]),(26,[(0,2,4)]),(26,[(0,2,4),(0,0,2)]),(26,[(0,3,4)]),(26,[(0,3,4),(0,0,2)]),(26,[(1,0,1)]),(26,[(1,0,3)]),(26,[(1,0,3),(0,1,2)]),(26,[(1,0,3),(0,1,3)]),(26,[(1,0,4)]),(26,[(1,0,4),(0,1,2)]),(26,[(1,1,3)]),(26,[(1,1,4)]),(26,[(1,3,4)]),(26,[(1,3,4),(0,1,2)]),(26,[(1,3,4),(0,1,3)]),(26,[(2,0,1)]),(26,[(2,0,1),(0,1,4)]),(26,[(2,0,1),(0,3,4)]),(26,[(2,0,1),(1,0,3)]),(26,[(2,0,1),(1,0,4)]),(26,[(2,0,3)]),(26,[(2,0,4)]),(26,[(2,1,0)]),(26,[(2,1,3)]),(26,[(2,1,4)]),(26,[(2,2,0)]),(26,[(2,2,1)]),(26,[(2,2,1),(0,1,4)]),(26,[(2,2,1),(0,2,3)]),(26,[(2,2,1),(0,2,4)]),(26,[(2,2,1),(0,3,4)]),(26,[(2,2,1),(1,3,4)]),(26,[(2,2,1),(2,3,4)]),(26,[(2,2,3)]),(26,[(2,2,4)]),(26,[(2,3,0)]),(26,[(2,3,0),(0,1,2)]),(26,[(2,3,0),(0,1,3)]),(26,[(2,3,0),(0,2,3)]),(26,[(2,3,1)]),(26,[(2,3,1),(0,1,4)]),(26,[(2,3,4)]),(26,[(2,3,4),(0,1,2)]),(26,[(2,3,4),(0,1,3)]),(26,[(2,3,4),(0,2,3)]),(26,[(2,4,0)]),(26,[(2,4,1)]),(26,[(2,4,1),(0,1,3)]),(26,[(2,4,1),(0,1,4)]),(26,[(2,4,1),(0,2,3)]),(26,[(2,4,1),(0,2,4)]),(26,[(2,4,1),(1,3,5)]),(26,[(2,4,1),(2,3,5)]),(26,[(2,4,3)]),(26,[(2,4,3),(2,2,1)]),(27,[]),(27,[(0,0,1)]),(27,[(0,0,2)]),(27,[(0,0,2),(0,1,2)]),(27,[(0,0,2),(0,1,3)]),(27,[(0,0,2),(0,2,3)]),(27,[(0,0,2),(0,2,4)]),(27,[(0,0,2),(1,0,3)]),(27,[(0,0,2),(1,0,4)]),(27,[(0,0,3)]),(27,[(0,0,4)]),(27,[(0,0,4),(0,1,3)]),(27,[(0,1,2)]),(27,[(0,1,2),(0,0,2)]),(27,[(0,1,2),(1,0,3)]),(27,[(0,1,2),(1,0,4)]),(27,[(0,1,2),(1,3,4)]),(27,[(0,1,3)]),(27,[(0,1,3),(0,0,1)]),(27,[(0,1,3),(0,0,2)]),(27,[(0,1,3),(0,0,3)]),(27,[(0,1,3),(0,0,4)]),(27,[(0,1,3),(0,0,5)]),(27,[(0,1,3),(0,1,2)]),(27,[(0,1,3),(0,1,4)]),(27,[(0,1,3),(0,2,3)]),(27,[(0,1,3),(0,2,4)]),(27,[(0,1,3),(0,2,5)]),(27,[(0,1,3),(0,3,4)]),(27,[(0,1,3),(0,4,5)]),(27,[(0,1,3),(1,0,3)]),(27,[(0,1,3),(1,0,4)]),(27,[(0,1,3),(1,0,5)]),(27,[(0,1,3),(1,3,4)]),(27,[(0,1,3),(1,4,5)]),(27,[(0,1,3),(2,0,5)]),(27,[(0,1,3),(2,2,5)]),(27,[(0,1,3),(2,4,5)]),(27,[(0,1,3),(2,5,0)]),(27,[(0,1,3),(2,5,4)]),(27,[(0,1,4)]),(27,[(0,1,4),(0,0,2)]),(27,[(0,1,4),(1,0,4)]),(27,[(0,1,4),(1,0,5)]),(27,[(0,1,4),(1,3,4)]),(27,[(0,1,4),(2,0,5)]),(27,[(0,1,4),(2,2,5)]),(27,[(0,1,4),(2,3,5)]),(27,[(0,2,3)]),(27,[(0,2,3),(0,0,2)]),(27,[(0,2,3),(1,0,3)]),(27,[(0,2,3),(1,0,4)]),(27,[(0,2,3),(1,0,5)]),(27,[(0,2,3),(1,3,4)]),(27,[(0,2,3),(1,4,5)]),(27,[(0,2,3),(2,4,5)]),(27,[(0,2,4)]),(27,[(0,2,4),(0,1,3)]),(27,[(0,2,4),(1,0,4)]),(27,[(0,2,4),(1,1,5)]),(27,[(0,2,4),(1,3,4)]),(27,[(0,2,4),(1,3,5)]),(27,[(0,2,4),(2,1,5)]),(27,[(0,2,4),(2,3,5)]),(27,[(0,3,4)]),(27,[(0,3,4),(0,0,2)]),(27,[(0,3,4),(1,0,4)]),(27,[(0,3,4),(1,3,4)]),(27,[(1,0,1)]),(27,[(1,0,1),(0,2,3)]),(27,[(1,0,3)]),(27,[(1,0,3),(0,1,2)]),(27,[(1,0,4)]),(27,[(1,0,4),(0,1,2)]),(27,[(1,0,4),(0,1,3)]),(27,[(1,0,4),(0,1,4)]),(27,[(1,0,4),(0,2,3)]),(27,[(1,1,3)]),(27,[(1,1,4)]),(27,[(1,1,4),(0,2,3)]),(27,[(1,3,4)]),(27,[(1,3,4),(0,1,2)]),(27,[(1,3,4),(0,1,4)]),(27,[(2,0,1)]),(27,[(2,0,1),(0,3,4)]),(27,[(2,0,1),(1,0,3)]),(27,[(2,0,1),(1,0,4)]),(27,[(2,0,1),(2,4,3)]),(27,[(2,0,3)]),(27,[(2,0,3),(0,1,3)]),(27,[(2,0,3),(0,1,4)]),(27,[(2,0,4)]),(27,[(2,0,4),(0,1,3)]),(27,[(2,1,0)]),(27,[(2,1,0),(0,1,3)]),(27,[(2,1,3)]),(27,[(2,1,3),(0,0,1)]),(27,[(2,1,3),(0,0,2)]),(27,[(2,1,3),(0,0,4)]),(27,[(2,1,3),(0,1,2)]),(27,[(2,1,3),(0,1,3)]),(27,[(2,1,3),(0,1,4)]),(27,[(2,1,3),(0,2,3)]),(27,[(2,1,3),(0,2,4)]),(27,[(2,1,3),(1,2,5)]),(27,[(2,1,3),(2,2,5)]),(27,[(2,1,4)]),(27,[(2,1,4),(0,1,3)]),(27,[(2,1,4),(2,4,3)]),(27,[(2,2,0)]),(27,[(2,2,0),(0,1,3)]),(27,[(2,2,1)]),(27,[(2,2,1),(0,2,3)]),(27,[(2,2,1),(0,2,4)]),(27,[(2,2,1),(0,3,4)]),(27,[(2,2,1),(1,0,3)]),(27,[(2,2,1),(1,0,4)]),(27,[(2,2,1),(1,3,4)]),(27,[(2,2,1),(2,4,3)]),(27,[(2,2,3)]),(27,[(2,2,3),(0,1,3)]),(27,[(2,2,3),(0,1,4)]),(27,[(2,2,4)]),(27,[(2,2,4),(0,1,3)]),(27,[(2,2,4),(2,4,3)]),(27,[(2,3,0)]),(27,[(2,3,0),(0,1,3)]),(27,[(2,3,0),(0,2,3)]),(27,[(2,3,0),(2,2,1)]),(27,[(2,3,1)]),(27,[(2,3,1),(0,2,4)]),(27,[(2,3,4)]),(27,[(2,3,4),(0,1,3)]),(27,[(2,3,4),(0,2,3)]),(27,[(2,3,4),(2,2,1)]),(27,[(2,4,0)]),(27,[(2,4,0),(0,1,2)]),(27,[(2,4,0),(0,1,3)]),(27,[(2,4,0),(0,1,4)]),(27,[(2,4,0),(0,2,3)]),(27,[(2,4,0),(0,2,4)]),(27,[(2,4,0),(0,3,4)]),(27,[(2,4,0),(2,2,1)]),(27,[(2,4,1)]),(27,[(2,4,1),(0,2,3)]),(27,[(2,4,3)]),(27,[(2,4,3),(0,0,1)]),(27,[(2,4,3),(0,0,2)]),(27,[(2,4,3),(0,1,2)]),(27,[(2,4,3),(0,1,3)]),(27,[(2,4,3),(0,1,4)]),(27,[(2,4,3),(0,2,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,7,8,10,11,14,15,16,18,19,22,23,24,26,27,30,31,35,39,40,41,42,43,44,45,46,47,48,50,54,56,57,58,60,61,62],[0,1,2,4,5,6,9,12,13,17,20,21,25,28,29,32,33,34,36,37,38,49,51,52,53,55,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 398 398 268435455 36 28 (ofL [72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_d_2 : List (List Nat) := rdLv WT 10 1 0xe5390e33
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 398 9 1 0 0 0 0x0) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
set_option maxHeartbeats 0 in
theorem stop_n_2 : 1 = stop_d_2.length := by decide +kernel
def stop_d_3 : List (List Nat) := rdLv WT 10 17 0x8100000ff43dc023f8f94394fd3e8e3400ce43f0e343ec033ccfa404c033cce443dc023e4f843dc023d80041c0033ccf543b0033d0f343c8f11b4e643a0f03bc6d404ce83b8e643b0e93b4e643b0e910ceb43a8e910ce6404ce839ce64
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (rdH 398 9 1 2 0 0 0x1d) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3 : 17 = stop_d_3.length := by decide +kernel
def stop_d_4_0 : List (List Nat) := rdLv WT 10 48 0x3b0e93c0933994ec04ce9470e6504c011b5084494133a40110d08504ce9004814214133a46d42107504ce93a1061b54133a06d3991253a4e83c06d39950a3a4e81b4e6504ce83bc6d3994133a4e81b51b504d053a4e81b54133a4e80051a53a4e8464014614ec04d053a46d504d133a5173994133a4e845ce653b0133a5163994133a4e8410e653b0133a4ee3994ec04ce9454e653a50e004434414ec3a4433991453b1133a4433994133a4433990b504ce93a0433994ec3a4433991253b0e9444433994ec3a4f010ce653b10a3a4433994133a44339910504ce943c433994ec3a50e10ce653b0133a50d3994ec04ce9430e6504ce9204e642d4133a4e8204e653b0133a4e73994ec3a4f0204e653b10a3a4813994ec04ce9424e6504c031b50841d4133a0034186d504d053a0031b54133a401411035408e8404010014ec04ce910ce65
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 17) (nx := stop_x_3) (rdH 398 9 5 30 0 0 0x960830230732f406c07301b1395073103a02304b073) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := rdLv WT 10 48 0x4d4023d80100141300c014712d53b13700cf00014ec200473f536508135004004d141300cf3000f551c0034cce63d54ec00cf44cce653b07000cf33994ec4c8033c00053b0031b4ff0a14ec04ce94c4e6504d1300c6d4b54ec04d3000c6d53b11300d271b542044c011b50353b0033c06d4bd5134b002004f9544cf7008004b947044c0345ce6504c440050440d41300c6d4112d504d2c00cfd4114133f5211b52b504c031b52a40d4ec00c6d10ceb53c8031b4e60a14f200cf01b4e653b1293c06d3994ec04d2945ce654991300d173994ec49803458e653b07000d093994ec00d28204e653b00349c6d2054ec00cf4204e653b12600d093994ec494f01b4e653b10a4946d3994ec00cf01b52453b0131b4423ad4ec48c133f44253f4411b4424894fd484411b44253b1200011f1b54ec408fd47c6d53b1021b4424794ec3c0003991d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 17) (nx := stop_x_3) (rdH 398 9 5 23 6 0 0xa3a381d8158019f81da81581ec1cc06c5d03b06b02303b02306b) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := rdLv WT 10 29 0x4d0000c003fd4ec394013f4e353b0fb00c013cd545518033c00053b14500cf00014ec00d27000e3508135510010014200040040ce350813550c010014203dc023f80054d402004fe3e54f7008013e542500cfd3f0fa38d4fb00cfd3e8e3504c033f4e438d41300cfd3ccfa504d403a1413994ec04d404fce6504c030053e40d4034f4010010354ecf1000e644ecf13c00039953c4ec033c00053b0e5004fd4e94f700939000f95080014e40040d4204d401001385080f7008003e1535008013e4f85
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 17) (nx := stop_x_3) (rdH 398 9 5 30 10 0 0xbb81db383d891bfbfab7b3a0f6bea09308b03d825aba7854d5d3d) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1 ++ stop_d_4_2)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) stop_l_4_2)
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 125 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := rdLv WT 10 48 0x4ce93a1190050463b0133a5043994ec04ce9464014558ec04ce9004fd10d8ec44ce94640110d8133a519004434418133a51943c0110d8ec3a5194380110d8ec04ce910ce653b0133a51910ce663b0133a40110ce663b0133a51953c4363b0133a40210ce663b0133a40010ce663b0133a54e0044363b0133a5190050d63b0133a5190050c63b0133a4fd1b44363b0133a46d10ce663b0133a40110d4d63b0133a4813994ec04ce9464014258ec04d4c404010018133a0030006d52d8133a0030046d4218133a0034646d41d8133dce800d191b58133a0031b4e653b0133a0031b4e663b0133a4011b50363b0133a40345ce6604cf73a40200104604ce94d5190050463b0133a403410e663b0e9464011054133a1190046d109813404010004242d8133a101004001098ec408e9404010018ec3a519004411b58ec3a501004001058ec04c033f46d5298ec04c031b54953b1191046d10891604c035206d3994ec04ce910c0d1198ec04ce951c0110d8ec00c5e3f46d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 125) (nx := stop_x_4) (rdH 398 9 7 151 0 0 0x9b14339cf2c84d8d72016026c02c26d01c5f99e438fe8eeaaa378ce00b035a806d506b00700580d80ea0380580ea0230dc03900b5025a01b0bc24ca0e61260e60360e60360e6036107300d81cc02c1ac00c1700d62867268a183984981cc1ac01180d60230830732f303d01ac016035802c24c00e80ec01606b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := rdLv WT 10 48 0xec04d5c0046d10995b00801000431098ec40919004411b594604d190046d1098ec04d5a0046d109813565190046d1098ec00cfd1046d53b003560001046d63b002004001052e63b01300cfd1046d63b020464011046d63b01300d173995763b013558031b4e663b01344ce9004fd63b01344ce9000e663b0133a4933994ec3a4f0000e653b0133a4f0000e663b10a3a4003994ec04ce9554e653b01344ce93f46d63b01344ce91b4e6604ce91b4e642d4133a4e80006d52d8133a4e8004005518133a4011b508504ce93a0011b508604ce93a1191b507604cf73a4e84646d604ce93a06d3994133a4e80046d3998133a4e80046d5358133a4e84640154d8e93a002004004618133a4e8008015498ec04ce93a06d3998ec04ce93f46d3e98ec04ce93f46d0d98ec04ce9004fd45d81344ce94640145d8133a4e84640145d8ec04ce945ce653b0133a40045ce663b0133a5190051663b0133a4fd1b51763b0133a46d45ce66544e93a00200400604ce93a002005506
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 125) (nx := stop_x_4) (rdH 398 9 7 190 29 0 0x6b07b06b07301183581183581181ac04606b09b02b01b00b006c09601600d805afe096016096204609b008c4704d81183582580d60a603604680d805809603304d812c0d60960358036402c06c009b3fcbf19c02cb717c10609b01b026c06c09b2036a08300d82ae09b49d17501b49c26c58d01b04d95e2b80e673aa500360e687939a03684d9ee73835884d80d9fe7b939909b4016778ce06b013601b00b109b00b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := rdLv WT 10 48 0xec00c0258c012058ec080031b4813998ec080030046d5898ec49803204e653b01300cfd1b50963b01300c6d424e663b12600d190050963b0133f46d1714ec04d251b4e653b01300c6d4914ec04d13004fd109813004fd10922504c013f5211094ec04c013f5211098ec04d13000423998ec04c6d108e64518ec04d610046d1098ec04d133f46d1098ec04d131b4423998ec48c13000420358ec04c6d109603998ec04c6d1087e3998ec1c0131b4423998ec04c013f5171098ec04c0045c423998ec04cfd1b5171098ec04c6d45c423998ec04c013f4431098ec04c0010c423998ec04cfd1b4431098ec04c6d10c423998ec498131b4423998ec04d010040057d8ec3f4411b44253b0fd000411b44263b158000411b44263b0133f4411b44263b15d0006d1095e63b1200006d1094ec408fd1b44253b102560001b442656c020046d108f963b0025746d108f964095b464011b44263b102570011b44263b1024655d1b442656c02004004b842656c13464011b4426
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 125) (nx := stop_x_4) (rdH 398 9 7 134 49 0 0x11835a076046076ef80581d80168076ef86e814c035801b06b2806c08c0ec005a076005835806c020c06c2ac14c06c0ab00d82ac1cc14c03615641ac02db7403600b06b09b00700b503582983581180d60a60d6326053106b03306b00298835829835829835819835814cb8c64c1ec1ac64d07b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := rdLv WT 10 48 0x1344c033f46d45d81344c031b5173998ec04c033f46d4598ec04c031b5163998133dc440080041181300c010010440d8ec1c01300d0439981311135464014118ec04c4400d0439981300c020006d5a581300d353f46d41181300d355a0001b581300c011b50440d8134b003001040358134b003464014118ec04c033f46d4558ec04c031b5153998ec04cfd1b52b53b01359c6d39941300d354646d4a98ec04c0310ce60498ec04c030010d3998ec00c6d10ce64518ec00d610046d10d8ec44c033f46d10d8ec44c031b4433998ec04c033f50d1b58ec04c03598001b58ec04c034346d3998ec04c033f46d4318ec04c031b50c3998ec04c0345ce65958f204c031b4e653b0f204c031b4e663b0134a46d3994ec04d294640145d8ec5901300c6d3998ec4991300c6d39992644c034640145d8ec4981300d173998ec49803464014598ec4981300d043998ec1c003204e653b01300c00424e663b07000d190050963b0031b4813982863b0030046d5882863b003464014a0816
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 125) (nx := stop_x_4) (rdH 398 9 7 118 62 0 0x20f3fc02c1ac06e073bc1ac06c24c50c20e5f09301b00b450c1cc24c1cc1ac4ed93c06c0bc7e09341ccd709322b4035801b06b026c03683998e9798bf049800c6f06b00319c24e1740ec005a01dc2e016076005a07601b60f00b83d09381d00b02303b7fc02c0ec00b79c03b7fd02303b7dc1ad) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := rdLv WT 10 48 0x14604c031b4e653b14604c031b4e663b02044c031b4e66081133dc020006d6081134d5190046d63b02004c011b5036081134b0020040063b01300c6d4bd5134d4020046d3e58ec04d2c008013e59134d402004004b98ec04cf7008004b98ec04c031b52e39981344c033f46d3e98ec04c035d0fd1b593b04c031b4e653b0030046d5cc2863b02000c011b57363b01300cfd1b53a63b0133f46d0d54ec04cad1b4e653b002004005c97163b003200fd1b54ec00c80560001b58ec00880004004b98ec04c03200fd1b58ec04c033f46d0cd81300c015546d40d8134b003464015558ec04c031b51c3998ec44c031b47e3998ec04c035c06d3998ec04c035bc6d3998ec5b81300c6d3998ec5b41300c6d3998ec1c11300c6d3998ec04c031b56c3998ec04d6b00c6d399813564030046d5a9813564031b4e653b013564031b4e663b013110011b503604d1300c0045ce663b01300d173989461c11300d190051763b07004c0345ce663b01300d173981263b0131100345ce66
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 125) (nx := stop_x_4) (rdH 398 9 7 116 76 0 0xf60360f607601b09307b454e6f0e3a1c54c1ed06b9dc01681d835800d3bb37879a03606b00306b00b03b06b01b07b03b001612601d835814c035801b00581ac06c0d601183581181ac0460171f80d81cd7709302b09301b00326700b01b06b03980d83981d8001cbe06b99c0ed33a12618606b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := rdLv WT 10 48 0xec04c030018839995900d1961c01001813564030058600181300c01610005a9813564030040061595900cf0000e6504d5900d82000e6604d5900d84000e6604d5900d83000e663b15900cf0000e663b01300d82000e6604d595000200541604d5900d8100541604d5900d1900541604d5900d80000e6604d5900c010017f604c440058000103604c444d4010017f6111350093d0040063b01300c723f57e63b01300c005f8e663b0131c8fd1654ec04c445f4e6504c440055540d41311135554e6504c03464015f155604d1300c0124503600cf05200039941300d480017b399803178013f52153b003178013f57a63b003179790040063b01300d790040063b01300c6d3fd4ec04c034c46d3998ec48c1300c013f58ec48c1300c003998ec48c1300cfd1b58ec48c1300c6d39981344c034d4fd1b581344c030046d40d8ec04c033f46d5e18ec04c031b57753b0134b0033f46d63b11300c6d3982863b01300c011b57663b0135d4031b4e663b01300d281b4e66
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 125) (nx := stop_x_4) (rdH 398 9 7 126 82 0 0x1260e601b00303981181d807301b07301b00307301b039801839800e5f009b06b00d81ac00d84d805806b0086001cbe073043001839810c006000e60560e604607609300ec12681d800b26b03b106b001835b6e056036d0e12600601600d802c03649e081adf701b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := rdLv WT 10 48 0x5b81300c003e8e663b0033c078000e663b01300c00654e663b0033c0010012465b41300c00398f563b01300d94000e663b16d00cf0000e661c0034d4020059363b0030080164d9265b41300c003e8e661c11300c013f4fa61c11300c003e8e663b01300c01644fd63b01300d91000e663b07000c015d0fd63b07000d74000e663b07004c03504e663b01300c473f4fa63b01300c473f59063b01311cfd4d94ec20047001360358ec00cf011c003998ec04c03001903998ec1c003004fd4e98ec1c0030013a3998ec1c0030058f4e987004c03554fa3998ec1c00324cfa3998203dc02004004cd8204d409004004cd81300d35004004d18ec08003004004d181300c010013340d81300d350013339981300c004cce63d58ec04c033cc003998ec1c0034cce6504c034d4010018e604c030098d0018c608135008010018c604c03008010018b600c090058a00028604d135ac03000e6604d6b00d83000e663b16b00cf0000e663b10a5ac03000e663b01300d89000e663b0134c803000e66
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 125) (nx := stop_x_4) (rdH 398 9 7 86 86 0 0xec046e381ac00c1ac06c3cc00581d83580d80183580d8016173829806d06b02306b03b0005871dbf6fa02b04301b015821acfb5c03bafc00d0c300b00ac03b00300b2801805a0560361c6036093add) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := rdLv WT 10 48 0x4c03004fd0cd22604c03004fd4843363b003004fd0cda563b01300c013f5a463b003000333991463b01300da3000e663b01300da2000e6604c0300400555a1604d7500c01001a065181300c01001a06080134d401001a0604cf7008010019f604d35024010019f63b0030080167c3a604c034d4013f51c604c03004fd470fa604c030040047103604c034d400470e663b01300d1c39812604c030011c398f563b01300c00678e6604c030011c3e8e6604cf700c020019d604c03004004a903644c03004fd1f8fa644c030007e3e8e663b01300d411f8e663b01300c013f59c63b01300c00670e663b003004fd1f93a63b0030007e4e8e6604c03005700019b604c034d4010019a604c035c000398f563b0033c170000e663b01300c00664e6604c035c0003e8e663b01300cfd1f0fa63b0033c0001f0e663b01300c00660e663b01300cfd1f19863b01300c013f59763b01300c0065ce665b81300d35000e665b81300c00398f563b01300d96000e663b13704c03000e663b16e00cf0000e66
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 125) (nx := stop_x_4) (rdH 398 9 7 38 93 0 0x75a0360060364b600603601261861260071f80584981d84981d80d801835800c1ac0ec1ac0ac03bbbc0ad) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := rdLv WT 10 48 0x3b02000c004e8e66080f700939001535008014e4003e58ec00c31005390018ec080036c8010018ec08003005393f58ec3ec03005393f58ec04c03004fd6c58ec08003004006c18ec080036bc0100181300c014e40040d8204d519005390018ec080034e40039981300d35004004e18ec08003004004e18133dc03008003e18204d402004003e18ec00c02004f93e18ec00c023d801001813004fd0d522504c013f5210d54ec04c013f5210d58ec04c013f53a0d58ec04c004e8353998ec04c016b8355cd8ec08001000355cd8ec428ad000e653b0132b4013f53a63b0132b4004e8e663b0203dc020003a63b01300dad000e6600c80004fd4854ec00c80004fd6a58ec00c80004fd6a98ec00c80004006b18ec00dab200010018ec00c80000e66a98ec08080004fd504c03200013f52163b003200013f5a563b01300c013f5a963b003200013f49463b020200003994ec00c80000e62518ec6a01300d7d3998ec04c035f5a7399813004006981553b003004fd0cd146
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 125) (nx := stop_x_4) (rdH 398 9 7 128 95 0 0x358a980f61161c60f6071e4e6260f62a787871b83dfe0f60d607b06b0cb00b04980181ef1f09301b454d8b83d835e2e296036e1e126e0f7fa814c0830530b3029816605305983981185980580d604b01986180d61d61c60d60e6011824c01185185d81ac002980230a30c300d601608301b041801b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := rdLv WT 10 48 0x3b01300c013f5be651803464015d000604c03004fd4854165181300d190054163b01300d5a0054163b01300d414fce663b1bd04c03504e6604d403a1190054163b013501413994ec04d40464014fd8133a003464015058ec04c02004006f181300c01600005d98135d403600003998135d403004005fd94604c036000039994604c03004005fd82004c016000040d82004d35004005fd8133dc02600003e581300c01001bb40d81300d35464014f98134d4026e80100181300c01001b940d9350093d004001358034d5194f4010019b74ec1300c013f593b00c013f42854ec1300c00399b866dd3b04c03000e664ec03000e60a153b04c036d80039993c4ec1300c0039993b00cf0000e653b13b00c013f42864ec1300c00399b563b13b00c003982863b01300c01001b463b0200042d0010363b0204d4010017363b0f70082d000f963b0030c4010013a63b003004fd4e82863b02000c013f53a63b003004fd3f13a63b0fb00c013f53a63b01300c013f5b363b0030013a398286
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 125) (nx := stop_x_4) (rdH 398 9 7 101 101 0 0x3583d81cc06c00c1ef5f00b6ce426daf805806b00da1260e6006c1ec06f1f028c06f2706b01bd5c824c28f4f01b0930abbfd0498003b05b07b003b337107b407612681d824c0ec16d8f8358c18b5e4e035a19600306b01b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := rdLv WT 10 48 0xec04c03001cf3998ec42803004007398ec00c02005cd64d94604c03004fd71194604c030040073194604c0372c0100194604c030040072994604c030040072594604c034640172194604c0371c0100194604c034640171994604c030040071594604c03708003999455181300c0039994600cf0000e655181300c00399c465181300dc3000e665181300d83000e663b01300dc2000e663b14504c03000e663b14600cf0000e663b0030c401000e363b02000c013f4e363b02000c01001c163b02000c00398e363b02000d430040063b02000d44004006081350080100193644d350c40100142044d35004fd5081350240100142608135008013f8006081130040040d4204d5190040038d82044d35000e65080f7008010014263b01300c00700e663b0033c0010012f63b003008013f8f964d402004003e4e364d402004f95095133dc02004003e581344c0350c003e981300cfd3e8e3500c02004f93e942644c03464016fc00604c03005743f52163b0fb00c015d0fd6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 125) (nx := stop_x_4) (rdH 398 9 7 150 109 0 0x7600f6037e783d81183da07601ec0360f6036f1d03d85180f614603da077d3f6e2361e6056003d800561a605600f6000ac48ceede7f971e1f5f8f8287015883da0565560560f600ac007b02be3ce4d9fc1af970f3108f8f0031230018879801879e4e9c98a0f6424d00b09300b42307b07301b0cb06b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := rdLv WT 10 39 0x3b003005d43f42863b003759d40002863b003754010002863b003750003982863b003004003fc2863b01305003000ff604c03004fd484e363b003004fd3f0e363b0fb00c013f4e363b01300c013f4f3604c0350dd300400604c03000e63d54263b0033c0003994263b01300c006c4e6604c030040040ce3604c034d54300400604c444d40200593604c034d4013f542604c034d401001d2604c034d54400400604c030040040d42604c034d40039942604c03004fd4857863b003004fd5e1a563b01300c013f5d163b003004fd5e09463b003000e65e094604cf700c023f80063b003004fd0a0e363b003004007042863b003000e60a0e363b00350c010002863b0035100100028604d7500d83000e663b17500cf0000e663b10a5d403000e663b01300dd0000e663b0134c003000e663b0134c003004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 125) (nx := stop_x_4) (rdH 398 9 7 50 122 0 0x157a096016126e1d6fe077ebede805803b09302b024c00c02fafe9c3cc0ac24c06c0ac06fb701580d81584980d801f3e0f603b01ba5c0ee97) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1 ++ stop_d_5_2 ++ stop_d_5_3 ++ stop_d_5_4 ++ stop_d_5_5 ++ stop_d_5_6 ++ stop_d_5_7 ++ stop_d_5_8 ++ stop_d_5_9 ++ stop_d_5_10 ++ stop_d_5_11)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) stop_l_5_2) stop_l_5_3) stop_l_5_4) stop_l_5_5) stop_l_5_6) stop_l_5_7) stop_l_5_8) stop_l_5_9) stop_l_5_10) stop_l_5_11)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 567 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := rdLv WT 10 48 0xec04ce940401001db7768ec04ce940401001cec04d133a50100400704dd93a003004001b5c133a003008001b507704cf73a003008001b5c133a003024010006d704ce800c020046d761c133a003464011b58134b0e800c0200400704ce800d01004001b5cec04ce800d190046d73b0133dce9008001b5cec04ce94d5190046d73b0133a52c00801001cec3a402200010006d73b0133a4034640145dc133a535008010010473b0133a40346401411c133a002004001098ec04ce9464011098ec3a402004001058133a002004001b44273b0133a5190046d109cec04ce9404010004273b0e900801000411b5cec04c020040010c4273b01300801001d763b01300c001b54a035cec04c03464011b54a73b01300c6d0345563b01300c0200443155cec04c034646d45c9173b0134646d1089163b002000411b442245cec04c034640145c9173b0134640110891604c03464015206d604c02005480004263b01300d19005481b5cec04c031b44303446704ce93a0020046d119cec04ce91b40d1198ec04ce90080110c4673b003178001b40d63b0e90085e0040063b0030096f17801001cec1c0030085e0046d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 339 0 0 0x480d8658d987180d82dc38c01b093057838c06c0e601b04980d8718dd86597980d93980d849a1501b07300ce03607300d871806c6cc02b806c9cc02c24c04c00c1ad01b15b043835849a0260162b603f83584d806c04c08c56c0d62b681ad03f9c980d849939a83581c603987180361c617181c6001b001ac0367960d606f32301ac016006c04606b101181ac1b603380d815cbac06c9ed03580d811cbcd403603f408d106b001683580580360160406c02c88c01300b013829806c016b66026016081ac00c24c1ac01b002c0d601b00583580d800581ad01b00b003600301d805800d805800300160e300309300180d801805e36c06c6ec01b09b005c02c0d601b00b01b000b45980d805a824c1ac01607600b01d81ac101d8058046035801603b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := rdLv WT 10 48 0xec04ce90080178c0073b0133a4001b436035cec04ce90080178981344ce90080100117704ce93a0020040045dcec04ce90040045c0d73b0133a4090040045dcec04ce90040045c9273b0133a5190051763b0133a5190040045dcec04ce9008010011673b0133a4001b517035cec04ce9464011b51773b0133a40100117771cec04ce94040100117704ce93a00200400785cec544e9008010018ec04d513a4020040073b013780020040063b0133a5e000801001cec04ce9008015418ec04ddf3a4020040077781344ce900801001dde04ce93a002004007778ec04ce946401001c133a4e8008010010473b0133a5190050463b0133a40200400455cec44ce9008010004373b0133a40100043035cec04ce9024010004373b0133a40100043249cec04ce90080110ddd73b0133a5190044363b0133a5190080110dcec04ce9464010004373b0133a4022400110dcec04ce9008010010d73b0133a40200400431cec04ce90006d10c0d73b0133a5190046d10dcec04ce90040010ddc73b0133a5010040010dcec04ce9464012058ec04ce9008010010973b01300801000e763b01344ce900400771cec04ce940401001147
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 212 26 0 0x1b15b403601c700b0dfa2d826c06d09139802d27309b139802c34e0ff27306b27306b100580da1b609b500b09b139863cb8c38c06c6cc30e1368002c1c6000b09b0e301b09b4001609b01b005821c2fe7460363664e6804c01680980584e60b78059e5804c215f00b00b80da10f082979a2a10f420e0ff00586460d62036802ca0360260d6036805d402d05e6023101300d700b32300b3230098400160db06301300b15b00b01b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := rdLv WT 10 48 0xec408020040010c4273b1020080100081109cec40802004001046d73b013464011b4420a1d4604c02004001b44273b013008011b4423e5cec08013464011b44273b013008010012e109c1356402004001b44273b013111190046d109cec00801000811082873b0200080100081109cec00c001046d0358ec00d19004411b58ec00d19004001046d73b00340401000411b5cec08002004001046d73b01300c001046d035cec04c03464011046d73b10200d190046d63b10200d01004001b5cec04c034640145d5773b01355803464011b5cec04c03465e61b58ec04ce9004fd53b1e53a4020040063b013790020040063b0133a5d60040063b0133a4003994ec04ce9004003998ec04ce9464015558ec04d133a4001b40d73b01344ce9464011b5cec48c133a40200400704ce9024010006d42dc133a5190046d42d8133a501004001b50b704dd93a4e8004001b5c133a4e8008001b507704cf73a4e8008001b5c133a4e8024010006d704ce93a0020046d761c133a4e8464011b58133a4e80080100153704ce94b0e800801001c133a4e8404010006d73b0133a4e8464011b5cec04ce90006d3e80d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 449 59 0 0x4b8c1ac60cb8c14d15f86d8358c197186d83581d85ce03634600d89ed01341ac02c2af06b0130afc2d701b12b01b27b40d65c60d65c60d60460d604606b10230835862c06b0c5855e01bc047035808c1ac08c1ac08c03580fc0462af436c1ac30c08ca0d60160bcc1ac0007600d603b06b32303580ec06b02781da4e6802f01300b0013002c12c26c12d0000d83580583580583580583580580000000d80580ac0016006c0058006c004b09b04b4000133810006c09b06b520960d6006e2cc001b06b00b06b00b06b00b06b00b001b00b01b00b000dc59802c0d601b00b000d804c016809805801b32b00b01b009850e3857c1fe01601b083203613601b19180d93d826c03627301b027300be406d1b3089c38c01b09b10f871821c0360e603609b01b0e31bb0f797980d89cd42a4036323019c3fe17f201b39352e345b01b1b301b4136036366015c06c9cc26c04c02c56d0df85fc1ac02d) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := rdLv WT 10 48 0xec04d190040045c4273b0130080100116109cec04c001b5171080d73b013464011b517109cec04c0100117109dc73b0134040100117109cec04c02004004544273b0020040010c42451cec44c020040010c4273b0130040010c42035cec04c090040010c4273b0130040010c42249cec04d190040010c4273b0130006d10c42035cec04d190046d10c4273b0130040010c42771cec04d010040010c4273c813008010004263b12644c0200400109cec49813024010004273b12604d190046d109cec49813404010004273b01344c0100042771cec04d01004001091473b013404010004276ddda3b013404010004273b01344d0100400109cec000411b4420358ec464011046d1098ec46401000411b44273b101004001046d109cec0080100041109e873b013000411b442035cec04d19004411b44273b0020040010443109cec00801000412044274095b008010006d109cec408010006d1095e73b1020095d0006d109cec408001b4420358ec408020046d108f973b1020080179c6d109cec409190046d1098ec40919004001b44273b102008010012e109cec40901004001b442756c13008010006d109cec40813464011b4427
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 191 95 0 0x206b2e352731402d4bcc00160db40c602640d60a60d60461420d618b01ac316004e2ef01bc08e009c1ac08c06b01f9718719c98afc14d06b177979857e0d63065d619b8c9c61e0531a30d5cb8c1ac62c60c14d06b1978c5c36cb8c02981acfcc1ac14c1ac0cc1ad01128299718c58298c586d8359719d5a0c5a406b0c581ac0a6756177862c06b323035829835819a3060d62bf2e3035809e1838bdc0a63465c64f6809a0d60160d62ef) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := rdLv WT 10 48 0xec00c02004007b98ec04c037b4010018ec04c03000813998ec1c003464012058ec04c03004005898ec04c03024010010973b07000c0200400425cec04c03464010010973b003464011b4810a1cec00c02004004a08173b003008011b4813e5cec08003464011b48173b00300801000814b9cec04c0300801001ec73b12600d190048163b00300801001eb63b02000d0100400205cec04c030006d4240d73b01300d190046d425cec49803008010010973b01300d0100400425cec04c001b45c0358ec04d190046d1718ec04d25464011b59de3b013494020040073b003008011b43a0a1cec08003008011b43a73b01300c6d0343a64ec13008010004263b013004fd1094ec04c013f4001098ec04c01000427a98ec04c00108e653b013464011b442451cec04c02005e91b44273b0130080100131109cec04d130006d1080d73b01344d190046d109cec48c13008010004273b013464011b442581cec04d190046d1087e73b0130096f00400109cec1c013464011b44273b013008010016c109cec04c02000427898ec04c01001171080d73b0130240100117109cec04c0100117108927
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 375 120 0 0x2c2ec0ec005801830c12bc0ec0160764a700180581d80581ac02c01b002c18607601601d81181d8809824f80581d801300b03b06181d800b003b001927d502340ec90e0d6971808c0ed06b40460d680ec00c08c0ec404c113c02c0ec009800160d6076a44f06ba01ac031880580c601306b013002c1ac00b03580160d601b101300b001300b00d81181d83581181d800b01d80581d8058103b0002c36c0a61560a6800d601603685594029806b5b30000006b00d81ac00d80580d80580d80580d805806b5b3005800006b014c2ac14d01b00b01b00b01b00b01b00b0000000000d6a0260160d60360260360d60260163e75520360d603680580d801606b002d) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := rdLv WT 10 48 0x3b01300c02004007e5cec04c0300801001f874ec03008010004363b01300c013f44363b0030240100043451cec04df7008010004373b01300c02004007d9cec04c03758010004373b01300c0010ce663b01300c0100043399df504c03008010010d73b01300c0900400435cec04c03464010010d73b003464011b443451cec44c030006d10c0d73b11300d190046d10dcec04c030080110de273b0137d0020040010ddde44c03008010004373b0034040100043451cec04c030010d1b40d73b01300d190050d1b5dde04c03008010010d73b01300d0100400435cec04c030006d4300d73b01300d190046d431cec04c034640145d6573b00300801001eb10dcf204c03464011b58f200c020040010d8ec3c81300d190046d73b0137cd190046d63b0134a5190046d63b0134a4020040045dcec04c03464781b58ec5901300d190046d73b12644c03464011b5d2644c03008010011773b12604c034640145dcec49803008010011673b12604c0346401411cec04c0300801001f273b01300c02004007c5cec04c0300801001f073b0200080100081165cec04c03004fd2058ec04c03005ef0018ec0800302401000817
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 264 150 0 0x426006026006002c5c601d85d8076016003b0cb00185d802c1ac0360d6000ec0060d60c603b0c3040ecaae0030c3005835806c0d6016186003030c0ee36c03b01b06b005c6d80760060d6076006424c00d2f3450af80c61260069424c04c00c0ec20e006026a0ff424c9ce5e607620260160009800162e301da0d607601306b013000b03581d8404c139c02c0ec009805806d02303b086e026016000985267805933c0ed424c97ea01600180d80181985d8003b00b0cb00180581d80581ac02c01b00b06b00ec1760760c60760002c07606b03b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := rdLv WT 10 48 0x3b0131112c00801001cec04c0300801809e273b01300c0200201789cec04c03008010020073b01300c02004007fdcec04c03004fd45d8ec04c03004fd00117704d1300c090040045dcec04c030040045dea73b01300c02004007f9c7044c030080100117704d1300d190040045dcec04c03001173998ec04c034640145c9473b07004c034640145dcec04c034640145c1273b013110034640145dc1344c030006d45c0d704d1300d190046d45dcec04c030080045de2704d1300d010040045dcec04c030006d4580d73b01300d190046d459c133dc03008004118ec04c0300801001fd73b01300c013f50463b01300c015a00063b01300c01001fc63b01300c02004007edc1311135008010010473b01300dfa00400604c034d51900400411cec04c03001043998ec1c01300d190050473b0131100346401411c133dc03008001b504704c034d4001b504035c1300d35464011b504704d2c00c0200400411c1300d35404010010473b01300c001b515035cec04c03464011b51577781300c0200400455cec04c001b52b0358ec04d190046d4ad8ec04d67464011b581300d35008001b52a73b01300d191b52a6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 344 172 0 0x1360361c601b0498658049865849911802c2ec0761760d601b06b01b00b0cb00093005911802c0060d630f8c5e61f03b20498c4e617307981c01618603b0c306b00d835800012849861a81ac5267871c0160d6036a4bf0d383580d84983ac1261c65df09313b0eb0cb09300cb09307580ec0260930cb00930cb09300b09300b0bb01d80581ac02c01b00b06b0018126196000b04980d83180181cc02c00c00ed2e384180d849865802c0d600344ec1ccb8e0361260730498b9e0165bf09300b0c301d80581ac02c01b00b06b00126003402c24d41ac4ec38c10e126276849965c06c24d513b07303f963c06c567093539313b01b09350b7805806b00c62016031804c1ac04c00b06b002c0d6005835806c404c02c004c02c03656720030016006016003223003000b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := rdLv WT 10 48 0xec04c03004004ba0773b01300d190046d4b9cec04c03404010012e704d1300c001b4fa035cec04c035d0001b40d74ec1300d190046d63b13b04c03464011b5cec00d190042d1b42873b003008010b4004a1cec00c020042d1b4f973b02000d190042d1b5cec00c020042d0012e73b01300c001b53a035cec04c03464011b53a73b0130006d0d40d63b013464011b43567d4ec04cad008001b5cec04cad464011b58ec04c02004005c58ec04c020046d3e45973b013008010012e165cec00c800006d0358ec08002200010006d73b01300c800006d035cec04c030006d0cc0d73b01300d190046d0cdc133dc03008005546d704c034d519005551b5c134b003008010015573b01300d190046d471cec04c0300a060040073b11300d190046d1f9cec04c03464015c06d73b11300c025bc01001cec04c034656f0046d73b16e04c03464011b5cec5b41300d190046d73b07044c03464011b5cec44c03008010016c73b01300d190046d5b1cec00d19006051b58ec81003464011b58ec04c03466030046d73b0135ac03464011b5c1356403464011b58ec04d5900d190046d73b0133dc44008001b5cec04c444d5190046d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 256 198 0 0x76026203607601306b00ec02600601607683580da5e6103b0002c0ec02c07612641ac0462660d6266035a186076849805806b00c6201603185ec0d6005835801606b00580d8058358b5801b00b16b101b001601b000b105300d8d7e0d60460d604606b0440462d686d835861811941ac00c4ec38c89d8398ace03669f003530300b06b40ac80980180d80192a61f00b003093406c02c036035806c1ac00d81ac01b06b0007600d601b06b01b035800c02c0d6a00d800d01b07305ae036073001809801a2b65df06b093456c5c706b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := rdLv WT 10 48 0x3b12304c0346401001cec48c1300c001b40d73b12304c03464011b5cec48c1300c01001dc73b12304c0340401001c1344c034d4001b40d704d1300d35464011b5c1300d35008010020b73b01300c001b40d5e1cec04c03464011b57873b01300d191b60f604d133dc03008001b5cec04c03008001b60e73b01300c6d0360d604d134b00300801001cec04e0c4b0030040073b0134b00346401001cec04d2c00c001b40d73b0134b003464011b5cec04d2c00d010040073b11300d190046d0a1cec00c02004000a20b73b0135d403464011b5cec04e0a00c020040073b11300c02004004a1cec04c03024010012873b01300d19005281b5cec04c03404010012873b01300d190060963b01300d190060863b01300d19006081b5cec04c03404010020875181300c09004001b5d4604c03464011b594604c03404010006d73b14604c03464011b5cec0811300d190046d7081134d402004001b5cec080133dc020006d73b02004d35464011b5cec080134b0020040073b01300d190fc6d63b11300c020046d3e5cec04d35008011b4f973b01300c0258c011b5cec44c03008010012e73b0134d402004004b9cec04c03024010012e7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 242 228 0 0x402c7cea0564ebe0368a583d87984980da06b062c01601ac002cece2961d61961b626600601600d80580d800b101b00b3a78d9801809835806c1a7c0d601b0b2e0d60061f680d805835809801858f06b01b00b106b03b06b404c02c1ad01b003013106b00b24380d80d607601306b013000b03580ecbcc1ac00ec00d603b06b323006b00b06b2f306b03b00d81ec101b07b05ce03607b003634601b424cebe9d9c0ace7e75f39783cc38c36ce9e0563468b58e4e1d6126a2d60d61368e6e01b00b2036002c0360059cfc00c3cc0ad003404c06c8fe72f079a80d603b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := rdLv WT 10 48 0x4c02005480012b604c037580152000604c035200039941300c015200039981300c020054883581344c03024015200073b01300d48000e6604c030080152000889cec04c03008018845573b01300e200040087dcec8641300d190040073b21900c02004000a1cec04e1e00c020040073b11300c0200400875cec44c0300a1c0040073b01300e1c0040086dcec04c03008010021a73b21900c02004001f9c1300c02005487898ec04c0300a1800400785c030085e0040063b21600c0200400849cec00c5e004fd53b003178013f40063b00317801001ea63b00300a1517801001d5900c02178010018ec00c02178010021473b0034645e00400849c030085e005480018ec00c0284c5e004007518030085e0040064ec030085e0040063b01300c5e004fd63b07000c0200400849cec04c03464010021273b0030085e001e263b0030085e004005b1cec35c03004fd53b01300d197506d63b01300c020046d845cec04c03024010013173b01300e10004004c5cec04c03464014c46d73b01300d01004004c5cec48c1300c010000d73b12304c0302401001cec48c1300c01000927
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 409 252 0 0x160e300060000ec00d80020076006d001849807c001d805803601600612600600b006c003e00b024c0ec006016006c00160076006c007601b00306b000600004980189d8024c1ac00c04c1ac1ec04c036000b06b03d80230009300d60000849806b207617601ac00e01600ec0d607600b024c02c03581d80581d8000e00b01260d600b03b003580eb03980ec24d013000b03b09303b03d80ec5c600b0076024c03580930006b00b000007609300b400c005800ec0000035800000760165e6103b0002c0ec02c01b01300ec8358098018bcc00c04c02d) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := rdLv WT 10 48 0xec04c03464015f000704d5900c0200541604c445640300801505cec04c44500020054173b0131100360401505c1356403008010014173b0131100346401505c13564030240160000704d5900d1900580001c133dc4400980001813111358b40160000704c444d51900580001c135640300801001b9704c444d402004006e5cec110030093d0040073b01300c723f54ec04c03004723f58ec04c03024010017e73b01300c720017e035cec04c03004728b18ec04c038ac010017e73b01300c72000e663b01300d19004005f9cec04c72000590358ec04c44464015f58133dc440080100155704c444d51900555604c4400d19005553e9c1300c020057c0015573b22804c0302401001c1344c034d5190049178a01300d3500801001cec04c034640124578704d138a40300801001cec04e2a8a4030040078a01300c02004003e9cec04c03464012453a73b01300c020040089dcec04d19004910d58ec04c034640124433704c020054800035604c03008015203a600c022000152000604c030080152055604c030240152000899c13008015222500181300c090054889000700c0200623520006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 358 261 0 0x1ac00c83700b06580180e61c68a70cb44f871a206b0cb44b87180d80187d849a035839801849a0063368018c4c0d633b04d8cec1360358ad8bbe136126456c1ac24c06d2e387581d80187d84da1bc38c24c3ad00760006d0ce00300b00ec02d0ae00000006c02c1ac00601601d805a15c06c02c03600b0cb00180580760160d601600d805835800207600b00d802c0006c02c1ac02d0be00300b00ec02c1ac02c00360160360160006b03b001805806c00c80d6006c02c2006c404c00b3c300b01b0098058a1839841977c10c006466c0030a1a0060e6010c000cb8e0e683719b200612605603686587980d83580180d81580d80ec24c00c0a60d6001606b000b006b00160e30eb03b000583ac12602300160e603607300181cc) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := rdLv WT 10 48 0x4c03024016280067d41300c020058a001cec04c03024016280073b01300e3926c01001c138e100004001358ec00c013f60553b003814003994ec00e370040053b20400c013f54ec81003000e653b01300cfd1cd4ec04c03464010023673b0135ac03004fd63b0135ac0375801001cec04d6b00c003998ec04d6b00c01000e673b01300c0900400621cec04c03005e63f58ec04c038d4010018873b01300dd67980063b01300e340040063b01300de6000e663b01300d1900400621cec04c0300400525813564038c00100181356403004008cd95900c0261c010018138bd5900c0100181356403004fd504d5900c010022e604d5900c090040041dc13564030240161000704e325640300400604d5900dd600400604d5900c010016a604d5900d19004008c5c13564034640161000704d5900c0039941356403004003998ec04d5900e300040073b0138bc030040063b01356403004fd63b01300c010022e63b0135640375801001cec04d5900c003998ec04d5900c01000e6704d5900d19004003e9c1300c020057c610007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 816 277 0 0x2000ec02c03580361a5806c0001ac000000001d806b00760001b000760000358006c01ac01d80001ac0000000760360000003580000000ec06c01ac0001d800000358001d806b00001d80003580006c0d601600649619601b0bb01d85d800d835802c1ac02c1ac02c000d961a01b0c301d861800d835802c00c02c00c1ac006961aa41accae03600b06b00b06b00b32b803619600300b0bb01d805800001b00d623fc00601618603b00b00035806c02c801b00b01b00b06b002f00b000d835801b0006006c00183ec196001832c03600619603ac0e61968f7000c196006196006000ec000d803b0cb00186580000001b01cc000c0360030cb07301b00060cb0030cb000030001d80d800c126239c064f00181cc0061260e681da44b94638cd80da00760006c001003b40060e6006cc8e000760e60034006c00c32383980d83981d800c07300360001832c00c1ac00c0000760036003065800c32c1ac00601600003039831800181ac00060003b001b00183580200307340ed00183598fc00c1cc00688f06b00180598fc003093073225c) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := rdLv WT 10 48 0xec04c030044763d9f53b01300e4711c0073b01300e4700400641cec04c0311c003998ec04c03464010019073b07000c010013a035cec1c003024010013a73b07000c01000924e9cec1c003464010013a73b07000c010013a169cec1c0038e4010013a73b070008010013a0d5cec00a460042d0003573b07000c026b401001c7004c0346401554fa73b0203dc020040024dcec08135024010009373b02000c0200493505cec04e4500c020054173b0200240100093165cec1c0034640124cfa73b00300801002443e9cec00c090040090c2873b00300801002420a1cec04c1400c0200242704cf700c02004004cdc204d402004004cd8ec04c03004fd4cd8ec04c030064100181300d35024010013373b02000c09004004cdcec04c03004004d18ec00c02004009018ec04c038fc0100181300d35464010013373b01300c004cce663b07000d190053363b01300c010018e604c03008010018c8f9c1300d35008010018c73b02000c0200400631c1300c020018c3e98ec04c03008010023d73b0138f003004008e9cec04e3b00c020040073b003024010023a0a1c0300801628000a18130500300801628007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 306 295 0 0x603b01b00b01d8058000d805835802d39e00300b00ec06b00b000d80580d802c00c1ac00c1ac02c81d800c02c00da2802d023402c00c4cf875a65c10c32c14d00581d865825a67c32c0ac38c056071a056997001871802b09470e30f30e32330cb0bb03b0058003b001835806c002c0ec02c8cc32c2ec0ec0160060760002c0764cb80da63d4c3945a186800b035800c056002c00646619617607600b0358003297702b04301b4ab945a18612be07600b00ec0060d601b002ca2d0c303b00b03b00b20d60158006016400c02c01d80180580180164a686181d802c01d81ac006a4fd28e4038c00161c6196016065849835809800c04d26e17649b800ec12d0cb) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := rdLv WT 10 48 0x3b01300d190040065dcec00c02004001f99773b16e04c03004fd65b81300c09004003e9cec5b81300dd60040075b81300d19004003e9cec5b81300c003998ec5b81300c01000e673b01300c0900400655cec04c03004783f58ec04c03928010019573b01300dd61e00063b01300e490040063b01300c78000e663b01300d1900400655cec04c03004004918ec5b41300c013f58ec5b41300dd60040073b16d04c03000e663b16d04c0300400399cec1c0030080164d96d04c0302401000fa75b41300d19004003e9c7044c03004003e80d71c11300c09004003e9c7044c0300400248fa71c11300d19004003e9cec44c03008016440073b01300c0164400035cec04c03024016440073b0130080164400921cec04c03005910009273b01300d1900591001d1300c0200591000fa73b07000c015d000035cec1c003024015d00073b07000c015d000249cec1c003464015d00073b07004c0346401505cec04c0311cfd53b01300c47000fa035cec04c03004473f59f53b01300c0911c0073b01300c0900400641cec04c0311c006400d77d4ec04c0211c004d9cec04c47001360358ec0088000447001367
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 398 315 0 0x8001d92986580d83580d83581581d86592983580583580580053f8001d965a0360d60360d605607600b00300b00300b001965a906b467703b4b2c1ac02c1ac02ccee07604601d865800c02c03b035806c1ac0007600601604603b002c006046076002c006046076a6f001805807606b00d835808076016076801811803b00b03b010dc02c803b002c0001d8036003065801835800c02c00001d803600306b00a00306b40eccde51b801835800c02ccde00650f300161e6084402c0ec00c0ac1ac06c00d06b00d83580da0d60360166f60060d6a402c01d8001b4f7800c02c03b00b4f380000001b00b4fba00300b00ec02c01b00b0cb00180580760358058000360060160060d600600b44ef829801b00b0806d06b183023) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := rdLv WT 10 48 0xec04c0300a180054173b01300c015047e249cec04c03464015047e73b01300c010019c035cec04c03024010019c73b01300c010019c249cec04c03464010019c74ec03024010007e64ec03008011fa5663b13b00c09004001f9cec00c010007e4e80d73b003024010007e4e9cec00c010007e2493a73b003464010007e4e9cec00c020042d0025473b01300c0900400951cec00c02004009565473b01300c010025494dcec04c03024011f85573b01300e520047e155cec04c030249d00400704cf700c0200570001cec04c03006510018ec04c03004fd5c181300d35024015c000704c03024015c0003e9cec04c03004006698ec04c03940015c000704c034d4020040093dcec04c03758015c000704c03464015c0003e9cec04c035c0003998ec04c0300570000e673b01300c0200400939cec04cf700c020007c73b0139340300801001cec04c033f47c53b01300c001f0fa035cec04c03004fd1f18ec04c030007c3998ec04c03024010019873b01300d1900400661cec04c030007c6600d73b01300e4c0047c63b01300e4b00400661cec04c030040065c0d73b01300c090040065dcec04c0300400249977
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 288 342 0 0x6b406ca01607600b00ec68603b0f30eb00581d800581d805a86180d6006133006c1960060cb000c1ac00c00760060cb0030007600601601b00306b00306b00300b0406d5fe0c601600683180181ac0000cadf09300ec03600ec00c02c0360060d601d806c0006a076800c1acd0e40060d600601668700030cb01b00301300760000001b55f800c02c03b00b0001b00b56ba00300b00ec02c000d801805865800c02c03b00b006c1ac0060d60030058036ac7001805807601600d800b00306b005a076016006c006805a01d80580d805865805800ed) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := rdLv WT 10 48 0x4c034d4010011c249c1300c010011c248fa73b01300dd600400471c1300d35464010011c704c03464010011c3e9cec04c030011c3998ec04c0300400470e6704c03008010019d8f9c1300d35008010019d73b01300e6000400471cec04c03004004725e73b0030080100266604cf79940200400555c13995350240100155704e6100c02004004a9c135d403008010012a75181300c02004004a9c2004d35008010012a73b01300c0200664001cec04c03758004a981300d35464010012a73b01300c004a8e6604e6300c02004004a9cec04c03004fd4a981300d35988010012a704e6100c0200400555cec04c03980004a981300d3597c010012a73b01300c004aa5e63b01300c020025d600d35008010007e38dd1300d35024010007e744cf700c02004001f9cec04c03008010025c73b01300c090047e835cec04c0396c011fa0d73b0139680302401001d1300c010007e3e80d744c03024010007e3e9d1300c010007e248fa744c03464010007e3e9cec04c03005411f80d73b01300c09005411f9cec04c02005419647e73b01350002005411f9cec04c03005419607e73b01300d81005411f9cec04e5700c02005417
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 195 358 0 0x1b56ee0060364b6b5700b000d03b08001805801835806c00c24c0003430c0ecd2e00306b4801869700b035801849801a5c6003005800c32c00c32c0363661d60360260060730018098006839801959c07301b000186180ec00c1ac0360060024c02c00c02607300300b000180d8000c2ec0760060d601b0058001832c0060260060360060049805801804c0059b58498e587584999980180984100b03b06b0fb1d30031d3013) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := rdLv WT 10 48 0xec04c0320001001ea73b020200010009263b020464800040063b01300c80000e663b0df00c013f54ec37c03000e653b01300c013f57d63b01300d7d3994ec04c030017d3998ec04c03464015f5a7704d0000c013f541300c01001a6504d0000c003994ec04c039b4e653b01300c013f43363b01300c013f4000cdcec04c03004007a83373b01300c000cce663b01300c013f45563b01300c017a85563b01300c003985563b01300c09005600e9cec04c039b0015803a73b01300c020066b0e9cec04c030266a0040073b01300cfd9a14ec04c03004fd9a18ec04c03002683998ec04c039a4009a036704d7500c0900400555cec04c030240199c0075181300c0900400555c2004cf700801001557080134d40900400555c134d4020040067d8ec04c03024010019f704c03008010019f3e9c1300c02005bf0015573b003008010b40067dc1300c02005550ea3e73b02000c02005550e9c133dc03008010011c74ec03008010011c604c034d4010011c035c1300c010011c3e80d73b01300c013f51c604c034d40900400471c1300c0900400470fa7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 813 368 0 0x8c02c04614617606b02301ac00119e18618358617861835830c0d616b0126035a18606b012600d601b0c306b20461860060160060160006b001d8000006b00000001d806b0000760000001ac00d81ac06c01612600300b0bb01d80581ac02c0006c0160093000d6049982e402c213c0d60000004980580d80580d805842780d805835849800c02c30c07601606b00b01b00300b06b000404981ac03606b00012600000010036024c00003600000009303580000006c0000001260000006c000000d685d81ac02ca85d8359abc32c006176006b00b01d80da0030bb06b0d5e01600300b430c0d600b4006186006b00b0018058006b006c02c32c00601617603b00b00003580d80580d805806b00b01b400601618603b00b00358036003b0000000d865800c02c03b00b0001b00b09300180580760160006c00c02c24c00601601d80580360d60030049805803612600300b00ec02c01b06b001260760160203683591b32e9d33e5cfa65d07582183ad2e7c00c1d6000601b001a1260d60030eb001875ae5c30c1ac00c875ad3c00b03b005838c076036b8f5c38500300580000c02c00c1ac03600601606b000301b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := rdLv WT 10 48 0xec04e76008010018ec04cad758010018ec04cad000e653b0132b401000e663b0132b4010013a035cec04cad024010013a73b0132b401000924e9cec04cad464010013a79d4ec04cad46401001e743b0132b6390040073b01300c02004009cdcec04cf700c020003a73b0139c80300801001cec00c02004009c43a73b0204d402004000e9cec00c029c0010003a73b01300c013f43a63b003024010003a0a1cec08003024010003a73b01300c017a83a67d41300c026b401001cec04c03025ad0040073b01300d196b401001cec00e6c004000e82873b02000e6c004000e9cec04c03000e60e98ec04c039b1ad0040073b003008010b4f90e9cec04c02005ae0d43a73b02000801000350e9cec04c030058f0e98ec080038e4010003a73b01300c019bc3a63b0020042d000f9165cec08002004001643a73b003200013f54ec00c80004fd0018ec00c80004007a98ec00c80000e653b003200010000d6a9cec00c0920001001aa73b00320001000926a9cec00d1920001001aa73b0030266e20001001cec08080004000358ec04c03200013f58ec04c03200013f40073b02002480004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 448 390 0 0x6c0058006c02c1ac06c02c004b0c304b0c30000000d81460d7216186412c1ac0dbe000d8358058358058358058358058036036f802c0d601b00b006ca14664b875865835801809a1d61c606b113023001d805865800c02c1ac0ec02c0ec00c02c0d601b06b003b00b01181d835808c0ec0160d6006026016c8f02303b11302301d80581d8017256076016076c8f00180583581d80581d80180581ac03600580760d68118758c181ac60c03b00581d801805806c03b00b06b03b004c02c1ac0cc1ac0049862b81ac00010930204617606cf035804606b008c049818ee04617606cf06b02301ac08c000126185e06b0126062f8118618000020d6a0c342ec04614617606b008c0d618ae0460d6024c06b42ec0d6024c01ac0361760d60012690230bb20061760d66b702303590230bb00300b00300b35b81c30a30c30358023) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := rdLv WT 10 48 0xec04c03004fd0013a73b003024010013a0a1cec08003024010013a73b01300c01001ea4e9cec00c01000924e82873b02000c01000924e9cec00d19004004e82873b02000d19004004e9cec04c030013a3998ec00c02004009dc2873b02000c02004009ddcec04c4400c020067773b02000c010013a169cec04c030058f0013a73b02000e39004004e9cec04c03004009bd3a704cf700c024e400608135008014e40063b003008014e4003e5cec08003005390000d73b01300db20040063b01300c014e4fd63b02000c0900539001cec04c03004006c18ec08003005390009273b01300daf00400604c034d51900539001cec08003464014e40073b01300d39000e663b01300c0100138604c0300801000f88f9c1300d3500801000f873b02000c02004003e1cec04c013f43553b013004fd0003563b013004007a83563b013000353994ec04c010013a0d40d73b013024010013a0d5cec04c01000924e83573b013464010013a0d5cec04c0163c000d5a743b0138e4010003573b013004009bc3563b013464010b5ae0d5cec008010b4003e43573b020464010b4000d5cec04cad004fd5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 469 406 0 0x498b174e39bbc02c006016361dafe0d60c35161e9bf00583581d80181ac0360d601600300b004981d80181d83586d83586581aca0c24d36e1aee1d61c6012600eb3130e331309314b6838659098719858100f611601c61e61c6d6f30b07b693b3fc38d67bb3bc1ec1ad6afb55c24c32c2ed0318002c00612619617681260160930358058036002c24c32c2ed09300b20060160f60d6d3f03d861a002c0d600307b06b69b84986585da000b001b49d14b07b01b68bad1f06b68781ec30d09300b04981ac02c01b00016024c02c093283430d0005830c0d618600b0cff424c06d50530bb0530bb001ac02c14d0b3280a617606e7000001ac0a606b00a60160a601602980dce00b00001ac0a61860a61860a60160a601602980580000000006b506181ac030c003580160bb02306b460c02c06c30c1ac30c1ad18304b0bb04b0bb0000d83580583580583580583580580000001b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := rdLv WT 10 48 0x4ce800c0200400505cec04d4000d190054173b013a0c0200400505cec04c0300a8200541704c0300801000faa05cec04c0300801a027f704d7500c0900580001c135d403464016000075181300c0900580001d4604c0346401600007080133dc02600006080134d51900580001c134d40200580000f9704c034d519004006edc1300d35008010013e73b01300d190053e604d7500c02004006e5d4604c0300801001b97080134d402004006e5cec04c03009ba00400704c034d519004006e5c034d4024f4010018ec00c024f4010004d73b0034653d0040063b01300c013f67e63b01300e7e3994ec04c030027e3998ec04c03464010027c73b01300d190067e9f1cec04c039f4010027c74ec13008010027b64ec1300c013f553b04e7a0080100193b04c037580100193b04c03000e654ec1300c01000e663b13b04c03004fd63b13b04c03000e663b01300e793994ec04e7800d190040073b0203dc020b40063b0204d5190042d001cec4d4020042d000f973b00300801734004e9cec00c02004003e53a73b003004004e80d0a1cec08003004004e80d73b01300c013f53a6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 612 433 0 0x3abc38c03636612681ac5ad00d86184983587d835921a906b07b23b406c68d01b03582d6028c35dc3ac38c1ac0eb7338c4c3ac1ac5ac28c3ad16b06b09369395ade0360d6824c06dcae72b849a013024c04c00b093002c1d6076036366146e4f0eb40264126e3701b0cb093003ac0e3f437849b8dd0bb677849a013024c04c00b093002c01d81ac0ec01612600300b01d8018058006b01b0058024c0035812601618603b00b00d600000049805807601601ac24c00601603b00300b00d60000498002c1b601d832c1ed0cb400ec24c02c24c02c03b00b09300b09300b0000003b00b06d8002c1ec0000ed20f6800000ec02d2126803b00f6126707007607b03b09300b09300b00ec02c24c02c24c01c1c01612601d80580001d832c1261960360d60360d681d81260160d6016006016000003b041260f60360d60360d680007600049801d806b0000760000001ac03680183585187582d60358d7707580d6075851875b6fcccc1ac5ad92e1d68b59a4e56b79b5e0d6b69c176a049865a8499bbc0160d607600606b00d83580583580181da0030cb) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := rdLv WT 10 48 0xec04c0346401001c073b01300c010012f63b00300801000f938dcec00c02004f95099134d402004003e58ec04cf700801000f9704d1300d19000fa38dc1300c003e80d38d81344c03024003e8e3704c0300801002883e9c0300801000fa0a142744c0346401000fa0a1d1300c02005cd000fa73b01300c0200400a1dcec04c03464010028675181300d19004003e9c2000c02004003e94270811300d19004003e9d1300c02004003e4fa73b01300c0200400a15d1300c02005bf00181300c02005bf70c0073b01300d19005bf001d4600c02005740018ec00c0200574000f973b01300c015d0fd63b01300c015d0fd001cec04c0300574001ea73b02000d1900574001cec04c035d0003998ec08003008010027f744e8300801000fa644c0300a82004003e9d4604c03008010014173b01300c02005413e5cec04c03008010028473b01300c013f54163b01300d19005410a1cec0801300d190054173b01300d413994ec04c03001413998ec04c03464015053f73b1bd04c0346401505cec04d19005419658ec04c02004004fe59704d403a00200400505cec04d40464015058ec04d40008010013f7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 423 470 0 0x101d806c3a38059007a381d8798f3f1e3e42302b00311b00188798018798b5bd02de6e0062168798006816073f0031c98798816000d01b733b6fc1ad03d802c1ec24c0c620160c600b09303180583d80ec1ac06c1ac1ecef777380dbc7d06ce4c1ede2e0763469c981da05804c00c38c01ec0e337b07b78b801a0d601b0cb01ec1d6196ef70c306b04981ac093001805803580361760d6012685da0d670f20061760d60360d6176a0f38780180580180583580da18606b04981ac24c00601600d600d8186a0700300b00300b000d60e300f62e60e337b03d871bb9c36c036366036026076013012680d600b09300180585d80ec02c0d601600d805803580d802c06b093404d06b0126001ac0933b5cecf00b0ebf03580000012659793fe01601ac24c00601618603b00b035805803601600035801975ba0098358098016006b00b06b76387180d8d9939a20260161399d6e0160d6013002d) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := rdLv WT 10 48 0x3b01300c3d3994ec04c0346401a4d94604c0300801001c875181300c0200400a49d4604c0300801001c675181300c0200400a45d4604c0300400035c475181300c013f554604c0302401001c475181300c09005c3001c1300c0200400a329075181300c0900400a41d4604c0300801a3c007a2c1300c0200400a39d4604c03024010028e75181300c0200400a35d4604c0300400249c475181300dd60040065181300d1900400a31d4604c0346401001c47a2d4604c0346401001d4604c034640170c0075181300c0039954604c03004003998ec5181300c013f58ec5181300dd60040073b14604c03000e663b14604c0300400399cec0800300400034e373b02000c090040038dcec0800300400248e373b02000d190040038dcec08003008010019373b02000c0900400509cec08003008013f80070813500801000e36081134d4010000d6081134d4090040060813500801001426081134d401000926081134d519004006081133dc020040063b01300c010fcfd63b01300c0900400701cec04c03a2801001c073b01300dd60fc0063b01300e890040063b01300c3f000e66
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 605 492 0 0xec06c01ac0001d800000358003b00b01ac06c002c1ac00b001c0fc36c03636603636702f01b1b30eb03b01b1b3833c17c01d8003620f619600ec0000000d86583d80da1265360760f646cc03646cc0363664006c0f6ef703b5007406c1ec06d7ff8d180da0076000000d920f6801d81dfc00d883da00ec00361dfc1ec06c01ec000076000d832c8ec1ec32c1ac02c1ac02c000001d80001b00300b00300b45360f6906b40eceee0360f65360f6e8706b00b06b00b3bb80d81ec28d4d3f1abe0f65eee81dafa70f37c7846d7c3835bd3c3cc1ec3cc07b079807b7a387983dbddc01e61c643cc0ac34c0ac01ec040ac003d840563bb1cb07b0e58007b0158858e5be3d32e02b0f341b0798836f672f3f00159c980879838c0ac34c0ac01ec00ac007b0158f0c0ac68c0562346015ad270a9a0560f60005675f08b0b319981ec54c07b19981edaee1c600f6f37333533e0f62a60f676701d805806c02c32c00601600d601600003600600b006c00606b1ebe00300b006b00b006c00160d607601b00b03b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := rdLv WT 10 48 0x1300d350240100142704c034d40100092509c1300d354640100142704c034d6a000400509c1300d35a700100142704c034d402004fe001cec04c03004fd5e18ec04c03004fd0017873b01300c01001ea5e1cec04c03000e65e18133dc03008010014273b01300c013f60d63b01300c010017763b01300c017aa0d63b01300e9f0040063b01300c0039a0d63b003004000342838dcec00c09004000a0e373b003004002482838dcec00d19004000a0e373b003a78010002838dcec00e9d004000a0e373b00300801001930a1cec00c09004000a14273b003a700100028509cec00c02004fe0002873b003008010029b509cec04d7500e9a0040073b013a640300400a61cec04e9700c010018ec04d7500c013f58ec04c03004006858ec04d7500c01001a173b013a58030040063b0135d40375801001cec04c03004005d98ec04d7500c010017673b0135d403000e663b0135d40300400399cec04c030048f3f58ec04c0302401001cf73b01300e950040073dcec04c03a50010018ec04c0323c003998ec04c0346401001cf73b01300c01001ce63b003008017340038dcec04c03230e65
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 447 525 0 0x7c784980da056126036957281580d86587984980d87981d92d8d9be1e1be03619617606b0bb01ac90d42ec1acf6e03600301b006b00d85d806b00b40061760d685d9edc00c02c0060160065a618606b10c300d603600301b006b00d861801805800c02c06b3d9c24d0003617603b00b03580580d800c006b01b00b01b00b06b07af00b006c06b003601600601ac006c02c06c02c1ac006035805800d86180ec02c0d6016036003001ac1ed03b0c307b0bb2903b1db837835a0c60d60c60d6196036035801b05d806c1ac0ec00c1ac036086006c1ac90c32c1ac02c1ac02c000d969af1c0d600301ac0060c60d60160d60c300d82180d969ba7c1e5c03606b00180c300d83581d801835806c10c001b00300b00300b4b4d520d678f01b2d374b8358058358059e3c1ad01b00b035805806c32c00601601ac0000d80180581ac83f800c02c0358036001606b00d80580da18601601b0058d5a00361007601ac06c0000ec000006b003b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := rdLv WT 10 22 0xec04c03005d43f58ec04c03759d40018ec04c03754010018ec04c03750003998ec04c03004003fd8ec04c03004fd38d8ec04c03004007058ec04c03000e638d8ec04c0350c0100181300c020040064e3e73b013110030080164dcec04d1300d19006a273b01300c013f54263b01300c01001d263b01300d440040063b01300c0039942604c03008013f8008f9c1300d3546401000e3704ea100c020040038dc1300d35a7401000e3704c034d4020040064dc1300d3500400035427
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 567) (nx := stop_x_5) (rdH 398 9 10 334 548 0 0x103b09300b01d805824c00601601d81ac0360d60008040207612600300b00ec0d601b0002c24c03b00b207650601603b207f7005941800ec00607b86bbf3de4e01260161260165424c02c076016012603b00306b00d8016800c02c0f70cf7e3800b035800c0f70c77df802c012603b00b009301d801835806c002c24c02d13f85fbedc857600586180580d95d8000583ce26e1264a712f02b03b0058000ec24c0ec02c0ec00306b00d800581d805929c49c0ac0ec016076016000ec94c00c00b007659711f85bbebc00160032cb88781580ec02c0ec00b2cb503b00b003b09303b00b03b000c1ac036005835805a0d6f7741ed0f30cb0f37d3a91d02b424c06d) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1 ++ stop_d_6_2 ++ stop_d_6_3 ++ stop_d_6_4 ++ stop_d_6_5 ++ stop_d_6_6 ++ stop_d_6_7 ++ stop_d_6_8 ++ stop_d_6_9 ++ stop_d_6_10 ++ stop_d_6_11 ++ stop_d_6_12 ++ stop_d_6_13 ++ stop_d_6_14 ++ stop_d_6_15 ++ stop_d_6_16 ++ stop_d_6_17 ++ stop_d_6_18 ++ stop_d_6_19 ++ stop_d_6_20 ++ stop_d_6_21 ++ stop_d_6_22 ++ stop_d_6_23)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5) stop_l_6_6) stop_l_6_7) stop_l_6_8) stop_l_6_9) stop_l_6_10) stop_l_6_11) stop_l_6_12) stop_l_6_13) stop_l_6_14) stop_l_6_15) stop_l_6_16) stop_l_6_17) stop_l_6_18) stop_l_6_19) stop_l_6_20) stop_l_6_21) stop_l_6_22) stop_l_6_23)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1126 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := rdLv WT 10 48 0xec04ce9464010018ec04d133a402004001b60133a402004001b50b704ce93a002004001b5cec04ce93a002004001b60ec04ce9008010006d3ea0ec04ce9008010006d0da0ec04ce9008900046d73b0133a4020040045dcec04ce9008010006d45e0ec04ce900801001e17778ec04ce900801001cec04ce9008010010473b0133a4020040010dcec04ce9008010006d10e0ec04ce9008010008173b0133a401001dc63b0133a50100400604ce800c02004001b5cec04ce800c02004001b60ec04ce94d402004001b60ec04ce9008010006d1660ec04ce900c020040045e0ec04ce900c02004004120ec04ce9008010004273b0133a402004001b44283b01300c0200400a8c4383b0133a40200400a8dcec04c03008010006d52a0ec04c03008011b45573b01300c020006d45c9183b013008001b442245cec04c03008001b4913ea0ec04c0300801001172460ec04c020040010891704c0300801520001b5cec04c0300801520001b60ec04c03008011b44311a0ec4981300c020046d11a0ec04ce9008011b44673b01300c020046d1f84683b07004c03008011b44683b01300c021b491119cec04c03008010004311a0ec04ce9008010004673b0030085e004001b5cec04c030085e004001b60ec35c03008010006d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1267 0 0 0x31b0000000362b60162b60162b604b00b0480006d00b031b00000dc59805a85ce127843e5c60e7900b0e3063c16f08401b09b00d9758b8cbace4c74600d86cc803609b45b2eb01b22d84da2d84d97580d916ca8421001b806cbac5c65d607380cf42874237006c366400d806e8b603602601608f80d80580da16f850e123846e1c60d6043c02c06c6cd15b00581aca2b606b15b04b00d805a2cc009b03be0160d61005806ca2da2802d24e6826c0168b8c1cf45b00d83580d804c06c02c0d600b00d940161c6a04da000b09b280585c62805806c02c3660260800b2e3109b406c043c80009b01b00b01b002c26d45b400b080980168b60168b8c02ce4ce8c02c0360161b30130005905d62802d55009d4136802cbac0360d603601301b00b035802c0365005815ea0139718bac0460160404c00b41360165d6016975805806c02c366026000b04b09b04b4000360d60160d60160d60160d60160000000000d8d980006d54003660260c60260c60260c60260c60260360260c62b60162b60162b60162b601636601b00b00d80d980580d80580d80580d80580d805800d80980580d809800597580da2d8a8481006c1cc0361d62e30eb1d1a19607380cf000361b3200d81cd16c0360260060d60361260368658e8c32c1ac00c1ac1c601b1b309301b01300b406c02c06d3a303dc0d6402c06c6cc06c56c1ac06c6cc06d2eb01b0930cb41ac06c00c0d601b06b0930cb45b539306b00d80580d8d980d8e4c0368718175800d601603603580401b06b00d9d1826c1ad2eb06b0b8c0d600b00006c746920360d6975a076186043971806c0059d1826c02cbac5c601680d805806c02c36602602802c1acbac1ac30c02c076404c00b0e320160d60002c26602600b006b01b005a44612620260016829806c016b6602600b00d600b133093035a00619609326306b00306b002c406c002c0d601b013c38c02c393014c1b601606b00b0c1809800b006b00d801802c003101b002c00ec02d01b00b000d80180583ec06c02c0030930018016001a19600307180d80187d835800c02d009e36c0760163d60765009b20160d60002d166026016000d81d87d806c02c0070fb003000581ac000583ec04c002c0ec1ac2ec07618603b01b06b003600b00d80580d8058006c026c02c01735300b0b8c016001b00b0d98098002d0049835802c266026000e016009300b041ac02c06b00b09980980580ec801606b03b44cc02c2ec0760160d66a6076186003b00580ec01613300ec012601601d80581ac02c5c60d60160d603b00b099809805807606b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := rdLv WT 10 48 0xec04c02004001087e73b0130080100042251cec1c013008010004273b0130080100093109cec04c01000422498ec04d19004001098ec04c02004001b4424520ec04d13008010006d10a0ec04c02004001b4425820ec04c02004001b4421fa0ec1c013008010006d10a0ec04c02240001b44273b0130080100117109cec04c02004001b51710a0ec04c02004004104273b0130080100043109cec04c02004001b44310a0ec04c02004001096573b12604c0200400109cec49813008010006d10a0ec04c02004002044273b01300400109dc63b013404010004263b002004001046d109cec04c02004001046d10a0ec40802004001b44273b10204c02004001b44283b013008010006d1082883b02004c02004001b44283b01311002004001b44283b01300c020040010c4283b01300c02004002044283b00300801000411b5cec04c0300801000411b60ec40803008010006d73b01300c020040045d5783b013008010004255dcec04d5600c02004001b60ec04c03009e60006d73b0133a402004003e9cec04ce900801002a577d4ec04ce900801001cec04ce9008016000073b0133a4010000d63b0133a4090040063b0133a40200400a91cec04ce9008010015573b0133a401000926
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1510 116 0 0x102c0160362561b600368160a61c639301b005835804c1ac02c0d600d835902c1ac0161b600160db0e31c980580d80581ac02c306026000580db06b01b39301b0f4c01306b013035805835801603625601b036c01b006d80160db002c38c72601603601606b00b0c18098000b3b305300b02983583fb001ac02c06c02c06c02c06c02c06c02c000000000358c1801ac1e18060c029835805835805835805835805a3060d6030601603601603601603601603601606b013017c00b8cb00b000000c180d8059171c0a62a3971831809805835900b250e339316fc56f0e320162a78a5e5c6406c4ac06c2ac06d00580d895901b500580d89580dad9809801005806b00d9d18718a2802d06d871835804c1ac02c0d600b00d800e306b5005a9c9a2d8002c38c02d06d80581ac02c3060260016009bc1c6a2802d438c7261c600b06b00983580581ac01601b06b13bc47f01b088e0d6a00b51758002c1b6871805872606d80581ac02c3060260016065c0db3930db0e30db401306b013035805835801640029806d814d02bc0160a69718002c38c72602bc02c0d6016183013000589ce23b9718bac14c2ac14d001ac02c06c02c06c02c06c02c06c02c0000000000358c1800d6aa0260c60260c60260c60260c60d60160d60160d60160d60163060d603060162560162560162560162560160d60c18098005800000c1901203780d61c63930e301ac306401bc0d6836c4e711bc06b816e0d6a836d06b18301b06d80588de5d6746a2828835a0a60358718e4c38d06d88ee035860c1ad014c0d674611bc06b2e32eb1d1a02606b00b053115c888e016036016836d06b1834b8c06d0db10bc06c60c0ec06c02c06c36c02ce8d01303580580da016a01b00b0db109c06c60c3ff01b3a3406d06b01b18306b01b06b00d83585d81d80d81d80d941ac03606b1830bb03b2e34041ad02300d61ff8718e4c38c00d7016e01ac3060d6804606b0bb06d85daa0161760db0bb06b2eb06b0c301b03b02eb06b001d81ac0ec06b0201d83580ec38c1e61c600ec06b1718359758358076183201d81ad45b093263393001606b0e31c98bac1b601606b00b0c1809800b00a706b00da00b09300b003071806c6cc06c00c02c10130005806c00b006c005837b09b006b0058358ad802cdec5c637b00d800d601601b00b1b5804d80058358059b58b8c6d601b00b00d80586cc04c025f005806c002cb8c0d619980d83580d86660013601633303580d80580d80160d62b630b0009b17180584d806c02c0360161b301300005838b0000d835805835805835805835805800000000006c6cc0400d8343000d980983180983180983180983180980d809831835805835805835805835805835806c02c00d80580d80580d80580d805800d80980580d8098005801b001603600580d805801b4d6c02c2e3005a036016000d80586cc04c0005801b000580d80e3c04c01600d97d8b8c02c00360161b3013000160e0c000360d60160d60160d60160d6016000000001001b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := rdLv WT 10 48 0x3b01300c02004001f1cec04c03008010027e73b003008010006d10d1483b11300c02004001b44383b01300c02240011b44383b01300c020040010de18778ec04c03008010004383b01300c0100043771cec04c03404010004373b01300c02004004346d83b01300c02004001b50c83b01300c020040045d6583b0030080100043595cf204c03008010006d73b0f204c03008010006d83b0137cc02004001b5cec04d29008010006d73b01300c021e0001b5cec04c0300801a986d73b16404c03008010006d83b12644c03008010006d83b12604c03008010011783b12604c03008010010483b01300c02004002063e83b02000c0200400205df53b01300c02004002060ec04c0300801000811660ec04c03004002040d73b01300c0900400205cec1c003008010008173b01300c0100081249cec04c03464010008173b01300c0200400425cec04c03008010003a73b003008010006d2042883b02000c02004001b4818778ec04c03008010008183b12600c0200400205cec04c0300400205dc73b01300d0100400205cec04c03008010006d4260ec04c02004001b45c73b01349402004001b5cec04c03008011b43a73b013008010004225dcec04c020042d0004273b013004001080d63b01302401000426
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1284 208 0 0x1d80580d8018005800c32c00601601d805800d80180583ec04c0001607600b099809805812600300b01d801805806b01b00300b07d809805800d60768b8e5d6219c0ec00b287590de01616fc21f0bb0c300b03b8db077d0bb25d60761863db81d85da0760030bb213c00c0ec2ec005865800c2ec0160d601b06b0000ec30c01d809801809801a18606300580ec18600b01d908e0930c3005835806c1ac18c0260360160d607600b00d805a80d809801824c06c87183ae19681d80181d9438c1cf0bb0c30f3432c24c38c7f70932631c5c0058b8c07640b87580002c383a2eb00ec02c0404c00b01d86583cc02d03b00b00ec0162bb86d80585c600b01d805876c04c001607686583cc02c24c02c00c1d60761c65c60763b60d601d802c201d83580ec38c1e601601d80581ac0160360d60160d603b00b0c1809805807606b00d80582026005806d07980580760160d6036016000d80586cc04c001604607603600601602026000b01d800580ec06c0059758076000b0998098002c03b00585c600580ec1ac00ed0cb0f30bb079838cb8c0ec76c0ed1f5c3cc2ec0162b797181d8ed849865a84981d80185da076a00b0db2e303b1db0030e306b01b0031830bb03b00b200603b07580f3e0461e1c01d838c0ec80c0d6040601d901a00b06b33300313341ac06c1ac4cc2ec0ecd8c2ec03b001619600300b03b00b0358058036000b01d8058407680581d861a02600163ab824c18601606b00b0d980d80583581d809800581181d802c0ec0ece026074f00b40ec0002c2ec0ec01619600300b03b00b03580580360005840261860762026016081d802c0ec04c00b1d1c0060160760163060d601600d8809800585d81c60160cb402c1d6865a05d81d80185d835806c1ac00c0260060160d600600b00180581181d802c0ec02c0ec000b0cb00180583581d80581d80180581ac0360d60360060160fb01300016442f0230bb0c30d6e07617683595084e04607637f83586af03b401672635f80192d81181d805810130373805a0760001617607600b0cb00180581d80581ac02c01b0002c004c76c0261868098001636f824c1860163060d60161b301b00581d80981402c1d6871833e196805849801901300b0404c002c38c7260161760db00b035805860c04c0058006b01b00b035801b00b0404c00b00d875900b0bb17180583580d805800360161b301300b00d85404c00b0eb00b0bb000016133013000583580d802c06b0000b035a1c60161c9802c035805860c04c000580d6031802c1ac00b0e31c9805806b00b0c180980000b003597180581ac1f5800d601603601603601603601603601601ad6cc0000000005001ac1dd800000d62560ab00b12b00b12b00b4000000006b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := rdLv WT 10 48 0xec04c0300801001172520ec1c01300c020040045e0ec04c03008010011704a0ec04c4400c020040045e0ec04c030040045c9273b01300d190040045dc1344c03008010006d45e0ec04c03008900006d45e0ec04c030040045ddc73b01300d010040045dcec04c03008010006d45a01300d35008010010473b02004c030080100104804c0300801001043e9cec04c03004004100d73b01300c0900400411cec1c01300c02004004120ec04c4400c02004004120ec04c03004004109273b01300d1900400411cec04c02004004112b73b01359c0200400411cec04c0300400412a873b01300ea700400411cec04c03008004112a704c034d402004001b504804c03008010010445dcec04c0300400411dc73b01300d0100400411cec04c03008010006d4560ec04c02004001b52b73b01359c02004001b5cec04c03008001b52a73b0030080100043451cec04c0300801000438fa0ec04c030080100043a961f53b01300c020040010e0ec00c020040010c9773b01300c020040010c5983b01300c02004040004383b01300c0100043035cec04c03024010004373b01300c020040010ea483b0030080100043251cec04c03008010007110e0ec04c030040010c9273b01300d190040010dcec04c03008010010d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1132 275 0 0x142e19609326309303b4126196941e1260030cb20303b281c02c24c98c24c06ce4c1261964ff835800c1ac06c0d6126196000b0bb01d85d835806c1ac000499318498098018098019131802d263093131849805849805aa824c06726300586180ec30c1ac0360d64c600306b00b06b00184c600609300b50eb1f5c02c1c617386593be0161264468498658002c2ec0761760d601b06b000049931849809801809801931a063005911849898c0161264c600b0c301d861835806c1ac18c02603601606b005806c02d43e38bee15785d86183580d81d824c0eb0100e61c64cb81964c3875832c0360cb00d80cb0730cb024c1d60260c6806c0e306b00d8d9800b0eb0002c24c1c604980d805824c32c02c00600584980585d80ec02c0d601600d805835800c24c0630098805903181cc01602600b04980586180ec02c0d60161b301b1013012ee802c36c06c00c3ec24c32d25bd04c1ac06c00c3ec24c32c09300b0bb01d80581ac02c01b0002c2013263402600b404c00b0499202600b13180586180ec02c60c1ac02c01b005849809800016075836c02c0d6016183013000b00e301b038c32c001601d60160d61c601601b00b0d98098002c24c32c09300b0bb01d80581ac02c01b0000587d804c38c32c001601d60163061c60161b30e300580d809800580186580060005800301b00b0035438c0f721964a380d921e09300161d60002c1c619600930cb024c02c2ec07601606b00b006c000b001325b098d005809800b13180586180ec02c60c1ac02c36603600b093013000b50eb402c2e7844e17618601603b2026016080980058658e4c1d60db00b035805860c04c0058006b01b00b035801b00b0404c00b00d865826c1d62e300b06b01b00b0006c02c366026000b2200180005800c06c0000c036016006237c076003171800c2ec03b002c1d60764261c600617607617600682ec07618607600680ec2ec82c0ec006176457801800b171800ed0eb0000b20300b06b01b0bb03b01b03b01b06b03b0c3021c0ec1ac5c603b0bb00ec02c01d865800c2ec0160d601b06b00003b0c30801d801a18606300580ec01603b229c12618600b06b00d83583181ac06c02c0d600b00d83585d92eb03b0c30bb2001601b001875800583bf90180ec30c1ac0360d6076176002c32c00617600b06b00d8358004003b0c3007600b4801d805979803b8db227c00618600b06b00d8358007600626601618601d80585d838c4865a05d81d801805835806c1ac06c1960fb065800c0d601612600300b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := rdLv WT 10 48 0x3b0132b402004001b5cec04c03008370046d73b02004c02004001b45983b01300c020b4001b45983b00300880004001b5cec04c0300880004001b60ec37c03008010006d704d0000c02004001b5cec04c0300801002ab73b01300c02004001b6ab83b01300c02004001b43383b01300c02014011b5c1300d3500801001551b60ec04c03008010006d4720ec04c0300aaa0006d73b11300c02004001b47e83b01300c02005700006d83b01300c025bc01001cec04c030096f004001b60ec5b81300c02004001b60ec04c03008770006d73b16d04c03008010006d83b07044c03008010006d83b01300c02004005b1cec04c03008010006d5b20ec00c02006050006d73b20400c02004001b5cec04c0300a030040073b01300c0280c010006d83b0135ac03008010006d83b01300c02aa4001b5c1356403008010006d73b01356403008010006d83b01311135008010006d83b01311002004001b45983b01300c02005e263b01300c020046d789cec04c03008007898ec04c03008001b5e273b01300c0200400789c1344c03008010011773b02004c030080100117804c03008016000045dcec04c03008010011725e0ec04c0300801001172560ec04c030040045c0d73b01300c090040045dc1300c0200400555177
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1328 327 0 0x36016801b0058406c00b00d875828c02c2ec5c601680d805800360161b301b0002c26602600581ac3ac02c0ec000160368b5a0db1e7c06c60cb4f006c4ccb8c06c0ec5a7a00d604cc08c009301ac5c6041c035813305d836c2ec04606b402d1330bb06d85d83597183586180d81d80d8003b01ac01d84cc03b0024c01d80d62e306b2eb06b00ec099807603580d81260d60360126006c26600d835806c3ac5c61d6024c06b0003604cc01b01ac06c035803613300d8024c2ec076176005806b00001b13306b00d899835805806d40160d65c60d618601603b00584cc04c02c00d61c601607601606b000b0358480d921e1c603619680d8cd849865801a1d600600b40b2fb0030c300b200603600006000581ac00c02d0eb003005a0581580186180595ee01b013001a0361960061c60360061f619600300b03b432c00619600ec1ac0ec00f006c1ac00c02600600b006c3ec0006c00c1ac00c02c006016036801631b806c3ec03b432c3cc24c02c24c1d60761c65c60763b603600600b000ec00580ec0d6006865801865800c1c60360061f64a2f0032b3c0167a60560063b6076802c01b0fb001b001865800c32c01600760000036802c62700d87d80181ac0360358403600606b0030e300187180d60006c07d8007606b01b06b00760d601b01ac03b100d80181ac00c38c0061c600ec06b0003603ec00303580d835865800c32c01d802c00d801ac0360358007600006d035806c3ec01b200b09300b093071806c6cc06c00c0001600d801601b03580d87d800c01b0fb0033a30806c00c1cc00761960030cb393087e0006c07d800607301b013000ce8c06d0cb001865835800c1c60360061f6126801805a0064cb81ad00318301b15b06b01b18301b0126001ac0000000024c02d01d805803582660004980590fe03b00b03580582ef01b00b01ac02c2660c60016133013002c001d80000000001b10018058076016003607d809800164f3800c02c03b00b187c06c02c00360060160fb0130016036006001600d600300b00ec02c006c00c02c1f6009300b01b00b01b00b003580584cc06c0001612600300b00ec02c006c00c02c1f6026000b000600126071805832ca470eb28bc02c289c32c07619601603b06586d86581260e326309340361964060760360d604980001606b00b024c02c1ac06c0cb04993186581da01b09326306b01b06b0030930cb00300b003002c24c88c01617603b0bb06b00d83580d80586580002808024c016849802c30c0761860d601b06b00024c002c3ac0005838c32c006005801824c02c0360cb) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := rdLv WT 10 48 0xec04c0300801ad06d73b01300c02005e91b5cec04c0300801002b373b01300c02004004c5cec04c0300801001311b60ec04c03008010020b73b12304c0300801001cec48c1300c02004001b601344c034d402004001b60ec04c03008010006d5e20ec04c03008001b60f73b0133dc03008001b5cec04c03008011b60d73b013ac803008011b5cec04c0300801002b173b0134b00300801001cec04d2c00c02004001b60ec44c03008010006d0a20ec04d7500c02004001b60ec04c0300801002b073b01300c02004004a1cec04c0300801001281b60ec04c03008010020973b01300c0200400821cec04c0300801002081b614604c03008010006d73b14604c03008010006d83b02044c03008010006d83b02004d35008010006d83b01300c020006d22dcec04c030083f0006d73b01300c020046d3e5cec04c0300801abc6d73b01300c02004004b9cec04c03008010006d4ba0ec04c0300801002ae704d1300c02004001b4fa83b01300c02005740006d83b01300c02005e30006d84ec1300c02004001b5cec4ec1300c02004001b60ec04c0300801ab46d73b01300c0200400ab1cec04c03008010006dab20ec00c020042d0006d0a20ec08003008010b4001b60ec04c03008010006d4ea0ec04c02004001b4357
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1276 368 0 0x1758076000b09980760d603b0cb005807600b0b8c00b01d83580ec01600d87d806c26601b003035801832c076337800d87d803697581d8002c32c00601607601601d802c0d601600d80583580d80180583ec04c0016101d85d800c32c0760060160d601b06b00ec1f640007680d80980181ac33397581da1a8e66b8798000b01d805800c02c0ec12601603b00b00303580580360160d60360060160fb013000581d800c0760060761260360d60360d602600602606b00306b00b500306b00300b550bb193c3775315c06cd2750eb0db432c36cb8c6878658d1a86d85d83597183586183580585d86d8418c02c0eb00b06b000b03580d803580180d6006035849a035989e03601265978018151e0d604cc1264e389670759008f81ac4cc0d6809801607580583580002c26602600b0035802c00d89980d81ac00d80d60060cb01d803580361f6003001603600301b0bb01d80581ac02c01b00b00301b00300b07d809800b0359d1a03600674600601b04dc2ec07617609b187e06b00301b043c01ac00c3ed000359d1963e029fc1ad006c04c00c83593a3253c043c1ad02b438ce4d07181585d86183585d997e0360260160d60360160369c9832c02d06d806c6cc005865800c02c1ac0760358058006c00c02c1f60260016206d977e400d865800c32c0db03b06b06d835836c000006d06b00b0e6e1b620360d6076016101300b035865800c02c03b00b03580580360160d60360060160fb01300b00ec0d65d60d607600d6203b035865800c32c0ec03601606b006cbac1ac0000ed00b06b2eb20d60761080360f601b0cb079865803b39308be0006c366401b03d80da1960f306583cc1c601b1b3093315c0ecc2f438c60b83cc1c60560763b6126a036613a1e61d6607836c3ac1ad01b18301b099803b06b001b133003580d806b00306b00d805806c00c016101b002c01d805806c00b006c00581da03681d976e5b3801b0fb007639788ae00361f6006c4cc00d8358018359006c00584cc01b06b007601600d801601b06b003b406d00ecba72d7c400d865800c32c38f801d801b035888e0061f6400081d8e3e22380d903b009801b06b01b001619600300b00ec02c0d6016001b00300b07d8098002d14b0eb37b00b0719bd8498a5805a45a0d60362661766f60d66f60d61860060766f601600601600626600b06b0bfc00c4cc0d65d601d802c081d801603b0cb07980591de07601601d802c69f0db00b0b8c01603b00b0ed81d8002c0ed0cb049832c02c00c1d60761c65c60763b600584cc04c02c1ac03b00b006c000b00d607613301d8024c01d806b00003b13306b2eb03b13306b01d811a35b83581183586181d85d83585da2660d60760d6a357a0760d60460763b603b500b0759bd8719bd849941802c32c00c8083180058718e4c02c2ec1b601606b00b0c1831800b000d603601606b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := rdLv WT 10 48 0xec04c03466bc0040073b07004c0300801002bb83b00300aba0040063b0030085e004006d5cec00c02178010021273b21600c0217801001cec00c5e004000358ec00c09178010018ec00c02178010016073b0030085e00400555cec00c02178010001273b04400c0217801001cec00c5e004002498ec00d19178010018ec00c02178010003a73b0030085e00400245cec00c02178010011473b02000c0217801001cec04c03008010021273b0030085e0040025dcec04c03178010000d73b01300c0917801001cec00c02178010009473b07000c0217801001cec04c03178010009273b01300d1917801001cec00c02178002444673b00317ab90040063b00351c5e0040063b0030085e004001f84683b07000c02178010004683b01300c5eae401001cec04c0351c5e0040073b0d700c010000d63b0d700c090040063b0d700c0200400555cec35c03004002498ec35c03464010018ec35c03ae4010018ec35c0351c010018ec35c030085e0040073b0030085e0040063b01300c0200400ae1cec04c03466b70040073b01300c0935401001cec04c0300801002b673b01300c02750001b5cec04c0300ab50006d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 2192 440 0 0x6b099812603b0c306b00d8358133024c099800c06c00b049801805801805824d20303b0030fb000012601ac00000024c02c01ac1330358406016006b01d606b004606b049835804c07585d80d600b01d803ace57024ce1f0eb37bc1760d602306b024c2660261d604980581ac01603b075824c08c24d0eb0230eb06b0bb06b133023000d690180d6176000358000460024c0003580ec009300b00d6076016076016000f800000a0000049806b000000498058201ac02c30c02c44c02c0093003b0eb03b00b004606b00980eb03b0024c3ac0260016093002c1d60760160d602301ac02c26602601d6016009301ac002c3ac12601607601606b00b09980980582ec805801ac0ec126076126875808c1ac016080ec2ec1ac08c0006b00b06b00ec0049806b000024c02c03581d80581d8058000001ac4cc1ac04609306b0099808c04c1ad049861835808c030c1ac02c1ac02c06b00b79b004cc02c0ec02c1ac02c0ec02c0ec02c0ec02c0ec06b01d80581d8058099805808c0161d600585d8005875824c02c1ac04603580584cc04c02c07600016076049835802c26607600b03b0016849805812600b003580584cc04c02c176400b035800c5c609301d800c24c0ec1ac04606b01d84cc07604980581ac007609303b09343ac0ec3ac1ac0ec1ac4cc0ec00d60e30000d60003b04980e30498759bde1266f382ec012606b00d83581260fb065801805835801802c00601606b007600b0001d909300b024c016006b00b09980980581ac000b012601ac049800d603b01ac02c00000ec001ac2076012601ac0049800000d60c300b11300b01d80d80580d805806c005800c3ac1260160d602301ac02c2660260160d640600b035803b04987581180ec1ac04c1ac04c1ad20300583580583580581d889802c1d6007601617603b001c049806b0126000d6016001d8058018058018058001ac03b09303b06180ec1ac0076800c30c06b00d835803b06b01d805bcd81d83580003b00300b00300b099800b03580016076100b0009300d60000000012601601ac0ec02c0ec02c1ac13300000049800006b79b000024c02c01ac133035861805889805803580580ec30c81d805801e076226076003809300d6024c000000358000ec049806b001260000d6016f360035830c02c44c02c07603601603601606b0076001ac049801d8035800001d800006b0103b0024c00358000000024c02c03b00b00d607601ac002c0e603b0016076126000760160d62e306b01d80584cc04c02c00930076000001ac001d80000006b0003b033049835800001d81ac02c1ac02c03b00b01ac02de4c0ec1ac000001d804cc00ec00000000035800000ec00126000000001ade4c0009300b00ec02c00d601607600024c0358009300006b00b03b01ac00000ec000012601ac00000024c02c01ac13300ec02c0ec002c0f6056076002c0007600306b00d83580d80180583ec04c0001601b001d801805806c00c02c24c00601b000c0930030002c0030002c0360126016006b00ec00d603b00000b06b00ec0005812600300b0001ac06c00c02c1f60260000b2eb03b01b0030058103b001600619600b01d802c2e3002c076036002c07603603580ec26603b003009301d8358b8c1acbac0ec4cc07606b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := rdLv WT 10 48 0xec04c0300801884008fa0ec04c030080188400a961f53b01300c02006210020ec04c0300801884001660ec04c0300801012210020ec04c030240188400704c0300801af40063b01300c02006bd001cec04c03009d40004673b01300c020040087dcec8641300c020040073b11300c02004001182883b0135d403008010004683b01300c0200400875d4604c03008010004673b14604c03008010004683b02044c03008010004683b01300c020fc00119cec04c0300a1c0040074ec1300c0200400119cec04cad008010004673b01300c02004004704683b01300c020012a119cec44c03008010007e11a0ec04c03008015c00011a0ec04c03008010016c11a0ec5b81300c020040011a0ec04c03008780004673b16d04c03008010004683b07044c03008010004683b07004c03008015544683b01300c025bc010004683b07000c0200493119cec04d6b00c020040011a0ec04c03009e600046704d5900c0200400119cec04d5900c020040011a0ec04c4400c020055511a01300c02005482444673b01300c02005e2245cec04c030080078846704c030080152000119cec0801300c02af00100201300c02af0010015573b01300c02af0010009483b07004c0300abc0040083b01300c02af0010001283b0131100300abc004008
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1061 461 0 0x187185d81d85d80ec00c0ec30c2ec0760060761760760030bb10580d83580d85d81d85d80ec17603b0c303b0bb03b06b401b031802c03b049861802c1ac0360d607606b06300b035805800000076016003607d800ec00d800186580180580000000ec06c00600cb00180580187d800ec0360060d600060d60060160000335303b01b0030002c00612600b00ec02c5c600160931a981d824c01d800093035806c1ac03b07d809a0060160d600600b00180580004981ec06c1ac06c1acea70f300012600601600601673b879849a05642ec30c1ac2ece9706b01300b06b01b0cb3930eb0db0cb20d60363661b6801ac00d865800c32c006b000001b01ec006c0f61960f30cb381c0ec1ec00ec001b0d981ec00d83d80d86583cc1960f307581d80d8d984983d8e8f03b0e30f303b1db00b00d8018000b00ec02c036000b03b406c06b0cb0018658000d60061f64000d60006c00c02c00c02c0d60f601d8000161960f300b37fc0ec02c03b00586d8b8c02c0760161db03b0005806c02c1ac00d802c006c028c02c80c2ec02c2e30058006c02c366036000b0030930bb03b0030c300306b400c0e6000c06c00030000b0030930bb400c30cacf00306b01300186580187581d80187d865800c1ac06c0d66eb81d80d87d80760160cb07983ac0763b60460760360060000b00ec000b0030cb0030cb00183ac0ec00c3ec00c02caf72030f30031db00300b0eb0fb00306b01b00b06b003c0ec06c3ec006c00c01603b00b01b0002c06c0160fb013001603b00580d8659c98759718658359d1838c0363660360060001601b000580d87d800c06c073003600607338bc0ec1cc00ec32c006196000d83ec0e6006c1cc1ac04c0030cb00183ac0ec32c0060d60061f61260e60061f600600b01d806c005849800b07d80d839bc002c1f603600b084980581260076016006b00b09980d800b06b003600600b0049800c02cddf03b00b00ec01600360060160fb013001600d801802c00300b006c00b003024c70b81d805807600b001b00300b07d80d8058006196003005824c32c1ac4cc12601b038c24c32c006000b0030498018358016006049800c012626619609303b0930cb09300186581d901865824c4cc32c1260361261960d61260030cb06b01b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := rdLv WT 10 48 0xec04c0200400b118ec04c0302401002c373b01300c0200400b09cec8a01300c0200400704d1300d35008010009183b01300c02004002457883b01300c0200491835cec04e2900c0200400704d1300c0200400244fa83b01300c02005740009183b01300c02004008889183b01300c02004002453a83b01300801000910d5cec04c03008012443a73b0030088000400245cec04c0300880004002460ec04c0300801000910ce0ec04c030080124455704c030680200548001c1300c020054800036704c03008010b548001c1300c020054800059704c030080101148001c1300c015200003581300c090054800181300c020054800226704c030080152224001c1300c0200548002c1704c0300801522c0001c1300c02005480012a704c030080152000411c1300c015200024981300d190054800181344c030080152000704c034d40200548001c1300c0200548000fa704c030080160148001cec04c03005480000d73b01300c0900548001c1300c02005480015573b01300c0152000249cec04c034640152000704c0300548afc00604c03af80152000604c030080152000244fa83b01300c01522bf001cec04c03af80152000704c0300801520006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1846 472 0 0x3b035800c02c03b00b01b03ec00000000000d9a1861806b0058006ceec1260360000d6006c02c1ac002c32c00601601ac006c00c02c1f60260002c07601b000799f0e0360d60360d60560760260060260067b387983580583580590007605603691eee1963468759c985d86d835861800c2ec36c00b3b7c32c0160eb00b06b000160fb01b00b00d67c68003617603b0bb01ac000d80187da0006b0000360162961968498a581da2583580d89987584985d9bd83586185d8019bd801899800cec709306b13306b21960932830030cb4083180059e7e1c60161c9802c2ec1b601606b00b0c1831800b000d604607600b3cdc3ac01d8000b07d81d800583581180d613301183580467978498118049800d613301182ec1b61760d6008c02c4cc3ac24c2ec1b61760d61861760db21d67261761b60d61860061761b60059e4e1c60ebf00b06b000583ec06c02c03580d81d80360000e6006196006196001d804980ec0161c601b093001d865800c24c02c0060eb00ec02c07600581d805a1c601600d802c06c00c02c1f607601601d80186580180802c06c00b0e300d8049871800da1d612601d824c016001b0cb001849805800c01601b002c3ac0760160360160360060160fb01b00b006c00c32c00c100b00d8016001d805803601600ec00d80184980180580000000360061f6000360075f600360760360e612603b06309300d83184980ec02c24c0360160f1f01d9e1e0e601b073063049831805824c02c06c02c06c02c003601601b000b01b00b01b00b2076000c1d600188718018036000300b049800061c603b400c0760e3065905801838c03619601d801805824c02c007600601600601601cc00c38c06c001871800343ac00c03b00180d8001805824c00060e301b039875865801806c00c1cc1d603b0cb00180360fb065801805824c02c001b0edf0cb006c00c00b039805800061d603b0030e300d80180d800c1f6006005800c000b0e30cb002c00c0161d603b21c601600d802c06c00c02c1f60c6016001812600b000ec02c01b00b0076006c00c24c00c02c00000020000000ec02c01b00b48000ec0006c00627600601603b00000d8015c02c00cacc036001807180d865807609300b09300b03b3b5c00c000761b61960930007607580ec32c00600d80187d800398758658018001b003039865800c8658000d824c3ac32c02c00c09313b09307580ec1c601b01260018016003012603b00b09300d80580d80180583ec18c02c00303580181ac006024c00c00b003093000b0076006c24c006016003b00d8018358018358018058000c000930000ebec03b09303b406c24c06c1cc009300b001802c30c0761860d601b06b06303583180581ac02c06c02c06c02c00c09301b002c03600300b00030076006016003600307d8018002c001803b003612600300b001d806c00c1ac00c1ac00c02c00180024c00076006c00189d800c02d00309300076006c000c1ac00c02c00cacc00c00ec0360023800c0001d805803601600ec00d80184980180580006c1f600000003600657d80000076016003607d800ec00d800189d80180580001b003000b0006276126276126803b003612600300b001d806c00c1ac00126000001abec0076006c00189d800c02c126003b003600060d6006016000000076016003607d800ec00d800184980180580001b003000b0) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := rdLv WT 10 48 0xec04c0300801b2c0073b01300c0179800b29cec04c038d4017980073b01300c0179800249cec04c034640179800704d5900c01002c8604ec75640300400604d5900c02004008c5c13564030080100107704ec95640300801001c13564030080161000704d5900c010000d604d5900c0900400604d5900c0100092604d5900d190040063b0135640300400b21cec04ec7564030040073b01300c020040041dcec04d5900c010000d73b0135640302401001cec04d5900c010009273b0135640346401001cec04cf7110020040073b0131100200400835c135640300801000fa73b01300c020057c001cec04c4400c020054173b013110030080100141804d5900c0200580001c1311135008016000073b0131100300801001b983b01300c00b180d63b00300ac50040063b01300c720000d63b01300c011c800035cec04c03024011c80073b01300c02004005f9cec04c03008011c8005fa0ec04c03008016100073b01300c011c8002c1cec04c038ac011c80073b01300c011c800249cec04c03464011c80073b013008011c800165cec04c44008010017d704d5900c0200400555c13111350080100155704c4400c0200400554fa8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 2042 499 0 0xb0cb00b0bb01d805835806c1ac06c00c02c1f60260002c00c1ac03619600300b0bb01d80580360000587d8058400d802d12d805861876c02c1ac03601601b00002c03619600300b0bb01d805803600100b006c02c00d00b00406c00b400601618603b00b0406c02c000d80580d805803603c700b00d8002c01d8001b00761960030cb0036000000760061f6004003600181d80186580181d801865801b03b01b0e301b00186580d800c1d603b0eb40fb003065800c1c601b0e30000007d875819600600e61260cb439d0eb0cb00ec038c0361960360cb07d832c00641dd0570cb00d8018073000c1cc221e000c3ac076001871806c00c06c0060fb001832c0006076006199800c06c0061c60060360030fb0003065800603980000c38c065800c1cc32d1070eb01d81967261c619600d832c06c1960fb065800c19686f901f0030cb00760006c01d865800c32c0000000200360061f60201b001834301b03b01b07301b07301b0730203ec01a19201cc0360000007d803b0003600ec32c006196006c000002004000ec000d803b00321b4000076800d00369000000153e0001d800d800c1960030cb06b00183180000c0fb003100ec006196000181d801861801b001865809800c196003065801865800c32c00006073003000b000603600030bb01d801835806c00c06c0060fb003002c000c000760036003065800c32c1ac006016000001b1000c3ec2003068601b0c301d86180d83980d83980583580d83580fb06b400c18c1ac00c1ac18c1cca4c1cd04706b00b06b00b00180fb06b09301b00b0000760036003065800c32c1ac00601600001b00192d801840001d8001b000309300300d8423c00681f835800c02d200000654b8ccc0d601b00ccc103709b06b19981ac66604d9f6e00b01ac56c1aca8f001802c00300b003000b001835801800161d60658018039849832d0eb01d832c02c036038c036032c00641dd0570cb001832c37b001ac32c06c00cdec00c02d0bb01d85d81ac01b37b000d63a33e7c81ac00c3a3483ace8c1ac02c00040d6849a01640d60360061f60d6065835800c1ac32d0eb01d832c1ac0360659c9871865806c1960360cb07d832c0060cb480f8018658616040358c2c24cc2c24c6160d600d84d835a00301ad405c997093540ec38c0160061f600ec03580003b000035800000000d8000003580203035800000024c01ac133035880c0ec2ec035803b000367f7800c02c03b00b3f1c0000000000d80187d80806c00c0d600300b00ec02cfc701b00b00d802c32c00601601d805835805800000d81f6016036201606b005806c02c0360167fb824c02c30c0760160d60161b301b00b06b00d8000161d61960160cb402c1967e7802c2ec0761760d601b06b003009801805835801802c00640166f61967ef801871865800b0cb00b0bb01d80583580580360160d60360060160fb0130000581d802c03601619600300b00ec02c1ac02c00003601600607d8058403668600b00d805806c00b44b601618603b00b06b00b0d980d802c0360000581d802c03601619600300b00ec02c1ac02c00003601600601600d8058018998058007600b080d8016800c02c03b00b01b00b006c02c0d60360160006c02c06c02c006c000b003133005835805a036005836c000b006b0006c00b00d8404c00b39300b06b01b0002c01b000c1260030fb0018003b0006c0060fb00061960061960030430018393400c40c3930800c1cc04339300180d8132e003420d09339303b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := rdLv WT 10 48 0x1300d35008010013373b02000c02004004cdc1300c02004004ccfa73b01300c0100133035cec04c03024010013373b07000c02004004cdcec04c03004004cc9273b01300d19004004cdcec04c03008010018c73b01300c02004008ea3e83b01300d35008010023a83b003008010023a0a1cec04c03008010023a3ea1f53b01300c02004008ea0ec04c03008010023a1660ec04c03024010023a704c03008016280063b01300c020058a001cec04c030089b0040073b01300c0226c010b400804d00008010004d63b003006050000d63b003024018140063b003006050009263b003464018140063b01300c0900605001cec81003004000358ec81003024010018ec81003004002498ec81003464010018ec04c03000730358ec04c03464010007373b01300ece0000d63b01300c0200541049cec04c030080100236704d6b00c0200580001cec04c0300801002cd73b0135ac0300801002cd83b013b316b00c020040083b0135ac0300400035cec04d6b00c0900400704d6b00c0200400555cec04d6b00c010009273b0135ac0346401001cec04c03005e60000d73b01300c09005e6001cec04c03008010018873b01300c02005e6001888
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1898 559 0 0x4abc3ac0718219694b80ac086065a4de1d60cb00d86581d806c12470cb35b0cb03b0838c17603b0e33b30e302b251e001d8123f0e303b038c00161d61237000b071865805819601603b06591986585d81d802c007600306b00d8001603b00b080ec02c06c02c00d00b03b00328b430d005809801601d830c02c1ac036404c02c06b00016015801800b0497c00c01601da006000591986585d81d802c01d800c1ac0360002c201328b430c0ec02600b404c02c103b00581d809801603b001835806c80980016a406a19600585d8058718000580ec02c00601607617603b00306b00d83580d80180583ec04c0005871800c60c80c076400c10c80c07680581d86584983581da06b183242e00ed20f0e300ec1ac03b0bb000ec0d60161961260d62663d3875a3ee0031330530e309300b03589990181d975a00ec023fe8f7805812601d81ac02c1ac0361e3c18c0160400001d805871900b0801d80e30cb00760161968fb805800000007600e303b00cb2016400760d601b06b0030098018058358018058003b00300b00300b35303580761960030cb035801d802c01b3530001ac000760060160060160d607601606b35303b400c2ac38c2ac38c0200006b0000001b02e3000003600006b000000001d80035800203600000035803b0c303b0c30000d603ec006c001ac01d80006b00000000760001ac000003600786080d8358000000ec0036000abf001d86181d86180006b00ec1261860000d601600003b01b0000001ac0000040ec0003580806c006068600d60003b60000035806c03ec01d800d80035803b01b0000001ac000000ec0001ac000ec06c0c180d800007600d803c300763060406c1ac00000055b801d806b0000760000d60000000406c035801b003000d6000d80580180d600300b00ec02c60c001ac0360060005801899802c01d8006b012600ec0000000000001b0035800581d60160d600b0998098058035802c6f601ac0160d6805800c32c2ec07617600000d6032c00b0eb00b06b006c24c0360001603ac002c06c00603617603b00b06b00d80180d80180583ec04c0005832c0160360d6036366016036016065925865806c2ec07617600360d600b06b00b06b00b000001b0031b30806c68600b0c301d861801b306b06306b063005835805835805806c0160360161260d6206366006c006000b01b000b0eb00b003600300d8005849619601b0bb01d85d800d835802c1ac02c1ac02c000201b18d806c30c07618600006c0160d60160d60169000154e01b0cb00180585d80ec02c0000360d9805845dc006c02d17f04980586180ec02c035806c000b00d61d60e30cb00b065a0160cb453c01617603b0bb06b01b00306b003009801805835801802c00600b065a2de) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := rdLv WT 10 48 0xec1c003008010014275b41300c02004003e9c7044c0300801000fa73b01300c0200591001cec04c0300801644003ea0ec1c003008015d00073b07000c0200574000fa83b07004c03008010014181c01300c0200580000fa83b07004c0300801001b983b01300c001d40d63b01300c0200447000fa83b01300c0211c00a95df53b01300c0211c0077d4ec04c030080111c0083b01300c470000d63b01300c0111c00035cec04c030240111c0073b01300c0200400641cec04c030080111c006422d13b01300c02004470020ec04c0300801b400073b0130080111c004d9cec04c03004470004e73b01300e4700447001cec04c03004470009273b01300d1900447001cec1c003008010b4003ea0ec1c003008010013a73b07000c020042d0013a83b07000c0200539001cec00c020042d002cf73b070008010b4000d5cec1c003008010003a71c01300c0200400554fa83b0133dc03008010009383b01300c0200493835cec08135008010009373b02000c020040024cfa83b01300c0200493505cec08003008016000024e0ec080020040024c5973b01300c0200493155cec1c00300801000933ea0ec00c02004009118ec00c020040090c2873b01300c090040090dcec04c0300801002427
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1284 599 0 0xac00c005800030930030002c126006016065a1260cb402c03606580ec32c36c32c00066f696637b0f300b0f300b5075802d53f737b00b00ecdec1b600337b4006a19600300b06b01d80d680366f60d600601300181ac02c1d6a0060d6006424c02c1acdec0060cb1bd830c1aca6f60166f6101802c176a00b0cb00b03581d90eb00586d80d80187d849802c00c02c3ac80c0ec00c3ec01d806b00007600006b000000001b000d60069df802c1acdec1ac4cc00636b0030002c000c0760061b6006036000601b00b00060079836c00337b000c02d39733326ee0003005801a75e6f600b06b33300313300760006d39f00180580760169c780000000001b0030fb0100d8800c02c03b00b006c02c32c00601601d80d6016000003607d80584036016868601601b00b4e9c1260160d603b01ac02c3660360160d601b00002c3ac32c00c02c0cb402c1969af802c1ac07606b00d835801804c0360161960d6003005800c402c1c66f61969b78058000c32c0167266660064b61c6196016003002c32c02c24c07601606b00b006c02c1ac06c00c02c1f602600005a0db406c00b0e31c9805835836c06b00b0c183180000b4b8c36c00d800c07603601619600300b00ec06b00b000003601600607d80584036016868601601b002d12d80586180ec02c3060161b301b005806c0000b00180ec06c02c32c00601601d80d6016000006c02c00c02c01b00b00313300b000d800c0762036005a00300b00ec02c60c06c02c01b00b03580d8058001b00b01b00b006c000b003133002c3cc1bd8a00b075a802c6f600169939bda830b00166f6016616000585d8000b17181180016008c1860d601d802c1860805971800585d8005a5c601181d802c0ec02c0ec080583581d80016a49805806d30703b0130eb0934adc0ec1ac0ec02c1acccc1ac4cc1d601b00586580580d8058358000b01d800583580ec01600361d601b0ecc1d6900d800c3ac01b12af07580d87581ac0430eb06d87183ad2f701b20303b0eb4016075880584cc04c00580ec002c1ac07600b0eb3b300d8ed838c0801b07180298f3e0db07580d9d980d8ecc14c03600b0e300b01b00b06b000580ec00b06b01d892d700b03b00006c800c02c006c0fb0000000000259e00ec2ec0ec1ac963801d800c1b620007601603b04980d835806c1ac18c0d607601606b020761962000b0cb00180580760160d601b06b01b00300b07d8098000b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := rdLv WT 10 48 0xec04c030007c0358ec04c03004001f00d73b01300c09004001f1cec04c03004001f09273b01300d19004001f1cec04c03008010019873b01300c02004001f1988b6cec04c03008010007c83b01300c0200400b69cec04c03008010007cb660ec04c03004001f0b773b01300e4b004001f1cec04c03008015c0001f22d83b01300c02004001f20ec04c03b5c000358ec04c0300ad7005700020ec04c0300ad7004001f20ec04c03008010019773b01300c020040065cfa83b003008010011c251cec00c02004001f8fa25216e04c0300801000fa73b01300c0200400b59cec5b81300c010000d73b16e04c0302401001d6e04c03008010015573b16e00c02004001f9cec5b81300c010009273b16e04c0346401001cec04c03008011e0003ea1f53b01300c02004780020ec04c03004780000d73b01300c0900478001cec04c03008010019573b01300c0200478001958b54ec04c03008011e00083b01300c02006d4001cec04c0300478002d373b01300e4a00478001cec00c02004780007e73b01300c011e000249cec04c03464011e00073b01300c0200400b49cec5b41300c010000d73b16d04c0302401001cec5b41300c010009273b16d04c0346401001cec1c00300801000e37
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1449 651 0 0x1d8000001b54bc00601601d8058000000201b00187d806d001805807601600d8005865800c02c03b00b000036016100d87d80580d861805806c002d53f04980586181ac02c1ac0360d601b0002c0ec02c00619600300b00ec02c00006c02c00c02c006c02c00c4cc02c00ec02d01b0016001b0016a9b800c02c03b00b006c0d603601601b0030002c00c4cc0161d61960160cb402c196802c2ec0761760d601b06b003009801805835801802c006402c196a8f800c32c0160064b61c6196000b0cb00b0bb01d805835806c1ac06c00c02c1f60260002c06c02c0d63064060760360760160030cb0018058076016000036016006016100d87d80580d861805806c000b44b601618603b00b18300d805806c000b00d87d800c32c0061f60d6003005875805801875800c1d600325b007600000d607600000000000006c003075801835899801835801805800c01603600606b1330018ded401653dcdec3ad402c0061960d607600606b00d835801804c00c02c1ac00c01600300584981d8bec005800c0360018001693f801802c00c3ad2d703b424c0e30cb00b032d4e700b0759bd865a9ae01603b06581b61961e619600b0dac3cc32c0160eb0002c07601600300b03b09301d801835806c1ac06c00c02c1f60260002c001d92986580d83580d83581581d865929835805835805800003b1db080ec0003431db06b06306b25960d60160d601603b00580d80584980588d8ed80ec0e303b0018002c0007600301d80186d8001603b003075801802c00c46c000158000ec94c32c06c1ac06c1ac0ac0ec32c94c1ac02c1ac02c000203b0018d80d83580d835815801d80192cb06b00b06b00b480001d95ce00b06b1330f337b005801899811807619600300b00ec0d601b06b0000760ed805852dc0766863b601d805a97e09300b06b01d81ac0360d603b00000b0eb038c02c19680583acdec32d48f00583581d80181ac0360d600601300300b06b003005800c0160cb52bc00c32c0160064b6038c00586580584980ec02c1ac0360d60360060160fb01300001604601d865800c02c03b035806c1ac0001d802c3ec02c203b3431db01d802d12d80586180ec02c60c36601603b000002c3ac00b01d800004601d865800c02c03b035806c00080580980580d805801a01600ec08c081d8016800c02c03b00b06b00d805a076016000ec02c00ec0fde00b01b00058dac00c002c006036000309301d801835806c00c06c0060fb003002c000c001d8036003065801835800c02c00000187d840060034301b06b01b06b07d83583183594572a306b00b06b00b001b09301b00b0001d8036003065801835800c02c0008000ec00360289e0060d600300b480000656f86d60f300b03cc00b0f3002c0ec03cc0800b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := rdLv WT 10 48 0x4c03008005552a3e9cec04c0300400b7d2a73b01300e5f004004a9cec04c03008004aabb73b00300aba00400555cecb80030080100155704c0300aaa001553e9cec04c0300400412df73b01300e5f00400411cec04c0300aaa0010473b01359c0200400555cec00c02005d40007e73b003008010007e38dcec00c02004001f942744c034d402004001f9cec04c03008010007e83e0ec04cf700c02004001fa0ec04c03008011fa0d73b0139680300801001d1300c02004001f8fa73b01300c02005411f9cec04c0300801001411fa0ec04c03008010019c73b01300c02004001f9b983b003008010007e3e89784ec03008010007e63b13b00c02004001f9cec00c02004001f93a73b003008010007e0e9cec00c020042d0007e1660ec04c03008010025473b01300c020047e155cec04c030089d00400704c034d40200570001c1300c0200570000fa73b01300c015c000035cec04c03024015c00073b01300c015c000b79cec04c03b74015c00073b01300c020040093dcec04c03005700009273b01300d1900570001cec04c0300801002dc73b01300c02004001f23e83b01300d35008010007c83b01300c02004001f0fa87d4ec04c03008010007c83b01300c02004001f0598
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1358 684 0 0x16006000160060160030cb03980180402c00301b000185d80ec00c1ac03600b000301b001896c1000c02c400c02c000187d8000c30c0760061c601b00321b000c1ac00c00b0000060005ae2e0060930cb0098005824c00b00e301ac02c26602601d6016004986580ec00581d8498001d80e306b01d80584cc04c02c0093000300b00060012619604980585d80ec02c0d601600d80002c4cc0261c6196013005809300586580586180ec02c60c38c02c36603600b06b013000b00030200b049801b000580d801601d6016001b00b0d9809800160eb00b171802c3ac0000b171800ed20d70f0eb0002c6d60f301d80005880c056002c003000b01580060005a4fe0060160eb01d801841d6b7f815a1d60560eb00187580561d639303ac5c605601d60db005835801861801805835901b03b0bb0030c3075abae12681ac00c1acccd56f06b075802c06d0cb01b00581ac01603b40b00da0db01d6006c02c07617600d8358098018098019ad87583580583580590000d8758058a1d60161d6500b04983ac37b0eb00b01d83ad02c3ac00c003ac016a0760162a8075a013035a1d62802d02c06c00c30ce6701d6aa0160030cb00b01d85d835806c1ac00c0260060160d600600b00183585d81d801861933e0160761d69361718758003b0eb00b4ab00b0b8c02c210000001d82e30001d802e30eb00ec1d64ab002c80760eb0000ec5c603b1402ca0eb0dec3ac002c0eb0005808c0761d600058efe0760165c60d6066076b07902cbad2001b0cb001865805a01d97585d80360d60061f64001b005800c1ac81600b01b438c06c01606b00580ec06d06d902c32c00619601603b0bb006c1ac00c02600600b40b1000360060160060e301b05d800c06c032d01b56fc3ac32c00c00360acf865800c19600360cb56dc3ac0cb00b0196ac7802c2ec071865800300b00d81960030cb01d801832c00c01d801805806c00c1ac00c1ac00c02c0000187d80362040060c3225b6003030c1260160d601b06b418c00c06b00306300b035805800d84980d80580ec00c196006003b00d80183580183580183180001a1f6000c186006032c00c32c00181d80180980180d80186580d800619600619600400c002c00180d800182ec0760060d601b00301b00183ec00c00b000301d801832c00c01d801805806c00c1ac00c1ac00c02c00806c0064b6006003b00d8801a40076006016006c24c00601b00060d600601601d806c0aff000619601607601600d8018005800c32c00601601d805800d80180583ec04c0005800c38c00c60c80c0ec02c80180d87d805a0360160361261960d601681ac60d557005835899800c3ac01600626603601606b13320303b01b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := rdLv WT 10 48 0xec04c0300801002f273b01300c02006f1001d3b04c03008010015573b01300c0200400bc1cec04c0300801bbc0073b01300c0200400bb9cec04c0300801002ed73b02000c020042d00155804c0300801001554e9cec04cad008010015573b01300c02005550e9cec04c03008370055573b01300c0200400bb1cec04c0300aeb00400704eea00c0200400555c1340003008010015573b01300c0200400ba5cec04c0300801002e8704c0300ae700400555c1300d35008010011c704c03008010011c3e9cec00c02004004709773b01300c010011c035cec04c03024010011c73b01300c010011c249cec04c03464010011c73b01300c0200400675cec04c0300400472df73b01300e5f00400471cec00c0200400472e673b2e500c02004004cdcec04c03004004cedf73b01300e5f004004cdc13995350080100155704c034d402004004a9cec04c03008010012a0a20ec0801300c02004004aa01300c02004004a8fa73b01300c010012a035cec04c03024010012a73b01300c01000924a9cec04c03464010012a73b01300c02006e40012a83b2e304c03008010012a83b013b8803008010012a83b01300c01b84004a9cec04c03988010012a704c034d402004005552a8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1545 742 0 0x930cb000584980585d81d801805835806c1ac06c00c02c1f602601600498018758024c000c0ec00c2ec00c06c00c1ac000c1ac00c02c000607181d800c001600060bc0ec02c03b00e300b01d805876c0ec000b01c601d800b0007600601601d802c1ac0360d60360060160fb013000162fb001800b0003b00300b00301b00306b01b00183ec00c00160000c0e600930030001d801835806c00c00024c32c024c001d805835806c1ac06c00c02c1f60260160093075941838d83f40763b6038c00161760002c1c6196003002c00619601601b065801b000580d801601d6016001b00b0d980d8001641d6804c00581d80585d8000b0018002c12600b00d800180016001800160e3000586580581ac02c0ec00c02c0d601b06b01b00300b07d8098000b000303b00300b00301b00306b01b00183ec00c00058000c036003000580d80161d6016000d8005838c00d80093003093000d81d6196000d81ac32c000d84cc1960049806c0126001b00030bb01d8018036000601606b00300036002c000d85d80ec02c00c02c00360060160fb01300b0024c03601d805803600600b00180005800604983ac00c0eb2fb075ac13b01e5f61d600317ff5f9c0eb006c2f7e1d6726126303ec038bfbafbe0016075a0587580180758bec00162e301d81ac07686580005901805850030058000300b00306b00d80180581ac00030c308000c225b600b001802c0061f609301b005835806c1ac18c0d60c601606b005806c24c2801802c00060160060d601b00300b0358020041003005a403b000cc0c0b1700060160060d601b000300b03580192d800194016176001619601603b00300585d80ec02c1ac0360d60360060160fb0130001600183ac00c016000300b00306b00d80180581ac01000030eb000c1d600600b4000180e300d8001805824c001801600307180060005af4e006038c00c005800ed003000b00307186585d81d802c01d800c1ac036000058ed804c071804c005800c03b00b003071806c02c0ec04c00160e300180cb4800c32c001865800c06c001865800cbbb8007300185d7c1cc90f075810735cfc1960e612603617607603618680180584980180d86d80194acc00c806c00c80c0ec1ac036366016126000b0eb000b049839849800d12c02c07300300b000603600030bb01d801835806c016000180585d1c269c006073093002c00c002c3ec24c02c0d600b0c301d805835806c4d78318016024c0e60060100b000c06c000617603b00306b00d802c000c06c00625b0400300b100300b0006016006016003048380580180d8000c30c0760060d601b00321b001806c00c00b00180d800187590580182ec30c07617600303b1db003406c1ac006036366073003000b0400603600030bb01d801835806c0160061f601003000b00061f600030c30ed8018c186cc00c06c00c016000060e6b93865901b19b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := rdLv WT 10 48 0x13400030040024981340003464010018ec04d0000d190040073b01300d19006fd63b01300c02006fc001cec04c03024010026d73b01300d190066d63b01300801002fb63b01300c0100033035cec04c03024010003373b01300c01000920cdcec04c03464010003373b01300c0200400be9cec04c03004000345573b01300c0900400155cec04c03004002485573b01300d1900400155cec04c0300af9004001560ec04c03be0010005573b01300e5200400155cec04c0300801002f773b01300c02005600e9cec04c0300a6a0040073b01300c0900400bd9cec04c03008009a03673b01300c020b4009a1cec04c03002680358ec04c03004009a00d73b01300c09004009a1cec04c03004009a09273b01300d19004009a1cec04c030080100268bd60ec04c03004009a2f473b01300e69004009a1cec04c0300ae70b40073b01300ee70000d604cf700c0200400555c135d403008010015573b01300c0200400bcdcec04c030080199c0075181300c0200400555c2004d35008010015573b01300c020040067dcec04c03008010028e70801300c0200400554fa804c0300801555413e9c1300c0200680554fa704c0300801a0000554fa8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1882 778 0 0x24c0d601b035800093000000d80009300035800d80c6c00006d09300009980930406c1ac00000036013301b0000c6c0006c00c12600360004980001b012600ec00000036024c01d800d835800000d80180266000d8024c007601b00306b000306b00300b00006c02c006c0024c02c06c02c06c02c1ac02c366001b0001ac18d8000000d81ac02c1ac02c1ac02c1ac02c101b06b0000000d804cc02c000000024c02c06c02c06c02c1ac13300000006b00b38b0bb035800b06b2cfc32c006176006b00b01d802c00601602806b0033430c3000d600b41aceec1261860000d600b00d8059c185d81ac005806b0c306b0cb00185d801ac02c07600b001805801804c00cc6c30c1ac030c02c861835830c01606b3d1cb373c300186180d601b00c300b01d802c00600585d801619600300b06b03b003035806c1ac06c00c02c1f60260002c01b00b01b00b06b00478058036016100d865800c02c2ec0760160000d81ac114701b00b00301300b3bb2bde0160d6404c002ceec12601618603b00b06b00d915f01300b0001ac06c02c06c02c1ac005802619600300b0bb01d8058001b060c18df01300b006c02c06c02c06c0260059e1800c02c30c07601601b0030358098000b01b00582ec30c0ec0160360160360160d6001619600300b0bb01d805806b0fb01300b0358018404c00b3c32bce0160d6001678625b00b0c30ed805835806c02c06c04c000b04980ec049803b06b00d8358007600b00183ac076805807601603ac07690eb03b00b001865807606b00d8358100000ec30c06c001d824c02c0360d601b06b03b03583180581ac02c001d989f049802c03600760eb00ec32c02c0ec01600d80580d80180000b01d8016000760000006c32c00601601d8058000000201b00187d806c24c00601601d8058036001612600300b00ec02c0000d805840361f6016024c02c00d800b04981ac02c30c0760160d601b06b00d8016012601607601601b003049800c02c03b00b00006c02c00c02c006c02c00c4cc02c04c00c26300b03b00b101b0016036016001b00b001898c00601601d805803606b01b00b00d8018001600626600581d802c0ec30c03b09300b03b00b00d801824c00601601d805800036016006002c98c0361f6131900b00360005931824c02c30c07601630601b00b00d800160d600ec09301ac01b0eb01b0030758000076001ac049803b00000000000000d800c1cd87f07180d81260060eb01c60930030399f6e1262762cbd8374adc24c00c0735e7c24c4ec271c24c32c1261c6006c0cb024c832c00d82ec001b17870cb01b0cb005801b06b03b00306b001b00300b07d8098000b00186d8759000303b00181ac00c0360060d600060d60060160001b0126419600001d800361b3065977f03d86580d81c60361d60e300d83ac10c1d69006c1d6186f01b0255e02eee1d60361d6080180d8c2f80181db09e81620006c000c02c00c03b00180360030fb001806c00601606b00300036002c000ec02c006c00c02c1f60260002c4ec24d071a0eb01b0058758000581c6012600581261d60658018126003005800c24c4ec24c02c) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := rdLv WT 10 48 0x3b01300801000350e9cec04c0300801000350ea0ec04cad008010003a73b01300c010005a0e9cec04c038e4010003a73b01300c02c1401001cec04c0300837004003ea0ec04c0300837004004ea0ec04c020dc010003573b01300c020dc010003583b013008010fc00165cec04c02004003e45973b020008010b400165cec04c0300801000590ea0ec00c80004000358ec00c09200010018ec00c80004002498ec00d19200010018ec00c0220001001aa73b00300a6e20001001cec08002200010018ec04c03200010000d73b01300c0920001001cec04c03200010009273b01300d1920001001cec04c0300801001aa73b0df00c010000d63b0df00c090040063b0df00c010009263b0df00d190040063b01300c010017d035cec04c03024010017d73b01300c010017d249cec04c03464015f58ec04c03464010017d73b01300c02004005f5a783b01300c010017dc11cec04c03c0c010017d704c0300801c080063b01300d190070163b01300c0200400c01cec04eea00d190040073b01300c02006ff001c134000300400bf98138e10000c01001813400030040003581340003024010018134000300801002e87
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 2294 805 0 0xb0eb00b0bb0002c80da1700b438c72601606b00b06d80580d60161830c3000160d62e306b480c0ec02c0ec0d62e30358c1806c0ec3530119019a9800b0eb00b0bb00b0d4c002c3ac14601640617601601b0d4c03601601b00b0d98618000b0230076016076001603b005880ec32c0060160d607601607600601606b00d800160360060168f303b00b00320340161d60161761013000b0eb04980589985d80580ec02c0d61b300b52301300580d8098000b00d800ec00c02c006c0060fb003000000160d626600b001802c00c0166f61265060eb00b001802c00c38c7260160d60db01ac02c3061860002c3ac02c2ec000b20302300b029802c14c08c1ac02c14c0d6306046016003005801805803580002c0d6003640b05367dc06c4ac36c02d9c06c06b006c02c01b102c14c06c102c5c62d6035838c06b16b12e306b16b67bc79f0eb06b2e306b05c60d690181d80581d81ac06c1ac4cc00c02c0ec0024c333e06b00001260671c08c2ec0b57000001400000930cc381ac000000930401accdfb34e18600024c32ee06b0000126066dc08c2ec000000d62660d6023049835809980f0c1261863060d665bc08c1ac0010009983586183c3008c06b19af0230c3009980db550bb0230db0bb0e304980db01ac36c266186036cb8c0d61b61760db04987181b606b06183586d90180db02341ac36c1acb8c0ec02305d836c2ec08c0b8c3ac30c1ac30c1ac0b8c1ace4c10185d80d605d81460d61d60b8d99f198701ac36c1ac1d61460461d6008d97706b32de1860bb06d85d81181acb4f0126035a17606b012600d601b0bb000d60bb38b0230bb00300b00300b168e000a0126035a18606b0012600d601b0c3000035830c68618683580d80580d805809301ad0bb0358093006b00d85d8006b05d9c181185d8018058018058001ac30c1acc6c126061835a18604600619e1800c30c18306b0c300d861805804cc1ac861835830c06c0ec06c18663604618606b00300b00300b099836c016176001619600300b03580581d80180581ac0360d60360060160fb01300016003b000000d60000003b8f303b0000d60200ec076c24c0358000ed800000093007601ac0ec001ac0076000001ac000000ec0001ac0003b0330498358000003b012600ec035a0760d6000000ec0266076036049835802c0d6002c24c00601617603b00b0358058000d802c0d601b00b0801b00b0030fb00b0049835800b0009300b0c301d80581ac02c0360160d60360260160001260d600b06b024c00601617603b00b03580580d8018002c0099804c1e180d83580d83580d83580d83580000008026601678609300b64dc6460163060d63efc06c06b00998404c02c01b00b01b00b01b00b01b00b07df80d8026001678600300b0c301d8058c180d80580d80180581ac04c0200b40b0bb0c303b049835802c1ac09300180585d80ec02c0d601603600600002c4cc0261f601601b013002c1260d6002c2660260059e1824c02c30c3b60163060d601601b00580d8098001600000ec006c0fb001d800d81f60018498018658000006c126000ec00000036024c01d800d8358000001b0004cc06c016036016036016001b0bb01d80581ac02c00360060160fb01300b001ac63601b0c301d83580006c00c000d601b005801805801800d6003001600ec00c02c006c0060fb003000580006012606b00d81ac000498000001b00093000358006c00024c6961b301b06b0000004980d2c06c3ac06c0024d1df06cc0360024c0d601b03580009300000006c000930006b0101b0024c0d61b303580024c0000006b0686024c1ac1b3006c001ac38c00d8009301b093000d81d619601b0358658001b099832c0093) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := rdLv WT 10 48 0x1300c0200539000fa73b01300c014e400035cec04c03024014e40073b01300c014e400249cec04c03464014e40073b01300c02004003e1cec00c020042dc200073b013004000d40d63b013024010003563b013004002483563b013464010003563b013008010013a0d5cec04c01000351698ec04e39004000d58ec04c020042d6b8000d60ec080020042d0003573b0132b402004003e9cec04cad00801002a577d4ec04cad00801001cec04cad008016000073b0132b4010000d63b0132b4090040063b0132b40200400a91cec04cad004002498ec04cad464010018ec04cad008010013a79d4ec04cad00801001cec04cad004001698ec04cad8e4010018ec04c03008010003a8fa0ec04c034d402004000ea0ec00c02004000e82873b02000c02004000e9cec04c0300801000fa0ea1f53b01300c02004000ea0ec04c03004000343a73b01300c09004000e9cec04c03004002483a73b01300d19004000e9cec04c03009ad0040073b01300c026b4010003a8c1cec04c03008010003a83b01300c020ec010003a83b01300f06004000e9cec04c039b0010003a73b02000c020042d0003a83b01300c02004004e83a89d4ec04c03008010003a8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1903 836 0 0x38c0930000160e3024c0ec02c126196176812601609303580580360000b00302063100b06303d861a012601609303580586cc06c418c0000b0930cb0bb409300b04981ac02c01b00000b01b00b003402c04c00c2834830c01686180585060161260163060d601600d8861805806c00c00160c60005a901a002c32c02c2ec000b0cb001805824c02c0ec00c02c24c1ac0360d60360060160fb01300000580ec1ac03b000b09981d800581ac14c2ec14c2ec006b00b05300b05300b014c02c0b8f0000000005001ac7ec16618600000359dd82cc02c30c3f6016800000000d60a61760a6176003580582980582980580a6016000006b1830000001ac0a61860a6186018301860d60160d60160d60160d60168c183580c180582980582980580a60160359e9e0b8700b000000c182980582ec500b075a64ea00b06b06d81ac1860d601606b005814c007180eb0bb001ac1d60160a601602980580000000001003581d60c30630c301760c60d60160d60160d60160d60160d60c60160d60c60161d6402c2ec3f6016830618600160000030606b18339b0eb0bb2e306b005971829805ad0f82980d8b8e46cb8c006b0e31c98718035860c1ac80c1ac4b8c1ad342e0464061d60d617606b01183583ac28c1d600d600b06b16b00eb1bd806c006b00b00d8058dac3ac0002c1ac02c80c2ec02c2e30dac03601601b00b0d983180002cb8c0d617620b01b06b01b0ccc006b00b0eb01ac06c02c06c00b06b16b16fe14603ac00b00eb00b0a300d805806c02c3660c60000b04b0bb04b0bb0000d83580583580583580583580580000000001b1b30100363e60a30c300d981ac06c30c1ac18c1ac18c1ac18c1ac18c1ac0360c60d60160d60160d60160d60160d601b00b0036016036016036016036016001b00b00d8005801b0016036005801b2030bb00b0b8c01680d805800360161b301b000160961760961760001b06b00b06b00b06b00b06b00b0000000002006c09618609618600000006c5ac02c5ac02c30c096016090000000d82ddc02c06f61d66f600b051a80583acded403ac6f601b06b01b06180d80581ac01601b007581760360d60361d61461d600028c06c02c06c00b0a340eb0bb0000d83580583580583580583580580000000000d8d98001b03ac2ec006cc1860c61860c601860c61860c61d60162d60161760162d60160d980580d83660c60161d6402c2ec3e60160d980580d83180580d8618005b08e1c60060d6006306406076016076016400da8f20301d809805a1d619612606b01b06b00b40d6306046d3b83ac0231adc1c61a4702303b05d80820cf78119a6f307e001d8d5e0e306b20760359a3f01d880c01607619612606b13300300b03b06b03b00581d800c02da5f00306b003133023007601607601a9c02c03b00b080ec32c0060160d607601607600601606b00d802c06c000b0521c0ec02c00d404cc6b8058618404c002da5704980581ac01603601606b00d949f01300b01ac000581180ec02c0ec0016009865800c02c1ac0ec02c0ec00c02c0d601b00583580181d7c04c02c08c0ec68dc04c02c03b00b03b0026005b49e00300b13303b00b03b00300b035806c3bb80980016038c01612603b09306b00d80865a0060160d600b075a62e196801805801802c0ec0160eb4c5c32da2f00303b005865802c24c00c96c80c0ec1ac02c0d630603604607600b03b00b03b0002c32c0060160d607601607600601606b00d83587d809802c1ac00c2a02618cf00b0c30002d12d80589986180580ec0163061b300b01b0130002e4ada1702303b681d20306b01d8ed802c0ec32c1266f612650600303b00b03b00581d800c1d609300325b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := rdLv WT 10 48 0x4ec1300c010000d64ec1300c090040064ec1300c0200400959d3b04c0300801002f074ec1300c010009264ec1300d190040064ec1300c02004003e9d3b04c03008016000073b13b04c0300400035cec4ec1300c090040073b01300c0200400959cec4ec1300c010009273b13b04c0346401001cec04c0300801002a63ea1f53b01300c0200400a9a0ec04c0302401002a673b01300c02006ad000fa83b01300c020070e001cecc341300d190040073b01300d190070a63b01300c020070c001cec04c03024010027973b01300d190067963b01300c020b40083dcec04cf700c020b40073b0139e00300801001cec00c020042d7340073b0204d4020042d001cec00c020042d000f973b02000c02005800b40083b003008010030b63b003008010b400c2dcec00c020042d0030a73b003008010013a0a1cec08003008010013a704c0300801600004e9cec04c03004004e80d73b01300c09004004e9cec04c03004002493a73b01300d19004004e9cec04c03008010027773b01300c02004009dd3a83b01300c02007090013a83b02000c020042d0013a83b01300c010013a169cec04c038e4010013a704c034d40200539001cec08003008014e4007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1965 893 0 0x38b003b09300b09300b00ec02c24c02c24c02c000000000763b60200ec00d0c1db03b07b09306309306309301d83184983184983184980584980584980ec02c24c02c24c02c01d80581d805ac8e0ed807601607601603b00b01d800586b601d800b03b002d63f000768f607601601d802d0db00b0b8c01603b00b0ed81d8002c038c03b000580305e07601601d807180580ec02c3b60760002c00e0c00ec24c02c24c02c03b00b09300b09300b000000002007600636000001d8a58058a5805807601629601629601690000000760bd700b093038c32c024c02c1d66f612629607580ec0718012601603b00e30058049835807600b024c07600b09300b09300b01d805876c18c000058000071607604980583580580180580003b00024c203b00000d0c76c0009300b06b00b06b00b00ec02c0ec02c06c02c06c02d6371db01d86b601d800b03b002c0000ec24c0ec02c07601600606b00b006c02c1ac06c00c02c1f60260002c000038303b024c02c1ac02c00c02c000760009301d80000636000762960162960160d601600601681d84980000765e79bd802c0d626601607601603b06b03b00b0f303b00180160d600626668603b005876c0ec01603b013000b03b04980580d80581ac0ec0160d601b06b00ec06b00005835899805800c01600d800c005803b00300b001b00183ec00c001600000ec0d60360d60360d6003b0009301d801805801805809300760006c0000013303b001b06b000001b003004cc003b00d8024c01d801805800d800c1f6000c1ac00c02c00060009300ec0d60760012601601d805806b00ec0006b031b049835800001d81ac02c1ac02c03b00b01ac02d03b06b00000076013300b035818c32c02c06b00002c1ac0ec01ac0ec06b07580d607606b1cbf0eb006b1bff07581ac1b606b00eb093075999835999835899b54e00eb00301b0007581ac00c06c3ac01ac00c3ec3ac000d67361d60060160060160d66660d681d889b94e20302303b11301d811807606b2030046007601718359718040358dfb83ac06b0075836ce6c3adcaf2e306b5a8f0eb2cfb81181d889b93edf7b62e04607622603b0176ed138011899803b03581d80d601d835899824c1ac08c0ec76c071800000004980580358266000930001ac01603b00b009300b0358058b8c1ac02c06b00b09983180002c00d600b0358000b01d824c1ac01613303b000b03580ec00581ace6c38dc9771dce6c38dc5f713c17606b2e3386e1c610dec0e306f67361c60a3723dc6f39b0e34dedc57711c1c60d6071835838c0ece1781c604980000581ac02c09300b01260bb50016b17a6ae1265cf802c1ac0ec00c0d601b06b00b06b003005800c02c014049801830d4012600b589d34f424c01604981ac0360d60c606b03b00b035802c0360160bb50016b0fa68e024ca0c24c0160d607600606b00d835805835801802c006016006013003061a8a0c0169418498a0c016b0ba67e0933d7cb97030c0ec00c0d601b06b283001941805835801802c00650058658200b0cb00182ec02c03b00581ac02c01b00b06b01b00300b07d80980002c1d61261c66f61265061960160060160cb00b065941838cdedc1f703c03ad002c1d699b802c1ac0ec00c0d601b06b00b06b003005800c02c0204980eb40c600b04980583ad32f4a0c0bb01d81ac3660d60c601303b00b035802c0761bf70eb00201ec24c19601b065806c06583d83acc2c38cc2cdd7b70e19661610e3030b03d828dbe76f3c1c66161c60d600e30f30e34c2dbbf6e9db7f0e3) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := rdLv WT 10 48 0x3b01300d8100400505c1344c0300801001413ea0ec04d4000801000fa73b0135000200400504fa83b01300c02005740014183b31604c03008010014183b01300d1900680604d1300c0200680000fa804c0300801a0148000fa83b01300c0200574a000083b01300c020068000141804cf700c0260000604d7500c0200580001cec04c0300801c540073b01300c02005807340085181300c0200580001c2004d35008016000073b01300c02005c3001cec04c0300801600003e601300d3500801001bb73b01300d19004006edcec04c03008010013e73b01300c014e400c4dcec04c038b4014e40073b013c500200580001c1300d3500801001b973b01300c02004006e42883b02004c0300801001b983b01300d19004006e5cec00c024f4010018ec04c03004004131373b01300e2d00400411cec04d67008016000073b01300d19c4801001cec04c03008010031173b01300c010027e035cec04c03024010027e73b01300c010027e249cec04c03464019f98ec04c03464010027e73b01300c02004009f1cec04c03008010027e9f20ec04c03004009fb1073b01300e7d004009f9cec04c0300801c3c0073b01300d190070864ec1300c020040038dd3b04c03008014e4007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1602 929 0 0x4c88c04c02c2632d1e20be016133013002c98c1260161861db00b18306b00b06cc01603602600058758058a58759bd805838cdec24c52c02c1bd84d8035802c1ac56c0166f62e31bd806c006b00b00d802c56c01606b15b06b00b01b06b43ac4cc02d0bb37b06b37b06b0c301d9bd802c0eb1330eb03b00307581d83597181d8ed803b0000000d8093007600360d60000006c0013301b0eb37b41d619629607612627612601609306b01b0eb37b0bb00337b003075899a00600b13306b00306b01b0030fb003b5e06b000001bff0000930758c4c3ac0206e03582660093271c0eb06b0065835865a0bb06b006c24c0360cb393175fc32c0161960160d603b035806c1ac06c00c02c1f60260000b03b2030030fb06b00309300300b06b01960d6432c1ac03603ac0761967261b619601b06580d832c3660cb01b0f3065a75dc06c32c30b01acc2c0201ac24cc2c0dfb875871835806c075835875bb3e30b0eb06b5d6f0eb0e30cb001619601612603b00b06b00b006c02c1ac06c00c02c1f60260000b40edbef40b01b0030fb06b13309300b04981d612607584981d61260116616126ecb865824c01b03ac763c049a0c30024c186012600306b005835806c18600309300b01d9d8700b09300d8018126800b0bb0809805812600300b0bb03b00300b06b00d83580d80180583ec04c02c009301c6049805824c0d601600d80000b1db031802c0718049805824c60c1ac02c3661c600b03b06300005838c065801601d60e300d805806c02c3660c60000b3ade00830930083405ceaf824dd570eb012600d849806c04986584985d81d80d861a09301b0db049a809849a01b09320303b01b1b3093402604980980160049800c02dd470c300b00ec0160d601b131e026000b0200126010185d80000001264807805841261018058049865804980585d80ec02c0d601600d80002c3ec02c126196000b00eb00b18306b00b0d9871802c06c04c00b09307180cb002c03ac1c601b00b00d80586cc04c000160c303584cc09303b00300b06b00d8358126026604981330049801805801805804980585d80581ac02c266026016049800c02c2ec0ec00c02c03580d80180583ec04c02c006b00ec02c1ac005849800c02c076006016001ac06c01606b01d805840760160360160061f601607600602601618600b0009300b0c300b01b00b00d60360260160003581d805812600300b01d801805835806c002c009980580ec24c0ec30cbcc1260d618603b06b0000001004cc02dd1f04980586180ec02c1ac646035804cc202601601d80581d805801d80581d804c002dd2700180580ec00c02c1ac03606b013000b012600b093401617603b0bb06b00d835801804c00c02c0d600b0019005849ba2e006076016049800c02c0760060160d601b00002c4cc0261f601603b013002c30c01613301300b104980586180ec02c1ac366016036026000581d801806c0126003b00d801835800183580180580003b000360000009981d800d8358000006c0013301b0dac3cc32c0160eb0002c24c02c3ac0760161b62e300b01d805876c18c000580e3032c00b012601686d8058b8c38c01603b00b0ed83180000b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := rdLv WT 10 48 0xec04c030043f0009273b01300d190043f001cec04c03008010003e73b11300c02004003e5cec04d3500801000f973b01300c020071b001cec04c03008010031a73b01300c0900400abdc1344c03008003e8e3704c0300801000fa38dc1344c0300801000fa38e31904d1300c02000fa704c0300801000fa509c1344c0300801000fa50a31804d1300c02004003ea11300c02004003e82873b01300c0200400c5cfa83b01300c02005cd000fa83b01300c0200400a19d4604c0300801000fa70811300c02004003e9cec04c0300801000f93ea0ec04c0300801002af3ea0ec04c03008016fc0073b02000c0200574001cec04c03005740000d73b01300c0900574001cec04c03005740009273b01300d1900574001cec04c03008010027f744c03008015d0003e9cec04e8300801000fa73b01300c02004003ea7f83b01300c02a0801000fa8c591300c02004003e9cec04c0300801001410a20ec0801300c02004005060ec04c03004005040d73b01300c0900400505cec04c03004005049273b01300d190054163b01300d1900400505cec04c0300801001414fe0ec6f41300c02004005060ec04c02004005065973b0135000200400505cec04d4000c02004005060ec04c0300400506587
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1486 958 0 0x1d805806c02c32c00601600d601600000d880580360160068058003b00b080d8016800c02c03b00b01b00b020360160006c186e0002c06c02c06c002c32c0060160d607601603b00b06b001b00300b07d8098000b01d8faf8f7796fbd02c0ac00c46d0f30056061780063930f300ac0400c10c036006206006ecf821b95e816801881800c36c00340b0309c000c06b102c000c065800c3ec01d801805800d800c1f6000c1ac00c02c0003005806c00c002c00619600300b00ec02c0d601600360060160fb01300b0003600b0036026001603609300b01b06b01b00b0006c06b0001612607183183ac3cc32c3cc832c02c03cc32c3cc0f6126418c000581ec049800168661260161260cb402c24c52c82c24c32c24c0e30eb0798658498a58024df2f7bfc0161d6001641b079824c00016879875802c24cdec24c52c24cdec02c3cc3ac32c0ec0e3007b438c1ed0e3171871807b01c60eb7c7c0e30db06b13300b00d90930cb06b20303b40060d60db0e30db00d67b61d60d6805800c32c0000d600600b001805849832c01ec02c432c02c0361ec70eb0cb01d832c36c036032c06c3cc32de7700d86584587187581c66f60f61c6003dbdde6f687183daf6f9bd80e301d80e3393071879871a1961260d62660d6f5f81d80da05bcde00306b400c0160d626601603601601b06b1bda1c66f61d6003586580d8019bd801805a006b006cdec00358e6d85706b400c02c00c02c6f68659bd87583585d8358999bd80035838c035880c1ac0769bd835bd3ef47901824c0d6049800c02c01ac01b0bb00d60bb4fbc1acbdf00300b00300b001409303580049805803586cc06c30c0035830d3e741ac06c02c06c02c12606b024c00601600d600d85d806b05da7be00601600601601ac04c00c04c00c2831018606b430c1ac28300180581ac60c1ac30c01b006181d81ac1869eb81ac266006016006016406802c2ec002c32c00601606b00b03b00300b035806c1ac06c00c02c1f60260002c32c09307a1c38c3ac24c52c3ade7f038c126041d61461d600518758358b580758dec0360035bbde01b06b00b775c32c24c0d626603b37b21260166f600306b779c00c24c0e30cb024c3acdec24c52c3ac24c0761260eb795c0ec2ec1ac0361861d600b01b0db01b093404c1ad00b4bdde4f40360160764060d601b1b3024cb5b80580d6002c24c00601617603b00b035805803601600d603600b00d6013100b06b00b01b00b0030fb00b0024cb5780581ac02c0024c02c30c07601606b00b0d980d80583580d8098058000932cee01606b024c00601617603b00b0358058036000b002660130263049920d600000022660d60131824cf1b9e2f00b789c1ac02de0f77dc06b00998404c02c263049966f279e0160d6413c026002c4c600300b0c301d8058c1835805803601606b01300402cf0fbc0e1761861d60d60761d600b42ec0161b65c60763b600b0e32d4e101300b0358718e4c02d06d80581ac02c3060260160003580d805835a2da00b45b2d3e20ce2026005a2d806c02d17180581ac02c0360161b30130001612681ac02d06740d600b01b1b30932d2e01606b024c00601617603b00b035805803600002c4cc0261f6013) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := rdLv WT 10 48 0xec04d7500d190040073b01300c0123c00035cec04c030240123c0073b01300c020040073dcec04c030080123c0073e0ec04c030048f000d273b01300e950048f001cec04c030048f0009273b01300d190048f001cec04c03008010032173b01300c0200400c81cec04c03024010031773b11300c02005cd001cec04c0300801c7c0073b01300c0200400c79cec04c03464012380073b01300c0200400c75cec04c03024010008c73b01300d190048c63b01300c0200400a4dcec04c03464010f594604c03008010028c75181300c0200400711e8b5181300c020040075181300c02005c3001d4604c030040003594604c030240100194604c03008010029075181300c0200400a39d4604c030040024994604c03464010018ec04c0300801001c473b14604c0300400035cec5181300c090040073b01300c0200400a41cec5181300c010009273b14604c0346401001cec0800300801000e373b02000c0200400509c2044d35008010018ec080133dc020040073b01300c0200400c71cec04c030043f0000d73b01300c090043f001cec04c0300801001c073b01300c020043f001c083b01300c010fc001b1cec04c03a28010fc007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 2050 1011 0 0x30c0ec00c1ac03608600a00d8018b4ddc706b00b06b00b480003666780581ac02c03619600300b00d600001b06cc02c06c402c0d601600d805c27e09300b000d601b0000b0eb0cb0db0cb00b065a0160cb847c01617603b0bb06b00d835801804c00c02c1ac00c016003005832e13700306b00b00d865800c02c03580001b00587d80580d802c30c02c03600b44b6016186016035806c02c036000160d601601b0cb001805806b00003600b00d805801a016001b0c300b101b002d00180586180ec02c101b00b0003600001619600300b0bb00b00ec01600360060160fb01300016024c1ac01613301300b024c00601617603b00b035805800d80180583ec04c02c006b006c02c006c1260160360160360d6000d80d60002c06dbe3e00690180188d81e6000ac0006032c0061f6003b00d801835800183580180580000c01b003000b001865800c02c03b01ac02c00360060160fb01300b000c1ac00606b00ec02c1ac0ec00d6076005835800c02c03b00b1830006b00d801802c06b002c06c0c9f001607600b099809805812600300b03b00d80583580580360160d60360060160fb01300b001ac06c07600b00ec0d607600d603b049805807601601ac03b01ac0016003b01b06b01b06b01b000001d81ac02c1ac02c03b00b06b00d805a0760d6000000327c07600b00d801802c41ee03601600606b0030cb00180580760160d6016001b00300b07d809805800606b0003b01b0306000003600f0c01d8c18101b06b0000000406c24c19600f7057832e06f1ec70eb0cb00ec1961b601b01960361e6196806c07b0cb07b0833e0bf81fe06707987580ec3ac36c0361b601b0f306cc3cc0cb403607981d87581d875824c06c36c06c36c6cc1e606583cc32c1ec1d607b01b10f3825c1ee05f0e301960f619705b81d603b0cb3930db0cb006c1960360cb0d9832c06c3cc19702b901b0cb0076000d883d865803b00000000003636602006c0ed80d83d80d83d8001db020f681db00f61053a08f0076003603660360f631fc00da1e6401b0cb01d801b393079803b1c980d8798001b0d980d879903d879832c06c120cb0001d800361b3065903d86580d865803b0006c41ec32c01d801b000000008001d801b000015401d82400000063b80d81ec32c0160eb000b00d805800c02c06c24c0760060d601b00301b00300b07d8098000b0001d800360cb23b07b0cb06b00b06b00b00000036366100d8076c1ac24c0ec24c000d983583183583183d94d83dbb7e0d60160d601600d94d988701b00b01b00b000d800b01b002c06c02c0006c24c0ec02c07601600606b00b001b00300b07d8098000b0001d800360cb23b07b0cb06b00b06b00b000020000ec0000360067c1c536edb835805835805a400006cc6707f9c3cc1ec4060f30e307b01e60a357dbc3cd40ec01e60d601e61c640fe7879805603b7bfc836056076838df67000767260f301d835810f30718e4c5c6726002e302b0e3079871839307b0db05c61c683cdbf70e33931fb71107b02b7d7c2e3015871a0f34abc38c7260561b6880560f605662b8ccc428cccc035806c33303585d85ac01addaf0eb06b19981adcbf0eb0051b0fefab8ccd30706b16b06b313c00b099809805812600300b00ec02c0d601600360060160fb01300b001ac07601601b00b0cb001805803580580000360d98058401d805806c02c06c02dfa7049805803580586cc06c02c1ac03600005875865805832d00b065befe00b06b01d81ac0360d600601300300b06b003005800c0160eb0cb7e7c00c07601601b00b0cb0018058035805800003600b0fb00b003b00b00d8016896c02c1ac0760160d60161b301b005806c0000b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := rdLv WT 10 48 0xec04d1300c020040064e0ec04c0300801002a273b01344c0300801002a283b01300c010000d509cec04c03024010014273b01300c0100092509cec04c03464010014273b01300ea000400509cec04c03a70010014273b01300c02004fe001cec04d1300c02004fe0020ec04c0300801cb00073b01344c0300801cb000804c034d4020040038dc1344c034d4020040038e01300d350080100142704d1300d3500801001428c601344c034d4020040083b01300c010000d5e1cec04c03024010017873b01300c01000925e1cec04c03464010017873b01300c020072b001cec04c03008010032a73b01300d190040083dc1344cf700c020040073b01300c0200400ca5cec04c03004000360d73b01300c0900400835cec04c030040024a0d73b01300d1900400835cec04f2800c02004008360ec04c03c9c010020d73b01300e5b00400835cec04c0300801c980073b01300c0200725001cec00c02004000a0e373b0030080100028509cec04d7500c010032473b013a657500c01001cec04c03008010029873b0135d403008010029883b013c8d7500c020040083b0135d40300400035cec04d7500c090040073b01300c0200400c89cec04d7500c0200400c8a0ec04d7500c01000927
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 1627 1069 0 0x7980181d801824c076186024c02c26602601606b03b00180580180ec02c03580d80180583ec04c001603cd03b09300303b00307980ec30c94e28702b03b00581d8058003b00b0800ec24c0ec02c0ec00306b00d80016081d805801965c4ff0e3bfee00b01300b2cb00b0c3000b1db049805824c0160360161260d601b20260160358000b25389dc0ac0ec0160760160760016003b09303b00b03b000c1ac03600b0358495c04c02cb2e26f02b03b009802d01300b00ec02c0ec009801600ec96c0ec02c0ec00306b00d92770130002c3ce26702b03b00160760160003b09303b00b03b000c1ac0360d61f6026000b225f86fc3cc026002c3cc02c30c002c3cc02c0ec02c96c30c02c07600b1830d980580d80980625786ddfef001619601601b00300584980ec02c1ac0360d60360060160fb01300000583cc32c0ec1ac07601607618600301b003005801865800c02c03b00b0358058006c00c02c1f602600002c0f303b0cb04981d83583cc1c65c60761860f67f9c3cc007b075807b5c3cdac1ecdac1ed0eb093020f6832d351c079832cccc32c68c0acfe78798041b88bd43ac0561d604353930eb41b02b09341b006cd6c036a9a8e0cb03cc0ec0eb06d9718658d184986d9ad81e60361d619617606b0bb01ace2c2ec69f80a0d603600301b006b00d85d806b005800c02c06b0032d30c3035861800d66861868358d9824c06c01ac036186001ac01601b00b0cb0bb03585d80d670617601ac30c1ac06c00603600d601b0bb00d600b001805801804c00cb4c1860d600c331b21860d60c331b0c30359efe69b80d800c06c18306b0c300d8030c02c0d600b001805835801619601603b0030058006b01b00300b07d80980000b0bb002c06c0060160d60760060d600601b06b01b00300b07d8098000b0c1835805835805806b002c1ac1a5e00b01b00180d83580ec02c006b00d8018000b04981e61260fdb99981ecccc1b6093075824dbff0cb09301b60935bfcccd4adc1ecccc24c52c24cd27000b09980980581ac06c00601617603b00b00300b006c02c1ac06c00c02c1f6026016003580d80580d80583580d1700b006c02c2001b0bb01d80581ac02c06c00600358203601600600980596196ef00b06b080980058d9824c02c30c07601606b00b00d88098058000d60360160360160d600058006c2ec07601606b00b01b0030005830608098058036016036016036004c00b003618603b00b18301b00b01b00181ac04c000580d801607681617618600b01b00b01b00b06b0002c00d85d80ec02c0d601603600187d80980580d600260162c32dce0160d600058d980580d805861876c02c60c1ac02c03600b01b0130000b0cb00b00d801802c2ec07601601ac06c00c02c1f60260002c03580d801802c00c32c00601601d8058358058006c00c02c1f602600002c0f61c607b0e355101879880e10f2e30e336b07b03b035a82ed335c0d63e5e836056838c01580ec0061c6076015a99ae0bb02b06da0bb01b001b6006c1ac90c32c1ac18c1ac18c00361f6196201b06180d80db0c300d801b60361965a60cb1b3433e2661965a619600d80980d832c000b01b00180d83580ec0d601b00301b00300b07d8098005800c0c6832c02ce4c06c1ac06c6cce4c06c02c06c6cc1ac4cc0cb05d806c1ac0ec00c1ac036086006c1ac90c32c1ac02c1ac02c0000362196036006366100d830c0360d609306b00d8f180283660d62d3773c1ac02c1ac02c0365a6c4b80d80580d805806c016036001603600305d805807600b035805800d80180583ec04c000580d80986580d80580d83ac36c00c36c0363660bb00d83581d801835806c10c00d83592186583580583580580006c432c201b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := rdLv WT 10 17 0xec04c03005d40000d73b01300c09005d4001cec04c03005d40033173b01300f30005d4001cec04c03005d40009273b01300d19005d4001cec04c03008010032f73b01300c0200400cb9cec04c0302401002b473b01300c0200400cb5cec04c0300400034e373b01300c090040038dcec04c0300400248e373b01300d190040038dcec04c03a7801000e373b01300e9d0040038dcec04c0300801001937
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 1126) (nx := stop_x_6) (rdH 398 9 11 724 1115 0 0x71607612601603b00b049800c02c03b035806c1ac0001d83b6016101d9a18ed84980580ec02c04981ac02c1ac07606b00d83580ec00002ce2c0ec24c02c076016093001805807606b00d83580003b00587d80581d802cd0c76ca0c02c1a18058a0c12601612603b00b1830d980580ec00002ce0c0ec24c02c076016093001805807606b00d800100b03b00b01b00b003402c01d98d81d85060160c6d03b00b0a0c00601601d805835806c02d03b00b0001d8371c00166a60760002c32c0060160d607601607600601606b00d83580d80180583ec04c0000b099809805812600300b01d801805806b01b00300b07d809805800d668600ec02c03b00580ec04c002c0ec12601603601609303b005835806c1ac03b01ac000580d8018005800c32c00601601d805800d80180583ec04c000581ee1ff807df47009300b093001600c620160c603b00b009301d801835806c005800cde383180581ee1f7805c024c0c600163b61260160024c1ac0366f7c18c000b03dc3df00780498002c18c076016012603b00306b00d80016036006016404c02c00d153c3cf0038576005861805a57600160c600580ec02c00601607618603b00306b00d805a57601601b0030001607b877c3cc00930002c076016012603b00306b00d83587d831800b001914bc3ae0f3002c30c000b1db0f300b049802c30c02c24c02c60c3660160360c6018a3e1cf7ffc002ca2f8798800b03b001805801805807600b06b00d83580d80180583ec04c00160f3) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1 ++ stop_d_7_2 ++ stop_d_7_3 ++ stop_d_7_4 ++ stop_d_7_5 ++ stop_d_7_6 ++ stop_d_7_7 ++ stop_d_7_8 ++ stop_d_7_9 ++ stop_d_7_10 ++ stop_d_7_11 ++ stop_d_7_12 ++ stop_d_7_13 ++ stop_d_7_14 ++ stop_d_7_15 ++ stop_d_7_16 ++ stop_d_7_17 ++ stop_d_7_18 ++ stop_d_7_19 ++ stop_d_7_20 ++ stop_d_7_21 ++ stop_d_7_22 ++ stop_d_7_23)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11) stop_l_7_12) stop_l_7_13) stop_l_7_14) stop_l_7_15) stop_l_7_16) stop_l_7_17) stop_l_7_18) stop_l_7_19) stop_l_7_20) stop_l_7_21) stop_l_7_22) stop_l_7_23)
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1121 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := rdLv WT 10 48 0x3b01300c02004001b41583b02004c03008010006d83b01300c1a008010006d83b01300c02004001b4fa83b01300c02005800006d83b01300c02004001b43683b01300c02004001b49783b09604c03008010006d83b01300c020042d0006d83b01300c02004001b45983b01300c02004001b49583b01305003008010006d83b01300c02004040006d83b01300c02004001b56083b01300c02004005546d83b01300c02004001b47e83b01300c02004001b49483b07004c03008010006d83b01300c020040024c6d83b01300c02004001b44d83b01300c02004001b41283b01311003008010006d83b01300c02004001c46d83b01300c02240011b5cec04c03008900006d73b01300c02240010006d83b01300c020040045dcec04c03008010006d45e0ec04c03008010010473b01300c02004001b50483b01300c020040010dcec04c03008010006d10e0ec04c03008010006d5960ec4981300c02004001b60ec04c03008010008173b01300c02004001b48183b013008010004263b013008010006d109cec04c03008010006d10a0ec04c03008010006d55e0ec04ce9008010018ec04ce9008010006d73b0133a403008010006d83b01300c02004001b6a383b01300c020006d245cec04c03008010006d2460ec04c03008011b44673b01300c02004001b4468
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1121) (nx := stop_x_7) (rdH 398 9 11 4211 0 0 0x5d60d607600d607603580ed52601d83580ec38c1e61c600ec06b17180d975835807618303ba9300ec0d674609303b01b00035802c036402c1401d80da258498a203b201b00ec06e0ec01b013553101b06b101b00b03b1e5c76f003715641001b45580360d601b18dc1e62cfa40406c02c01df81d86ce726087c000d86cc06e80c01b0358175824c1ac06c000d6016ad6035806c02c06c0d6216c06c0d60361c63930e30bb01d85d80d62e301b2eb00d65c60d60165c60d65d6006b0c1835c05803606b212606b00b6d300d600b06b026603f800b2e1260161d637b0eb0071c0ab806b026600fe06b005a03b0001ac02c03601691680d6049805abd8012603b00b06b00d805aa980d805a0ec04c002d0d60c6000b01260058c5e12601604980583ac6160167260d601606bcc2c01609300b12d831800b01b0058049912c01604983581d8035b9d8035813303b0024c2ec0761760358b8c0a7806b026601d8049835805803580d804c03b00b00d80580765d600ec02c01d8002d61607600580ec62704980589ae07601601d802c31f06b00b0b8c01603b00b0ed81d80a01644b09300580d601b00b55301b00b41d809807de1002c80c01603608fe01600ec049802c000d601d80581d80d6003b09980760049a401d80d62e306b2eb06b00ec099807606b5031914c02c0761d9c02d60c0ec00b412601620d6016406c016aa603601683b0130002d0e60c60064e2005875824c02c80c2ec02c5c607600b0c5c1ac02c2e3005a9181d805a3cc18c02c003b005971802c80c016106b406c02c06c02d9ec0337835813301b0024c4cf06d875e0358b8c06b806b026600d8049941ac81d81ac016036013006c02c03601600d80583580d805801b0016aa3006c1ac03630f824c02cbac5c601606b00b0006c02c36603601600d80d60160d60160d603b00d805aa980d805a0ec00d600583580160d601601b00b035805800da258424c0bac1ac06c016012603580360160360358001b099803600499758b8cbad20358001b026600d80d600b00d805aad80d801674609300b407606b00b55301b00b41d8098005a10c18c0025c400b0e3049805898e0db00b0358058b8c06c02c06b00b0c18318058003600b2e3005803580361f6006126006d6e601b00309301b0030cb001865803b393057e0006c07d800609300b00760003601606b00b0126036896804c016b26006002c12600b43d809800b080ec02c1ac036016aa602601683b01304ff080058c0e19601621b00300b07580ec02ce4c38c02c0c780d802c86c00c02c4b60260160018024c01643600644b00581da00b006c3ec00d28c076001b62d800fc06c00c3ac0061d6007640607601617f82b70003603ec00d807e824c06c02c0006c02c0d61403601d802c076002d7a602600580ec5ff079805894e07601601d802c2f70db00b17180d802c0760161db0130005a09300b01b00b06b00d805aa9809805a0ec04c0fdc2001640601603b047700b007603612640ed0058006c04c0d601b002c01b0fb001d806d176003701b0bee00315fd200e5c0ec02c2ef055e0006c07d8006e03601d800b001d802d126026005807601607601601d806c02d54c04c02d07600ec00b03b000b0eb11980590181d805807600b0b9cecc02c5c603600b01d805a6cc04c00160d600b007600b20300580d81ac03603580760036a7b00d80181ac00c38c0061c600ec06b0003603ec0030359d1824c840ec0006b0a00d800b00d800b5d1809801601b17bc7260165d603b00b39301b00b0006c02c366026000b41262eb01d806c02d54c04c02d076026039e1002c06b00b003672601600368961262801d9003602606b00d805a006c3ec00ce8c000da28c0360060d6036179c0062bb803b01ace4c10b8001b01f600181ac03600b00d805803600b42980360d600d80580d80580d80580d80580d805aa9809805a0ec00d801603600161c639300b127c07601606b00b0006c02c30602601600d80d600b003600b06b00580930000000000d7076000000024c02c45f01d8058051c06b04cc41ad00b000ec000000000daa9800000001b0b8e00300b00ec02c2a7000d81f6203680581ac03601603601603601603601600d805aa980d805a0ec035800c02c03b00b001b00300b07d8009300b01b00b01b00b003580584cc0036016006024c00601601d80581ac02c00360060160fb01b1005800c0d644b049a0cb04983ac87181260eb0932630930e30932630932258884987590930e34412644b049a28759438d09324c601dc12644b14bc32c80c3ac0ec32c0ec3ac80c32c1ac38c06c32c06c38c1ac32c1261f61961f6196093225809301b0cb22580d865809344b40162ddc69911802d6ec469811e093512c24c02c24c52f0cb00b084e1eb875853e0a5c1e704fc0cf04dc38d0935bb24c71a601dc08f049802d01d885e0d601b06b01b00980d80581ac0160360498044b049a0eb21c60260c60260c60260c60260c60260c60260c68896049805849805849805849906320260cb04983ac805871922026002c89629786590187581d80581d8759018059c9835a1c60360165c603687183580590d80da0261f60164b61f680980d805a45a01609300b44b4016b36026002d1160260016865805912c24c02c3ac1e7805851e1c6023e06388404c001689601680ec02d06b00b203600b55301300b41d8098802c049802d04061764bac3ac2ec0760c303b0c303b00c303b0c303b28759080c2ed175a81d90c3103b0eb210180ecbaca2002703b5c343ac24c2ec24c080c2ec1ac80c06c2ec06c80c1ac2ec0761f61761f6120306b0bb03b0901803b06b0bb50058b871b607600b5c311b6015d03b2875883e076016076406176016143841e13f81172eb043c0af40ed70c861c6d807601380ae824d005835806c1ac06c0260360160d607600b00d80581d85d601d8002d1d602600580ed079805a07601603b00584ee1b6016171802c0760161db01301402c89612601d805a0d6016406c016aa602601683b0131100590180580ec24c81da00b01b03b01b06b01301b01303580ec00b00ee30c001da30c009e03b41e690181dae1806ae07601613786d84ce17197586d80761db03b8c30013c0ec2ec0ec2ec97587590185d903b0bb01303b013003b01303b01303b0eb201617603b00b45d601681d901301d80581d805901880760160764404c002d0eb09300b09302030bb39306b10180d80597180d880c1ac02c86c06c80c04c3ec02c96c3ec80c04c03b120300b55a30130005a26c04c002c3ac80590185d805903b04be10380581072eb108098002d049805ae1805a0d6016406c016aa602601683b01300b01d8802c0ec0160e4c60c1ac60c1ac60c1ac60c1ac1c992881ac1c9aaa0d6460c03781ad6cc00000e4c1ad1d1a0260c60260c60260c602606b00b06b00b06b00b06b00b16cc8cb2d9805a3a32402d6cc1196026021c02c06b402d4e4c02ce4ce8d2a5402d06b5b301318300b460e32c04c1ac037810e01606b00b0e8ca5000d600b06b085c02cb8d6ac0bf02dc3a3240035805ad98035805a06b119603606b01b0e31c9871a0db41df01b00b02fc05b801ac3060d719600d81ace8c126506b20760006b01b005806c02c006c005a38c04c00b00da3a300b2eb171805a036016001b00b0d98098002d0498bac076016b56036016aa602601683b0131005806b0058000b8c6cc06c6cc06c01540171a03646cc406d05c6088007c06d6acbad16cbad01b516ca0bac04c06c04c06c04c06c04c006d22d805a2eb00b035c0360162d5916602600d80580d80580d80580d8058036016b5608b3006c023805a036016a945b402d4b8c02cb8cbad00b39302fd6cc0b7406d6ac04c6cc02d1b38b30130036007c04700b01b44b093140bac06d16c82eb0000d835806c02d00d80580371660001b45980360d601b47469758b8cbac06b48029c06c02c01b0d980dc59803606b5730130016863013000b0e31c9805a0db00b035805901b00b035805860c04c00581ace8c12601680ec02d6cc1ac02d54c04c02d07602601601b100580d802c01d8000000000d8ad300d8800c02c03b00b4003607d800bc000036006aa60001b00321b44b01b00b400601601d805800d80180583ec04c00b56980d802f00b00d8059001805807601680d8058006c00c02c1f603601606b1402c8961260076006c02d54c06c02d0760260160024c0000000035bbd80012648058406b04cc005e0000035c1d800d64368960d677b0024c900b003580584cc04c4016009300b407601606b00b203601603580584cc04c02c03600b024ca01640ec06b00d805aa9809805a0ec04c02c03600b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := rdLv WT 10 48 0x1300c02005480009173b01300c0200548000918cd81300c0200400245cec04c03008010033573b01300c0200621001cec04c0300801000cc73b01300c02004001191483b01344c03008010004683b01300c0200400119b583b01300c02004001182883b02004c03008010004683b01300c02004001189783b01300c020042d0004683b01300c02004005804683b01300c02004005544683b01300c02004001f84683b01300c02004001189483b07004c03008010004683b01300c020040024c4683b01300c02004001181283b01311003008010004683b01300c0200491119cec04c03008002444673b01300c02004002444683b01300c02af001001cec04c0300801002bb73b0030085e0040063b01300c0217801001cec00c02178010004673b01300c02178010004683b0d700c020040063b0d700c0200400119cec35c1300c020040011a0ec04c03008010033473b01344c03008900040083b01300c0200400ccdcec04c0300ab70040073b01300c0200400cc9cec04c03008d50040073b01300c02240010b40083b01300c02240010015583b01300c0224001245cec04c03008900004673b01300c02004001b51483b01344c03008010006d83b01300c02004001b5b583b01300d35008010006d83b01300c02004001b4288
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1121) (nx := stop_x_7) (rdH 398 9 11 4454 266 0 0x3b00b001b03ec0076006c060f8018058000d8afb02b3c00003b00081000ce03601643691600076006c100180580187d800ec00d80018358018058001abec006126000c048b003000ec00d908017c00c24c00c003b0000006c12600300b00ec02c006c0fb000006c579806c00c1260036016603a45800760001b00321b00360064b6006c00d12c000ec000001b049800c02c03b00b001b03ec00000360060016a45800760001b00321b00360064b6006c00d12c000ec80d87580d800001d943ac07610181da01b4200ec24c076203001d80d80760d60001d83580ec406000000000076000000d801875800c02c03b00b001b03ec000001401b00321b093000ece4c00d801971801b00321b00360064b6011fc00d801849835301d8126001d8024c9ff03b093003b0db17184980761db049803b04981d824c1ac03606b01d84cc0760d680581d80d607600b00d80581ac01da126007609300ec12607b2e9cb7f01b06b01b06b0049835805835805bc181260765a3962e03601603601612778612607600932030bb09317181d849880c2ec09306b43cc09306b0e317184990d824c4b609300ed12c04981ac036035800360126299c3ac1ac2e30359c981ac000d86cc0d6006c0d635301d80d824c006b003601606b00367260d6006cd4d03b00d80d60360358003606b0eb1c983590185d8358b8c0ec0d6000d86cc0d6006c1ad04980d83580360035801b00b035801b41ac006c126280ed03580d835803603589980d80035880d806b00d80d60000d81acaaf079835a0360d6003601ac9f703b06b003b0006c36606b00360035803b0058007601260164f381d805807600d601603b00b0ed81d8005909300b024c016001ac02c2660260048b802c035805835802c06b00b7730024c02c035805901b00b01ac02c266026000002c09300b2030bb00b17181d8035805a9181d805a3cc1ac02c01d800b01b00930076001b003049805803b00360d600009328fc0ec24c00ec001b07d824c00d849a2580d84981cc02600b78b00300160930b0f15ae000b101d805835806c06b00b0998098805801802a9c24c02c43600601628dc3ac02c4b381d802c38c03601643600601625b0130005a25802c1ac00c1ac86c0160d60160d6076802c01b0fb01d8001b001807e824c06c02c00d81ac0260d601606b006c3ac0061d6406265c00ec001b01f6001f8d8e406c03b00580ec02c0ec0002ca9f079805939e07601601d802c36c03601603b00b0ed8098002d04980580d805835806c06b00b0998098802c0d6001606b01d81bb805803b01b0932076802c01b06b01306b013035805835801600d87d8815fe076006c00dca9700194ee37b9271c4c7801d8003603ec003701b00ec016103b00581d8002c0ec1260160360160d601b01ac02c266003b06b03b000b0eb11980590181d805807600b3b300d80580ec02d366026000b203005803b005835805835806c01601b00b01b00b06b0000b2a3c7260165179a98058b8c0ec016726036016000d80586cc04c0016824c6a603b00d80581ac02c266026200b0006b003672601600360931400ec06c1ac02c000d601b01ac40760003600606b2a1c0060d651381d835801d8d4e0360d6003672603601600d83ec0d6006c1ac0498006b00000001012600ec02c01ac1330017800000d75560066741ac02c01d8000000000000036006ed600360060093001805935e00ec02c006c0fb0017865701b402c1ac00601601d805800d80180583ec0126016036016036016006b00b099801b002f005a126016049801d805801ac02c266026002c093001805940e07601601d802c006c00c02c1f603600c8e016001260d60eb20d6000012607604990181260360498358000000000049a2875941ac209301b009344b00093000d6000000001260eb201600d609980049a40601acb8c0ec0003590d803592d8006b44b1049835812601ac824c80c1ac80d03584cc024c1104f3835901a0934a41ac8998359271c80d035802e81d8126203075824c1ac80c2ec1ac81d81ac09303b13303b06b03b13303b006b03b43ac09310185d803580d85d80d90181ac0761f61761f61760093035a0760d62030bb0441ac00ec1ac4061760761260761d62440603b35303b06b4407606ee4060362030bb03b000f000012600001ade6c00009300b006b04cc04c4cb898f00b20009300081006b2e324fc000b8024c0358009300006b00b79b001ac900b06b13301b00b01b00b06b03b009300d649f81d80210358076000f06b002e301d835812600ec035804982e30441ac07612607680b8c0ec1ad100ec001c0498000000006b79300024c02c03b00b006b04cc06b03b00049824dc93f001ac204000070004980000003580581d80d600007601260d64060760d681d8000d601d876c0d600ec024c003580000000049805807601600d609980012612030003590d803592d8008ee0d601607600600ec00607b02b03b01b06b01b06b00126003b00343cc03b0032030bb01d97181d87190d80ec4b60001260003b024c00ec000000000358000001b0024c003b000000d600d8024c06c1ac00606b01b03b01b06b000004980180760064060160d600600d80183580590d809300325b0000000009301b00180d8006016006016006016006016126200d824c00c06c00c86c002c01d80000000001ac000003600049803b000001ac000ec06c1ac06c1ac06c000000ec24c076203001d80d80760d601643600764b601d80d60160d60160d600ec02c1ac0360160762035803b101800000003b000b06b00760160760160d607600b06b0076016076016a460760168f300d60760049800c02c03580580360160d60360060160fb03b10000005800d8006036000c02c00c02c00c02c00c02c86c00625b00300016001802c00c02c00c000b003b00300b001b00183ec00348b0005800c01d8000000000360075560000001ac000001b00190d806c0d6003b00000000036ed6000000006c000003580190d81ac03604982eb007771600ed71601d84980ec32c12619627b846f003b3930db0b3c2e32eb0db00ec3b607771601d824d12c03b06b00d81daa980ed07603b01b402c0ec835884076402c1400ec12601d889645f90ee41380d83580d83580980d80980d8fbe8960d60160d60162c5c4181d8e0e36780d80580d805ac5888303b04981d8c7e1962e7886c24d12c32c80c2ec46717181d87be2030bb10bd0f300b43cd2030bb00b3930e30b1c2e305dc38c86c0ed74c4b61872f601d81260bac00dd91801b59180360d601b0cb04983ac5c61d67260367460006c36603764600d80d62eb01d8003601606b0036016726016006ce4ce8c0360163a3406c12606b207c03680ec06b01355306b01b83b011035805ab180d603674638f867720d601683580d81ac42580d81ac06c32ce4c24ce8c24c5a70a6e1d60db0eb01ac5c6037c106b00b4801ac3060d6fa600d81ac81758f3e00ddfd801b5fd80360d601b0eb1c987585d97181d97581d90185d86de726089c000d86cc06efec01b035a09301b06b0006c02c0d6006c80582801b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := rdLv WT 10 48 0x3b01300c02004005549383b07000c020040024dcec04c03008010024373b01300c02004004cdcec00c020040024c7e73b01300c02004008e9cec04c0300b390040073b01300c020042d0004d83b0130500200400135cec00c02006050018ec04c03008018140073b20400c020040063b01300c02004001cdcec04c0300ace0040073b01300c02004003e81283b01300c02005800001283b01300c02004005541283b013008010004d049cec04d6b00c020040073b01300c02005e6001cec04c0300aa900400704d5900c020040063b0135640300801001cec04c444d4020040073b0131100300801000fa83b01311003008016000083b01300c0200400b19cec04c03008011c80073b0131100200400165cec04c4400c02004005560ec04c03008010b4001c60ec04c0300801000931c60ec04c44008010007173b01300c0200400b0dcec04c03008010033873b01300c02cdc01001cec04d1300c02004002460ec04c034d402004002460ec04c0306802004002460ec04c0300801000913ea0ec04c0300801600002460ec04c0300801000910da0ec04c03008010b4002460ec04c0300801000911660ec04c0300801010002460ec04c03008010015524601300c02005480018ec04c0300801520007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1121) (nx := stop_x_7) (rdH 398 9 11 4623 390 0 0x118c3ac06c03b00058000ec80c0ec00c03b0059d9806c02c0760169b30130001601d80181d801802c03b00d80590d801805896c04c0016007612600600ec80c01600000003640060160003607d800006c4e580aff00415c800003970003b01c6196800003b06588cc32c01d8718dcc38c200000000ec80c000760d601d80d800403b06b0000ec08c60e3432c80c2ec81d85d80981d809801d80981d80981da23191980585d80ec02c38c5f601681d901301d80581d805901880760160764404c002c0ec10185d83587180d80580d87183580590d80d90180987d80592d87d90180980d900b06b00b06b101805a599018058000360061d600300b001b03ec000000ec10180003b040601d8000000d80190d800764d8d400000ed201600760168d8c02c20000000a00ec86c24c0001d835807603601d90d801d92d801d90180000ec003580000126000ec001ac86c00ec96c0024c00ec0001ac000000001d805971801ac0ec00d61c60030e3006b05c60d601d83ec0eea0c00ec1ac000ec3ac12607640603b17181d8000d60164060160a003b002726000000000d6000000000d81718000d6001b00001c98220d603639303b20303b00d835801d83581d901839304401b06b0d6e00ec39301d880c0ec06c1ac06c1ac06c00ec1ac0000ec07260d61d60d600ec40607601ac200ec24c076203001d80d80760d60001d83580ec4060000000001d801c983580d81d80d83587d80d87d80d817180d8039305c67261718883580d839300760880360d6036357839300000d603930000400d600d80580d80580d80580d80580358803606b01b0058072603581d80d64060167260006b21b006b25b0003580d80d6896016024c00358000012603581d80d6406001ac0009300006b2000049803b006b04cc01b006b44b06b01b006b1bd9c98035802c0d66f606bbb30059bd80ec0006b402c1ac01b06b00b0cb049806f603584cc1acdec000d60360d60368359bd80358058e4c00b06b00b30b01d805835806c02c0360161b301300160d6000167b38658058126061601672601609300b12d8998077f802c12603612600b01b0016006c001600d800b5d5809802c01b2fb01d8059c980d801800360161b30130001679b865805886c00c02c1d603b00b00190d801805896c04c0005835805801b21b00300360001d81ac00601601d80580d81f600000000000d872600001b00580d6035fc06c02e30cb006c80c3ac0ec32c0ec3ac80c32c06c1c601b0cb01b0e301b0e300d835871806c1ac06583ac06c6cc06c3ec32c0361f619601b0072686585c61d60d6196a0d69dfe0e300d871a03646cc06c39301b432c5c60361d6007261718882bdc06c69705c60360d60360d60360d60360d6366036366036366036366006b00b06b00b06b00b06b00b06b00364418c02d424c02c24cf8d00b017190180581ac00d83580590d901b0fb00b25b0fb418c00360160360160360160360160880d857780e780580d8059c980580d6016024c00358000012603581d80d6406000d643600d64b600006b01b00001260160360160360160d617180d6099803600d672603583478058002e300ec06c3ed01b43ec06c0154171a03643ec00ec726365c11057380d8d0e0000002e30cb01b03b01b0e300d83580180d80183586587d80180d80187d801801d80187d80190da0360064b687d80180d80181c7e0e4c00ce1f07580ec3ac1ac32d00306b003373c1c601b0e3400c87d806c726006036365c00c01d80d80184980180d80190d801801b4415be00633f80b8c00c86c24c00001719c99718006010c000c00385ce4c01719c9881ad3ac7eb06b0031c986c780180430439306b4eb1fac00306b00319dc6f60e4c24d0cb06f61d67260d66f600d6006000359c99b0e06b1bd80d76967260d66f603b26f601ac06c00c01ac06c0d639300506b00d80181ac1c9849a1960c2c3ac4e4c1ac01626612626606b001835849805849805826d44e08c0d661603b30b09330b09301b00300b01b0031b9e6160167260d613600d84d83580d801b2181f73d600180d60160d6016a27046400c5770126001ac000049817181ac06c100012600ec01ac133006c00126035a4060d60b8c0ec0000006b44b06b006c06b05c60360d60360d60360760360d61f60361f600ec00d60160d601601b4e05c603601680da20c6036016a126016126746805800da7017180d83580590d901b0fb00b25b0fb418c003601603601603601603601608803600b01b00580d60160360168960160002e30298136014c00d804d8025c6d2652d83580d839300a606b01b693296c01b06b01b19bc039301719c997180d601b107260d60064361003003b100301b00580801849800c02ce4c06c00c3ec006000d800d28615ae001d9c9800c01b0031c980d80180d800c1f6000c1ac2bb800c01ac0760058718e4c02c03580580360160d601b00b0c18098002c06b0002c3ac1260164061760162e303b00581d805a9181d805a3cc1ac001603601601ac06c02c0d6002c036002c006c002c0ec02c0ec02c00ec001b00b0c18098000b01b00b01b00b006c000ec02d366026000b001b01d801b06b00b06b0000003b000606b0018058076016003607d800000d801800581c98101b001c9806c0160b8c10185d8000006c07260d61d62e3080c2ec0200000001b393006c24c01b06b0000101b01ac0001b072600000000006b00000001b035806c0d601b03580360760000d90d800d92d801ac00036024c00358000012600d81d80364060003643600364b600000003580000000006c02c0ec00c01d89166af81581d80d83580d835807600669fa4583580583580581dd7580076aeb01d849807663b86581d886c24c00ec40617601d801a1e601d8018718b8c0ec86c07625b00ed12c03b3e3406c00606b006d01d835800c01b0030fb0001ac03600320d6001b55d806c1ac01b31bc32c06c7261260360eb06d80d801ac01b00341ac06c035806c30601b03580d81ac0d8c0060d60360000d60036ac300d835803667787180d87260076036006b006c00cb8c1ac06c035806c30601b03580d81ac24d003006b0058358133003f98ce307c04983ac6f61d600358133007f035802d01d8006b000c02c00601689680d60012603b00b06b00d80580d80180583ec18c002d5960c6001600612600b01b002cc5f09300b024c02c1d630b00b06b185805824c02c4b60c6002d12c016024c01603601600609303b006b03b09980ec1ac03b339c24c0ec093001d803580ec26603b03581d812600306b00b006b0007af03b06b02300ec02c076005a00300b106b00b006c0160360060160fb03b0002d5b60760200b01b002ccdf0eb00b219849802c80c0ec02c5c607600b06b171805a9181d805a3cc0ec005901802c06c02c00cb8c01603601600603580d801ac01b099806c1ac01b335c24c06c09300d97ce0db01b06b2e301b00b006b00d84cc03606b01b024c006506b00ec0d600b00073f01b06b00b00d80167c600300b40760160360160360060160fb01b000b55980d80805806c00b333c38c02c72612600b2f7c1b601606b00b17180d80580d601618301b001606b00d8058019718058001b001800b0003571801802c003b00300b001b00183ec00c0016188e00310d801801d801b00321b001896c00c00b003024c00c036201d801b203b51406c87d901da880d83ec06d319d22d00760882adc03380da458c4703b24580181d801a19603648b00301b003432c06c0ec06c38c3ec00c06c00c3ec00c00ec00d801a122c824c0761d612601b0e34424c01b00320300300ec00c80c32c1ac00c01b00306b0cb01b00303ec00c06c00d22c00c1260d600689619603648b00301b200600ec00da2001802f8126006036006436) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := rdLv WT 10 48 0xec04c0300801001554ce0ec04c030080100155cee0ec04e6500c02004005560ec04c03008010012a73b01300c02004005552a83b01300c0200400556bb83b01300c02aa801001cec04c0300aaa004005560ec04c0300801001554120ec00c02004001f91473b11300c02004001f9cec04c034d402004001fa0ec04c03008010007e3ea0ec04c0300801600001fa0ec00c02004001f89773b003008010b4001f9cec04c03008010007e1660ec04c0300801010001fa0ec04c0300801001551fa0ec04c03008015c00073b01300c02005700007e83b01300c0200400ce9cec04c03008010007c73b01300c02004001f07e83b01300c02b5c01001cec04c0300ad7004001fa0ec04c0300801000fa2520ec04c0300801600002520ec04c0300801001552520ec00c02004001f89473b16e04c0300801001cec04c03008011e00073b01300c021dc01001cec5b41300c020040073b07044c0300801001cec1c01300c02004003ea0ec1c01300c02005800020ec04c03008010007573b01300c0200447001cec1c003008010b40073b07004c03008010015583b01300d35008010009383b00300801000930a1cec08003008010009373b01300c020040024cfa83b01300c02005800009383b01300c020040024c5983b01300c0200404000938
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1121) (nx := stop_x_7) (rdH 398 9 11 4463 533 0 0x71804c0058196001607601640617600640ec071908098000b01d805801838c03601643600601625b0130005a59802c0ec016006c0016036001601d6016726036006001b00b0d9809800163cdc0eb01d805800c86c00c02c4b6026000b393005835802c00c86c1b2e00181d801871880180d802c000c1c600612600307180d801ca980000061c60061c60d6003006c00ce4c06c00c06c0061b300061c60061c600302458927c605660065660065660065660064122c1260161260161260161264418c0006016006016006016006016880185a7827f805980e91664b801849801835a4580180d801901a0760060769018018359f180d80180da0d600643603680187d80192d87da00603600689629f80590d80180d801812622006001600001805801805801805801805a100314e7029f8058311c00621b00183ac0760061c601b00321b001896c00c00b000c0126196013000b049801601d6038c06b00b099809880580180498aa710eb00b2076071806c02c86c00c02c4b6026016001a25802d12c02c024c00358000012606b00303b00b03b0032030006b21b00d60064b600093000003580018058018058035826600301b03580180d80190d80d60e1e01607300180d800c436000c02c00c02c00c02c00c02c86c00625b08018001600000180580180580180580181ac006133000d22c00306b14b700b000c38c32c0260016093002c03ac07190809829f8400b0c0e07580ec02ce4c38c02c80d802c86c00c02c4b6026016001849802c1ac0eb001875800760061d60030eb05c60765c98000000ec00c24c0060b8c0001d801901800200000ec493001a91e1d620302b0bb00060186006186006a3389260061d642030bb40b015a05bad98d618600062080c2ec015bad98d60b470031c1c80c00c24c00c24c10185d84980190d880c2ec05617180101801971901801883ac06c00c0361d600d85d80ec2ec00600d80187d87580d902c3acb8c50eb01bc4b00d86d803600321d6000da7ee19603639301d60360d601b171806c06b00d8875800364e7c0d601b083ac926287e1d6df76c692625be0eb6fbb634fbc1d609300eb06b1bd81ac2664e5c0d61d66f607590183ac0760eb0bb40b00d875801830c00650eb00d80183ac06c1d60d620eb01b00306b124c1d6249802dd2f14c1d617603b00b03b2030bb00b40b00d87580d80187583ec30c3ac0060eb00b0eb00b74bc5320061d61960930cb0058358c2c1ac24c266126016093267e0eb04980184983ac06c02c00cc2c3ac1718003b49060165c603300b03b2c4c0000001d82e30000ec1ac0a00000764060001d875a4d81187586181d86181d86181d86181d875926c02d417011805ba998c618601680004061760076016076016076016076016ea663181d80058820301d60230b8c08c07626607626610180583581d8358024dc4061760165c640607640b0b8d00d902c06e9ac36c001b0e304980d97180d835806c5c6001b270e06b006c3ac0061d640617681601d840b00001b06b01b06b406d02c06c00c1ac81600b40b00378861d60030eb0bb01d881600d83ec06d02c01b0db001b281600361c609301b00b000360d601606b00b0358036006a058006c00601b003075801802c00c3ec00600007600320303b003001b00183ec0018758018758000c02c00d8001805824c00346b00301d901800c80c493001a1960360760361c6006036003003b003600689260060eb01d875871806c38d00321f6006080c00c03b0032030cb06b003006c00c1ac32c86c06d0030fb00325b0fb400c06c801835865835801a67e19603600301b001803b044167e1bfc06c00c24c00c06c00c86c00620300303b00d80183ac00c0ec3ac00c3ec00ec00c406076006003600307d80030eb0030eb00ec00036001803b003604c7c98380184980180076000000d832c00619600ec006c0fb00000003692601d80000806c00c1ac003b20303b2032406c0ec06c80c3ec06c3ec01d800da402c40603b20300b403601680da20c600d80580d80580d80580d80582200d802c06c016a126016126a01620300764060160d6801b06b00b21b20361f60164b61f6831801b00b06b00b006c02d12c02c0ec80c0ec02c80c0ec02c01b0fb01d800d800c3ac0061d601d805880c0ec02c001b01f601203601600097f800d835a5fe036024c00358000012603581d806b24dc80c00000006b20301000024c01d8035826600d8035a2583580d803581d901875800c3ac01d82030036003b080c01b0fb007600036003412603b0008fe97f9000360dec3cc02c3cc02deaef8c0164b7cdec3adeaef8c01640603b2030db00d86d81d804c0ec1e601603b00b4b5c32cdec09300dec06b37b04ccdec94b81acdec1d606b37b03b37b03b537b03581d830b00b07980166f601640603b00b0db00d80580ec02c3b6026002c3ac0002c32c126030b00b049805896c4cc0497c01609303b09300581d800b17d80d8076000b00ec005af6c04c016103b00300ec0161b601b00b01d805876c04c0005a56e19601621b003005800c38c03601643600601625b0130001640601600ec86c00c01d8000364006016003607d800000001b000255e0001247000ec84f80d80000000017181d87181960761f619603b0fb0cb001d87181d8ed81da259879865835865a1e60d61e692f865805c61c681d91db03b25987981da1960364b30f301d901865a017181d871a20b2f03b1b9c0005c63b60763b607603b60763b6076900b002e3220c6016a126016126a0160002e306b00b21b20761f60164b61f6831800ec02c0ec02d0b8c03b00b03b00b440ec2c9c0fdc02c06c1bb80580d8059018058093000d6000004980d60760359018003590d803592d8001ac0ec0000049805807601600d609981ac06c023b80d60dbe016000002e30cb00d83580180d80183586580d81d80d87180180d800c06c00c3ec00c06c00c3ec00c00ec00d801a3ee235801865835865a0060d60068ab83ac0761d61c601b0e3400c87d806c00603600301b00309300301b00321b0030076006d1058f86d7003093005c69660017180560f3203000603b60f300560068f7823582e320341e688790182e35e3264c76c000c40600343cc00d0572030056bc64c982c5c00c6cf0cb0499bd849a1966f628d6037b06b13306b13306b235801a37e0d6234e6f6893b79dada35a1de0eb1bd875a14ede76b66168dfa6f680d80183580d8019bd8359bd835a40680766f64061b601b0db00307d8400653b865824c46b00c2c1ac4cc24c4cc24d1bf11ac24c02c24c00b51b83337b424cc2c24c06c00c02c06c00c8ab98580590180ec02c0ed10f20300b0db00d86d80d801b3181f747600181d60161d6016a37066400c57f0126001ac00012600d607600035900012600ec01ac133006c0012603590183582e303b0000001ad12c1ac01b01ac0017187d80d87d803b001b528058005c601680da20c6036016a126016126a0162e30076406016726405c60360d6016436406c3ec02c96c3ed063000d80580d80580d80580d80582200d802c06c0160360160d6016036016896016000b8c0463b60763b607626603b133002303b48860160d602e3011805a9d92263b6016a473402c90b8c08c02d9aca431db003b00b03b00b10180ec02c0ec02d4ec91303b01039700b0001802c003602006126003002c00c3ec006001d800d2b6161e001a49800c082b81d801800d800c1f6053b857f001807580d886b87580364060eb017187580981d87581dcd98758098ecc1d6402d84e6ececc3ac06c1b603604321d60160761d6076016c27376196726107f075806c0d61d62e301b0eb01ac0ec80c3ac02c0ec3ac0ec0d601606b0eb060c3ac81781ac3ac1b600006c3ac7661d6003660d8000001b425c10185d80d800102704061762e300000000367260760004000006c8678ecd0bf042dc00364e18000000083b8076001b0001df803b0875805875805b75da180580eb429dbaed0c32c24c20de03ac1ac6f603587582661d6407c0d61d66f61d600b0bb01d85d9d9806c3ac0ec0262330eb402c3ac03b0eb00b20307580ec1ac0ec1d60d60160d68c6207580161d601617603b00b3b300d80580ec02d36602600580eb000b03b00758058358c2c02c12601625b133000581d80581d849802c126076406002c06c829806c02c06c02da0e94c06c1b6036053683a530e3049871806c0d60a62e301b05301ada0c133a53201e06b0ebc1b61d62330eb2030bb3b305c617600b03b009803601603b00b20300b3b301d83580ececc1ac02c1ac03601601b002c3ac46601640617601602e300b01d805a6cc04c002c1b60802c0ec00b0e304980580d805835806c06b00b060c001606b03b20300581d80581d835800b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := rdLv WT 10 48 0xec04cad008010b40073b01300c02004000e9cec04c03008010b4000ea0ec04c03008370040073b01300c020dc010b40083b02004c0200400165cec04c03008010b4001660ec00c02200010018ec04c03008800040073b0df00c020040063b01300c02004005f5cec04c0300801c040073b01300c02005800009583b0130080100059255cec04eea00c020040073b01300c0200400cf5cec04c0300801cf000704d0000c020040063b0134000300801001cec04c0300801002fd73b01300c02004009b5cec04c03008010b4040020ec04c14008010100073b01300c02004000cdcec04c03008010005573b01300c0201401001cec04c0300801001600da0ec04c03008010b4005820ec04c0300801002f673b01300c02004009a1cec04c0300801002685820ec04c0300ae70040073b01300c02b9c0100160804c034d40200400555cec04c0300801001550a20ec0801300c020040055601300c0200400554fa73b01300c02004005543683b01300c02004005549783b09604c03008010015583b01300c020042d0015583b01300c02004005549583b013050030080100155804c030080100155581cec04c03008010011c73b01300c02004005551c83b01300c0200400556e683b2e504c0300801001558
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1121) (nx := stop_x_7) (rdH 398 9 11 4720 690 0 0xb8c1860c61860c640617181860c61860c61d643b00b203002e300b533242c18c02d0810185d9c9971880d01b2030631b300b46cc80c18c06c02c5c60161d643b00b203005c6016a66485861800580d996f00b01b10180581d90181d9019353520320764060260760260076026076026076900b20301d805b22e35300b40ec809975703b00b03b58bc02c80d41f10f703b20301d80581d910131a2e032700b509300b093561f00b24dc507901843dc0ec1ac02c1ad01b00b01b35306b00b21b01b404c3ec02c96c3ed01301b00b2e300b06b00b00ec02c101a92b00b01d801691019402c9a9802d03b00b2026002c3ac02c80c2ec000b203002c80c0161d609300b2030bb00b17181d80581ac5c6016a460760168f30c3000580d800b00760000003600612610007600036436006c00c96c00d90018058076016003607d80d801835801b0032e302c4e003b000006c0eee01604600ec02c0ec02c1ac0ec02c5c600ec02c0ec02d48c0ec02d1e607600580ec000b4006016076500b006c0160360060160fb03b0377005807601640607600016036005901802c0b8c07265c6035814603605c605306d8051820647cb8da2ca6306b01b0726805c6216e0a6d1653180360d60363b781c98359719c986db1be40672617186d901806b00d872601b06b12e300d61b603580049803582e300d604cc1ac505cb8c1acb8c1ac4cc1ac76720361d781260d64061760d62e303b001ac0ec17183580580ec02c0000e4c1acc6f97181ac26601260881ac5c60d64060e4c1ac5c641ac8998359480cd0f0358ebe5c61b6049880c0045c61b606b024c1ac4cc2ec0d626617606b00007260d64060d60361760364061b601ac3ec2ec3ec2ec01260d62e30db06b10185d82201ac0ec36c1ac4060eb04987590182e310182e320d6430c1ac06c2ed0db01b10185d9a0e06b1d5c002e301d835812607605c601ac024c1718220d60760e4c05c60760d6880760d60763a7839301b06b01b06b01b06b01b06b01301b01301b01301b0130035805835805835805835805835806c02d01b202601b024c06c02c06c02c06c02c7261b3e0360d6404c44cd01300580d600b00e4c02c80d03b00b03b2eb20300b0e4c1ac1b3e0360d601643603680987d80592d87da02600d80580d601689601606b00b0076000000d8049803b001b03ec06c00c013930003b000000d801835806c00d12c06c00c24c00004036001835801b006b005806b002c024c02c24c02c09301b024c1ac0360161b30630000580d6049802c1ac02c1ac02c049805896c0035824c03580d8002c000000024c02c06c02c06c02c1ac13300000001ac05c60003582e305f1c1ac02e30cb006c80c06b03b0000000000000000006b1c984980dac1e1962e301b0eb106b01b001003582e30000000000d60000006c006b00d81ac03606b006c0ec03606b0001b21b001b25b0000d6006c01d80000000001ac01b00309308003b0001b21b00360064b60001ac000001b001ac02c002e301b06b01b06b01b06b13301b1331212603600b8c0498220d60360b8c06c24c06d3f7c2e311006c1ac06c74700000000b8c06c1ac06c024c1ac00009321b024c96c00000000012601b02c0e1262e301b0eb01b02bee126726171806c200930076000000d8049803b001b03ec0003b000806c00306b00368018126000ec0000036006896036035806c00c02e300000d809801ac02c1ac02c1ac02c1ac02c02003601605c60004006c1ac003612615f7006c0ec01b203006c171800d90d800d92d800360d600da258058035818c01600d6005871824c02c0358058b8c06c02c06b00b0c1831800b0eb04980590185d8058b8c0ec06b00b52303b00b479831802c00b8c02c0d6000002c049800000000000d60b8c400358036024c02c06c02c06c02c01ac13301b000b01b00580d81acb8c10182e306b0bb06b06d835830c1ac30c05d83580e4c1ac3ac5c610185d82206b0e4c3ac5c610182e320d6430c67f81ac72f3930db0930bb09310185d803580d85d80d86d806b0fb0bb0fb0bb03597186d806b01b0bb436c06c2ec06c4061760e4c06c1ac06c1ac06c1ac06c1ac04c06c04c06c04c06c04c00d60160d60160d60160d60160d601b00b406c80980581c9805a80e03601603685780583580360d64404c67b8025c02c039300b20340ec02c0ecd4c80c02c0d6006c1ac02c86c06d0130fb00b25b0fb404c06c02cb8c02c1ac02c01b00b035805803b00360001d801800726000ec0006c86c00d80192d806c00c06b0018058076016726001b03ec06b00360065c60160726003b000d800039380ec0126007612600760d62e306b05cfc24c0ec0009303b0930e300d84980001d83581d835a076126036075807612600eedec32c0061960933930e30eb006c3ac38c03b07d81d8758076126001d90eb003b00b003b06b171801dae6e0160765bbc1ac0ec02c80c02c0ec06c43ac003b04060760364660361d603600000761d62330eb007676601b3b30800000003b09301d880c007603601d8358000760d603b1018001d844b0746036076036746049803b001b044b212603b402c24c00d805a0368831803601603601603601603601608803600b01b00b112c24c02c1ac896016406803b20300b06b3a300360d6016436406c3ec02c96c3ed06300360160d601600d912c02c19603b001b0fb003093001b001865800c32c01d8003603ec001b00b00760000d80184980d805801800498006b0000024c06b03b01ac80c0035800024c081ac06c10000af7849803b006b04cc01b006b44b06b01b000930076006c012603b006c00930001b0032bde12600ec000d835a2584980d849800d801824c7261c6b5b80d80eb0cb10d87187580d8cd801b065afd9c980d8e4c32c06c1d65f60e61d6072620e6196c0649d839806cbec06c3ac1b1e01c9806c32d80c93b006c1cc06c71f579c0eb41fc32ce4c38c2aee036196006c5c66cb832d36c7db0cb2adea8381cc5a70cb0e4c1c601b03b00360eb3932fb0eb01bc0b0758001b0bb2e303b0e303b2030bb0e30006c3660361d6559c0d61d60361d686580d886c00c06c1c600d801804c00c02c12600b001900b0036801800d90d80180d801a1960360e301d806d0eb006c03b006c96c06c04c00c04c86c06c00d69f39309300d80581dac8e72601b94b01b0f3000406c00c0406c02c083b81d871800361b301ba132abe06b167c1e61d61c683ac24c4ec039824c02c24c02c24c02c24c02db8cb3309300b0eb21de0161c6361c02db8cb3313b000b577c0eb41bc071805b719666196555d4ff14cf0b2e01609300b03ac24ce4c0e339309301b024c10d849a016036126036a165c02c06c603988e633865824c3ac04981d804981d8093c3301d85d80ec2ec1ac5c60d604984cc24c3ac00093005871806c24c00c02601d805800c805849835801835a0061260d60160d617d801d802c0ec000b00575c0ec02c03b0058358b8c02c0760161db03b00016865805886c00c03b00b0e300d80590d801805896c04c0100b0076801803b012600b03980d81d80d87180024c03b024c0ec24c0040ec00c040ec02c01d8358b8c1ac03b09981dd15801268660eb4076283002c076005a19601621b0030058498059c9871805901b00590d801805896c04c002c12602200581d80590185d8058b8c0ec0160d62e300b52303b00b4798618002c80c4402c00c80c005801b00580d80016001b2fb1718058006c02c3660360002d0cb00b10d80180583ac07601b00b21b00300b12d8098000b06b00b00360d60060036436109300d81d80d875872603600b00049803604980d84980001b2fb17197da036006020360161c98001b09980dced8012600001d805800d81f60000003b00300b001b03ec00c002c4360000080d801810d80d80180493001a1d617603b0bb0006018600618600689260061d642030bb40b17da05a006430c000c97384060760065f6006816882d5c00c71749300309300303b02030bb06b20301b00301b20306b00301b0030fb0030fb0901835801835880c00c86c00c06c00c06c00c24c00187580183ac00c0160072d60000c565c0ec0064061760030eb0030eb42000c3ac00c3ac000c071806c000c02c1260006076003038c03b000580207600603b00e300b01d805876c04c000b256e1960160060e300d80590d801805896c04c00168c600b2030058000c0160061d60360030e30003075801849800c00b003963000001901800c158f03b00187580186d81d800c3b6000c3ac00c3ac) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := rdLv WT 10 48 0xec04c03008015d0003ea0ecc581300c02004003ea0ec04c03008010014173b01300c0200400504fa83b01300c0200680001cec04c0300801a00003ea01300d35008016000073b01300c02005800002883b02004c030080160000804c0300801600003e9cec04c0300801001bb73b01300c02005800034183b01300c02005804e40083b01300c02005800034083b01300c02005800033583b01300c02004006e5cec04c0300b3f0040073b01300c02005800010483b01300c02c4801001cec04c03008010033e73b01300c02004009f9cec04c03008010027e0da0ec04c0300801c200073b01300c02007080003683b01300c02004003e89783b01300c02005800009783b003008010003625dd3b04c03008010018ec4ec1300c020040073b01300c0200400a99cec04c0300801ab40073b30d04c0300801001cec04c03008010030a73b01300c02004009e5cec04c034d4020042d0020ec00c020042d0002873b02000c020042d001cec04c03008010b4003ea0ec04c03008016002d0020ec25803008010b40073b01300c02004004e9cec04c03008010b4004ea0ec04c03008014e40073b003008010b4000d9cec04c02004000d58ec04c020042d0003573b01300c020042d0003583b0132b402004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1121) (nx := stop_x_7) (rdH 398 9 11 4602 839 0 0x83ac0d600024c35fe0eb0106b0eb06b00093075a39e0d626650eb09303581d60000d60761d6777cedb81261c4f041d6001ac00000930758dec1d66f60d62661260d6406075800006b775c0760d6112ce8c1264835809835809835809835809801ac02c1ac02c1ac02c1ac02c106b20260160896517d457238e8638058359eee38bce2720262266809802c06b00b112c24c02c06c89601640681d80581da40601672641ac06c02cb8c06d41ac02c86c06d0130fb00b25b0fb404c06c02c06c02c06b2258058200b4b84980583ac06b02660059709300b0eb1bd8758240358133001ac02c90001daf01ac06ddaf06b0076000000d8049803b001b03ec01b003093006c603a458001d8000006c00c1ac036006896036048b000ec00201b000c1ac00d820004998ce43ac6f61d601ac00126b47968707580d604cc024c1ad01d8006b000d12ddaf20075fc000000002001ac759c24c32c24db0f0cb00d6036126006b2e306b09301ac7cb0358e4c1ac3ac6161d60e17001ac81b0035865ba6e093169c0e306b0758358075835985875b8ddf981ac2ecb8c0ec38c0ec80c2ec38c1ac0360d601b0eb0d986187580d9c9875985875b8ddf99d2f01b20eb007261d612613309300b049900b0db04980d824c36c06c02c06c02c3ad00b0726126865985838c0d61d60d687583581d60d61d60d64b661626612626612661606b079835849805849805985b72e0a350b82b035849985849806c02c0364c2c02c80c0761c6076d839018719c983585180361460d601b62b06ce7ec06c1e68c2c02cc2d0bf50b82b3a4e0362cf806b0000001aff00004987591bf00b006b04cc004982cb805800035810d80001093080c2ec00000000012610185da018c2d00c20009303b040609306b024c06c0000204980d8126038c0009301d802c24c02c24c02c0760161db063000016e2384980584980e300b049805896c18c02c24d0cc016406001601c6035fe024c016024c02c24c02d081b6709300b0499c98438c01609300b12d831805849a3d802c0ec00001606b0009300b09300b024c03600b00d80586cc18c000160d601d6016024c02c4b60c601612672600b06b00058498658004980ec02c24c0360160360060160fb063000580498018c5f00eb01c601609300b12d831805849a25802d12c0160024c49413000000000093288e46dc02d04c70780584000049a406024cb8c0ec049835812603604990d804992d800049a25849805803b0003600000498003b0001b21b00360064b600000000024c000006c0049865802cb8126016126016126016126418c02c80980016024c01631780758059c98438c01609300b12d831805849a45802c06c0160093203009303586160d60000126076049901812603604981ac86c024c96c0000000004983ac6161d60d630b06b0824c06c0b3f800498006b00000000049840617600d60998012610180000101ac06c06b03b09303b2032eb04983590180ec1ac04c0ec04c03b013003580583580583580ec02c06b00b40ec80980ec02c0ec02c80c03b20301d80581d90131133404c016035802d4049acfe016203007640601606b01b00b01b2eb06b00b21b01b404c3ec02c96c3ed01301b00b01b00b01ac02d12c02c0d601607600d60bb06b026600930bb01d85d800d604cc001260d601600006b03b01ac003b0000006c024c1acf03b001b03ec01b00309308003b000000d801835806c00d12c000760040360018358003b0009300760001ac03b09980ec024c0060d6d6781d80358023b81d83581d801ac6f606b024c00d61d606b005a87e6f60d626600b20301d8000d601603b389e1266f60126000d604cc0d6705cdff9bda198359bd830b0024c00b0024c03b00583580584980580ec02c3b60c600002dc4709300b024c030b00b049805896c18c005901802c049802c0ec0016000000012601600d6099800000035805807606b2e3012601600d609981ac4060016dc783580002e31db03b1db03b01db03b1db03b713d47b40171a076476c40ed50dc00b8d105b381d8f8e00000000017181d8718ed84980ec76c24c0761f619603b0fb0cb001d87181d8ed81da11ec84983591ec3cc12640619602e30930e34424c07647b09301dacde19603b43cc076b33865a85e017181d871a201d84981d8f7e005c60000076900b00b8c02c2001d800b8c0000fbc03b0930b3380760b8c003b01b00ec1ac02c86c00ec96c003b06b00ec80c001d80000036400601601d805800d81f600d80184984001d8000d90d801b00325b000d801835811fc003b000d80003db8003b009303b0093203009303580d804983583ac0760d6000000000000024c06c0b2784980b8c0ec1ac200930076000000d8049836fe076003607d80d800c24c0076000201b000c1ac00da0060498003b000000d801a2580d80d601b003005c609306b0000ec00d60160d601601d80580d6016100ec24c0000760d60400ec1ac0076126164f0000ec06c03b06b00b21b003b25b000ec1ac03b44b00760eb06b0498358dd387583587583590185d8358b8c0ec006b52306b03b8f3003586d84401ac32ce4c361e0eb006b17180d875806b2031075801ac3060d61d60d60db39b07597183597181d80581d81ae3ecd0780d83ac1ac08c1ac30c1ac30c00d67360d61d601adc8cc03035b6ee080c2ec1ac002030bb06b0b8c3ace6c08c3ac02306b723300c0230358f3e681c2030bb02e320302306b1330bb133040603590183585d806b39320301002e302306b02341ac4060463b60763b60771e65c626605c6006b39b372e0d60647c2e3035a9592060d6076db7b64e39b6c1c80c06b393350e17181181ad8cca0b1db003b39b03b591d0b8c01181d835a95920601d835879733feccb81d877e4060eb035812601603ac00d7f84980580d3f835875806b09983587581ac3ac02c1d689383589999f7653c3ac01617603b0001ad1ec3ac1ac02c07606b075a01260058009300584981d802c1ac02c24c02d48c0ec02d1e606d9c24c02c009339306b00b34ce61600b049805896c18c00581d802c049802c80c000016000d6000000000049805a40d617180d60998318076024c02d00035826607600016196406093203065824c32d137b0e3024c1d61265061261c612650612643310499bd8498758499bd849871a2093219824d63f284e1d6447cdec3ac38c6f61c684992831a4e0931e3c10187581d865809306b0e301b0cb01b0e306b0cb04987d86587d865824c866024c0ec32d406c32c06d587c075a28300b01d6126a972464061260161264061960160936a9c38c3acd1b9bd875871a1261d64a0c3ac24cdec3ac02c1d688baa5c91998f651c3ac0bb01d81ac5c60d60760c303b00b035805812601603b00b0219824d0cb090185d81260c601860c61860c688660498058498058498058499106300b4332030cb024ce4c1ac80c38c06c02cb8c06c80c38c1ac02c86c06c80c18c3ec02c96c3ec80c18c06c02d1ec80c02c32c126016110f20300b0e3185805a0c6430c002c06c80580d880c02c0000000d60080c06b04cc06b203012601600d609983580005800000d6436406040d61c99018c18358c18358c18358c1835839306b2e306b203440d60e4c80c5c640683591831a3e06b1e1c00000e4c1ac0eb0bb0123617606b00b06b00b0203035aa192360c60168759c98059c9880c02c20d64060c63060168c19018318358059719018058758e6c02c21fe406016a8648d86180058cbf993f10180587360d61a87203001ac0b8c80c02c1ad00b0eb06b2e306b0480c001ac36c00358718e4c38c0d60b8c1ac80c00d618306b203035880cb8c1ac5c606b91b32eec9b901875824c1ac80c2ec1ac5c6076003581d80b8c1ac02c0760160002e31b301b1b301b0055005c680d91b3101b58dc5c60364060882d7c06c77f) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := rdLv WT 10 40 0xec04c03008017500073b01300c02ad401001cec04c0300801002b473b01300c02005e9001cec04c0300801000e373b01344c0300801000e383b31904c0300801001cecc641344c03008010020ec04c03008010014273b01344c03008010014283b31804c0300801001cecc601344c030080100201344c034d4020040073b01300c02004005e1cec04c03008010020f73b0133dc0300801001cec04c03008010020d73b013ac80300801001cec44c03008010002873b0135d40300801001cec04c030080123c0073b01300c02d0801001cec04c03008010031773b01300c02005cd001cec04c03008012380073b01300c0223401001cec04c03008010008c73b01300c020043d001d4604c03008010018ec5181300c020040073b02044c0300801001cec080134d4020040073b01300c020040022dcec04c03008010fc0073b01300c02004003e5cec04c0300801002af704d1300c02004003e9cec04c0300801000fa0a20ec0801300c02004003ea0ec04c03008015d0007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1121) (nx := stop_x_7) (rdH 398 9 11 4490 978 0 0x5c604981d80ed81d8ed81d8219805800b8c24c883180590cc0499018058000b8c1ac02c86c81d87d80592d87da0c6003b00b03b00b529c2e300ec02c0ec02d103b0bbf090f00b01b201603623bc02c0b8c24c00358000012603581d80d6406000d643600d64b60009303581d801ac000024c01d8035826606b01b020241c1ac00b8c00000ed18c46601601718058407608c603b002e300008ff00ec24c03b203001d90d8007603601d83580590d801d92d800760d608ef00076000000d80184930076003607d803600612601b2498003b0001b21b00360064b6001b00306b080d824980760000047b8036006047b22173db857c80cfeb87990181260c64060f30632bb0632bb0633e6e08f60164061260161264060161260161264418c02d1ec126016a4f90192070f300b3db1b5805a0c64aec002c5c6e47879849805835a3d84981d80590187981d80581260160d67b60360160366d60d601643603683187d80592d87da0c6036016203201603601603601646b8003ce20f2030f3203079880c1e60c6f9f9f2f0f30cb080c2ec126406176016bd73464061e64060f300b5eb9a32e3079886c1e607617607601261c62e30e321b03b0f312d861879817680ec3cc0004981d803590180000358000000498006b203000024c06c083590183cc80c01ac133003581d824c4360001e68f60f304981ecb8c1261c64061e64060f306b007c9c04980bb012640617604981d84981da4061e64060f320309398b02599103a0dc2ae4067f3c0ec80c04c0ec04c00ec04c0ec04c0edf1f12cc3cc02c80c07601683635b00b40ec8098058259805901a92e23fe07640603b00b03b2202600165c61e612601601d80590d901a59879847fc0ec24c02c1ad06c06c02c06cd6c1ac02c86c06d0130fb00b25b0fb404c06c80583580583588d700b10180580079c3fe4061e64060f320301303b01303b7c5c3cc80c1e6016be73560cb080c3cc40617603b2030bb00b5f39ab0cb09301d90183cc5c60f309300ec38c5c61c64360761e625b0c30f320930f305d80d801849806c00cb8c0001d80000000001b00308d60d60400ec006c0fb01b003046b00000003b09303b0cb03b00300ec24c0765c6007696601e70fb97180ec38c0ac0ec06c3cc06c80c003b0037c3c3cc24c07690183cc80c0ee66c1961018003b2030bb00ec72607f1cb8c07262e307260002e3065886c36c3ac1b6019600e4c32c1d60db0eb283db61e1960726436e0f61969a63f183d865a91e17186d8759541fc32ce4c2e303930cb4d31f8c68c6af81ec8bf2e304060b8c1ac4060d62030db06b06183586180bb06b01c98358758b8c2030bb0440d61c98758b8c20305c641ac8618d57035916e5c61b61261760761b603617603590d83590183580d85d80d90186d806b0fb0bb0fb0bb035a1b6035880c2ed0db01b0bb01b10185d839300000d60072606f1c0001ace4c126016a438dac02c020115e03584980d603603581d80d6406000d643600d64b60006b01b00b01b111e0160809300d65c612601ac0ec06b203007efc000003590d80d64b60003b4e1260377e000d60016df09351fc66687380d810393c06b04cc0229c1ac1c980d83580d83580d83580d83580980d80980d80980d809801ac02c1ac02c1ac02c1ac02c1ac03601680d901300b039300b51dc06c02c06d0df00b1c9872380d835910131a9e089f00b1c9849805803601640681d80581d9ad90180587260d60e4701b06b00b21b01b404c3ec02c96c3ed01301b2016035888f00b035805803b01b003093006c00c5c60007600000001b00321b00d80192d801b0030072600ec1ac08006c0fb01b00301c9800760000044b80d802e30e3101835880c38c1ac18617618601760f8383930e32101838c0561c6e5660986185d8e4c0ac38c8406176015871b9598260ba702b21dc80c38c24c2ec24c80c3ac2ec1ac2ec24c2ec86c80c000104f8000000171836c0360d61b601b06b01960eb06d80d87d86590da01b25b43ec32c03600e4dd9f075836c3ac1ac32d41ad765c1b601b0db406c8d980d8726036b6b86580d86d80d8758a01b5b3c32c1105cf80d90de1b64061b64060360d60360d60360d60360d63660363660363660db0035805835805901835805835901805835801b220c6016a1260161267b6ecb80590186d81d805801ac00d83580590d901b0fb00b25b0fb418c00360160360160360160360160880d800580d900b01b10ce016000b8c0d6000004980d607601ace4c80c00000006b20301ac06c000024c06c36c06c80c01ac133006c0803581d90181d901800000367bfc83601640603b00b0080006c80c000001b0930b67803607600d8358000d90d800d92d800360d608670036081d800000367bdc006ec78375e076003607d80360061261007600d8019c981d800000360060d610000ec00000360171800001ac072600d6076000006b00e4c06b01b01ac80c02ce4c000d643600d64b6035800ec02c0ec02c03b00b006b103b000b01b01ac06c4278058093000d6000004980d60760359018006b00024c01ac0ec001ac00012600ec01ac13303580d81006b00760360d60360d60360000ec00d60160d601601d805835806c02c203b1c980000ec1ac0801d83580ec01601c980007603601d83580590d801d92d800760d603b109e016000e4c06c0003b0030072600ece4c003607d80d80180726000ec00000360060d6101b1c9800ec0004036001835801b0000b8c6cc06c6cc06c01540171a03646cc4803b044171e03641b8000000b8c32c0360d61c601b06b0cb01b03b01b0e31b30cb00d8d9865806c3ec32c0361f619600760360f7383930f3761c32c1ac32d0f306b0f375dc1d603b0eb0e300d871a03646cc0363930f300dad7e19601b43cc036b53865803b0036882e1c41781d90d849817187180ec00fe39c997187182030e306b071901835838c1e607605c60761c60f303b07b7c3930f30e305c61c683cdb070e33930b8c0ac38d76c9831db01d87981d871bece171807687981da0ee1c602b03b0e35db260c16fe07641380d90d8498171809c9801719c986d90186d835836c80c1ac1d60f301b02e301b0eb06d80d803930f306b75fc3ac05c61b60d6dd38759c9881ad38c7f306b01b1c987980dad6e1d6faf805c61b603686b8758e4c06c1ad38c7f3006c1ac06c81f01260000000d6076003580d800024c01d803582660102e009301ac80c1ac17181d80001ac96c01ac86c041ac01b01ac17180d83580d83580d81d80d8358d980d8d9803b003580583580580c97817180d9106300b509300b09339b75dc02c00c9780b8c06c1ac02c86c80d87d80592d87da0c6001b00b01b00b01b00b01b00b04406c2ddc203c02c06c80580d87e700b040ec100000367b5c006eb78373e076c938006c0fb0007600000100e403600612600ec06c17181d80000d80192d801b00321b0806c00c1ac00076000000d9ecf1d9805807601600d80584001d800000ffe00d84985a9c001d8000d90d800d92d800360d607e70036049be0e3dbe6f6038c1d6126296032c03d824cdec24c3acaa126d7f86581ec24c38db6cb3b049a8ce1d647bcdec3acaa0de0e31bd871b6d967629634fc1263efbd1e1d6076126076f378759aff0cb03b093171b89e1961267260719c98093086c24ddf73b8e107581ac0eb001ace4c3acdec3ac1af08c3ac1ac80c2ec1ac5c60760001ade6700d835865824c32c06b0eb001ac90eb01ac06c1ac06d06b0db03580d8393093432cdec7268719bd81ac03ac06b13337b00358798000359c9ad3e89bda19e0d76a67260d69bd806b00d806b7afc80c1ac03b01ac06c0d6393000d6f2f806c1ad0cc10183ac1260d6120306b024c1ac4cc2ec1ac4cc2ec0358049840606b0bb0440d68661d609303b10185d80d67260d64060d60361765c603620300d61f61761f617606b03b20301ac4060eb0498758475c80c2ec1ac6f641ac8618d370358fae24060362030eb) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1 ++ stop_d_8_2 ++ stop_d_8_3 ++ stop_d_8_4 ++ stop_d_8_5 ++ stop_d_8_6)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 328 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := rdLv WT 10 32 0x3b01300c0200400451cec04d1300c020040073b01300c02004006d5cec04c034d4020040073b01300c02004000a1cec04c03008010001573b02004c0300801001cec04c03068020040073b01300c02004003e9cec04c03008016000073b01300c02004000d9cec04c03008010009773b09604c0300801001cec04c03008010b40073b01300c0200400165cec04c03008010009573b0130500300801001cec04c03008010100073b01300c0200400581cec04c03008010015573b01300c02004001f9cec04c03008010009473b07004c0300801001cec04c03008010009373b01300c0200400135cec04c03008010001273b0131100300801001cec04c03008010007173b01300c0200400245cec04c03008010004673b01300c0224001001cec04c03008010006d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 328) (nx := stop_x_8) (rdH 398 9 9 3578 0 0 0x4360000b8c76c0ec76c0ec076c0ec76c0ec215802e37032e0c76c0ec215adb80171b8197060b3c0ec69d0ac0017181da5d90d97181d92d81dbd992d8210840b8c21b05c6042b277ce4e6bc94f0b8c80c7262e339320304364064364b64064b640621b12d90d90192d90d92d90dc8f82159018b8d0ce557af2033931719c9ae592e64b643610ad6bc80c9de5c65572aa339019c98b8ce4d72c97325b21b35f2c71ef19f05c6436000b8c6cc06c6cc06c6cc06c6cc06c01c982e30726d8658d8d980d839305c6726171806db0cb1b057e03632e726005c6036086c06c25b01b21b1c98b8c7262e31c98b8c7262e30200251c09c985c639306b10d860c1ac60c1ac60c1ac60c01ac96c1ad2ece4c86c1adecce4c96c04679c9835971835bf78091c9835a658f8606b06773935a7171a5b83c7048e4c1ad32c7c31831ab81ac63c10005c6366036366036366036366006d22e3938c707e702e37132fac6cc036726036cde17180da57901801b7132fac15b80d8c3a5c643603643600b8c06c86c06c96c06c96c210845c6036007260171860c0ec60c00ec01c982e33930b8c0d6d3654583581d8393017181d835b4d951601d83581d8bf8e4c86c0ec86c017183590d81d92d81d92d8421082e301b42b21b0501004002e31b301b1b301b7b32e325b01b21b01b25b01b4bb2e321b0076006d21e3938bf4081f7ceae05c6c464f98d9806ce4c06d99d02171894e076006d88c9f3055e0362ee0005c60072602e30c18358c18358c18358c1803592d83590d83592d807262e306b203039305c639306b4f3200c0d60e4c2e3203039305c639306b4f3200c60c69e06b16f050ace4c126483581260d62660d626600d642b10da2dc24d07e7d700d6d9659581ac197d0ad67d4bd39d27c81e77e0d6d965958998d1c0d62ce85716e126a5c60d65c6c338359c98359718359718359c983590d83584b60d6086ca3ce523706b021589272604b61264b61264b61264b612716e085641b9f3ce3e126726a06409824d0ad21264b8c24debd39309325c61263934bb21b50309325b0937b325b81309321b093010ad65d49d37d25c80e76e726a0640992d8cfc15f2e75212613e971824c80cb8c1260d617183581260d62660d626601ac024d05e2e306b7a720300d6e666158d5e0936572031719018358b8c1adcccc2b13319b82ae84990d83590d849a0d6a46f4e4067260d61718359c983590d83592d83592d83590d8358b8ca3ae51f706b000171858185c60ed81d8ed81da47b480171b5996063b603b47b03b64f58f002e36b32c0c15381d8a7a8b8c86c0ed0ac86c0005c60769764365c60764b6076f664b65c6076436076a462105c60764361000002e301d83581260764b60764360764b607643600ec0358049971b9980f8e5c601ad92ca2306b01d84981db23a0402e303b06b64b288c03b06b03b1472e32032e32032e343328971901800148d219af4e40613a78b8db5d48c8f3291a90d90190da19a406e66901a726a24b8ce4c80d2ec86ca464b6406f664b68f321b2030b8da9c866c7eb0e4064c72e32034471719c7a9191e652332f29f1c713f2d72a837901800e4c97183581260d62660d626601ac024c1acb8c1ad38b839306b673292c0d60e4d5fc5c691e7260d639f2e306b673292c4cc64e06b1370051c9897180e4c1ac86c1ac96c1ac96c1ac86c1acb8c4239306b05c60360d60360d60360d60360d6366036366036366036366006b39306b4082e306b6ab2a6c1ac036726036c6e0b8c00db55953600d825e83590d80d90d80017180da5d90d97180d92d80dbd992d97180d90d80d9c9884017180da1590d82800000b8c06c09301b13301b13301b25b01b21b01b25b01b21b003601260b8c72602e36cf06b61b274c1ac036126036c5e08121f85c601b61b274c01b06b01b12700e4c1ac2e30c18358c18358c18358c18358039306b2e306b4e4c1ac2e341ad30c7bb03580272617181c9835a5d90d9c983592d835bd992d9c983590d83597180e4d5dc5c690e0d62e306b4c31eec60c63e06b11f1239306b08560e4c06c0ec06ce4c3ec06c3ec01d800d842b40769c9806ce4dc2cb6b0fb01b0313a15803b0036e165b5829701b117313a15a0765c60365c6076aae0367260365c60365c603672603643603612d80d90d9479ca5ce03600856249c982fd896c86c96c86c96c86c96c86d042b5529c9afd92664b6436c4e085656f51f4bf47f1ff9cb9c9afd92664b643662e51e37e21e50ad4971a8ce8e4c971a3934bb21b5fb21b12dbd992dc9992d8a46ea84fa10da07640607690180da49901b03b01b2030fb01b0fb00760036924d2034076901a01b5d0cc3b0fb00da4980da517171917c0ec00dba198760a1c06c41d486c06c86d24d01b60b45f03b39301b0b8c06ce4c06c86c06c96c06c96c06c86ca3ae52d701b00002e31db03b1db03b01db03b1db03b4966802e37a32f2c76c0769660769002e37a32f2c13f81d87fa5c64360764360005c60769764365c60764b6076f664b60845c6076c1617180d90d840800002e30fb01b0fb01b25b01b21b01b25b01b21b0076003691ad408102e365b28cc3ec0368d6036971ba180b8d1dc0ec00db2d946609dc1ee0764060764065c68c65c6a40640ec80c026cc5c6076918d20301d901a2e3582c4d980ed18ca2f81d85c680ecb8c0ece1d82c9b304de0ef40ec86c80c86c0ed20374340ece4c0ec2e303b3932034bb21b60b03b25b03b7b325b9b303b21b20763ee40681d8379018b8c0ec00e4c1ac06c0ec06c1ac3ec06c3ec01d80d8039306b01da726206b6a329cc1ac06c1c9803b1fb839301b6a329cc01b06b01b0e700539303b12e301c980d90d80d92d80d92d84239301b0000b8c6cc06c6cc06c6cc06c6cc00d91c9a00b8dd8cb9b1b300d9c980da0417180dbb19736099c06c37d2e321b01b21b0002e301b4bb21b2e301b25b01b7b325b0422e301b39300b8c06d0ac86c14000402e301b0fb01b0fb00760364b60364360364b6036436006c8e4d040902e363b278c3ec036726401d8e4c05c66fe036c764f1825f01b0d707260360d60360d60360d603618301b18301b18301b18301b007260d65c64035a7d8ff60d60360e4c06cb8c06d39301b0b8d01b4fb1fec01b06b01b0cf00e4c1ad01b0b8c0e4c06d2ec86ce4c06c96c06decc96c108e4c1ac5c603607691607680da45901b03b01b43ec06c3ec01d800da48b501da806d6bb2aac3ec036916401d801b6bb055584ae49e48e36e03603e02eaa436036856436a45a40ecb8c06cb8c0ed01b39301b2e301b2e301b39301b4bb21b6bb01b25b01b7b325baab01b21b01b55301f0176531b701b45049920d6049835899835899806b0093240358ed65dd9dac824d552835bb59776266546bc01e00e84990d83590d849a0d6aa5c60d6971aa0d67260d65c60d65c60d67260d6976436ed60d64b60d6f664b77760d64360d6ca635e0d6aa601e00e07612607680d83580d83580d81d80d835812600ec080d90d84990d9093406cb8c0ecb8c81d9c980d97180d97180d9c980da5d90db2980d92d80dbd992dd0d80d90d804983581d900d6ca650d83580d8d7bb583580d84990076006d94ca1b00d8dbb5d901b41ac31c2fc2dd14896aa8005534896aaaa8aa641d8aa6912d5555553041d954c07c05c03c01d5521b44b21b44b5525c6aa726a52e3539352ec86caa64b7076f664b683b21b5536bb576b5) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9 : 32 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := rdLv WT 10 1 0x3b01300c02004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 32) (nx := stop_x_9) (rdH 398 9 5 64 0 0 0x114856aa8004bb4856aaaaa5d8f664bb4856aaaaa5d8f664bb55) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 8594556426939911560
def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.not, [16]⟩, ⟨.and, [13, 17]⟩], 18⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 9) (p2 := 11) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127159__k13

theorem PEqualNP.Outside.V_meta_127159__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8594556426939911560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8594556426939911560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127159__k13.upper, PEqualNP.Outside.V_meta_127159__k13.lower⟩
